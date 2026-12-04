module

public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

/-!
# Graphs with Two Positive Adjacency Eigenvalues and Zero Nullity

This module formalizes **Oboudi's (2016) structural characterization** of finite simple graphs with
exactly two strictly positive adjacency eigenvalues and zero nullity (*Ars Math. Contemp.* 12,
271–286, Theorem 2.18), together with the canonical family of **reduced half-complete graphs**
`SimpleGraph.reducedHalfCompleteGraph t` ($G_t$, Duan et al. 2023; Oboudi 2016) and the universal
invertibility of `A(G_t) + I` for all `t ≥ 2`.

## Main declarations

* **Reduced half-complete graphs $G_t$**:
  - `SimpleGraph.reducedHalfCompleteGraph` (`_def`, `_adj`, `_two_mul_adj`,
    `_two_mul_add_one_adj`, `instDecidableRelReducedHalfCompleteGraphAdj`),
  - `SimpleGraph.reducedHalfCompleteGraphFourIsoPathGraph`,
  - `SimpleGraph.complDoubleNestedGraphIsoSubstReducedHalfCompleteGraph`,
  - `SimpleGraph.complDoubleNestedGraphSumBotIsoSubstReducedHalfCompleteGraph`,
  - `SimpleGraph.Embedding.reducedHalfCompleteGraphPred`,
    `SimpleGraph.Embedding.reducedHalfCompleteGraphOfLe`,
  - `SimpleGraph.isUnit_det_adjMatrix_add_one_reducedHalfCompleteGraph`.
* **Non-negative inertia obstructions**:
  - `SimpleGraph.nonnegInertia_adjMatrix_real_eq_card_pos_add_card_zero`,
  - `SimpleGraph.nonnegInertia_adjMatrix_real_le_of_embedding`,
  - `SimpleGraph.Iso.nonnegInertia_adjMatrix_real_eq`,
  - `SimpleGraph.three_le_nonnegInertia_bot_fin_three`,
  - `SimpleGraph.three_le_nonnegInertia_cycleGraph_four`,
  - `SimpleGraph.three_le_nonnegInertia_cycleGraph_five`,
  - `SimpleGraph.three_le_nonnegInertia_reducedHalfCompleteGraph_thirteen`,
  - `SimpleGraph.isChainGraph_compl_of_nonnegInertia_le_two`,
  - `SimpleGraph.isEmpty_embedding_reducedHalfCompleteGraph_thirteen_of_nonnegInertia_le_two`.
* **Oboudi's Theorem 2.18 (2016)**:
  - `SimpleGraph.oboudi_disconnected_two_pos_eigenvalues_zero_nullity`,
  - `SimpleGraph.oboudi_connected_two_pos_eigenvalues_zero_nullity`.
* **Concrete witnesses**:
  - `SimpleGraph.connected_reducedHalfCompleteGraph_four`,
  - `SimpleGraph.card_pos_adjEigenvalues_reducedHalfCompleteGraph_four`,
  - `SimpleGraph.card_zero_adjEigenvalues_reducedHalfCompleteGraph_four`,
  - `SimpleGraph.not_connected_top_fin_two_sum_top_fin_two`,
  - `SimpleGraph.card_pos_adjEigenvalues_top_fin_two_sum_top_fin_two`,
  - `SimpleGraph.card_zero_adjEigenvalues_top_fin_two_sum_top_fin_two`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Reduced Half-Complete Graphs `G_t` -/

section ReducedHalfComplete

/-- The **reduced half-complete graph** `G_t` on `Fin t` (Duan et al. 2023; Oboudi 2016).
With `s = t / 2`: `{0, ..., s - 1}` and `{s, ..., 2*s - 1}` each induce a clique; for `i < s` and
`s ≤ j < 2*s`, `i` and `j` are adjacent iff `2 * s ≤ i + j`; when `t = 2 * s + 1` is odd, vertex
`2 * s` is universal. -/
def reducedHalfCompleteGraph (t : ℕ) : SimpleGraph (Fin t) where
  Adj i j := i ≠ j ∧ (i.1 = 2 * (t / 2) ∨ j.1 = 2 * (t / 2) ∨
    (i.1 < t / 2 ∧ j.1 < t / 2) ∨ (t / 2 ≤ i.1 ∧ t / 2 ≤ j.1) ∨ 2 * (t / 2) ≤ i.1 + j.1)
  symm.symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 | h4 | h5 <;> omega⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `SimpleGraph.reducedHalfCompleteGraph`. -/
theorem reducedHalfCompleteGraph_def (t : ℕ) :
    (reducedHalfCompleteGraph t).Adj = fun i j ↦ i ≠ j ∧ (i.1 = 2 * (t / 2) ∨ j.1 = 2 * (t / 2) ∨
      (i.1 < t / 2 ∧ j.1 < t / 2) ∨ (t / 2 ≤ i.1 ∧ t / 2 ≤ j.1) ∨ 2 * (t / 2) ≤ i.1 + j.1) := rfl

/-- Adjacency characterization in `SimpleGraph.reducedHalfCompleteGraph`. -/
@[simp, grind =]
theorem reducedHalfCompleteGraph_adj {t : ℕ} {i j : Fin t} :
    (reducedHalfCompleteGraph t).Adj i j ↔ i ≠ j ∧ (i.1 = 2 * (t / 2) ∨ j.1 = 2 * (t / 2) ∨
      (i.1 < t / 2 ∧ j.1 < t / 2) ∨ (t / 2 ≤ i.1 ∧ t / 2 ≤ j.1) ∨ 2 * (t / 2) ≤ i.1 + j.1) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.reducedHalfCompleteGraph`. -/
instance instDecidableRelReducedHalfCompleteGraphAdj (t : ℕ) :
    DecidableRel (reducedHalfCompleteGraph t).Adj :=
  fun _ _ ↦ decidable_of_iff' _ reducedHalfCompleteGraph_adj

/-- Adjacency characterization in the even reduced half-complete graph `G_{2s}`. -/
theorem reducedHalfCompleteGraph_two_mul_adj {s : ℕ} {i j : Fin (2 * s)} :
    (reducedHalfCompleteGraph (2 * s)).Adj i j ↔
      i ≠ j ∧ ((i.1 < s ∧ j.1 < s) ∨ (s ≤ i.1 ∧ s ≤ j.1) ∨ 2 * s ≤ i.1 + j.1) := by
  have hi := i.isLt; have hj := j.isLt
  simp only [reducedHalfCompleteGraph_adj, Nat.mul_div_right s two_pos]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, by rcases h with h | h | h | h | h <;> omega⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, by rcases h with h | h | h <;> omega⟩⟩

/-- Adjacency characterization in the odd reduced half-complete graph `G_{2s + 1}`. -/
theorem reducedHalfCompleteGraph_two_mul_add_one_adj {s : ℕ} {i j : Fin (2 * s + 1)} :
    (reducedHalfCompleteGraph (2 * s + 1)).Adj i j ↔
      i ≠ j ∧ (i.1 = 2 * s ∨ j.1 = 2 * s ∨
        (i.1 < s ∧ j.1 < s) ∨ (s ≤ i.1 ∧ s ≤ j.1) ∨ 2 * s ≤ i.1 + j.1) := by
  simp only [reducedHalfCompleteGraph_adj, show (2 * s + 1) / 2 = s by omega]

/-- Explicit isomorphism `reducedHalfCompleteGraph 4 ≃g pathGraph 4` sending
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 3`, `3 ↦ 2`. -/
def reducedHalfCompleteGraphFourIsoPathGraph :
    reducedHalfCompleteGraph 4 ≃g pathGraph 4 where
  toFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  invFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Complement bridge for even `t = 2 * s`: `(doubleNestedGraph a b)ᶜ` is isomorphic to the
clique-substitution of `reducedHalfCompleteGraph (2 * s)` with part sizes concatenating `a` and
`b`. -/
def complDoubleNestedGraphIsoSubstReducedHalfCompleteGraph {s : ℕ} (a b : Fin s → ℕ) :
    let p : Fin (2 * s) → ℕ :=
      fun k ↦ if h : k.1 < s then a ⟨k.1, h⟩ else b ⟨k.1 - s, by omega⟩
    (doubleNestedGraph a b)ᶜ ≃g
      (reducedHalfCompleteGraph (2 * s)).subst (fun i ↦ (⊤ : SimpleGraph (Fin (p i)))) := by
  intro p
  have hp_lt (i : Fin s) : p ⟨i.1, by omega⟩ = a i := by simp only [p, i.isLt, ↓reduceDIte]
  have hp_ge (j : Fin s) : p ⟨s + j.1, by omega⟩ = b j := by
    simp only [p, show ¬ s + j.1 < s by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  let toF : DoubleNestedVert a b → Σ i : Fin (2 * s), Fin (p i)
    | .inl ⟨i, u⟩ => ⟨⟨i.1, by omega⟩, u.cast (hp_lt i).symm⟩
    | .inr ⟨j, v⟩ => ⟨⟨s + j.1, by omega⟩, v.cast (hp_ge j).symm⟩
  let invF : (Σ i : Fin (2 * s), Fin (p i)) → DoubleNestedVert a b := fun ⟨k, w⟩ ↦
    if h : k.1 < s then .inl ⟨⟨k.1, h⟩, w.cast (by simp only [p, h, ↓reduceDIte])⟩
    else .inr ⟨⟨k.1 - s, by omega⟩, w.cast (by simp only [p, h, ↓reduceDIte])⟩
  have hadj_map : ∀ x y : DoubleNestedVert a b,
      ((reducedHalfCompleteGraph (2 * s)).subst
        (fun i ↦ (⊤ : SimpleGraph (Fin (p i))))).Adj (toF x) (toF y) ↔
        (doubleNestedGraph a b)ᶜ.Adj x y := by
    rintro (⟨i₁, u₁⟩ | ⟨j₁, v₁⟩) (⟨i₂, u₂⟩ | ⟨j₂, v₂⟩) <;> dsimp only [toF]
    · by_cases hi : i₁ = i₂
      · subst hi; rw [subst_adj_mk_same, top_adj, compl_adj]; simp [Fin.ext_iff]
      · have hne : (⟨i₁.1, by omega⟩ : Fin (2 * s)) ≠ ⟨i₂.1, by omega⟩ :=
          fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
        rw [subst_adj_mk_of_ne hne, reducedHalfCompleteGraph_two_mul_adj, compl_adj]
        simp [hne, i₁.isLt, i₂.isLt, hi]
    · have hne : (⟨i₁.1, by omega⟩ : Fin (2 * s)) ≠ ⟨s + j₂.1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [subst_adj_mk_of_ne hne, reducedHalfCompleteGraph_two_mul_adj, compl_adj]
      have := i₁.isLt; have := j₂.isLt
      simp only [hne, ne_eq, not_false_eq_true, true_and, Sum.inl_ne_inr,
        doubleNestedGraph_adj_inl_inr, not_lt]; omega
    · have hne : (⟨s + j₁.1, by omega⟩ : Fin (2 * s)) ≠ ⟨i₂.1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [subst_adj_mk_of_ne hne, reducedHalfCompleteGraph_two_mul_adj, compl_adj]
      have := j₁.isLt; have := i₂.isLt
      simp only [hne, ne_eq, not_false_eq_true, true_and, Sum.inr_ne_inl,
        doubleNestedGraph_adj_inr_inl, not_lt]; omega
    · by_cases hj : j₁ = j₂
      · subst hj; rw [subst_adj_mk_same, top_adj, compl_adj]; simp [Fin.ext_iff]
      · have hne : (⟨s + j₁.1, by omega⟩ : Fin (2 * s)) ≠ ⟨s + j₂.1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; exact hj (Fin.ext (by omega))
        rw [subst_adj_mk_of_ne hne, reducedHalfCompleteGraph_two_mul_adj, compl_adj]; simp [hne, hj]
  refine ⟨⟨toF, invF, fun x ↦ ?_, fun y ↦ ?_⟩, fun {x y} ↦ hadj_map x y⟩
  · rcases x with ⟨i, u⟩ | ⟨j, v⟩; · simp [toF, invF, i.isLt]
    simp only [toF, invF, show ¬ s + j.1 < s by omega, ↓reduceDIte, Sum.inr.injEq]
    exact Sigma.ext (Fin.ext (by dsimp; omega))
      ((Fin.heq_ext_iff (by congr 1; exact Fin.ext (by dsimp; omega))).mpr (by simp))
  · rcases y with ⟨k, w⟩; by_cases h : k.1 < s
    · simp only [invF, toF, h, ↓reduceDIte]
      exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff (by simp [p, h])).mpr (by simp))
    · simp only [invF, toF, h, ↓reduceDIte]
      exact Sigma.ext (Fin.ext (by dsimp; omega))
        ((Fin.heq_ext_iff (by congr 1; exact Fin.ext (by dsimp; omega))).mpr (by simp))

/-- Complement bridge for odd `t = 2 * s + 1`: `(doubleNestedGraph a b ⊕g ⊥_k)ᶜ` is isomorphic to
the clique-substitution of `reducedHalfCompleteGraph (2 * s + 1)` extending `a, b` with part size
`k` at the universal vertex `2 * s`. -/
def complDoubleNestedGraphSumBotIsoSubstReducedHalfCompleteGraph {s k : ℕ}
    (a b : Fin s → ℕ) :
    let p : Fin (2 * s + 1) → ℕ :=
      fun idx ↦ if h1 : idx.1 < s then a ⟨idx.1, h1⟩
        else if h2 : idx.1 < 2 * s then b ⟨idx.1 - s, by omega⟩ else k
    (doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k)))ᶜ ≃g
      (reducedHalfCompleteGraph (2 * s + 1)).subst (fun i ↦ (⊤ : SimpleGraph (Fin (p i)))) := by
  intro p
  let q : Fin (2 * s) → ℕ :=
    fun idx ↦ if h : idx.1 < s then a ⟨idx.1, h⟩ else b ⟨idx.1 - s, by omega⟩
  let eEven := complDoubleNestedGraphIsoSubstReducedHalfCompleteGraph a b
  have hp_lt (i : Fin (2 * s)) : p ⟨i.1, by omega⟩ = q i := by
    simp only [p, q]; by_cases h1 : i.1 < s; exacts [by simp [h1], by simp [h1, i.isLt]]
  have hp_last : p ⟨2 * s, by omega⟩ = k := by simp [p, show ¬ 2 * s < s by omega]
  let liftEven : (Σ i : Fin (2 * s), Fin (q i)) → Σ i : Fin (2 * s + 1), Fin (p i) :=
    fun z ↦ ⟨⟨z.1.1, by omega⟩, z.2.cast (hp_lt z.1).symm⟩
  let toF : DoubleNestedVert a b ⊕ Fin k → Σ i : Fin (2 * s + 1), Fin (p i)
    | .inl x => liftEven (eEven x) | .inr z => ⟨⟨2 * s, by omega⟩, z.cast hp_last.symm⟩
  let invF : (Σ i : Fin (2 * s + 1), Fin (p i)) → DoubleNestedVert a b ⊕ Fin k := fun ⟨idx, w⟩ ↦
    if h : idx.1 < 2 * s then .inl (eEven.symm ⟨⟨idx.1, h⟩, w.cast (hp_lt ⟨idx.1, h⟩)⟩)
    else .inr (w.cast (by
      rw [show idx = ⟨2 * s, by omega⟩ from Fin.ext (by dsimp; omega), hp_last]))
  have hsub : ∀ u v : Σ i : Fin (2 * s), Fin (q i),
      ((reducedHalfCompleteGraph (2 * s + 1)).subst
        (fun i ↦ (⊤ : SimpleGraph (Fin (p i))))).Adj (liftEven u) (liftEven v) ↔
      ((reducedHalfCompleteGraph (2 * s)).subst
        (fun i ↦ (⊤ : SimpleGraph (Fin (q i))))).Adj u v := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩; by_cases hi : i₁ = i₂
    · subst hi; dsimp only [liftEven]; rw [subst_adj_mk_same, subst_adj_mk_same, top_adj, top_adj,
        ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff, Fin.val_cast, Fin.val_cast]
    · have hne : (⟨i₁.1, by omega⟩ : Fin (2 * s + 1)) ≠ ⟨i₂.1, by omega⟩ :=
        fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
      dsimp only [liftEven]; rw [subst_adj_mk_of_ne hne, subst_adj_mk_of_ne hi,
        reducedHalfCompleteGraph_two_mul_add_one_adj, reducedHalfCompleteGraph_two_mul_adj]
      have := i₁.isLt; have := i₂.isLt
      simp only [hne, hi, ne_eq, not_false_eq_true, true_and]; omega
  have hadj_map : ∀ x y : DoubleNestedVert a b ⊕ Fin k,
      ((reducedHalfCompleteGraph (2 * s + 1)).subst
        (fun i ↦ (⊤ : SimpleGraph (Fin (p i))))).Adj (toF x) (toF y) ↔
        (doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k)))ᶜ.Adj x y := by
    rintro (x | z₁) (y | z₂) <;> dsimp only [toF]
    · rw [hsub (eEven x) (eEven y), eEven.map_rel_iff]; simp [compl_adj]
    · have hne : (⟨(eEven x).1.1, by omega⟩ : Fin (2 * s + 1)) ≠ ⟨2 * s, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := (eEven x).1.isLt; omega
      dsimp only [liftEven]; rw [subst_adj_mk_of_ne hne,
        reducedHalfCompleteGraph_two_mul_add_one_adj, compl_adj]; simp [hne]
    · have hne : (⟨2 * s, by omega⟩ : Fin (2 * s + 1)) ≠ ⟨(eEven y).1.1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := (eEven y).1.isLt; omega
      dsimp only [liftEven]; rw [subst_adj_mk_of_ne hne,
        reducedHalfCompleteGraph_two_mul_add_one_adj, compl_adj]; simp [hne]
    · rw [subst_adj_mk_same, top_adj, compl_adj]; simp [Fin.ext_iff]
  refine ⟨⟨toF, invF, fun x ↦ ?_, fun y ↦ ?_⟩, fun {x y} ↦ hadj_map x y⟩
  · rcases x with x | z
    · have hlt : (eEven x).1.1 < 2 * s := (eEven x).1.isLt
      simp only [toF, liftEven, invF, hlt, ↓reduceDIte, Sum.inl.injEq]
      have hpair : (⟨⟨(eEven x).1.1, hlt⟩,
          ((eEven x).2.cast (hp_lt (eEven x).1).symm).cast (hp_lt ⟨(eEven x).1.1, hlt⟩)⟩ :
          Σ i : Fin (2 * s), Fin (q i)) = eEven x :=
        Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by simp))
      rw [hpair, eEven.symm_apply_apply]
    · simp only [toF, invF, show ¬ 2 * s < 2 * s by omega, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by simp)
  · rcases y with ⟨idx, w⟩; by_cases h : idx.1 < 2 * s
    · simp only [invF, toF, h, ↓reduceDIte]
      have happ : eEven (eEven.symm ⟨⟨idx.1, h⟩, w.cast (hp_lt ⟨idx.1, h⟩)⟩) =
          ⟨⟨idx.1, h⟩, w.cast (hp_lt ⟨idx.1, h⟩)⟩ := eEven.apply_symm_apply _
      rw [happ]; exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by simp [liftEven]))
    · simp only [invF, toF, h, ↓reduceDIte]
      have hidx : (⟨2 * s, by omega⟩ : Fin (2 * s + 1)) = idx := Fin.ext (by dsimp; omega)
      exact Sigma.ext hidx ((Fin.heq_ext_iff (congrArg p hidx)).mpr (by simp))

/-- One-step induced subgraph embedding `G_{t - 1} ↪g G_t` for every `t ≥ 3`. -/
def Embedding.reducedHalfCompleteGraphPred (t : ℕ) (ht : 3 ≤ t) :
    reducedHalfCompleteGraph (t - 1) ↪g reducedHalfCompleteGraph t := by
  by_cases hpar : t % 2 = 0
  · let s := t / 2
    let f : Fin (t - 1) → Fin t := fun k ↦
      if h1 : k.1 < s - 1 then ⟨k.1, by omega⟩
      else if h2 : k.1 < 2 * (s - 1) then ⟨k.1 + 2, by omega⟩ else ⟨s - 1, by omega⟩
    have hf_val (k : Fin (t - 1)) : (f k).1 =
        if k.1 < s - 1 then k.1 else if k.1 < 2 * (s - 1) then k.1 + 2 else s - 1 := by
      dsimp only [f]; split_ifs <;> rfl
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hv := congrArg Fin.val hij; rw [hf_val i, hf_val j] at hv
      have := i.isLt; have := j.isLt; split_ifs at hv <;> exact Fin.ext (by omega)
    refine ⟨⟨f, hf_inj⟩, fun {i j} ↦ ?_⟩
    have hdiv1 : (t - 1) / 2 = s - 1 := by omega
    simp only [Function.Embedding.coeFn_mk, reducedHalfCompleteGraph_adj, hdiv1]
    rw [hf_inj.ne_iff, hf_val i, hf_val j]; refine and_congr_right fun _ ↦ ?_
    have := i.isLt; have := j.isLt; split_ifs <;> omega
  · let f : Fin (t - 1) → Fin t := fun k ↦ ⟨k.1, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Fin.ext (by simpa [f] using congrArg Fin.val h)
    refine ⟨⟨f, hf_inj⟩, fun {i j} ↦ ?_⟩
    have hdiv1 : (t - 1) / 2 = t / 2 := by omega
    simp only [Function.Embedding.coeFn_mk, reducedHalfCompleteGraph_adj, hdiv1]
    rw [hf_inj.ne_iff]

/-- Induced subgraph chain: `G_{t₁} ↪g G_{t₂}` whenever `2 ≤ t₁ ≤ t₂`. -/
def Embedding.reducedHalfCompleteGraphOfLe {t₁ t₂ : ℕ} (h1 : 2 ≤ t₁) (hle : t₁ ≤ t₂) :
    reducedHalfCompleteGraph t₁ ↪g reducedHalfCompleteGraph t₂ := by
  induction t₂ with
  | zero => exact absurd (h1.trans hle) (by omega)
  | succ n ih =>
    by_cases heq : t₁ = n + 1
    · subst heq; exact Embedding.refl
    · exact (Embedding.reducedHalfCompleteGraphPred (n + 1) (by omega)).comp (ih (by omega))

private lemma adjMatrix_add_one_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    ((G.adjMatrix ℝ + 1) *ᵥ x) i = ∑ j : V, if G.Adj i j ∨ i = j then x j else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, adjMatrix_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j
    · simp only [hadj, hij, ↓reduceIte, or_false]; ring
    · simp only [hadj, hij, ↓reduceIte, or_self]; ring

private lemma sum_ite_sub_ite_eq_single {m : ℕ} {P Q : Fin m → Prop} [DecidablePred P]
    [DecidablePred Q] (x : Fin m → ℝ) (k : Fin m) (hPk : P k) (hQk : ¬ Q k)
    (heq : ∀ j, j ≠ k → (P j ↔ Q j)) :
    (∑ j : Fin m, ((if P j then x j else 0) - (if Q j then x j else 0))) = x k := by
  rw [Finset.sum_eq_single k]
  · simp [hPk, hQk]
  · intro j _ hjk; simp [heq j hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma mulVec_adjMatrix_add_one_reducedHalfCompleteGraph_two_mul_injective (s : ℕ) :
    Function.Injective (((reducedHalfCompleteGraph (2 * s)).adjMatrix ℝ + 1).mulVecLin) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  have hrow (i : Fin (2 * s)) :
      ∑ j : Fin (2 * s),
        (if (reducedHalfCompleteGraph (2 * s)).Adj i j ∨ i = j then x j else 0) = 0 := by
    simpa only [Matrix.mulVecLin_apply, adjMatrix_add_one_mulVec_apply, Pi.zero_apply] using
      congrFun hx i
  have hrow_side : (∀ i : Fin (2 * s), i.1 < s →
      (∑ j : Fin (2 * s), if j.1 < s ∨ 2 * s ≤ i.1 + j.1 then x j else 0) = 0) ∧
      (∀ i : Fin (2 * s), s ≤ i.1 →
      (∑ j : Fin (2 * s), if s ≤ j.1 ∨ 2 * s ≤ i.1 + j.1 then x j else 0) = 0) := by
    refine ⟨fun i hi ↦ (Finset.sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl).trans (hrow i),
      fun i hi ↦ (Finset.sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl).trans (hrow i)⟩
    · rw [reducedHalfCompleteGraph_two_mul_adj]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp only [hij, ne_eq, not_false_eq_true, true_and, or_false]; omega
    · rw [reducedHalfCompleteGraph_two_mul_adj]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp only [hij, ne_eq, not_false_eq_true, true_and, or_false]; omega
  have hx_right_gt (k : Fin (2 * s)) (hk : s < k.1) : x k = 0 := by
    let i₁ : Fin (2 * s) := ⟨2 * s - k.1, by omega⟩
    let i₀ : Fin (2 * s) := ⟨2 * s - k.1 - 1, by omega⟩
    have hdiff : (∑ j : Fin (2 * s), ((if j.1 < s ∨ 2 * s ≤ i₁.1 + j.1 then x j else 0) -
        (if j.1 < s ∨ 2 * s ≤ i₀.1 + j.1 then x j else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, hrow_side.1 i₁ (by dsimp [i₁]; omega),
        hrow_side.1 i₀ (by dsimp [i₀]; omega), sub_self]
    rwa [sum_ite_sub_ite_eq_single x k (Or.inr (by dsimp [i₁]; omega)) (by dsimp [i₀]; omega)
      fun j hjk ↦ by have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); dsimp [i₀, i₁]; omega] at hdiff
  have hx_right (k : Fin (2 * s)) (hk : s ≤ k.1) : x k = 0 := by
    by_cases hlt : s < k.1; · exact hx_right_gt k hlt
    have hks_row := hrow_side.2 k hk
    rwa [Finset.sum_eq_single k (fun j _ hjk ↦ by
      by_cases hj : s ≤ j.1 ∨ 2 * s ≤ k.1 + j.1
      · have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); simp [hj, hx_right_gt j (by omega)]
      · simp [hj]) (fun hk' ↦ absurd (Finset.mem_univ k) hk'),
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hk) h] at hks_row
  have hx_left_pos (k : Fin (2 * s)) (hk0 : 0 < k.1) (hks : k.1 < s) : x k = 0 := by
    let i₁ : Fin (2 * s) := ⟨2 * s - k.1, by omega⟩
    let i₀ : Fin (2 * s) := ⟨2 * s - k.1 - 1, by omega⟩
    have hdiff : (∑ j : Fin (2 * s), ((if s ≤ j.1 ∨ 2 * s ≤ i₁.1 + j.1 then x j else 0) -
        (if s ≤ j.1 ∨ 2 * s ≤ i₀.1 + j.1 then x j else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, hrow_side.2 i₁ (by dsimp [i₁]; omega),
        hrow_side.2 i₀ (by dsimp [i₀]; omega), sub_self]
    rwa [sum_ite_sub_ite_eq_single x k (Or.inr (by dsimp [i₁]; omega)) (by dsimp [i₀]; omega)
      fun j hjk ↦ by have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); dsimp [i₀, i₁]; omega] at hdiff
  ext k; change x k = 0
  by_cases hk : s ≤ k.1; · exact hx_right k hk
  by_cases hk0 : 0 < k.1; · exact hx_left_pos k hk0 (by omega)
  have h0 := hrow_side.1 k (by omega)
  rwa [Finset.sum_eq_single k (fun j _ hjk ↦ by
    have : j.1 ≠ 0 := fun h ↦ hjk (Fin.ext (by omega))
    by_cases hjs : s ≤ j.1; exacts [by simp [hx_right j hjs],
      by simp [hx_left_pos j (by omega) (by omega)]])
    (fun hk' ↦ absurd (Finset.mem_univ k) hk'),
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h] at h0

/-- **Universal non-singularity at `-1`**: for every `t ≥ 2`, `A(G_t) + I` is invertible over `ℝ`.
-/
theorem isUnit_det_adjMatrix_add_one_reducedHalfCompleteGraph (t : ℕ) (ht : 2 ≤ t) :
    IsUnit (((reducedHalfCompleteGraph t).adjMatrix ℝ + 1).det) := by
  have hinj : Function.Injective (((reducedHalfCompleteGraph t).adjMatrix ℝ + 1).mulVecLin) := by
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show s + s = 2 * s by omega]
      exact mulVec_adjMatrix_add_one_reducedHalfCompleteGraph_two_mul_injective s
    · have hs : 1 ≤ s := by omega
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
      have hrow (i : Fin (2 * s + 1)) :
          ∑ j : Fin (2 * s + 1),
            (if (reducedHalfCompleteGraph (2 * s + 1)).Adj i j ∨ i = j then x j else 0) = 0 := by
        simpa only [Matrix.mulVecLin_apply, adjMatrix_add_one_mulVec_apply, Pi.zero_apply] using
          congrFun hx i
      let i0 : Fin (2 * s + 1) := ⟨0, by omega⟩; let is_ : Fin (2 * s + 1) := ⟨s, by omega⟩
      let ilast : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
      have hx_last : x ilast = 0 := by
        have hcomb : (∑ j : Fin (2 * s + 1),
            ((if (reducedHalfCompleteGraph (2 * s + 1)).Adj i0 j ∨ i0 = j then x j else 0) +
              (if (reducedHalfCompleteGraph (2 * s + 1)).Adj is_ j ∨ is_ = j then x j else 0) -
              (if (reducedHalfCompleteGraph (2 * s + 1)).Adj ilast j ∨ ilast = j
                then x j else 0))) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow i0, hrow is_, hrow ilast]; ring
        rw [Finset.sum_eq_single ilast] at hcomb
        · have h1 : (reducedHalfCompleteGraph (2 * s + 1)).Adj i0 ilast ∨ i0 = ilast :=
            Or.inl (reducedHalfCompleteGraph_two_mul_add_one_adj.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega,
                by dsimp [ilast]; omega⟩)
          have h2 : (reducedHalfCompleteGraph (2 * s + 1)).Adj is_ ilast ∨ is_ = ilast :=
            Or.inl (reducedHalfCompleteGraph_two_mul_add_one_adj.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [is_, ilast] at this; omega,
                by dsimp [ilast]; omega⟩)
          simp only [h1, h2, or_true, ↓reduceIte] at hcomb; linarith
        · intro j _ hjl
          have hjlt : j.1 < 2 * s := by
            have : j.1 ≠ 2 * s := fun h ↦ hjl (Fin.ext h); have := j.isLt; omega
          have h3 : (reducedHalfCompleteGraph (2 * s + 1)).Adj ilast j ∨ ilast = j :=
            Or.inl (reducedHalfCompleteGraph_two_mul_add_one_adj.mpr
              ⟨Ne.symm hjl, by dsimp [ilast]; omega⟩)
          by_cases hjs : j.1 < s
          · have h1 : (reducedHalfCompleteGraph (2 * s + 1)).Adj i0 j ∨ i0 = j :=
              if h0j : i0 = j then Or.inr h0j else Or.inl
                (reducedHalfCompleteGraph_two_mul_add_one_adj.mpr ⟨h0j, by dsimp [i0]; omega⟩)
            have h2 : ¬ ((reducedHalfCompleteGraph (2 * s + 1)).Adj is_ j ∨ is_ = j) := by
              rintro (hadj | heq)
              · rw [reducedHalfCompleteGraph_two_mul_add_one_adj] at hadj
                dsimp [is_] at hadj; omega
              · have := congrArg Fin.val heq; dsimp [is_] at this; omega
            simp only [h1, h2, h3, ↓reduceIte]; ring
          · have h1 : ¬ ((reducedHalfCompleteGraph (2 * s + 1)).Adj i0 j ∨ i0 = j) := by
              rintro (hadj | heq)
              · rw [reducedHalfCompleteGraph_two_mul_add_one_adj] at hadj
                dsimp [i0] at hadj; omega
              · have := congrArg Fin.val heq; dsimp [i0] at this; omega
            have h2 : (reducedHalfCompleteGraph (2 * s + 1)).Adj is_ j ∨ is_ = j :=
              if hsj : is_ = j then Or.inr hsj else Or.inl
                (reducedHalfCompleteGraph_two_mul_add_one_adj.mpr ⟨hsj, by dsimp [is_]; omega⟩)
            simp only [h1, h2, h3, ↓reduceIte]; ring
        · intro hl; exact absurd (Finset.mem_univ ilast) hl
      let x' : Fin (2 * s) → ℝ := fun k ↦ x ⟨k.1, by omega⟩
      have hx'_zero : ((reducedHalfCompleteGraph (2 * s)).adjMatrix ℝ + 1).mulVecLin x' = 0 := by
        ext i; simp only [Matrix.mulVecLin_apply, adjMatrix_add_one_mulVec_apply, Pi.zero_apply]
        have hsum_split : (∑ j : Fin (2 * s + 1),
            if (reducedHalfCompleteGraph (2 * s + 1)).Adj ⟨i.1, by omega⟩ j ∨
              (⟨i.1, by omega⟩ : Fin (2 * s + 1)) = j then x j else 0) =
            ∑ j : Fin (2 * s),
              if (reducedHalfCompleteGraph (2 * s)).Adj i j ∨ i = j then x' j else 0 := by
          rw [Fin.sum_univ_castSucc, show Fin.last (2 * s) = ilast from Fin.ext rfl, hx_last,
            ite_self, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl
          by_cases hij : i = j; · subst hij; simp [Fin.ext_iff]
          have hne : (⟨i.1, by omega⟩ : Fin (2 * s + 1)) ≠ j.castSucc :=
            fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
          rw [reducedHalfCompleteGraph_two_mul_add_one_adj, reducedHalfCompleteGraph_two_mul_adj]
          have := i.isLt; have := j.isLt
          simp only [hne, hij, ne_eq, not_false_eq_true, true_and, or_false, Fin.val_castSucc]
          omega
        exact hsum_split.symm.trans (hrow ⟨i.1, by omega⟩)
      have hx'_eq : x' = 0 := mulVec_adjMatrix_add_one_reducedHalfCompleteGraph_two_mul_injective s
        (hx'_zero.trans (map_zero _).symm)
      ext k; change x k = 0; by_cases hlt : k.1 < 2 * s
      · exact congrFun hx'_eq ⟨k.1, hlt⟩
      · rw [show k = ilast from Fin.ext (by dsimp [ilast]; omega), hx_last]
  refine isUnit_iff_ne_zero.mpr fun hdet0 ↦ ?_
  obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hx0 (hinj (by rw [Matrix.mulVecLin_apply, hAx, map_zero]))

end ReducedHalfComplete

/-! ### 2. Non-Negative Inertia Bridge and Small-Graph Obstructions -/

section NonnegInertiaObstructions

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- For every finite simple graph `G`, `G.isHermitian_adjMatrix_real.nonnegInertia` equals the sum
of the number of strictly positive adjacency eigenvalues and the nullity. -/
theorem nonnegInertia_adjMatrix_real_eq_card_pos_add_card_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.isHermitian_adjMatrix_real.nonnegInertia =
      (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card +
        (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0).card := by
  let hA := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hnonneg : hA.nonnegInertia =
      (Finset.univ.filter fun i ↦ 0 ≤ G.adjEigenvalues i).card := by
    rw [hA.nonnegInertia_def]
    refine Finset.card_bij (fun v _ ↦ e.symm v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun i hi ↦ ⟨e i, ?_, e.symm_apply_apply i⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def, hA] using hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def, hA] using hi
  have hunion : (Finset.univ.filter fun i ↦ 0 ≤ G.adjEigenvalues i) =
      (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i) ∪
        (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i)
      (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0) :=
    Finset.disjoint_left.mpr fun i hp hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hz; linarith
  rw [hnonneg, hunion, Finset.card_union_of_disjoint hdisj]

/-- Induced graph embeddings preserve monotonicity of `nonnegInertia` of the real adjacency matrix.
-/
theorem nonnegInertia_adjMatrix_real_le_of_embedding [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) :
    G.isHermitian_adjMatrix_real.nonnegInertia ≤ H.isHermitian_adjMatrix_real.nonnegInertia := by
  have hsub : (H.adjMatrix ℝ).submatrix f f = G.adjMatrix ℝ := by ext u v; simp [f.map_adj_iff]
  have hle := H.isHermitian_adjMatrix_real.nonnegInertia_submatrix_le f.toEmbedding
  rwa [Matrix.IsHermitian.nonnegInertia_congr hsub
    (H.isHermitian_adjMatrix_real.submatrix f.toEmbedding) G.isHermitian_adjMatrix_real] at hle

/-- Graph isomorphisms preserve `nonnegInertia` of the real adjacency matrix. -/
theorem Iso.nonnegInertia_adjMatrix_real_eq [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.isHermitian_adjMatrix_real.nonnegInertia = H.isHermitian_adjMatrix_real.nonnegInertia :=
  le_antisymm (nonnegInertia_adjMatrix_real_le_of_embedding e.toEmbedding)
    (nonnegInertia_adjMatrix_real_le_of_embedding e.symm.toEmbedding)

/-- Obstruction 1: the edgeless graph `⊥ : SimpleGraph (Fin 3)` (`3K_1`) has `nonnegInertia = 3`.
-/
theorem three_le_nonnegInertia_bot_fin_three :
    3 ≤ (⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix_real.nonnegInertia := by
  rw [Matrix.IsHermitian.nonnegInertia_congr (adjMatrix_bot : (⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ
    = 0) (⊥ : SimpleGraph (Fin 3)).isHermitian_adjMatrix_real Matrix.isHermitian_zero,
    Matrix.IsHermitian.nonnegInertia_zero, Fintype.card_fin]

private lemma three_le_nonnegInertia_of_three_vecs {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (v₁ v₂ v₃ : Fin n → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂, v₃])
    (hpsd : ∀ a b c : ℝ,
      0 ≤ (a • v₁ + b • v₂ + c • v₃) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (a • v₁ + b • v₂ + c • v₃))) :
    3 ≤ G.isHermitian_adjMatrix_real.nonnegInertia := by
  let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range ![v₁, v₂, v₃])
  have hfin : Module.finrank ℝ U = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hnonneg : ∀ v ∈ U, 0 ≤ RCLike.re (star v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
    intro v hv; rw [Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
    rw [show (∑ i : Fin 3, c i • (![v₁, v₂, v₃] i)) = c 0 • v₁ + c 1 • v₂ + c 2 • v₃ by
      simp [Fin.sum_univ_three, add_assoc]]
    simpa [RCLike.re_to_real] using hpsd (c 0) (c 1) (c 2)
  have hle := G.isHermitian_adjMatrix_real.finrank_le_nonnegInertia_of_nonneg U hnonneg
  omega

/-- Obstruction 2: `cycleGraph 4` (`C_4`) has `nonnegInertia ≥ 3` (eigenvalues `2, 0, 0, -2`). -/
theorem three_le_nonnegInertia_cycleGraph_four :
    3 ≤ (cycleGraph 4).isHermitian_adjMatrix_real.nonnegInertia := by
  let v₁ : Fin 4 → ℝ := ![1, 1, 1, 1]; let v₂ : Fin 4 → ℝ := ![1, 0, -1, 0]
  let v₃ : Fin 4 → ℝ := ![0, 1, 0, -1]
  have hli : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, v₃] at h0 h1 h2 h3
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i; fin_cases i; exacts [hc0, hc1, hc2]
  refine three_le_nonnegInertia_of_three_vecs v₁ v₂ v₃ hli fun a b c ↦ ?_
  have hd : ∀ i j : Fin 4, ((cycleGraph 4).Adj i j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 2) := by decide
  rw [show (a • v₁ + b • v₂ + c • v₃) ⬝ᵥ ((cycleGraph 4).adjMatrix ℝ *ᵥ
      (a • v₁ + b • v₂ + c • v₃)) = 8 * a ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, adjMatrix_apply, v₁, v₂, v₃, hd]; ring]
  positivity

/-- Obstruction 3: `cycleGraph 5` (`C_5`) has `nonnegInertia ≥ 3` (eigenvalues `2`, and double
`(-1 + √5)/2 > 0`). -/
theorem three_le_nonnegInertia_cycleGraph_five :
    3 ≤ (cycleGraph 5).isHermitian_adjMatrix_real.nonnegInertia := by
  let v₁ : Fin 5 → ℝ := ![1, 1, 1, 1, 1]; let v₂ : Fin 5 → ℝ := ![2, 1, -2, -2, 1]
  let v₃ : Fin 5 → ℝ := ![0, 1, 1, -1, -1]
  have hli : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, v₃] at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i; fin_cases i; exacts [hc0, hc1, hc2]
  refine three_le_nonnegInertia_of_three_vecs v₁ v₂ v₃ hli fun a b c ↦ ?_
  have hd : ∀ i j : Fin 5, ((cycleGraph 5).Adj i j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 3) := by decide
  rw [show (a • v₁ + b • v₂ + c • v₃) ⬝ᵥ ((cycleGraph 5).adjMatrix ℝ *ᵥ
      (a • v₁ + b • v₂ + c • v₃)) = 10 * a ^ 2 + 8 * b ^ 2 + 2 * c ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, adjMatrix_apply, v₁, v₂, v₃, hd]; ring]
  positivity

/-- Obstruction 4 (sharpness of `t ≤ 12`): `reducedHalfCompleteGraph 13` (`G_{13}`) has
`nonnegInertia ≥ 3`. -/
theorem three_le_nonnegInertia_reducedHalfCompleteGraph_thirteen :
    3 ≤ (reducedHalfCompleteGraph 13).isHermitian_adjMatrix_real.nonnegInertia := by
  let v₁ : Fin 13 → ℝ := fun i ↦ if i.1 < 6 then 1 else 0
  let v₂ : Fin 13 → ℝ := fun i ↦ if 6 ≤ i.1 ∧ i.1 < 12 then 1 else 0
  let v₃ : Fin 13 → ℝ := ![1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1]
  have hli : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h2 := congrFun hc 2; have h8 := congrFun hc 8; have h12 := congrFun hc 12
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, v₃] at h2 h8 h12
    norm_num at h2 h8 h12; intro i; fin_cases i; exacts [h2, h8, h12]
  let A := (reducedHalfCompleteGraph 13).adjMatrix ℝ
  have hAv₃ : A *ᵥ v₃ = 0 := by
    ext i; simp only [A, Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.zero_apply]
    fin_cases i <;> simp [Fin.sum_univ_succ, v₃]
  have hv₁Av₁ : v₁ ⬝ᵥ (A *ᵥ v₁) = 30 := by
    simp [A, dotProduct, Matrix.mulVec, adjMatrix_apply, Fin.sum_univ_succ, v₁]; norm_num
  have hv₁Av₂ : v₁ ⬝ᵥ (A *ᵥ v₂) = 15 := by
    simp [A, dotProduct, Matrix.mulVec, adjMatrix_apply, Fin.sum_univ_succ, v₁, v₂]; norm_num
  have hv₂Av₂ : v₂ ⬝ᵥ (A *ᵥ v₂) = 30 := by
    simp [A, dotProduct, Matrix.mulVec, adjMatrix_apply, Fin.sum_univ_succ, v₂]; norm_num
  have hsymm (x y : Fin 13 → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    calc x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (A *ᵥ x) := by rw [transpose_adjMatrix, dotProduct_comm]
  refine three_le_nonnegInertia_of_three_vecs v₁ v₂ v₃ hli fun a b c ↦ ?_
  have hv₂Av₁ : v₂ ⬝ᵥ (A *ᵥ v₁) = 15 := (hsymm v₂ v₁).trans hv₁Av₂
  have hAv₃_dot (w : Fin 13 → ℝ) : w ⬝ᵥ (A *ᵥ v₃) = 0 := by rw [hAv₃, dotProduct_zero]
  rw [show (a • v₁ + b • v₂ + c • v₃) ⬝ᵥ ((reducedHalfCompleteGraph 13).adjMatrix ℝ *ᵥ
      (a • v₁ + b • v₂ + c • v₃)) = 30 * a ^ 2 + 30 * a * b + 30 * b ^ 2 by
    simp only [A] at hv₁Av₁ hv₁Av₂ hv₂Av₁ hv₂Av₂ hAv₃_dot hsymm
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hv₁Av₁, hv₁Av₂, hv₂Av₁, hv₂Av₂,
      hAv₃_dot v₁, hAv₃_dot v₂, hAv₃_dot v₃,
      (hsymm v₃ v₁).trans (hAv₃_dot v₁), (hsymm v₃ v₂).trans (hAv₃_dot v₂)]; ring]
  nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]

private def isoOfEq {α : Type*} {G₁ G₂ : SimpleGraph α} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  ⟨Equiv.refl α, by subst h; simp⟩

/-- Complement-chain-graph theorem: every finite simple graph `G` with `nonnegInertia ≤ 2` has a
chain-graph complement `Gᶜ.IsChainGraph` (`{2K_2, C_3, C_5}`-free). -/
theorem isChainGraph_compl_of_nonnegInertia_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.isHermitian_adjMatrix_real.nonnegInertia ≤ 2) : Gᶜ.IsChainGraph := by
  refine ⟨⟨fun f ↦ ?_⟩, ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩⟩
  · have := nonnegInertia_adjMatrix_real_le_of_embedding (compl_compl (cycleGraph 4) ▸
      compl_compl G ▸ Embedding.complEquiv (f.comp twoK2GraphIsoComplCycleFour.symm.toEmbedding))
    have := three_le_nonnegInertia_cycleGraph_four; omega
  · have := nonnegInertia_adjMatrix_real_le_of_embedding ((compl_top : (⊤ : SimpleGraph (Fin 3))ᶜ
      = ⊥) ▸ compl_compl G ▸
      Embedding.complEquiv (f.comp (isoOfEq cycleGraph_three_eq_top.symm).toEmbedding))
    have := three_le_nonnegInertia_bot_fin_three; omega
  · let eC5 : cycleGraph 5 ≃g (cycleGraph 5)ᶜ :=
      ⟨⟨fun i ↦ ⟨(2 * i.1) % 5, Nat.mod_lt _ (by decide)⟩,
        fun i ↦ ⟨(3 * i.1) % 5, Nat.mod_lt _ (by decide)⟩,
        fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩,
        fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide⟩
    have := nonnegInertia_adjMatrix_real_le_of_embedding
      ((compl_compl G ▸ Embedding.complEquiv f).comp eC5.toEmbedding)
    have := three_le_nonnegInertia_cycleGraph_five; omega

/-- Every finite simple graph `G` with `nonnegInertia ≤ 2` is `G_{13}`-free. -/
theorem isEmpty_embedding_reducedHalfCompleteGraph_thirteen_of_nonnegInertia_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.isHermitian_adjMatrix_real.nonnegInertia ≤ 2) :
    IsEmpty (reducedHalfCompleteGraph 13 ↪g G) :=
  ⟨fun f ↦ by
    have := nonnegInertia_adjMatrix_real_le_of_embedding f
    have := three_le_nonnegInertia_reducedHalfCompleteGraph_thirteen; omega⟩

end NonnegInertiaObstructions

/-! ### 3. Oboudi's Theorem 2.18 (2016) -/

section OboudiTheorem

private lemma card_filter_adjEigenvalues_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card =
      (Finset.univ.filter fun i ↦ P (H.adjEigenvalues i)).card := by
  let f : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr (Fintype.card_congr e.toEquiv)
  refine Finset.card_bij (fun i _ ↦ f i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
    (fun j hj ↦ ⟨f.symm j, ?_, f.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [e.adjEigenvalues_eq] at hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [e.adjEigenvalues_eq, Function.comp_apply, f.apply_symm_apply]; exact hj

private lemma card_filter_adjEigenvalues_eq_card_filter_roots {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card =
      (((G.adjMatrix ℝ).charpoly).roots.filter P).card := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.filter_map, Multiset.card_map]; rfl

private lemma card_filter_adjEigenvalues_sum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P ((G ⊕g H).adjEigenvalues i)).card =
      (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card +
        (Finset.univ.filter fun i ↦ P (H.adjEigenvalues i)).card := by
  have heq : (G ⊕g H).adjMatrix ℝ = Matrix.fromBlocks (G.adjMatrix ℝ) 0 0 (H.adjMatrix ℝ) := by
    ext (u | w) (v | z) <;> simp [adjMatrix_apply]
  rw [card_filter_adjEigenvalues_eq_card_filter_roots (G ⊕g H) P,
    card_filter_adjEigenvalues_eq_card_filter_roots G P,
    card_filter_adjEigenvalues_eq_card_filter_roots H P, heq, Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero), Multiset.filter_add, Multiset.card_add]

private lemma card_filter_adjEigenvalues_top_fin {n : ℕ} (hn : 2 ≤ n) (P : ℝ → Prop)
    [DecidablePred P] (hneg : ¬ P (-1)) :
    (Finset.univ.filter fun i ↦ P ((⊤ : SimpleGraph (Fin n)).adjEigenvalues i)).card =
      if P ((n - 1 : ℕ) : ℝ) then 1 else 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [card_filter_adjEigenvalues_eq_card_filter_roots (⊤ : SimpleGraph (Fin n)) P,
    charpoly_adjMatrix_top ℝ, Fintype.card_fin]
  have hne : (Polynomial.X - ((n - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _
      (by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-1 : ℝ)))
  have hrep : (Multiset.replicate (n - 1) (-1 : ℝ)).filter P = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hneg
  rw [Polynomial.roots_mul hne, Polynomial.roots_pow,
    show ((n - 1 : ℕ) : ℝ[X]) = Polynomial.C ((n - 1 : ℕ) : ℝ) by simp, Polynomial.roots_X_sub_C,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by simp [sub_eq_add_neg],
    Polynomial.roots_X_sub_C, Multiset.filter_add, Multiset.card_add, Multiset.nsmul_singleton,
    hrep, Multiset.card_zero, add_zero]
  by_cases hP : P ((n - 1 : ℕ) : ℝ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      Multiset.filter_eq_self.mpr fun _ hx ↦ (Multiset.mem_singleton.mp hx) ▸ hP,
      Multiset.card_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      Multiset.filter_eq_nil.mpr fun _ hx ↦ (Multiset.mem_singleton.mp hx) ▸ hP,
      Multiset.card_zero]

private lemma card_zero_adjEigenvalues_top_fin_of_eq_one {n : ℕ} (hn : n = 1) :
    (Finset.univ.filter fun i ↦ ((⊤ : SimpleGraph (Fin n)).adjEigenvalues i) = 0).card = 1 := by
  subst hn
  have hA0 : (⊤ : SimpleGraph (Fin 1)).adjMatrix ℝ = 0 := by ext i j; fin_cases i; fin_cases j; simp
  rw [card_filter_adjEigenvalues_eq_card_filter_roots _ (fun x ↦ x = 0), hA0,
    Matrix.charpoly_zero, Fintype.card_fin, pow_one, Polynomial.roots_X,
    Multiset.filter_eq_self.mpr fun _ hx ↦ Multiset.mem_singleton.mp hx, Multiset.card_singleton]

private def compl_completeBipartiteGraph_iso_top_sum_top (n₁ n₂ : ℕ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂))ᶜ ≃g
      (⊤ : SimpleGraph (Fin n₁)) ⊕g (⊤ : SimpleGraph (Fin n₂)) :=
  ⟨Equiv.refl _, fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp [compl_adj]⟩

private lemma compl_doubleNestedGraph_sum_bot_connected {s k : ℕ} {a b : Fin s → ℕ} (hk : 1 ≤ k) :
    (doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k)))ᶜ.Connected := by
  let z0 : DoubleNestedVert a b ⊕ Fin k := .inr ⟨0, hk⟩
  have hreach : ∀ x : DoubleNestedVert a b ⊕ Fin k,
      (doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k)))ᶜ.Reachable x z0
    | .inl _ => Adj.reachable (by simp [z0])
    | .inr z => if h : z = ⟨0, hk⟩ then h ▸ .refl _ else Adj.reachable (by simp [z0, h])
  have : Nonempty (DoubleNestedVert a b ⊕ Fin k) := ⟨z0⟩
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

private def compl_sum_empty_iso {V : Type*} (G : SimpleGraph V) :
    (G ⊕g (⊥ : SimpleGraph (Fin 0)))ᶜ ≃g Gᶜ where
  toFun | .inl v => v | .inr i => i.elim0
  invFun v := .inl v
  left_inv | .inl _ => rfl | .inr i => i.elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    exacts [by simp [compl_adj], j.elim0, i.elim0, i.elim0]

private noncomputable def subst_quotient_embedding {I : Type*} {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, SimpleGraph (W i)) (hW : ∀ i, Nonempty (W i)) : Q ↪g Q.subst H :=
  ⟨⟨fun i ↦ ⟨i, (hW i).some⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩,
    fun {i j} ↦ by by_cases hij : i = j; exacts [by subst hij; simp, subst_adj_mk_of_ne hij]⟩

private lemma not_connected_sum_of_nonempty {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : ¬ (G ⊕g H).Connected := fun hconn ↦ by
  obtain ⟨w⟩ := hconn.preconnected (.inl (Classical.arbitrary V)) (.inr (Classical.arbitrary W))
  have hstay : ∀ {x y : V ⊕ W} (_ : (G ⊕g H).Walk x y), x.isLeft → y.isLeft := by
    intro x y p; induction p with
    | nil => exact id
    | @cons u v _ huv _ ih =>
      intro hu; refine ih ?_; rcases u with _ | _ <;> rcases v with _ | _ <;> simp at hu huv ⊢
  have hfalse := hstay w rfl; simp at hfalse

private def iso_compl_doubleNestedOne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {a b : Fin 1 → ℕ} (hk0 : k = 0)
    (eDNG : Gᶜ ≃g doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k))) :
    G ≃g (⊤ : SimpleGraph (Fin (a 0))) ⊕g (⊤ : SimpleGraph (Fin (b 0))) := by
  have ha_eq : a = ![a 0] := by ext i; fin_cases i; rfl
  have hb_eq : b = ![b 0] := by ext i; fin_cases i; rfl
  have e1 : G ≃g (doubleNestedGraph a b)ᶜ := (isoOfEq (compl_compl G).symm).trans
    (eDNG.compl.trans (hk0 ▸ compl_sum_empty_iso (doubleNestedGraph a b)))
  have e2 : (doubleNestedGraph a b)ᶜ ≃g (completeBipartiteGraph (Fin (a 0)) (Fin (b 0)))ᶜ := by
    rw [ha_eq, hb_eq]; exact (doubleNestedGraphOneIsoCompleteBipartite (a 0) (b 0)).compl
  exact e1.trans (e2.trans (compl_completeBipartiteGraph_iso_top_sum_top (a 0) (b 0)))

/-- **Oboudi's Theorem 2.18 (2016), Disconnected Case**: every disconnected finite simple graph `G`
on `≥ 3` vertices with exactly two positive adjacency eigenvalues and zero nullity is isomorphic to
`K_{n₁} ⊕g K_{n₂}` with `n₁, n₂ ≥ 2` and `n₁ + n₂ = |V|`. -/
theorem oboudi_disconnected_two_pos_eigenvalues_zero_nullity {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hpos : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 2)
    (hzero : (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0).card = 0)
    (hdisc : ¬ G.Connected) :
    ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin n₁)) ⊕g (⊤ : SimpleGraph (Fin n₂))) := by
  classical
  have hnonneg : G.isHermitian_adjMatrix_real.nonnegInertia ≤ 2 := by
    rw [nonnegInertia_adjMatrix_real_eq_card_pos_add_card_zero, hpos, hzero]
  rcases (isChainGraph_compl_of_nonnegInertia_le_two
      hnonneg).eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with
    ⟨hbot, _⟩ | ⟨_, h, hh, a, b, ha, hb, ⟨eDNG⟩⟩
  · have htop : G = ⊤ := compl_inj_iff.mp (hbot.trans compl_top.symm)
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact absurd (htop ▸ connected_top) hdisc
  · set k := {v : V | Gᶜ.IsIsolated v}.ncard
    have hk0 : k = 0 := by
      by_contra hkne
      have eG : G ≃g (doubleNestedGraph a b ⊕g (⊥ : SimpleGraph (Fin k)))ᶜ :=
        (isoOfEq (compl_compl G).symm).trans eDNG.compl
      exact hdisc (eG.connected_iff.mpr
        (compl_doubleNestedGraph_sum_bot_connected (Nat.pos_of_ne_zero hkne)))
    have hh1 : h = 1 := by
      by_contra hhne
      have eG : G ≃g (doubleNestedGraph a b)ᶜ := (isoOfEq (compl_compl G).symm).trans
        (eDNG.compl.trans (hk0 ▸ compl_sum_empty_iso (doubleNestedGraph a b)))
      exact hdisc (eG.connected_iff.mpr (connected_compl_doubleNestedGraph (by omega) ha hb))
    subst hh1; let n₁ := a 0; let n₂ := b 0
    have hG_iso := iso_compl_doubleNestedOne hk0 eDNG
    have hzero_sum : (Finset.univ.filter fun i ↦
        (((⊤ : SimpleGraph (Fin n₁)) ⊕g (⊤ : SimpleGraph (Fin n₂))).adjEigenvalues i) = 0).card =
        0 := by rw [← card_filter_adjEigenvalues_iso hG_iso (fun x ↦ x = 0), hzero]
    rw [card_filter_adjEigenvalues_sum (⊤ : SimpleGraph (Fin n₁)) (⊤ : SimpleGraph (Fin n₂))
      (fun x ↦ x = 0)] at hzero_sum
    have hn₁_ge : 2 ≤ n₁ := by
      by_contra hlt
      have := card_zero_adjEigenvalues_top_fin_of_eq_one (by have := ha 0; omega : n₁ = 1); omega
    have hn₂_ge : 2 ≤ n₂ := by
      by_contra hlt
      have := card_zero_adjEigenvalues_top_fin_of_eq_one (by have := hb 0; omega : n₂ = 1); omega
    have hsum_card : n₁ + n₂ = Fintype.card V := by
      have hc := Fintype.card_congr hG_iso.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc; exact hc.symm
    exact ⟨n₁, n₂, hn₁_ge, hn₂_ge, hsum_card, ⟨hG_iso⟩⟩

private lemma oboudi_t_le_twelve {V : Type*} {G : SimpleGraph V}
    (hnoG13 : IsEmpty (reducedHalfCompleteGraph 13 ↪g G)) {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    (e : G ≃g (reducedHalfCompleteGraph t).subst (fun i ↦ (⊤ : SimpleGraph (Fin (p i))))) :
    t ≤ 12 := by
  by_contra hgt; exact hnoG13.false (e.symm.toEmbedding.comp
    ((subst_quotient_embedding _ _ fun i ↦ ⟨⟨0, hp i⟩⟩).comp
      (Embedding.reducedHalfCompleteGraphOfLe (by omega) (by omega))))

/-- **Oboudi's Theorem 2.18 (2016), Connected Case**: every connected finite simple graph `G` on
`≥ 3` vertices with exactly two positive adjacency eigenvalues and zero nullity is isomorphic to a
clique blowup (substitution of nonempty cliques `⊤`) of `reducedHalfCompleteGraph t` for some
`3 ≤ t ≤ 12`. -/
theorem oboudi_connected_two_pos_eigenvalues_zero_nullity {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hpos : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 2)
    (hzero : (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0).card = 0)
    (hconn : G.Connected) :
    ∃ (t : ℕ) (p : Fin t → ℕ), 3 ≤ t ∧ t ≤ 12 ∧ (∀ i, 1 ≤ p i) ∧
      (∑ i : Fin t, p i = Fintype.card V) ∧
      Nonempty (G ≃g (reducedHalfCompleteGraph t).subst
        (fun i ↦ (⊤ : SimpleGraph (Fin (p i))))) := by
  classical
  have hnonneg : G.isHermitian_adjMatrix_real.nonnegInertia ≤ 2 := by
    rw [nonnegInertia_adjMatrix_real_eq_card_pos_add_card_zero, hpos, hzero]
  have hnoG13 : IsEmpty (reducedHalfCompleteGraph 13 ↪g G) :=
    isEmpty_embedding_reducedHalfCompleteGraph_thirteen_of_nonnegInertia_le_two hnonneg
  rcases (isChainGraph_compl_of_nonnegInertia_le_two
      hnonneg).eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with
    ⟨hbot, _⟩ | ⟨_, s, hs, a, b, ha, hb, ⟨eDNG⟩⟩
  · exfalso; have htop : G = ⊤ := compl_inj_iff.mp (hbot.trans compl_top.symm)
    let eFin : G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) := by
      subst htop; exact { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
    have hposV : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V - 1)
    have hpos1 : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 := by
      rw [card_filter_adjEigenvalues_iso eFin (fun x ↦ 0 < x),
        card_filter_adjEigenvalues_top_fin (by omega) (fun x ↦ 0 < x) (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd hposV h]
    omega
  · set k := {v : V | Gᶜ.IsIsolated v}.ncard
    by_cases hk0 : k = 0
    · have hs2 : 2 ≤ s := by
        by_contra hlt; have hs1 : s = 1 := by omega
        subst hs1; have : Nonempty (Fin (a 0)) := ⟨⟨0, ha 0⟩⟩
        have : Nonempty (Fin (b 0)) := ⟨⟨0, hb 0⟩⟩
        exact not_connected_sum_of_nonempty _ _
          ((iso_compl_doubleNestedOne hk0 eDNG).connected_iff.mp hconn)
      let p : Fin (2 * s) → ℕ :=
        fun idx ↦ if h : idx.1 < s then a ⟨idx.1, h⟩ else b ⟨idx.1 - s, by omega⟩
      have hp : ∀ i, 1 ≤ p i := fun i ↦ by
        dsimp only [p]; split_ifs with h; exacts [ha ⟨i.1, h⟩, hb ⟨i.1 - s, by omega⟩]
      have hG_iso : G ≃g (reducedHalfCompleteGraph (2 * s)).subst
          (fun i ↦ (⊤ : SimpleGraph (Fin (p i)))) := (isoOfEq (compl_compl G).symm).trans
        ((eDNG.compl.trans (hk0 ▸ compl_sum_empty_iso (doubleNestedGraph a b))).trans
          (complDoubleNestedGraphIsoSubstReducedHalfCompleteGraph a b))
      exact ⟨2 * s, p, by omega, oboudi_t_le_twelve hnoG13 hp hG_iso, hp,
        by simpa [Fintype.card_sigma] using (Fintype.card_congr hG_iso.toEquiv).symm, ⟨hG_iso⟩⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let p : Fin (2 * s + 1) → ℕ := fun idx ↦ if h1 : idx.1 < s then a ⟨idx.1, h1⟩
        else if h2 : idx.1 < 2 * s then b ⟨idx.1 - s, by omega⟩ else k
      have hp : ∀ i, 1 ≤ p i := fun i ↦ by
        dsimp only [p]; split_ifs with h1 h2; exacts [ha ⟨i.1, h1⟩, hb ⟨i.1 - s, by omega⟩, hk1]
      have hG_iso : G ≃g (reducedHalfCompleteGraph (2 * s + 1)).subst
          (fun i ↦ (⊤ : SimpleGraph (Fin (p i)))) := (isoOfEq (compl_compl G).symm).trans
        (eDNG.compl.trans (complDoubleNestedGraphSumBotIsoSubstReducedHalfCompleteGraph a b))
      exact ⟨2 * s + 1, p, by omega, oboudi_t_le_twelve hnoG13 hp hG_iso, hp,
        by simpa [Fintype.card_sigma] using (Fintype.card_congr hG_iso.toEquiv).symm, ⟨hG_iso⟩⟩

end OboudiTheorem

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Connected witness: `reducedHalfCompleteGraph 4` is connected (isomorphic to `pathGraph 4`). -/
theorem connected_reducedHalfCompleteGraph_four : (reducedHalfCompleteGraph 4).Connected :=
  reducedHalfCompleteGraphFourIsoPathGraph.connected_iff.mpr (connected_pathGraph_add_one 3)

/-- Connected witness: `reducedHalfCompleteGraph 4` has `2` positive adjacency eigenvalues. -/
theorem card_pos_adjEigenvalues_reducedHalfCompleteGraph_four :
    (Finset.univ.filter fun i ↦ 0 < (reducedHalfCompleteGraph 4).adjEigenvalues i).card = 2 := by
  rw [card_filter_adjEigenvalues_iso reducedHalfCompleteGraphFourIsoPathGraph (fun x ↦ 0 < x),
    card_pos_adjEigenvalues_pathGraph_four]

/-- Connected witness: `reducedHalfCompleteGraph 4` has zero nullity. -/
theorem card_zero_adjEigenvalues_reducedHalfCompleteGraph_four :
    (Finset.univ.filter fun i ↦ (reducedHalfCompleteGraph 4).adjEigenvalues i = 0).card = 0 := by
  rw [card_filter_adjEigenvalues_iso reducedHalfCompleteGraphFourIsoPathGraph (fun x ↦ x = 0),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
  have heig (k : Fin 4) : (pathGraph 4).adjEigenvalues ⟨k.1, by simp [k.isLt]⟩ =
      2 * Real.cos (((k.1 : ℝ) + 1) * Real.pi / 5) := by
    rw [show (⟨k.1, by simp [k.isLt]⟩ : Fin (Fintype.card (Fin 4))) =
      Fin.cast (Fintype.card_fin 4).symm k from Fin.ext rfl,
      adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 4 k, pathAdjEigenvalue_apply]; norm_num
  have hpos1 : 0 < (pathGraph 4).adjEigenvalues ⟨1, by simp⟩ := by
    rw [heig ⟨1, by decide⟩, show ((((⟨1, by decide⟩ : Fin 4).1 : ℝ) + 1) * Real.pi / 5) =
      2 * Real.pi / 5 by norm_num]
    exact mul_pos two_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hneg2 : (pathGraph 4).adjEigenvalues ⟨2, by simp⟩ < 0 := by
    rw [heig ⟨2, by decide⟩, show ((((⟨2, by decide⟩ : Fin 4).1 : ℝ) + 1) * Real.pi / 5) =
      3 * Real.pi / 5 by norm_num]
    exact mul_neg_of_pos_of_neg two_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hi : i.1 < 4 := by simpa using i.isLt
  interval_cases h : i.1
  · have hi0 : i = ⟨0, by simp⟩ := Fin.ext h
    exact hi0 ▸ (lt_of_lt_of_le hpos1 ((pathGraph 4).adjEigenvalues_antitone (by decide))).ne'
  · have hi1 : i = ⟨1, by simp⟩ := Fin.ext h; exact hi1 ▸ hpos1.ne'
  · have hi2 : i = ⟨2, by simp⟩ := Fin.ext h; exact hi2 ▸ hneg2.ne
  · have hi3 : i = ⟨3, by simp⟩ := Fin.ext h
    exact hi3 ▸ (lt_of_le_of_lt ((pathGraph 4).adjEigenvalues_antitone (by decide)) hneg2).ne

/-- Disconnected witness: `K_2 ⊕g K_2` is disconnected. -/
theorem not_connected_top_fin_two_sum_top_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Connected :=
  not_connected_sum_of_nonempty _ _

/-- Disconnected witness: `K_2 ⊕g K_2` has `2` strictly positive adjacency eigenvalues. -/
theorem card_pos_adjEigenvalues_top_fin_two_sum_top_fin_two
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj] :
    (Finset.univ.filter fun i ↦
      0 < (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).adjEigenvalues i)).card =
      2 := by
  rw [card_filter_adjEigenvalues_sum _ _ (fun x ↦ 0 < x),
    card_filter_adjEigenvalues_top_fin le_rfl (fun x ↦ 0 < x) (by norm_num)]; norm_num

/-- Disconnected witness: `K_2 ⊕g K_2` has zero nullity. -/
theorem card_zero_adjEigenvalues_top_fin_two_sum_top_fin_two
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj] :
    (Finset.univ.filter fun i ↦
      (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).adjEigenvalues i) = 0).card =
      0 := by
  rw [card_filter_adjEigenvalues_sum _ _ (fun x ↦ x = 0),
    card_filter_adjEigenvalues_top_fin le_rfl (fun x ↦ x = 0) (by norm_num)]; norm_num

end Witnesses

end SimpleGraph
