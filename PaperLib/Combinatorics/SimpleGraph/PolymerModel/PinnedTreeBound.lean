module

public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Penrose
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.TreeDecomposition
public import Mathlib.Analysis.SpecialFunctions.Exponential

import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinned Tuple Tree-Majorant Partial-Sum Bounds

Inductive tree-majorant upper bounds on length-truncated pinned spanning-tree sums over ordered
polymer tuples under the Kotecký–Preiss convergence hypothesis.

## Main declarations

- `PaperLib.SimpleGraph.pinned_tuple_partial_sum_le`
- `PaperLib.SimpleGraph.pinned_tuple_partial_sum_weighted_le`
-/

public section

open scoped Nat BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PolymerModel

private lemma sortedPartElem_symm_partOrderIso {n N : ℕ} {w : Fin N → ℕ}
    (I : OrderedTuplePartition n N w) {l : Fin N} {j : Fin n} (hj : j ∈ I.parts l) :
    I.sortedPartElem l ((I.partOrderIso l).symm ⟨j, hj⟩) = j := by
  rw [← I.coe_partOrderIso]
  exact congr_arg Subtype.val ((I.partOrderIso l).apply_symm_apply ⟨j, hj⟩)

private lemma symm_partOrderIso_sortedPartElem {n N : ℕ} {w : Fin N → ℕ}
    (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l))
    (ha : I.sortedPartElem l a ∈ I.parts l) :
    (I.partOrderIso l).symm ⟨I.sortedPartElem l a, ha⟩ = a := by
  have heq : (⟨I.sortedPartElem l a, ha⟩ : I.parts l) = I.partOrderIso l a :=
    Subtype.ext (I.coe_partOrderIso l a).symm
  rw [heq, (I.partOrderIso l).symm_apply_apply]

section PinnedBound

private lemma card_spanningTreeFinset_mul_factorial_eq {P : Type*} (G : SimpleGraph P)
    {m d : ℕ} (Γ : Fin (m + 1) → P) :
    (d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ)).filter fun T : SimpleGraph (Fin (m + 1)) ↦
        Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ) =
      @Finset.sum {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m} ℝ _
        (@Finset.univ _ (Subtype.fintype (fun μ : Fin d → Fin (m + 1) ↦
          (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m))) fun μ ↦
        ∑ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
          ∑ a : (c : Fin d) → Fin (μ.1 c).1,
            ∏ c : Fin d,
              (@ite ℝ (Γ (I.sortedPartElem c (a c)).succ = Γ 0 ∨
                  G.Adj (Γ (I.sortedPartElem c (a c)).succ) (Γ 0))
                (Classical.propDecidable _) 1 0) *
                ((spanningTreeFinset (incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) := by
  classical
  let s := (spanningTreeFinset (incompGraph G Γ)).filter fun T : SimpleGraph (Fin (m + 1)) ↦
    Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d
  have hs_mem : ∀ T : SimpleGraph (Fin (m + 1)), T ∈ s ↔
      T ≤ incompGraph G Γ ∧ T.IsTree ∧
      Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d := fun T ↦ by
    simp only [s, Finset.mem_filter, mem_spanningTreeFinset, and_assoc]
  let eMu : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m} ≃
      {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m} :=
    { toFun := fun ⟨μ, h1, h2⟩ ↦ ⟨fun c ↦ ⟨μ c, Nat.lt_succ_of_le (h2 ▸ Finset.single_le_sum
        (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))⟩, h1, h2⟩
      invFun := fun ⟨μ, h1, h2⟩ ↦ ⟨fun c ↦ (μ c).1, h1, h2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eTot :
      (Σ T : {T : SimpleGraph (Fin (m + 1)) //
          T ≤ incompGraph G Γ ∧ T.IsTree ∧
          Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
        (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent)) ≃
      Σ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
        Σ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
          Σ a : (c : Fin d) → Fin (μ.1 c).1,
            {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c).1) //
              ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
                Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
                (Tblock c).IsTree} :=
    (spanningTreeComponentEquiv G Γ (m := m) (d := d)).trans
      (Equiv.sigmaCongr eMu fun _ ↦
        Equiv.sigmaCongrRight fun _ ↦
          Equiv.sigmaCongrRight fun _ ↦
            Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ Iff.rfl)
  have hL : (d ! : ℝ) * (s.card : ℝ) = (Nat.card
      (Σ T : {T : SimpleGraph (Fin (m + 1)) //
          T ≤ incompGraph G Γ ∧ T.IsTree ∧
          Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
        (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent)) : ℝ) := by
    let inst1 : Fintype {T : SimpleGraph (Fin (m + 1)) //
        T ≤ incompGraph G Γ ∧ T.IsTree ∧
        Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d} := Subtype.fintype _
    let inst2 : ∀ T : {T : SimpleGraph (Fin (m + 1)) //
        T ≤ incompGraph G Γ ∧ T.IsTree ∧
        Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
        Fintype (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent) := fun T ↦
      @Fintype.ofFinite _ (by
        have : Finite (treeDeleteZeroGraph T.1).ConnectedComponent := inferInstance
        exact inferInstance)
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    have hinner : ∀ T : {T : SimpleGraph (Fin (m + 1)) //
          T ≤ incompGraph G Γ ∧ T.IsTree ∧
          Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
        (Fintype.card (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent) : ℝ) = (d ! : ℝ) :=
      fun T ↦ by
        have : Finite (treeDeleteZeroGraph T.1).ConnectedComponent := inferInstance
        let instC : Fintype (treeDeleteZeroGraph T.1).ConnectedComponent := Fintype.ofFinite _
        let eC : (treeDeleteZeroGraph T.1).ConnectedComponent ≃ Fin d :=
          Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, T.2.2.2])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin d)) eC),
          Fintype.card_perm, Fintype.card_fin]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]; congr 2; rw [← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.ofBijective
      (fun T : s ↦ ⟨T.1, (hs_mem T.1).mp T.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h),
       fun T ↦ ⟨⟨T.1, (hs_mem T.1).mpr T.2⟩, rfl⟩⟩)
  rw [hL, Nat.cast_inj.mpr (Nat.card_congr eTot), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.cast_sum]
  refine Finset.sum_congr (by ext; simp) fun μ _ ↦ ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hadj : ∀ c : Fin d,
      Γ (I.sortedPartElem c (a c)).succ = Γ 0 ∨ G.Adj (Γ (I.sortedPartElem c (a c)).succ) (Γ 0)
  · have hcond : ∀ c : Fin d, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ :=
      fun c ↦ by
        rw [incompGraph_adj]; refine ⟨(Fin.succ_ne_zero _).symm, ?_⟩
        rcases hadj c with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    have hprod1 : (∏ c : Fin d,
        (@ite ℝ (Γ (I.sortedPartElem c (a c)).succ = Γ 0 ∨
            G.Adj (Γ (I.sortedPartElem c (a c)).succ) (Γ 0))
          (Classical.propDecidable _) 1 0) *
          ((spanningTreeFinset (incompGraph G (fun x ↦ Γ (I.sortedPartElem c
            (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ)) =
        ∏ c : Fin d, ((spanningTreeFinset (incompGraph G (fun x ↦ Γ (I.sortedPartElem c
          (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) := by
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      split_ifs with h
      · exact one_mul _
      · exact absurd (hadj c) h
    rw [hprod1, ← Nat.cast_prod, Nat.cast_inj]
    let eTb :
        {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c).1) //
          ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
            Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
              (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
            (Tblock c).IsTree} ≃
        ((c : Fin d) → spanningTreeFinset (incompGraph G (fun x ↦ Γ (I.sortedPartElem c
          (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))) :=
      { toFun := fun Tb c ↦ ⟨Tb.1 c, mem_spanningTreeFinset.mpr ⟨(Tb.2 c).2.1, (Tb.2 c).2.2⟩⟩
        invFun := fun Tb ↦ ⟨fun c ↦ (Tb c).1, fun c ↦
          ⟨hcond c, (mem_spanningTreeFinset.mp (Tb c).2).1, (mem_spanningTreeFinset.mp (Tb c).2).2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eTb, Fintype.card_pi]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [Fintype.card_coe]
  · push Not at hadj
    obtain ⟨c₀, hc₀⟩ := hadj
    have hzeroL : Fintype.card
        {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c).1) //
          ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
            Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
              (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
            (Tblock c).IsTree} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun Tb ↦ ?_⟩
      have hadj0 := (Tb.2 c₀).1; rw [incompGraph_adj] at hadj0
      rcases hadj0.2 with h | h <;> [exact hc₀.1 h.symm; exact hc₀.2 h.symm]
    rw [hzeroL, Nat.cast_zero, eq_comm]
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    have hneg : ¬ (Γ (I.sortedPartElem c₀ (a c₀)).succ = Γ 0 ∨
        G.Adj (Γ (I.sortedPartElem c₀ (a c₀)).succ) (Γ 0)) := fun h ↦ by
      rcases h with h | h <;> [exact hc₀.1 h; exact hc₀.2 h]
    refine mul_eq_zero_of_left ?_ _
    exact (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) 1 0).mpr fun h ↦ absurd h hneg

private lemma tupleSplitRootEquiv_sum {P : Type*} [Fintype P] [DecidableEq P] {m d : ℕ}
    (γ₀ : P) (μ : Fin d → ℕ) (hpos : ∀ c, 1 ≤ μ c) (I : OrderedTuplePartition m d μ)
    (a : (c : Fin d) → Fin (μ c))
    (f : ((c : Fin d) → Fin (μ c) → P) → ℝ) :
    (∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
        f (fun c x ↦ Γ.1 (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ)) =
      ∑ Δ : (c : Fin d) → (Fin (μ c) → P), f Δ := by
  let e : {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ≃ ((c : Fin d) → (Fin (μ c) → P)) :=
    { toFun := fun Γ c x ↦ Γ.1 (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ
      invFun := fun Δ ↦ ⟨Fin.cons γ₀ fun j ↦ Δ (I.colorOf j) ((rootSwapEquiv (hpos _) (a _)).symm
        ((I.partOrderIso (I.colorOf j)).symm ⟨j, I.mem_parts_colorOf j⟩)), rfl⟩
      left_inv := fun ⟨Γ, hΓ0⟩ ↦ by
        apply Subtype.ext; ext u
        refine Fin.cases ?_ (fun j ↦ ?_) u
        · simpa using hΓ0.symm
        · simp [sortedPartElem_symm_partOrderIso]
      right_inv := fun Δ ↦ by
        funext c x; dsimp only; rw [Fin.cons_succ]
        have hinv : ∀ {c₁ c₂ : Fin d} (hc : c₁ = c₂) (j : Fin m) (hj : j ∈ I.parts c₁),
            Δ c₁ ((rootSwapEquiv (hpos c₁) (a c₁)).symm ((I.partOrderIso c₁).symm ⟨j, hj⟩)) =
              Δ c₂ ((rootSwapEquiv (hpos c₂) (a c₂)).symm
                ((I.partOrderIso c₂).symm ⟨j, hc ▸ hj⟩)) := by
          rintro c₁ _ rfl j hj; rfl
        rw [hinv (I.colorOf_sortedPartElem c _) _ (I.mem_parts_colorOf _),
          symm_partOrderIso_sortedPartElem, Equiv.symm_apply_apply] }
  exact Fintype.sum_equiv e _ f fun _ ↦ rfl

private lemma fin_one_pinned_sum {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) (γ₀ : P) :
    @Finset.sum {Γ : Fin 1 → P // Γ 0 = γ₀} ℝ _
      (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _))
      (fun Γ ↦ ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin 1, |w (Γ.1 i)|) =
      |w γ₀| := by
  classical
  let e1 : {Γ : Fin 1 → P // Γ 0 = γ₀} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨fun _ ↦ γ₀, rfl⟩,
      left_inv := fun ⟨Γ, hΓ⟩ ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hΓ.symm),
      right_inv := fun _ ↦ rfl }
  have hterm : ∀ Γ : {Γ : Fin 1 → P // Γ 0 = γ₀},
      ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin 1, |w (Γ.1 i)| = |w γ₀| :=
    fun Γ ↦ by
      rw [spanningTreeFinset_of_unique, Finset.card_singleton, Nat.cast_one, one_mul,
        Fin.prod_univ_one]
      have h0 : Γ.1 0 = γ₀ := Γ.2; rw [h0]
  have hcard : @Finset.card {Γ : Fin 1 → P // Γ 0 = γ₀}
      (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) = 1 := by
    change @Fintype.card {Γ : Fin 1 → P // Γ 0 = γ₀}
      (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _) = 1
    rw [Fintype.card_congr e1, Fintype.card_unit]
  rw [Finset.sum_congr rfl fun Γ _ ↦ hterm Γ, Finset.sum_const, nsmul_eq_mul,
    show @Finset.card {Γ : Fin 1 → P // Γ 0 = γ₀}
      (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) = 1 from hcard,
    Nat.cast_one, one_mul]

private lemma pinned_tree_d_step {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) (γ₀ : P) (m d : ℕ) :
    (1 / (m ! : ℝ)) *
      @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
        (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) (fun Γ ↦
        ((d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ.1)).filter
          fun T : SimpleGraph (Fin (m + 1)) ↦
          Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) *
          ∏ i : Fin (m + 1), |w (Γ.1 i)|) =
      |w γ₀| * ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
        ∏ c : Fin d, (1 / ((((μ.1 c).1 - 1)!) : ℝ)) *
          ∑ γ' ∈ incompatFinset G γ₀,
            @Finset.sum {Δ : Fin ((μ.1 c).1 - 1 + 1) → P // Δ 0 = γ'} ℝ _
              (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Δ ↦
              ((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) *
                ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ.1 x)| := by
  classical
  simp_rw [card_spanningTreeFinset_mul_factorial_eq]
  have hprod_split : ∀ (Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀})
      {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c) (I : OrderedTuplePartition m d μ)
      (a : (c : Fin d) → Fin (μ c)),
      (∏ i : Fin (m + 1), |w (Γ.1 i)|) =
        |w γ₀| * ∏ c : Fin d, ∏ x : Fin (μ c),
          |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ)| := by
    intro Γ μ hpos I a
    rw [Fin.prod_univ_succ, Γ.2]; congr 1
    rw [I.biUnion_eq_univ.symm, Finset.prod_biUnion (fun _ _ _ _ h ↦ I.pairwiseDisjoint h)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_; symm
    exact Finset.prod_bij (fun x _ ↦ I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x))
      (fun x _ ↦ I.sortedPartElem_mem_parts c _)
      (fun _ _ _ _ h ↦ (rootSwapEquiv (hpos c) (a c)).injective (I.sortedPartElem_injective c h))
      (fun j hj ↦ ⟨(rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩),
        Finset.mem_univ _, by rw [Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso I hj]⟩)
      (fun _ _ ↦ rfl)
  have hswap1 : ∀ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
      (@Finset.sum {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m} ℝ _
        (@Finset.univ _ (Subtype.fintype _)) fun μ ↦
        ∑ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
          ∑ a : (c : Fin d) → Fin (μ.1 c).1,
            ∏ c : Fin d,
              (@ite ℝ (Γ.1 (I.sortedPartElem c (a c)).succ = Γ.1 0 ∨
                  G.Adj (Γ.1 (I.sortedPartElem c (a c)).succ) (Γ.1 0))
                (Classical.propDecidable _) 1 0) *
                ((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ)) *
        ∏ i : Fin (m + 1), |w (Γ.1 i)| =
      @Finset.sum {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m} ℝ _
        (@Finset.univ _ (Subtype.fintype _)) fun μ ↦
        ∑ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
          ∑ a : (c : Fin d) → Fin (μ.1 c).1,
            |w γ₀| * ∏ c : Fin d,
              (if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1,
                    |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|) :=
    fun Γ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hprod_split Γ μ.2.1 I a]
      have hmul : (∏ c : Fin d,
          (@ite ℝ (Γ.1 (I.sortedPartElem c (a c)).succ = Γ.1 0 ∨
              G.Adj (Γ.1 (I.sortedPartElem c (a c)).succ) (Γ.1 0))
            (Classical.propDecidable _) 1 0) *
            ((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
              (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ)) *
          (|w γ₀| * ∏ c : Fin d, ∏ x : Fin (μ.1 c).1,
            |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|) =
          |w γ₀| * ((∏ c : Fin d,
            (@ite ℝ (Γ.1 (I.sortedPartElem c (a c)).succ = Γ.1 0 ∨
                G.Adj (Γ.1 (I.sortedPartElem c (a c)).succ) (Γ.1 0))
              (Classical.propDecidable _) 1 0) *
              ((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ)) *
            ∏ c : Fin d, ∏ x : Fin (μ.1 c).1,
              |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|) := by ring
      rw [hmul, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hmem : (Γ.1 (I.sortedPartElem c (a c)).succ = Γ.1 0 ∨
          G.Adj (Γ.1 (I.sortedPartElem c (a c)).succ) (Γ.1 0)) ↔
          Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ := by
        simp [mem_incompatFinset, Γ.2]
      have hite : @ite ℝ (Γ.1 (I.sortedPartElem c (a c)).succ = Γ.1 0 ∨
            G.Adj (Γ.1 (I.sortedPartElem c (a c)).succ) (Γ.1 0))
          (Classical.propDecidable _) 1 0 =
          if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then 1 else 0 := by
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hmem.mp h1) h2
        · exact absurd (hmem.mpr h2) h1
        · rfl
      rw [hite]; ring
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hinner_mu : ∀ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
      (∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
        ∑ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
          ∑ a : (c : Fin d) → Fin (μ.1 c).1,
            |w γ₀| * ∏ c : Fin d,
              (if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1,
                    |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|)) =
      (Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℝ) *
        (((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) *
          (|w γ₀| * ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
            (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ x)|))) := by
    intro μ
    rw [Finset.sum_comm]
    have hI : ∀ I : OrderedTuplePartition m d (fun c ↦ (μ.1 c).1),
        (∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
          ∑ a : (c : Fin d) → Fin (μ.1 c).1,
            |w γ₀| * ∏ c : Fin d,
              (if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1,
                    |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|)) =
        ((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) *
          (|w γ₀| * ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
            (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ x)|)) := by
      intro I; rw [Finset.sum_comm]
      have ha : ∀ a : (c : Fin d) → Fin (μ.1 c).1,
          (∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀}, |w γ₀| * ∏ c : Fin d,
            (if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) *
                ∏ x : Fin (μ.1 c).1,
                  |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|)) =
          |w γ₀| * ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
            (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ x)|) := by
        intro a
        have hstep := tupleSplitRootEquiv_sum γ₀ (fun c ↦ (μ.1 c).1) μ.2.1 I a fun Δ ↦
          |w γ₀| * ∏ c : Fin d,
            (if Δ c ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G (Δ c))).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ c x)|)
        have hstep' : (∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀}, |w γ₀| * ∏ c : Fin d,
              (if Γ.1 (I.sortedPartElem c (a c)).succ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G (fun x ↦ Γ.1 (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ))).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1,
                    |w (Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) x)).succ)|)) =
            ∑ Δ : (c : Fin d) → (Fin (μ.1 c).1 → P), |w γ₀| * ∏ c : Fin d,
              (if Δ c ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G (Δ c))).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1, |w (Δ c x)|) := by
          refine Eq.trans (Finset.sum_congr rfl fun Γ _ ↦ ?_) hstep
          refine congrArg (|w γ₀| * ·) (Finset.prod_congr rfl fun c _ ↦ ?_)
          have h0 : Γ.1 (I.sortedPartElem c (a c)).succ =
              Γ.1 (I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (a c) ⟨0, μ.2.1 c⟩)).succ := by
            rw [rootSwapEquiv_zero]
          rw [h0]
        rw [hstep', ← Finset.mul_sum]; congr 1; symm
        exact Fintype.prod_sum (fun (c : Fin d) (Δ : Fin (μ.1 c).1 → P) ↦
          (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
            (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) * ∏ x : Fin (μ.1 c).1, |w (Δ x)|))
      simp_rw [ha, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
        Fintype.card_fin]
    simp_rw [hI, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      OrderedTuplePartition.card_orderedTuplePartition μ.2.2]
  simp_rw [hinner_mu]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun μ _ ↦ ?_
  have hspec := Nat.multinomial_spec Finset.univ (fun c ↦ (μ.1 c).1)
  rw [μ.2.2] at hspec
  have hprod_ne : (∏ c : Fin d, (((μ.1 c).1)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hspecR : (∏ c : Fin d, (((μ.1 c).1)! : ℝ)) *
      ((Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℕ) : ℝ) = (m ! : ℝ) := by
    exact_mod_cast hspec
  have hmult : ((Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℕ) : ℝ) =
      (m ! : ℝ) / ∏ c : Fin d, (((μ.1 c).1)! : ℝ) := (eq_div_iff hprod_ne).mpr (by linarith)
  have hcoeff : (1 / (m ! : ℝ)) *
        (((Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℕ) : ℝ) *
          (((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) * |w γ₀|)) =
      |w γ₀| * ∏ c : Fin d, (1 / ((((μ.1 c).1 - 1)!) : ℝ)) := by
    rw [hmult]
    have hcast : ((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) = ∏ c : Fin d, ((μ.1 c).1 : ℝ) := by
      push_cast; rfl
    have hfac : ∀ c : Fin d, ((μ.1 c).1 : ℝ) / (((μ.1 c).1)! : ℝ) =
        1 / ((((μ.1 c).1 - 1)!) : ℝ) := fun c ↦ by
      have hpos := μ.2.1 c
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (μ.1 c).1 ≠ 0)
      rw [ht, Nat.succ_sub_one, Nat.factorial_succ]; push_cast
      have ht0 : (t ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    calc (1 / (m ! : ℝ)) * (((m ! : ℝ) / ∏ c : Fin d, (((μ.1 c).1)! : ℝ)) *
            (((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) * |w γ₀|))
        = |w γ₀| * (((∏ c : Fin d, ((μ.1 c).1 : ℝ)) / ∏ c : Fin d, (((μ.1 c).1)! : ℝ))) := by
          rw [hcast]; field_simp
      _ = |w γ₀| * ∏ c : Fin d, (((μ.1 c).1 : ℝ) / (((μ.1 c).1)! : ℝ)) := by
          rw [Finset.prod_div_distrib]
      _ = |w γ₀| * ∏ c : Fin d, (1 / ((((μ.1 c).1 - 1)!) : ℝ)) := by
          congr 1; exact Finset.prod_congr rfl fun c _ ↦ hfac c
  calc (1 / (m ! : ℝ)) *
        (((Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℕ) : ℝ) *
          (((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) *
            (|w γ₀| * ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
              (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                  ∏ x : Fin (μ.1 c).1, |w (Δ x)|))))
      = ((1 / (m ! : ℝ)) *
          (((Nat.multinomial Finset.univ (fun c ↦ (μ.1 c).1) : ℕ) : ℝ) *
            (((∏ c : Fin d, (μ.1 c).1 : ℕ) : ℝ) * |w γ₀|))) *
          ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
            (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ x)|) := by ring
    _ = |w γ₀| * ((∏ c : Fin d, (1 / ((((μ.1 c).1 - 1)!) : ℝ))) *
          ∏ c : Fin d, ∑ Δ : Fin (μ.1 c).1 → P,
            (if Δ ⟨0, μ.2.1 c⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin (μ.1 c).1, |w (Δ x)|)) := by rw [hcoeff]; ring
    _ = |w γ₀| * ∏ c : Fin d, (1 / ((((μ.1 c).1 - 1)!) : ℝ)) *
          ∑ γ' ∈ incompatFinset G γ₀,
            @Finset.sum {Δ : Fin ((μ.1 c).1 - 1 + 1) → P // Δ 0 = γ'} ℝ _
              (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Δ ↦
              ((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) *
                ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ.1 x)| := by
        rw [← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun c _ ↦ ?_; congr 1
        have hlen : (μ.1 c).1 = (μ.1 c).1 - 1 + 1 := (Nat.sub_add_cancel (μ.2.1 c)).symm
        have hcongr_sum : ∀ {k₁ t : ℕ} (hk : k₁ = t + 1),
            (∑ Δ : Fin k₁ → P,
              (if Δ ⟨0, hk ▸ Nat.zero_lt_succ t⟩ ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) * ∏ x : Fin k₁, |w (Δ x)|)) =
            ∑ Δ : Fin (t + 1) → P,
              (if Δ 0 ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                  ∏ x : Fin (t + 1), |w (Δ x)|) := by
          rintro k₁ t rfl; rfl
        rw [hcongr_sum hlen]
        have hflt : (∑ Δ : Fin ((μ.1 c).1 - 1 + 1) → P,
            (if Δ 0 ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
              (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ x)|)) =
            ∑ Δ ∈ Finset.univ.filter (fun Δ : Fin ((μ.1 c).1 - 1 + 1) → P ↦
                Δ 0 ∈ incompatFinset G γ₀),
              ((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ x)| := by
          have hite_mul : ∀ Δ : Fin ((μ.1 c).1 - 1 + 1) → P,
              (if Δ 0 ∈ incompatFinset G γ₀ then (1 : ℝ) else 0) *
                (((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                  ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ x)|) =
              if Δ 0 ∈ incompatFinset G γ₀ then
                ((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                  ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ x)| else 0 := fun Δ ↦ by
            split_ifs <;> ring
          simp_rw [hite_mul]
          exact Finset.sum_filter (· 0 ∈ incompatFinset G γ₀)
            (fun Δ : Fin ((μ.1 c).1 - 1 + 1) → P ↦
              ((spanningTreeFinset (incompGraph G Δ)).card : ℝ) *
                ∏ x : Fin ((μ.1 c).1 - 1 + 1), |w (Δ x)|) |>.symm
        rw [hflt]
        have hfibΔ : (Finset.univ.filter fun Δ : Fin ((μ.1 c).1 - 1 + 1) → P ↦
              Δ 0 ∈ incompatFinset G γ₀) =
            (incompatFinset G γ₀).biUnion fun γ' ↦
              Finset.univ.filter fun Δ : Fin ((μ.1 c).1 - 1 + 1) → P ↦ Δ 0 = γ' := by
          ext Δ; simp
        have hdisjΔ : (incompatFinset G γ₀ : Set P).PairwiseDisjoint
            (fun γ' ↦ Finset.univ.filter fun Δ : Fin ((μ.1 c).1 - 1 + 1) → P ↦ Δ 0 = γ') :=
          fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun Δ _ h1 h2 ↦
            hne (h1.symm.trans h2)
        rw [hfibΔ, Finset.sum_biUnion hdisjΔ]
        refine Finset.sum_congr rfl fun γ' _ ↦ ?_
        refine Finset.sum_bij (fun Δ hΔ ↦ ⟨Δ, (Finset.mem_filter.mp hΔ).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.mk.inj h)
          (fun Δ _ ↦ ⟨Δ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Δ.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)

/-- **Pinned tuple tree-majorant partial-sum bound**:
under `∑ γ' ∈ incompatFinset G γ, |w γ'| * exp (f γ') ≤ f γ`, for every `N : ℕ` and `γ₀ : P`,
the length-truncated pinned spanning-tree sum up to `N + 1` is at most `|w γ₀| * exp (f γ₀)`. -/
theorem pinned_tuple_partial_sum_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) (f : P → ℝ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ') ≤ f γ)
    (N : ℕ) (γ₀ : P) :
    (∑ m ∈ Finset.range (N + 1), (1 / (m ! : ℝ)) *
      @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
        (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Γ ↦
        ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (m + 1), |w (Γ.1 i)|) ≤
      |w γ₀| * Real.exp (f γ₀) := by
  classical
  have hf_nonneg : ∀ γ : P, 0 ≤ f γ := fun γ ↦
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hKP γ)
  induction N generalizing γ₀ with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      fin_one_pinned_sum]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (hf_nonneg γ₀))
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hsplit : (∑ m ∈ Finset.range (N + 1), (1 / (((m + 1)!) : ℝ)) *
          ∑ Γ : {Γ : Fin (m + 1 + 1) → P // Γ 0 = γ₀},
            ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) *
              ∏ i : Fin (m + 1 + 1), |w (Γ.1 i)|) +
        (1 / ((0 ! : ℕ) : ℝ)) *
          ∑ Γ : {Γ : Fin (0 + 1) → P // Γ 0 = γ₀},
            ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (0 + 1), |w (Γ.1 i)| =
        |w γ₀| + ∑ m ∈ Finset.Icc 1 (N + 1), (1 / (m ! : ℝ)) *
          ∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
            ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (m +
              1), |w (Γ.1 i)| := by
      have hm0 : (1 / ((0 ! : ℕ) : ℝ)) *
          ∑ Γ : {Γ : Fin (0 + 1) → P // Γ 0 = γ₀},
            ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (0 + 1), |w (Γ.1 i)| =
          |w γ₀| := by
        rw [Nat.factorial_zero, Nat.cast_one, div_one, one_mul]; exact fin_one_pinned_sum G w γ₀
      rw [hm0, add_comm]; congr 1
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ by simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, by
          simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega,
          by simp only [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit]
    let F : ℕ → ℝ := fun k ↦ (1 / (k ! : ℝ)) *
      ∑ γ' ∈ incompatFinset G γ₀,
        ∑ Δ : {Δ : Fin (k + 1) → P // Δ 0 = γ'},
          ((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) * ∏ x : Fin (k + 1), |w (Δ.1 x)|
    have hm_bound : ∀ m ∈ Finset.Icc 1 (N + 1),
        (1 / (m ! : ℝ)) *
          ∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
            ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (m + 1), |w (Γ.1 i)| =
        |w γ₀| * ∑ d ∈ Finset.Icc 1 m, (1 / (d ! : ℝ)) *
          ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
            ∏ c : Fin d, F ((μ.1 c).1 - 1) := by
      intro m hm; have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hfib : ∀ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
          ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) =
            ∑ d ∈ Finset.Icc 1 m, (1 / (d ! : ℝ)) * ((d ! : ℝ) *
              (((spanningTreeFinset (incompGraph G Γ.1)).filter fun T : SimpleGraph (Fin (m + 1)) ↦
                Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) := by
        intro Γ
        have hmaps : ∀ T ∈ spanningTreeFinset (incompGraph G Γ.1),
            Nat.card (treeDeleteZeroGraph T).ConnectedComponent ∈ Finset.Icc 1 m := fun T _ ↦ by
          have : Nonempty (treeDeleteZeroGraph T).ConnectedComponent :=
            ⟨(treeDeleteZeroGraph T).connectedComponentMk ⟨0, hm1⟩⟩
          have hle : Nat.card (treeDeleteZeroGraph T).ConnectedComponent ≤ Nat.card (Fin m) :=
            Nat.card_le_card_of_surjective _ Quot.exists_rep
          rw [Nat.card_fin] at hle; exact Finset.mem_Icc.mpr ⟨Nat.card_pos, hle⟩
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd0 : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        field_simp
      simp_rw [hfib, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hcomm1 : (1 / (m ! : ℝ)) * ∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
            (1 / (d ! : ℝ)) * ((d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ.1)).filter
              fun T : SimpleGraph (Fin (m + 1)) ↦
                Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) *
              ∏ i : Fin (m + 1), |w (Γ.1 i)| =
          (1 / (d ! : ℝ)) * ((1 / (m ! : ℝ)) * ∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
            ((d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ.1)).filter
              fun T : SimpleGraph (Fin (m + 1)) ↦
                Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) *
              ∏ i : Fin (m + 1), |w (Γ.1 i)|) := by
        have heq : ∀ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
            (1 / (d ! : ℝ)) * ((d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ.1)).filter
              fun T : SimpleGraph (Fin (m + 1)) ↦
                Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) *
              ∏ i : Fin (m + 1), |w (Γ.1 i)| =
            (1 / (d ! : ℝ)) * (((d ! : ℝ) * (((spanningTreeFinset (incompGraph G Γ.1)).filter
              fun T : SimpleGraph (Fin (m + 1)) ↦
                Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d).card : ℝ)) *
              ∏ i : Fin (m + 1), |w (Γ.1 i)|) := fun _ ↦ by ring
        simp_rw [heq, ← Finset.mul_sum]; ring
      rw [hcomm1, pinned_tree_d_step G w γ₀ m d]; ring
    have hF_nonneg : ∀ k, 0 ≤ F k := fun k ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
    have hF_sum : (∑ k ∈ Finset.range (N + 1), F k) ≤ f γ₀ := by
      calc ∑ k ∈ Finset.range (N + 1), F k
          = ∑ γ' ∈ incompatFinset G γ₀,
              ∑ k ∈ Finset.range (N + 1), (1 / (k ! : ℝ)) *
                ∑ Δ : {Δ : Fin (k + 1) → P // Δ 0 = γ'},
                  ((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) *
                    ∏ x : Fin (k + 1), |w (Δ.1 x)| := by
            simp_rw [F]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        _ ≤ ∑ γ' ∈ incompatFinset G γ₀, |w γ'| * Real.exp (f γ') :=
            Finset.sum_le_sum fun γ' _ ↦ ih γ'
        _ ≤ f γ₀ := hKP γ₀
    calc |w γ₀| + ∑ m ∈ Finset.Icc 1 (N + 1), (1 / (m ! : ℝ)) *
            ∑ Γ : {Γ : Fin (m + 1) → P // Γ 0 = γ₀},
              ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (m + 1), |w (Γ.1 i)|
        = |w γ₀| * (1 + ∑ m ∈ Finset.Icc 1 (N + 1), ∑ d ∈ Finset.Icc 1 m, (1 / (d ! : ℝ)) *
            ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
              ∏ c : Fin d, F ((μ.1 c).1 - 1)) := by
          rw [Finset.sum_congr rfl hm_bound, ← Finset.mul_sum]; ring
      _ ≤ |w γ₀| * (1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d ! : ℝ)) *
            (∑ k ∈ Finset.range (N + 1), F k) ^ d) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (abs_nonneg _)
          have hswap_md :
              (∑ m ∈ Finset.Icc 1 (N + 1), ∑ d ∈ Finset.Icc 1 m, (1 / (d ! : ℝ)) *
                ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
                  ∏ c : Fin d, F ((μ.1 c).1 - 1)) =
              ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d ! : ℝ)) *
                ∑ m ∈ Finset.Icc d (N + 1),
                  ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
                    ∏ c : Fin d, F ((μ.1 c).1 - 1) := by
            let g : ℕ → ℕ → ℝ := fun m d ↦ (1 / (d ! : ℝ)) *
              ∑ μ : {μ : Fin d → Fin (m + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m},
                ∏ c : Fin d, F ((μ.1 c).1 - 1)
            have h1 : (∑ m ∈ Finset.Icc 1 (N + 1), ∑ d ∈ Finset.Icc 1 m, g m d) =
                ∑ m ∈ Finset.Icc 1 (N + 1), ∑ d ∈ Finset.Icc 1 (N + 1),
                  if d ≤ m then g m d else 0 := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [← Finset.sum_filter]
              have hflt : (Finset.Icc 1 (N + 1)).filter (· ≤ m) = Finset.Icc 1 m := by
                ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
                have hmle := (Finset.mem_Icc.mp hm).2; omega
              rw [hflt]
            have h2 : (∑ d ∈ Finset.Icc 1 (N + 1), ∑ m ∈ Finset.Icc d (N + 1), g m d) =
                ∑ d ∈ Finset.Icc 1 (N + 1), ∑ m ∈ Finset.Icc 1 (N + 1),
                  if d ≤ m then g m d else 0 := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [← Finset.sum_filter]
              have hflt : (Finset.Icc 1 (N + 1)).filter (d ≤ ·) = Finset.Icc d (N + 1) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
                have hd1 := (Finset.mem_Icc.mp hd).1; omega
              rw [hflt]
            rw [h1, Finset.sum_comm, ← h2]
            refine Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.mul_sum]
          rw [hswap_md]
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow : (∑ k ∈ Finset.range (N + 1), F k) ^ d =
              ∑ κ : Fin d → Fin (N + 1), ∏ c : Fin d, F (κ c).1 := by
            have hsum_fin : (∑ k ∈ Finset.range (N + 1), F k) = ∑ k : Fin (N + 1), F k.1 :=
              (Fin.sum_univ_eq_sum_range F (N + 1)).symm
            rw [hsum_fin, ← Fintype.prod_sum (fun (_ : Fin d) (k : Fin (N + 1)) ↦ F k.1),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow]
          let ι : (Σ m : Finset.Icc d (N + 1),
              {μ : Fin d → Fin (m.1 + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m.1}) →
              (Fin d → Fin (N + 1)) := fun ⟨m, μ⟩ c ↦
            ⟨(μ.1 c).1 - 1, by
              have hmle := (Finset.mem_Icc.mp m.2).2; have hc1 := μ.2.1 c
              have _hcle : (μ.1 c).1 ≤ m.1 :=
                (Finset.single_le_sum (f := fun x ↦ (μ.1 x).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans_eq μ.2.2
              omega⟩
          have hinj : Function.Injective ι := by
            rintro ⟨⟨m₁, hm₁⟩, ⟨μ₁, h1₁, h2₁⟩⟩ ⟨⟨m₂, hm₂⟩, ⟨μ₂, h1₂, h2₂⟩⟩ hEq
            have hcoord : ∀ c : Fin d, (μ₁ c).1 = (μ₂ c).1 := fun c ↦ by
              have hval := congr_arg Fin.val (congr_fun hEq c)
              have hc1 := h1₁ c; have hc2 := h1₂ c
              dsimp only [ι] at hval; omega
            have hm_eq : m₁ = m₂ := by
              have h1' : ∑ c, (μ₁ c).1 = m₁ := h2₁; have h2' : ∑ c, (μ₂ c).1 = m₂ := h2₂
              rw [← h1', ← h2']; exact Finset.sum_congr rfl fun c _ ↦ hcoord c
            subst hm_eq
            have hμ_eq : μ₁ = μ₂ := funext fun c ↦ Fin.ext (hcoord c)
            subst hμ_eq; rfl
          rw [← Finset.sum_coe_sort (Finset.Icc d (N + 1)), ← Fintype.sum_sigma']
          calc (∑ x : (Σ m : Finset.Icc d (N + 1),
                  {μ : Fin d → Fin (m.1 + 1) // (∀ c, 1 ≤ (μ c).1) ∧ ∑ c, (μ c).1 = m.1}),
                  ∏ c : Fin d, F ((x.2.1 c).1 - 1))
              = ∑ κ ∈ Finset.image ι Finset.univ, ∏ c : Fin d, F (κ c).1 := by
                refine Finset.sum_bij (fun x _ ↦ ι x)
                  (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  (fun _ _ _ _ h ↦ hinj h)
                  (fun κ hκ ↦ by
                    rcases Finset.mem_image.mp hκ with ⟨x, _, rfl⟩
                    exact ⟨x, Finset.mem_univ _, rfl⟩)
                  (fun _ _ ↦ rfl)
            _ ≤ ∑ κ : Fin d → Fin (N + 1), ∏ c : Fin d, F (κ c).1 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hF_nonneg _
      _ ≤ |w γ₀| * (1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d ! : ℝ)) * (f γ₀) ^ d) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun d _ ↦ ?_) 1)
            (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hF_nonneg _) hF_sum d) (by positivity)
      _ ≤ |w γ₀| * Real.exp (f γ₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsum_exp : 1 + ∑ d ∈ Finset.Icc 1 (N + 1), (1 / (d ! : ℝ)) * (f γ₀) ^ d =
              ∑ d ∈ Finset.range (N + 2), (f γ₀) ^ d / (d ! : ℝ) := by
            have hrange : ∑ d ∈ Finset.range (N + 2), (f γ₀) ^ d / (d ! : ℝ) =
                (f γ₀) ^ 0 / (0 ! : ℝ) +
                  ∑ d ∈ Finset.range (N + 1), (f γ₀) ^ (d + 1) / ((d + 1)! : ℝ) := by
              rw [Finset.sum_range_succ']; ring
            rw [hrange, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            congr 1
            refine Finset.sum_bij (fun d _ ↦ d - 1)
              (fun d hd ↦ by simp only [Finset.mem_Icc] at hd; simp only [Finset.mem_range]; omega)
              (fun d₁ hd₁ d₂ hd₂ h ↦ by simp only [Finset.mem_Icc] at hd₁ hd₂; omega)
              (fun d hd ↦ ⟨d + 1, by
                simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega, by omega⟩)
              (fun d hd ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hd).1]; ring)
          rw [hsum_exp]
          exact Real.sum_le_exp_of_nonneg (hf_nonneg γ₀) (N + 2)

/-- **Weighted pinned tuple tree-majorant partial-sum bound**:
if `∑ γ' ∈ incompatFinset G γ, |w γ'| * exp (f γ' + g γ') ≤ f γ` with `0 ≤ g`, then the weighted
spanning-tree partial sum up to `N + 1` with multiplicative factor `exp (∑ i, g (Γ i))` is at most
`|w γ₀| * exp (f γ₀ + g γ₀)`. -/
theorem pinned_tuple_partial_sum_weighted_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ)
    (N : ℕ) (γ₀ : P) :
    (∑ m ∈ Finset.range (N + 1), (1 / (m ! : ℝ)) *
      @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
        (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Γ ↦
        ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) *
          (∏ i : Fin (m + 1), |w (Γ.1 i)|) * Real.exp (∑ i : Fin (m + 1), g (Γ.1 i))) ≤
      |w γ₀| * Real.exp (f γ₀ + g γ₀) := by
  classical
  let w' : P → ℝ := fun γ ↦ |w γ| * Real.exp (g γ)
  have hKP' : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w' γ'| * Real.exp (f γ') ≤ f γ := fun γ ↦ by
    refine le_trans (Finset.sum_le_sum fun γ' _ ↦ le_of_eq ?_) (hKP γ)
    have hnn : 0 ≤ w' γ' := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn, mul_assoc, ← Real.exp_add]
    ring_nf
  have hbound := pinned_tuple_partial_sum_le G w' f hKP' N γ₀
  have hrewrite :
      (∑ m ∈ Finset.range (N + 1), (1 / (m ! : ℝ)) *
        @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
          (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Γ ↦
          ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) *
            (∏ i : Fin (m + 1), |w (Γ.1 i)|) * Real.exp (∑ i : Fin (m + 1), g (Γ.1 i))) =
      ∑ m ∈ Finset.range (N + 1), (1 / (m ! : ℝ)) *
        @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
          (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Γ ↦
          ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) * ∏ i : Fin (m +
            1), |w' (Γ.1 i)| := by
    refine Finset.sum_congr rfl fun m _ ↦ congrArg ((1 / (m ! : ℝ)) * ·)
      (Finset.sum_congr rfl fun Γ _ ↦ ?_)
    have hprod : (∏ i : Fin (m + 1), |w' (Γ.1 i)|) =
        (∏ i : Fin (m + 1), |w (Γ.1 i)|) * Real.exp (∑ i : Fin (m + 1), g (Γ.1 i)) := by
      have hpos_i : ∀ i : Fin (m + 1), |w' (Γ.1 i)| = |w (Γ.1 i)| * Real.exp (g (Γ.1 i)) :=
        fun i ↦ abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      simp_rw [hpos_i, Finset.prod_mul_distrib, Real.exp_sum]
    rw [hprod]; ring
  rw [hrewrite]
  refine hbound.trans_eq ?_
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
  ring_nf

end PinnedBound

end PaperLib.SimpleGraph
