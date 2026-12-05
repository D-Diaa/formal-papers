module

public import PaperLib.NumericalAnalysis.TimeIntegration.BSeries.Pruning
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multinomial Tree Assignments and Butcher Composition Product

Valid tree assignment matrices `IsTreeAssignment` / `treeAssignments`, the multinomial assignment
decomposition of Connes--Kreimer pruning on grafted multisets (`pruning_graft_sum_smul`), the
nonemptiness characterization of the subtree partial order (`nonempty_treeAssignments_iff_le`), and
the Butcher composition product `butcherMul`, identity character `butcherId`, and recursive right
inverse `butcherInv` on `BSeriesMap` and `butcherSpace`.

## Main declarations

- `PaperLib.NumericalAnalysis.BSeries.IsTreeAssignment`,
  `PaperLib.NumericalAnalysis.BSeries.treeAssignments`,
  `PaperLib.NumericalAnalysis.BSeries.mem_treeAssignments`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_graft_sum_smul`,
  `PaperLib.NumericalAnalysis.BSeries.nonempty_treeAssignments_iff_le`: multinomial tree assignment
  matrices and the assignment decomposition of Connes--Kreimer pruning.
- `PaperLib.NumericalAnalysis.BSeries.butcherMul`, `PaperLib.NumericalAnalysis.BSeries.butcherId`,
  `PaperLib.NumericalAnalysis.BSeries.butcherInv`,
  `PaperLib.NumericalAnalysis.BSeries.butcherMul_mem_butcherSpace`,
  `PaperLib.NumericalAnalysis.BSeries.butcherInv_mem_butcherSpace`,
  `PaperLib.NumericalAnalysis.BSeries.butcherId_butcherMul`,
  `PaperLib.NumericalAnalysis.BSeries.butcherMul_butcherId`,
  `PaperLib.NumericalAnalysis.BSeries.butcherMul_butcherInv`,
  `PaperLib.NumericalAnalysis.BSeries.eq_butcherInv_of_butcherMul_eq_butcherId`: Butcher
  composition product, identity character, and unique right inverse on normalized B-series
  characters.
-/

public section
noncomputable section
open scoped Finset

namespace PaperLib.NumericalAnalysis.BSeries

/-! ### Multinomial Tree Assignments and Pruning Decomposition -/

/-- Predicate asserting that `m : Matrix (Fin (n' + 1)) (Fin n) ℕ` is a valid tree assignment for
`(t', k')` and `(t, k)`: every positive entry `0 < m i.succ j` requires `t' i ≤ t j`, column sums
equal `k j`, and non-discarded row sums equal `k' i`. -/
def IsTreeAssignment {n' n : ℕ} (t' : Fin n' → RootedTree) (k' : Fin n' → ℕ)
    (t : Fin n → RootedTree) (k : Fin n → ℕ) (m : Matrix (Fin (n' + 1)) (Fin n) ℕ) : Prop :=
  (∀ (i : Fin n') (j : Fin n), 0 < m i.succ j → t' i ≤ t j) ∧
    (∀ j : Fin n, ∑ i : Fin (n' + 1), m i j = k j) ∧
    (∀ i : Fin n', ∑ j : Fin n, m i.succ j = k' i)

/-- The finite set `M(t', t)` of all assignment matrices for `(t', k')` and `(t, k)`. -/
def treeAssignments {n' n : ℕ} (t' : Fin n' → RootedTree) (k' : Fin n' → ℕ)
    (t : Fin n → RootedTree) (k : Fin n → ℕ) : Finset (Matrix (Fin (n' + 1)) (Fin n) ℕ) := by
  classical
  let bound : ℕ := ∑ j : Fin n, k j
  exact ((Fintype.piFinset fun _ : Fin (n' + 1) × Fin n ↦ Finset.range (bound + 1)).image
    fun f ↦ Matrix.of fun i j ↦ f (i, j)).filter fun m ↦ IsTreeAssignment t' k' t k m

@[simp, grind =] theorem mem_treeAssignments {n' n : ℕ} {t' : Fin n' → RootedTree}
    {k' : Fin n' → ℕ} {t : Fin n → RootedTree} {k : Fin n → ℕ}
    {m : Matrix (Fin (n' + 1)) (Fin n) ℕ} :
    m ∈ treeAssignments t' k' t k ↔ IsTreeAssignment t' k' t k m := by
  classical
  simp only [treeAssignments, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨⟨fun p ↦ m p.1 p.2, fun p ↦ ?_, by ext i j; rfl⟩, hm⟩⟩
  have hcol : m p.1 p.2 ≤ k p.2 := (Finset.single_le_sum (f := fun i : Fin (n' + 1) ↦ m i p.2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans_eq (hm.2.1 p.2)
  have htot : k p.2 ≤ ∑ j : Fin n, k j :=
    Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
  change m p.1 p.2 < (∑ j : Fin n, k j) + 1
  omega

private lemma card_fun_fiber_eq_multinomial {m n : ℕ} (k : Fin n → ℕ) (hk : ∑ i : Fin n, k i = m) :
    #(Finset.univ.filter fun β : Fin m → Fin n ↦
        ∀ i : Fin n, #(Finset.univ.filter fun c : Fin m ↦ β c = i) = k i) =
      Nat.multinomial Finset.univ k := by
  classical
  induction m generalizing n with
  | zero =>
    have hk0 : ∀ i : Fin n, k i = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcard : #(Finset.univ.filter fun β : Fin 0 → Fin n ↦
        ∀ i : Fin n, #(Finset.univ.filter fun c : Fin 0 ↦ β c = i) = k i) = 1 := by
      rw [Finset.card_eq_one]; refine ⟨Fin.elim0, ?_⟩; ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun x ↦ x.elim0, fun h ↦ by subst h; intro i; simp [hk0 i]⟩
    rw [hcard]; simp [Nat.multinomial, hk0]
  | succ m ih =>
    have hprod_pos : 0 < ∏ i : Fin n, (k i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i)
    let S := Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
      ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i
    have hsum_step : #S * (∏ i : Fin n, (k i).factorial) = (m + 1).factorial := by
      have hdecomp : S = (Finset.univ : Finset (Fin n)).biUnion fun i₀ ↦
          Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
            β 0 = i₀ ∧ ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i := by
        ext β; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          exists_eq_left']
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) fun i₀ ↦
          Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
            β 0 = i₀ ∧ ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
      rw [hdecomp, Finset.card_biUnion hdisj, Finset.sum_mul]
      have hbranch : ∀ i₀ : Fin n,
          #(Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
              β 0 = i₀ ∧ ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i) *
            (∏ i : Fin n, (k i).factorial) = k i₀ * m.factorial := fun i₀ ↦ by
        by_cases hki : k i₀ = 0
        · have hempty : (Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
              β 0 = i₀ ∧ ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i) =
              ∅ := Finset.filter_eq_empty_iff.mpr fun β _ ⟨h0, hcnt⟩ ↦ by
            have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin (m + 1)), h0⟩
            have hpos : 0 < #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i₀) :=
              Finset.card_pos.mpr ⟨0, h0mem⟩
            rw [hcnt i₀, hki] at hpos; exact Nat.not_lt_zero 0 hpos
          rw [hempty, Finset.card_empty, zero_mul, hki, zero_mul]
        · have hk_pos : 0 < k i₀ := Nat.pos_of_ne_zero hki
          let k' : Fin n → ℕ := fun i ↦ if i = i₀ then k i₀ - 1 else k i
          have hcongr : ∑ x ∈ Finset.univ.erase i₀, k' x = ∑ x ∈ Finset.univ.erase i₀, k x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [k', (Finset.mem_erase.mp hx).1]
          have hk'sum : ∑ i : Fin n, k' i = m := by
            have h1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
            have h2 := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ i₀)
            have hk'0 : k' i₀ = k i₀ - 1 := by simp [k']
            omega
          have hsplit_fun : ∀ (β : Fin (m + 1) → Fin n) (i : Fin n),
              #(Finset.univ.filter fun c : Fin m ↦ β c.succ = i) =
                #((Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i).erase 0) := fun β i ↦
            Finset.card_bij (fun j _ ↦ j.succ)
              (fun _ hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
              (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
              (fun c hc ↦ match c, hc with
                | ⟨0, _⟩, hc => ((Finset.mem_erase.mp hc).1 rfl).elim
                | ⟨j + 1, hj⟩, hc => ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2⟩, rfl⟩)
          have hcard_tail :
              #(Finset.univ.filter fun β : Fin (m + 1) → Fin n ↦
                  β 0 = i₀ ∧
                    ∀ i : Fin n, #(Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i) = k i) =
                #(Finset.univ.filter fun β' : Fin m → Fin n ↦
                    ∀ i : Fin n, #(Finset.univ.filter fun c : Fin m ↦ β' c = i) = k' i) := by
            refine Finset.card_bij (fun β _ j ↦ β j.succ) ?_ ?_ ?_
            · intro β hβ; obtain ⟨h0, hcnt⟩ := (Finset.mem_filter.mp hβ).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
              rw [hsplit_fun β i]
              by_cases hi : i = i₀
              · subst hi
                have hmem0 :
                    (0 : Fin (m + 1)) ∈ Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin (m + 1)), h0⟩
                rw [Finset.card_erase_of_mem hmem0, hcnt i]; simp [k']
              · have hnot0 :
                    (0 : Fin (m + 1)) ∉ Finset.univ.filter fun c : Fin (m + 1) ↦ β c = i := by
                  simp [h0, Ne.symm hi]
                rw [Finset.erase_eq_of_notMem hnot0, hcnt i]; simp [k', hi]
            · intro β₁ hβ₁ β₂ hβ₂ htail; ext c
              refine Fin.cases ?_ (fun j ↦ congrArg Fin.val (congrFun htail j)) c
              exact congrArg Fin.val ((Finset.mem_filter.mp hβ₁).2.1.trans
                (Finset.mem_filter.mp hβ₂).2.1.symm)
            · intro β' hβ'; have hcnt' := (Finset.mem_filter.mp hβ').2
              refine ⟨Fin.cases i₀ β', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i ↦ ?_⟩,
                funext fun _ ↦ rfl⟩
              have hs := hsplit_fun (Fin.cases i₀ β') i
              change #(Finset.univ.filter fun c : Fin m ↦ β' c = i) = _ at hs
              by_cases hi : i = i₀
              · subst hi
                have hmem0 : (0 : Fin (m + 1)) ∈
                    Finset.univ.filter fun c ↦ Fin.cases i β' c = i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                have hce := Finset.card_erase_add_one hmem0
                rw [← hs, hcnt' i] at hce; simp [k'] at hce ⊢; omega
              · have hnot0 : (0 : Fin (m + 1)) ∉
                    Finset.univ.filter fun c ↦ Fin.cases i₀ β' c = i := by
                  simp [Fin.cases_zero, Ne.symm hi]
                rw [Finset.erase_eq_of_notMem hnot0] at hs; rw [← hs, hcnt' i]; simp [k', hi]
          rw [hcard_tail, ih k' hk'sum]
          have hprod_k : ∏ i : Fin n, (k i).factorial = k i₀ * ∏ i : Fin n, (k' i).factorial := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (k i).factorial) (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ (fun i ↦ (k' i).factorial) (Finset.mem_univ i₀)]
            have hcongr_p : ∏ x ∈ Finset.univ.erase i₀, (k' x).factorial =
                ∏ x ∈ Finset.univ.erase i₀, (k x).factorial :=
              Finset.prod_congr rfl fun x hx ↦ by simp [k', (Finset.mem_erase.mp hx).1]
            have hfac : (k i₀).factorial = k i₀ * (k' i₀).factorial := by
              have hsub : k i₀ - 1 + 1 = k i₀ := Nat.sub_add_cancel hk_pos
              rw [← hsub, Nat.factorial_succ, hsub]; simp [k']
            rw [hcongr_p, hfac]; ring
          have hspec' := Nat.multinomial_spec Finset.univ k'
          rw [hk'sum, mul_comm (∏ i : Fin n, (k' i).factorial) _] at hspec'
          rw [hprod_k, ← mul_assoc, mul_comm (Nat.multinomial Finset.univ k') (k i₀), mul_assoc,
            hspec', mul_comm]
      rw [Finset.sum_congr rfl fun i₀ _ ↦ hbranch i₀, ← Finset.sum_mul, hk, Nat.factorial_succ]
    have hspec := Nat.multinomial_spec Finset.univ k
    rw [hk, mul_comm] at hspec
    exact Nat.mul_right_cancel hprod_pos (hsum_step.trans hspec.symm)

private lemma natCast_multinomial_eq {n : ℕ} (k : Fin n → ℕ) :
    (Nat.multinomial Finset.univ k : ℝ) =
      ((∑ i : Fin n, k i).factorial : ℝ) / ∏ i : Fin n, ((k i).factorial : ℝ) := by
  have hprod_ne : (∏ i : Fin n, ((k i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
  rw [eq_div_iff hprod_ne]; norm_cast; rw [mul_comm, Nat.multinomial_spec Finset.univ k]

private def graftBranchSlice {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    (W : Finset (Unit ⊕ Σ i : ι, V i)) (i : ι) : Finset (V i) := by
  classical exact Finset.univ.filter fun v ↦ Sum.inr ⟨i, v⟩ ∈ W

private lemma mem_graftBranchSlice {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    {W : Finset (Unit ⊕ Σ i : ι, V i)} {i : ι} {v : V i} :
    v ∈ graftBranchSlice W i ↔ Sum.inr ⟨i, v⟩ ∈ W := by classical simp [graftBranchSlice]

private lemma graftFamily_isRootedSubarborescence_iff {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (T : ∀ i, FiniteArborescence (V i))
    (W : Finset (Unit ⊕ Σ i : ι, V i)) :
    (FiniteArborescence.graftFamily T).IsRootedSubarborescence W ↔
      Sum.inl () ∈ W ∧
        ∀ i : ι, graftBranchSlice W i = ∅ ∨
          (T i).IsRootedSubarborescence (graftBranchSlice W i) := by
  refine ⟨fun hW ↦ ⟨by simpa using hW.root_mem, fun i ↦ ?_⟩, fun ⟨hroot, hbr⟩ ↦
    FiniteArborescence.isRootedSubarborescence_iff.mpr ⟨by simpa using hroot, ?_⟩⟩
  · classical
    by_cases hempty : graftBranchSlice W i = ∅
    · exact Or.inl hempty
    · right; obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [mem_graftBranchSlice] at hv₀
      have hroot_i : (T i).root ∈ graftBranchSlice W i := by
        rw [mem_graftBranchSlice]
        have hlift : ∀ x : V i, Relation.ReflTransGen (T i).edge (T i).root x →
            Relation.ReflTransGen (FiniteArborescence.graftFamily T).edge
              (Sum.inr ⟨i, (T i).root⟩) (Sum.inr ⟨i, x⟩) := fun x hx ↦ by
          induction hx with
          | refl => exact .refl
          | tail _ he ih =>
            exact ih.tail ((FiniteArborescence.graftFamily_edge_inr_same T i _ _).mpr he)
        exact hW.mem_of_reflTransGen (hlift v₀ ((T i).reachable v₀)) hv₀
      refine FiniteArborescence.isRootedSubarborescence_iff.mpr ⟨hroot_i, fun u v he hv ↦ ?_⟩
      rw [mem_graftBranchSlice] at hv ⊢
      exact hW.mem_of_edge ((FiniteArborescence.graftFamily_edge_inr_same T i u v).mpr he) hv
  · rintro (⟨⟩ | ⟨i, u⟩) (⟨⟩ | ⟨j, v⟩) he hv
    · exact (FiniteArborescence.graftFamily_edge_inl_inl T () () he).elim
    · exact hroot
    · exact (FiniteArborescence.graftFamily_edge_inr_inl T ⟨i, u⟩ () he).elim
    · rcases (FiniteArborescence.graftFamily_edge_inr_inr T).mp he with ⟨hij, he⟩
      subst hij; rw [← mem_graftBranchSlice] at hv ⊢
      rcases hbr i with hempty | hTi
      · rw [hempty] at hv; exact (Finset.notMem_empty _ hv).elim
      · exact hTi.mem_of_edge he hv

private lemma graftFamily_inducedArborescence_toRootedTree {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (T : ∀ i, FiniteArborescence (V i))
    {W : Finset (Unit ⊕ Σ i : ι, V i)}
    (hW : (FiniteArborescence.graftFamily T).IsRootedSubarborescence W) :
    ((FiniteArborescence.graftFamily T).inducedArborescence W hW).toRootedTree =
      graft ((Finset.univ.filter fun i : ι ↦ (graftBranchSlice W i).Nonempty).attach.val.map
        fun i : ↥(Finset.univ.filter fun i : ι ↦ (graftBranchSlice W i).Nonempty) ↦
          let hi : (T i.1).IsRootedSubarborescence (graftBranchSlice W i.1) :=
            ((graftFamily_isRootedSubarborescence_iff T W).mp hW).2 i.1 |>.resolve_left
              (Finset.mem_filter.mp i.2).2.ne_empty
          ((T i.1).inducedArborescence (graftBranchSlice W i.1) hi).toRootedTree) := by
  classical
  let G := FiniteArborescence.graftFamily T
  let S := Finset.univ.filter fun i : ι ↦ (graftBranchSlice W i).Nonempty
  have hSub : ∀ i : ↥S, (T i.1).IsRootedSubarborescence (graftBranchSlice W i.1) := fun i ↦
    ((graftFamily_isRootedSubarborescence_iff T W).mp hW).2 i.1 |>.resolve_left
      (Finset.mem_filter.mp i.2).2.ne_empty
  let B := FiniteArborescence.graftFamily fun i : ↥S ↦
    (T i.1).inducedArborescence (graftBranchSlice W i.1) (hSub i)
  have hf_bij : Function.Bijective
      (fun x : Unit ⊕ Σ i : ↥S, ↥(graftBranchSlice W i.1) ↦
        match x with
        | Sum.inl _ => (⟨Sum.inl (), by simpa using hW.root_mem⟩ : ↥W)
        | Sum.inr ⟨i, v⟩ => ⟨Sum.inr ⟨i.1, v.1⟩, mem_graftBranchSlice.mp v.2⟩) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | ⟨i₁, v₁⟩) (⟨⟩ | ⟨i₂, v₂⟩) h
      · rfl
      · cases h
      · cases h
      · have hs := Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))
        cases Subtype.ext hs.1; have hv : v₁ = v₂ := Subtype.ext (eq_of_heq hs.2); rw [hv]
    · rintro ⟨⟨⟩ | ⟨i, v⟩, hv⟩
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr ⟨⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨v, mem_graftBranchSlice.mpr hv⟩⟩⟩,
          ⟨v, mem_graftBranchSlice.mpr hv⟩⟩, rfl⟩
  have heq : Nonempty (ArborescenceEquiv B (G.inducedArborescence W hW)) := by
    refine ⟨{ toEquiv := Equiv.ofBijective _ hf_bij, map_edge_iff' := ?_ }⟩
    rintro (⟨⟩ | ⟨i₁, v₁⟩) (⟨⟩ | ⟨i₂, v₂⟩)
    · simp [B, G]
    · simp only [B, G, FiniteArborescence.graftFamily_edge_inl_inr,
        FiniteArborescence.inducedArborescence_root, FiniteArborescence.inducedArborescence_edge,
        Equiv.ofBijective_apply]
      exact ⟨fun hv ↦ congrArg Subtype.val hv, fun hv ↦ Subtype.ext hv⟩
    · simp [B, G]
    · simp only [B, G, FiniteArborescence.graftFamily_edge_inr_inr,
        FiniteArborescence.inducedArborescence_edge, Equiv.ofBijective_apply]
      refine ⟨fun ⟨hi, he⟩ ↦ ⟨congrArg Subtype.val hi, by cases hi; exact he⟩, fun ⟨hi, he⟩ ↦ ?_⟩
      have hi' : i₁ = i₂ := Subtype.ext hi; subst hi'; exact ⟨rfl, he⟩
  rw [← (nonempty_arborescenceEquiv_iff B _).mp heq, toRootedTree_graftFamily]; rfl

private lemma graftFamily_complementForest {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (T : ∀ i, FiniteArborescence (V i))
    {W : Finset (Unit ⊕ Σ i : ι, V i)}
    (hW : (FiniteArborescence.graftFamily T).IsRootedSubarborescence W) :
    complementForest (FiniteArborescence.graftFamily T) W =
      (Finset.univ : Finset ι).val.bind fun i ↦ by
        classical
        exact if graftBranchSlice W i = ∅ then {(T i).toRootedTree}
          else complementForest (T i) (graftBranchSlice W i) := by
  classical
  let G := FiniteArborescence.graftFamily T
  let R := G.orphanedRoots W
  let P (i : ι) (v : V i) : Prop :=
    (graftBranchSlice W i = ∅ ∧ v = (T i).root) ∨
      (graftBranchSlice W i ≠ ∅ ∧ v ∈ (T i).orphanedRoots (graftBranchSlice W i))
  let f : (Σ i : ι, {v : V i // P i v}) → ↥R := fun ⟨i, v, hv⟩ ↦ by
    refine ⟨Sum.inr ⟨i, v⟩, FiniteArborescence.mem_orphanedRoots.mpr ⟨?_, ?_⟩⟩
    · rcases hv with ⟨hempty, rfl⟩ | ⟨_, hvorph⟩
      · rw [← mem_graftBranchSlice, hempty]; exact Finset.notMem_empty _
      · rw [← mem_graftBranchSlice]; exact (FiniteArborescence.mem_orphanedRoots.mp hvorph).1
    · rcases hv with ⟨_, rfl⟩ | ⟨_, hvorph⟩
      · exact ⟨Sum.inl (), by simpa using hW.root_mem,
          (FiniteArborescence.graftFamily_edge_inl_inr T () i _).mpr rfl⟩
      · obtain ⟨u, hu, he⟩ := (FiniteArborescence.mem_orphanedRoots.mp hvorph).2
        exact ⟨Sum.inr ⟨i, u⟩, mem_graftBranchSlice.mp hu,
          (FiniteArborescence.graftFamily_edge_inr_same T i u v).mpr he⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, v₁, hv₁⟩ ⟨i₂, v₂, hv₂⟩ h
      have hs := Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))
      cases hs.1; have hv_eq : v₁ = v₂ := eq_of_heq hs.2; subst hv_eq; rfl
    · rintro ⟨⟨⟩ | ⟨i, v⟩, hmem⟩
      · exact (FiniteArborescence.mem_orphanedRoots.mp hmem |>.1
          (by simpa using hW.root_mem)).elim
      · obtain ⟨hvW, u, huW, he⟩ := FiniteArborescence.mem_orphanedRoots.mp hmem
        rcases u with ⟨⟩ | ⟨j, u⟩
        · have he' : v = (T i).root := (FiniteArborescence.graftFamily_edge_inl_inr T () i v).mp he
          subst he'
          have hempty : graftBranchSlice W i = ∅ := by
            by_contra hne
            have hTi := ((graftFamily_isRootedSubarborescence_iff T W).mp hW).2 i |>.resolve_left
              hne
            exact hvW (mem_graftBranchSlice.mp hTi.root_mem)
          exact ⟨⟨i, (T i).root, Or.inl ⟨hempty, rfl⟩⟩, rfl⟩
        · rcases (FiniteArborescence.graftFamily_edge_inr_inr T).mp he with ⟨hij, he⟩
          subst hij
          exact ⟨⟨j, v, Or.inr ⟨⟨u, mem_graftBranchSlice.mpr huW⟩ |> Finset.Nonempty.ne_empty,
            FiniteArborescence.mem_orphanedRoots.mpr
              ⟨by rwa [mem_graftBranchSlice], u, mem_graftBranchSlice.mpr huW, he⟩⟩⟩, rfl⟩
  have hdesc_eq : ∀ (i : ι) (v : V i),
      (G.descendantArborescence (Sum.inr ⟨i, v⟩)).toRootedTree =
        ((T i).descendantArborescence v).toRootedTree := fun i v ↦ by
    apply (nonempty_arborescenceEquiv_iff _ _).mp
    have hlift : ∀ z : V i, Relation.ReflTransGen (T i).edge v z →
        Relation.ReflTransGen G.edge (Sum.inr ⟨i, v⟩) (Sum.inr ⟨i, z⟩) := fun z hz ↦ by
      induction hz with
      | refl => exact .refl
      | tail _ hze ih =>
        exact ih.tail ((FiniteArborescence.graftFamily_edge_inr_same T i _ _).mpr hze)
    have hreach : ∀ w : Unit ⊕ Σ j : ι, V j,
        Relation.ReflTransGen G.edge (Sum.inr ⟨i, v⟩) w ↔
          ∃ y : V i, w = Sum.inr ⟨i, y⟩ ∧ Relation.ReflTransGen (T i).edge v y := fun w ↦ by
      refine ⟨fun hw ↦ ?_, fun ⟨y, hwy, hy⟩ ↦ hwy ▸ hlift y hy⟩
      induction hw with
      | refl => exact ⟨v, rfl, .refl⟩
      | @tail _ b _ hab ih =>
        obtain ⟨y, rfl, hy⟩ := ih
        rcases b with ⟨⟩ | ⟨k, z⟩
        · exact (FiniteArborescence.graftFamily_edge_inr_inl T ⟨i, y⟩ () hab).elim
        · rcases (FiniteArborescence.graftFamily_edge_inr_inr T).mp hab with ⟨hik, hkz⟩
          subst hik; exact ⟨z, rfl, hy.tail hkz⟩
    let dMap : {y : V i // Relation.ReflTransGen (T i).edge v y} →
        {w // Relation.ReflTransGen G.edge (Sum.inr ⟨i, v⟩) w} :=
      fun d ↦ ⟨Sum.inr ⟨i, d.1⟩, (hreach _).mpr ⟨d.1, rfl, d.2⟩⟩
    have hbij_d : Function.Bijective dMap :=
      ⟨fun _ _ h ↦ Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
          (Sum.inr.inj (congrArg Subtype.val h))).2),
        fun w ↦ let ⟨y, hyw, hy⟩ := (hreach w.1).mp w.2; ⟨⟨y, hy⟩, Subtype.ext hyw.symm⟩⟩
    exact ⟨{ toEquiv := (Equiv.ofBijective dMap hbij_d).symm
             map_edge_iff' := fun {a b} ↦ by
               obtain ⟨x, rfl⟩ := hbij_d.surjective a; obtain ⟨y, rfl⟩ := hbij_d.surjective b
               change (G.descendantArborescence (Sum.inr ⟨i, v⟩)).edge (dMap x) (dMap y) ↔
                 ((T i).descendantArborescence v).edge
                   ((Equiv.ofBijective dMap hbij_d).symm (Equiv.ofBijective dMap hbij_d x))
                   ((Equiv.ofBijective dMap hbij_d).symm (Equiv.ofBijective dMap hbij_d y))
               rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
               simp only [FiniteArborescence.descendantArborescence_edge]
               exact FiniteArborescence.graftFamily_edge_inr_same T i x.1 y.1 }⟩
  have hcomp_lhs : complementForest G W =
      ((Finset.univ : Finset ↥R).val).map fun c : ↥R ↦
        (G.descendantArborescence c.1).toRootedTree := by
    rw [complementForest_def]
    exact (multiset_map_finset_attach_coe R fun c ↦ (G.descendantArborescence c).toRootedTree).symm
  have hmap_eR : (Finset.univ : Finset (Σ i : ι, {v : V i // P i v})).val.map
      (Equiv.ofBijective f hf_bij) = (Finset.univ : Finset ↥R).val :=
    congrArg Finset.val (Finset.map_univ_equiv (Equiv.ofBijective f hf_bij))
  have huniv_sigma : (Finset.univ : Finset (Σ i : ι, {v : V i // P i v})).val =
      (Finset.univ : Finset ι).val.bind fun i ↦
        (Finset.univ : Finset {v : V i // P i v}).val.map fun v ↦ ⟨i, v⟩ := by
    ext ⟨i, v⟩; rw [Multiset.count_bind]
    have hsum : (Multiset.map (fun i_1 : ι ↦ Multiset.count (⟨i, v⟩ : Σ k, {v : V k // P k v})
        (Multiset.map (fun v ↦ (⟨i_1, v⟩ : Σ k, {v : V k // P k v})) Finset.univ.val))
        (Finset.univ : Finset ι).val).sum =
        ∑ j : ι, Multiset.count (⟨i, v⟩ : Σ k, {v : V k // P k v})
          ((Finset.univ : Finset {v : V j // P j v}).val.map fun w ↦ (⟨j, w⟩ : Σ k, _)) := rfl
    rw [hsum, Finset.sum_eq_single i]
    · have hcnt1 : Multiset.count (⟨i, v⟩ : Σ k, {v : V k // P k v})
          ((Finset.univ : Finset {v : V i // P i v}).val.map fun w ↦ ⟨i, w⟩) =
          Multiset.count v (Finset.univ : Finset {v : V i // P i v}).val := by
        rw [Multiset.count_map_eq_count' (fun w ↦ (⟨i, w⟩ : Σ k, {v : V k // P k v})) _
          (fun a b h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
      rw [hcnt1, Multiset.count_univ, Multiset.count_univ]
    · intro j _ hji; rw [Multiset.count_eq_zero]
      intro hm; obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp hm; exact hji (congrArg Sigma.fst hw)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hcomp_lhs, ← hmap_eR, Multiset.map_map, ← Multiset.bind_singleton, huniv_sigma,
    Multiset.bind_assoc]
  congr 1; funext i; rw [Multiset.bind_map, Multiset.bind_singleton]
  by_cases hempty : graftBranchSlice W i = ∅
  · rw [ite_eq_left hempty]
    have hsing : (Finset.univ : Finset {v : V i // P i v}) =
        {⟨(T i).root, Or.inl ⟨hempty, rfl⟩⟩} := by
      ext ⟨v, ⟨_, rfl⟩ | ⟨hne, _⟩⟩ <;> [simp; exact (hne hempty).elim]
    rw [hsing, Finset.singleton_val, Multiset.map_singleton]
    change {(G.descendantArborescence (Sum.inr ⟨i, (T i).root⟩)).toRootedTree} = _
    rw [hdesc_eq i (T i).root]; congr 1
    apply (nonempty_arborescenceEquiv_iff _ _).mp
    exact ⟨{ toEquiv := Equiv.ofBijective
               (fun d : {v : V i // Relation.ReflTransGen (T i).edge (T i).root v} ↦ d.1)
               ⟨fun _ _ h ↦ Subtype.ext h, fun v ↦ ⟨⟨v, (T i).reachable v⟩, rfl⟩⟩
             map_edge_iff' := by
               intro u v; simp only [FiniteArborescence.descendantArborescence_edge]; rfl }⟩
  · rw [ite_eq_right hempty, complementForest_def]
    let Rᵢ := (T i).orphanedRoots (graftBranchSlice W i)
    let g : ↥Rᵢ → {v : V i // P i v} := fun v ↦ ⟨v.1, Or.inr ⟨hempty, v.2⟩⟩
    have hg_bij : Function.Bijective g :=
      ⟨fun a b h ↦ Subtype.ext (congrArg (fun x : {v : V i // P i v} ↦ x.1) h),
        fun ⟨v, hv⟩ ↦ hv.elim (fun ⟨he, _⟩ ↦ (hempty he).elim) fun ⟨_, hm⟩ ↦ ⟨⟨v, hm⟩, rfl⟩⟩
    have hmap_g : (Finset.univ : Finset ↥Rᵢ).val.map g = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv (Equiv.ofBijective g hg_bij))
    rw [← hmap_g, Multiset.map_map]
    have hcongr : (Finset.univ : Finset ↥Rᵢ).val.map
          ((fun a ↦ ((fun c : ↥R ↦ (G.descendantArborescence c.1).toRootedTree)
            ∘ Equiv.ofBijective f hf_bij) ⟨i, a⟩) ∘ g) =
        (Finset.univ : Finset ↥Rᵢ).val.map fun v : ↥Rᵢ ↦
          ((T i).descendantArborescence v.1).toRootedTree := by
      congr 1; funext v; exact hdesc_eq i (g v).1
    rw [hcongr, ← multiset_map_finset_attach_coe Rᵢ
      fun c ↦ ((T i).descendantArborescence c).toRootedTree]

private lemma ofForest_multiset_bind_eq_prod {α : Type*} (s : Finset α) (f : α → Forest) :
    ofForest (s.val.bind f) = ∏ a ∈ s, ofForest (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Finset.prod_insert ha, ofForest_add, ih]

private lemma multiset_eq_sum_nsmul_iff_counts {n : ℕ} (u : Fin n → RootedTree)
    (hu : Function.Injective u) (k : Fin n → ℕ) (f : Multiset RootedTree) :
    f = ∑ i : Fin n, k i • ({u i} : Multiset RootedTree) ↔
      (∀ x ∈ f, ∃ i : Fin n, u i = x) ∧ ∀ i : Fin n, f.count (u i) = k i := by
  have hcount_rhs : ∀ i : Fin n,
      (∑ j : Fin n, k j • ({u j} : Multiset RootedTree)).count (u i) = k i := fun i ↦ by
    simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hu.ne hji.symm])
      fun hi ↦ (hi (Finset.mem_univ i)).elim]; simp
  refine ⟨fun hf ↦ ⟨fun x hx ↦ ?_, fun i ↦ hf ▸ hcount_rhs i⟩, fun ⟨hmem, hcnt⟩ ↦ ?_⟩
  · rw [hf] at hx; obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hx
    simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hi; exact ⟨i, hi.2.symm⟩
  · ext x; by_cases hx : ∃ i : Fin n, u i = x
    · obtain ⟨i, rfl⟩ := hx; rw [hcnt i, hcount_rhs i]
    · have hf0 : f.count x = 0 := Multiset.count_eq_zero.mpr fun hfx ↦ hx (hmem x hfx)
      have hr0 : (∑ j : Fin n, k j • ({u j} : Multiset RootedTree)).count x = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with h
        · exact (hx ⟨j, h.symm⟩).elim
        · simp
      rw [hf0, hr0]

private lemma branchLabel_eq_succ_iff {n' : ℕ} {t' : Fin n' → RootedTree}
    (ht' : Function.Injective t') {V : Type*} [Fintype V] (T : FiniteArborescence V)
    (S : Finset V) (i' : Fin n') :
    (by
      classical
      exact if _ : S.Nonempty then
        if hex : ∃ i : Fin n', ∃ hsub : T.IsRootedSubarborescence S,
            (T.inducedArborescence S hsub).toRootedTree = t' i
        then (Classical.choose hex).succ else 0
      else 0) = i'.succ ↔ S ∈ rootedSubarborescencesOf (t' i') T := by
  classical
  rw [mem_rootedSubarborescencesOf]
  refine ⟨fun h ↦ ?_, fun ⟨hsub, htree⟩ ↦ ?_⟩
  · split_ifs at h with _ hex
    · obtain ⟨hsub, htree⟩ := Classical.choose_spec hex
      exact ⟨hsub, by rw [← Fin.succ_injective _ h, htree]⟩
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact (Fin.succ_ne_zero _ h.symm).elim
  · have hne : S.Nonempty := ⟨T.root, hsub.root_mem⟩
    have hex : ∃ i : Fin n', ∃ hsub : T.IsRootedSubarborescence S,
        (T.inducedArborescence S hsub).toRootedTree = t' i := ⟨i', hsub, htree⟩
    rw [dite_eq_left hne, dite_eq_left hex]
    congr 1; apply ht'; exact (Classical.choose_spec hex).2.symm.trans htree

/-- Multinomial Assignment Decomposition Theorem. -/
theorem pruning_graft_sum_smul {n' n : ℕ} (t' : Fin n' → RootedTree)
    (ht' : Function.Injective t') (k' : Fin n' → ℕ) (t : Fin n → RootedTree)
    (ht : Function.Injective t) (k : Fin n → ℕ) :
    pruning (graft (∑ j, k j • ({t j} : Multiset RootedTree)))
        (graft (∑ i, k' i • ({t' i} : Multiset RootedTree))) =
      ∑ m ∈ treeAssignments t' k' t k,
        ∏ j : Fin n,
          (((k j).factorial : ℝ) / ∏ i : Fin (n' + 1), ((m i j).factorial : ℝ)) •
            ∏ i : Fin (n' + 1),
              pruningOpt (t j) (Fin.cases none (fun i' ↦ some (t' i')) i) ^ (m i j) := by
  classical
  let ι := Σ j : Fin n, Fin (k j)
  let T : ∀ p : ι, FiniteArborescence (t p.1).Vertex := fun p ↦ (t p.1).toArborescence
  let G := FiniteArborescence.graftFamily T
  have hG_tree : G.toRootedTree = graft (∑ j : Fin n, k j • ({t j} : Multiset RootedTree)) := by
    rw [toRootedTree_graftFamily]; congr 1
    simp only [T, toRootedTree_toArborescence]
    rw [multiset_eq_sum_nsmul_iff_counts t ht k]
    refine ⟨fun x hx ↦ let ⟨p, _, hp⟩ := Multiset.mem_map.mp hx; ⟨p.1, hp⟩, fun j ↦ ?_⟩
    rw [Multiset.count_map]
    have hcard : k j = #(Finset.univ.filter fun p : ι ↦ t p.1 = t j) := by
      rw [← Fintype.card_fin (k j), ← Finset.card_univ]
      refine Finset.card_bij (fun (c : Fin (k j)) _ ↦ (⟨j, c⟩ : ι)) ?_ ?_ ?_
      · intro c _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, c⟩ : ι), rfl⟩
      · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · rintro ⟨j', c'⟩ hp
        have hj' : j' = j := ht (Finset.mem_filter.mp hp).2
        subst hj'; exact ⟨c', Finset.mem_univ c', rfl⟩
    rw [hcard]; congr 2; ext p; simp [eq_comm]
  let tgt := graft (∑ i, k' i • ({t' i} : Multiset RootedTree))
  rw [← hG_tree, pruning_toRootedTree_eq_sum G tgt]
  let targetOpt : Fin (n' + 1) → Option RootedTree := Fin.cases none (fun i' ↦ some (t' i'))
  let labelMap (W : Finset (Unit ⊕ Σ p : ι, (t p.1).Vertex)) (p : ι) : Fin (n' + 1) :=
    if _ : (graftBranchSlice W p).Nonempty then
      if hex : ∃ i' : Fin n', ∃ hsub : (T p).IsRootedSubarborescence (graftBranchSlice W p),
          ((T p).inducedArborescence (graftBranchSlice W p) hsub).toRootedTree = t' i'
      then (Classical.choose hex).succ else 0
    else 0
  have hlab_succ : ∀ W p i',
      labelMap W p = i'.succ ↔ graftBranchSlice W p ∈ rootedSubarborescencesOf (t' i') (T p) :=
    fun W p i' ↦ branchLabel_eq_succ_iff ht' (T p) (graftBranchSlice W p) i'
  let matOfBeta : (∀ j : Fin n, Fin (k j) → Fin (n' + 1)) →
      Matrix (Fin (n' + 1)) (Fin n) ℕ := fun β ↦
    Matrix.of fun i j ↦ #(Finset.univ.filter fun c : Fin (k j) ↦ β j c = i)
  let validBeta : Finset (∀ j : Fin n, Fin (k j) → Fin (n' + 1)) :=
    Finset.univ.filter fun β ↦
      ∀ i : Fin n', (∑ j : Fin n, #(Finset.univ.filter fun c : Fin (k j) ↦ β j c = i.succ)) =
        k' i ∧ ∀ j c, β j c = i.succ → t' i ≤ t j
  let S_W := rootedSubarborescencesOf tgt G
  let labelFn : Finset (Unit ⊕ Σ p : ι, (t p.1).Vertex) →
      (∀ j : Fin n, Fin (k j) → Fin (n' + 1)) := fun W j c ↦ labelMap W ⟨j, c⟩
  have hsum_pair : ∀ (P : ι → Prop) [DecidablePred P],
      (∑ j : Fin n, #(Finset.univ.filter fun c : Fin (k j) ↦ P ⟨j, c⟩)) =
        #(Finset.univ.filter P) := fun P _ ↦ by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun jc _ ↦ ⟨jc.1, jc.2⟩)
      (fun ⟨j, c⟩ hjc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, c⟩ : ι),
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hjc).2).2⟩)
      (fun ⟨j₁, c₁⟩ _ ⟨j₂, c₂⟩ _ h ↦ by
        have hfst : j₁ = j₂ := congrArg Sigma.fst h; subst hfst
        exact Sigma.ext rfl (heq_of_eq (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
      fun ⟨j, c⟩ hjc ↦ ⟨⟨j, c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hjc).2⟩⟩, rfl⟩
  have hW_mem_iff : ∀ W, W ∈ S_W ↔ Sum.inl () ∈ W ∧
      (∀ p : ι, graftBranchSlice W p = ∅ ∨
        ∃ i' : Fin n', graftBranchSlice W p ∈ rootedSubarborescencesOf (t' i') (T p)) ∧
      ∀ i' : Fin n', (∑ j : Fin n, #(Finset.univ.filter fun c : Fin (k j) ↦
        labelMap W ⟨j, c⟩ = i'.succ)) = k' i' := fun W ↦ by
    rw [mem_rootedSubarborescencesOf]
    refine ⟨fun ⟨hW, htree⟩ ↦ ?_, fun ⟨hroot, hbr, hcnt⟩ ↦ ?_⟩
    · have hbr_sub := ((graftFamily_isRootedSubarborescence_iff T W).mp hW).2
      rw [graftFamily_inducedArborescence_toRootedTree T hW] at htree
      have hchildren := graft.injective htree
      rw [multiset_eq_sum_nsmul_iff_counts t' ht' k'] at hchildren
      refine ⟨by simpa [G] using hW.root_mem, fun p ↦ ?_, fun i' ↦ ?_⟩
      · rcases hbr_sub p with hempty | hTp; · exact Or.inl hempty
        have hmem_S : p ∈ Finset.univ.filter fun q : ι ↦ (graftBranchSlice W q).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr
            fun he ↦ by rw [he] at hTp; exact Finset.notMem_empty _ hTp.root_mem⟩
        obtain ⟨i', hi'⟩ := hchildren.1 _
          (Multiset.mem_map.mpr ⟨⟨p, hmem_S⟩, Finset.mem_val.mpr (Finset.mem_attach _ _), rfl⟩)
        exact Or.inr ⟨i', mem_rootedSubarborescencesOf.mpr ⟨hTp, hi'.symm⟩⟩
      · rw [hsum_pair (fun p ↦ labelMap W p = i'.succ), ← hchildren.2 i', Multiset.count_map]
        have hcard_eq : #(Finset.univ.filter fun p : ι ↦ labelMap W p = i'.succ) =
            Multiset.card (Multiset.filter (fun p : ↥(Finset.univ.filter fun q : ι ↦
              (graftBranchSlice W q).Nonempty) ↦
              ((T p.1).inducedArborescence (graftBranchSlice W p.1)
                ((hbr_sub p.1).resolve_left (Finset.mem_filter.mp p.2).2.ne_empty)).toRootedTree =
              t' i')
              (Finset.univ.filter fun q : ι ↦ (graftBranchSlice W q).Nonempty).attach.val) := by
          rw [← Finset.filter_val, Finset.card_def]; symm
          refine Finset.card_bij (fun (p : ↥(Finset.univ.filter fun q : ι ↦
              (graftBranchSlice W q).Nonempty)) _ ↦ p.1)
            (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hp ⊢
            exact ⟨Finset.mem_univ _,
              (hlab_succ W p.1 i').mpr (mem_rootedSubarborescencesOf.mpr ⟨_, hp⟩)⟩
          · obtain ⟨hsub, htree'⟩ := mem_rootedSubarborescencesOf.mp ((hlab_succ W p i').mp
              (Finset.mem_filter.mp hp).2)
            exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(T p).root, hsub.root_mem⟩⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, htree'⟩, rfl⟩
        rw [hcard_eq]; congr 2; ext p; simp [eq_comm]
    · have hW : G.IsRootedSubarborescence W := by
        rw [graftFamily_isRootedSubarborescence_iff]
        exact ⟨hroot, fun p ↦ (hbr p).elim Or.inl fun ⟨_, hWp⟩ ↦
          Or.inr (mem_rootedSubarborescencesOf.mp hWp).1⟩
      refine ⟨hW, ?_⟩
      rw [graftFamily_inducedArborescence_toRootedTree T hW]; congr 1
      rw [multiset_eq_sum_nsmul_iff_counts t' ht' k']
      refine ⟨fun x hx ↦ ?_, fun i' ↦ ?_⟩
      · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Multiset.mem_map.mp hx
        rcases hbr p with hempty | ⟨i', hWp⟩
        · exact ((Finset.mem_filter.mp hp).2.ne_empty hempty).elim
        · exact ⟨i', (mem_rootedSubarborescencesOf.mp hWp).2.symm⟩
      · rw [Multiset.count_map, ← hcnt i', hsum_pair (fun p ↦ labelMap W p = i'.succ),
          ← Finset.filter_val, Finset.card_def]
        refine Finset.card_bij
          (fun (p : ↥(Finset.univ.filter fun q : ι ↦ (graftBranchSlice W q).Nonempty)) _ ↦ p.1)
          (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
        · have htp : t' i' = _ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlab_succ W p.1 i').mpr
            (mem_rootedSubarborescencesOf.mpr ⟨_, htp.symm⟩)⟩
        · obtain ⟨hsub, htree'⟩ := mem_rootedSubarborescencesOf.mp ((hlab_succ W p i').mp
            (Finset.mem_filter.mp hp).2)
          exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(T p).root, hsub.root_mem⟩⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, htree'.symm⟩, rfl⟩
  have hmaps_beta : ∀ W ∈ S_W, labelFn W ∈ validBeta := fun W hW ↦ by
    obtain ⟨_, hbr, hcnt⟩ := (hW_mem_iff W).mp hW
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' ↦ ⟨hcnt i', fun j c hc ↦ ?_⟩⟩
    obtain ⟨hsub, htree'⟩ := mem_rootedSubarborescencesOf.mp ((hlab_succ W ⟨j, c⟩ i').mp hc)
    have hle := (le_iff_nonempty_rootedSubarborescencesOf (t' i') (T ⟨j, c⟩)).mpr
      ⟨_, mem_rootedSubarborescencesOf.mpr ⟨hsub, htree'⟩⟩
    simpa [T, toRootedTree_toArborescence] using hle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_beta]
  have hbeta_term : ∀ β ∈ validBeta,
      (∑ W ∈ S_W.filter (fun W ↦ labelFn W = β), ofForest (complementForest G W)) =
        ∏ j : Fin n, ∏ c : Fin (k j), pruningOpt (t j) (targetOpt (β j c)) := fun β hβ ↦ by
    have hW_char : ∀ W, W ∈ S_W.filter (fun W ↦ labelFn W = β) ↔
        Sum.inl () ∈ W ∧ ∀ p : ι, (β p.1 p.2 = 0 ∧ graftBranchSlice W p = ∅) ∨
          (∃ i' : Fin n', β p.1 p.2 = i'.succ ∧
            graftBranchSlice W p ∈ rootedSubarborescencesOf (t' i') (T p)) := fun W ↦ by
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hW, hlab⟩ ↦ ?_, fun ⟨hroot, hbr⟩ ↦ ?_⟩
      · obtain ⟨hroot, hbr, _⟩ := (hW_mem_iff W).mp hW
        refine ⟨hroot, fun ⟨j, c⟩ ↦ ?_⟩
        rcases hbr ⟨j, c⟩ with hempty | ⟨i', hWp⟩
        · exact Or.inl ⟨by rw [← hlab]; simp [labelFn, labelMap, hempty], hempty⟩
        · exact Or.inr ⟨i', by rw [← hlab]; exact (hlab_succ W ⟨j, c⟩ i').mpr hWp, hWp⟩
      · have hlab_eq : ∀ j c, labelMap W ⟨j, c⟩ = β j c := fun j c ↦ by
          rcases hbr ⟨j, c⟩ with ⟨hb0, hempty⟩ | ⟨i'', hbi'', hWp⟩
          · rw [hb0]; simp [labelMap, hempty]
          · rw [hbi'', (hlab_succ W ⟨j, c⟩ i'').mpr hWp]
        refine ⟨(hW_mem_iff W).mpr ⟨hroot, fun p ↦ (hbr p).elim (fun h ↦ Or.inl h.2)
          fun ⟨i', _, h⟩ ↦ Or.inr ⟨i', h⟩, fun i' ↦ ?_⟩, funext₂ hlab_eq⟩
        rw [← ((Finset.mem_filter.mp hβ).2 i').1]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card
          (Finset.filter_congr fun c _ ↦ by rw [hlab_eq j c])
    let branchPool : ∀ p : ι, Finset (Finset (t p.1).Vertex) := fun p ↦
      Fin.cases {∅} (fun i' ↦ rootedSubarborescencesOf (t' i') (T p)) (β p.1 p.2)
    let mkW : (∀ p : ι, Finset (t p.1).Vertex) → Finset (Unit ⊕ Σ p : ι, (t p.1).Vertex) :=
      fun f ↦ insert (Sum.inl ()) (Finset.univ.biUnion fun p : ι ↦
        (f p).map ⟨fun v ↦ Sum.inr ⟨p, v⟩,
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩)
    have hmkW_slice : ∀ f p, graftBranchSlice (mkW f) p = f p := fun f p ↦ by
      ext v; simp only [mem_graftBranchSlice, mkW, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, Finset.mem_map, true_and]
      refine ⟨fun h ↦ ?_, fun hv ↦ Or.inr ⟨p, v, hv, rfl⟩⟩
      rcases h with h0 | ⟨q, w, hw, hqw⟩
      · cases h0
      · have hs := Sigma.mk.inj_iff.mp (Sum.inr.inj hqw); cases hs.1
        have hvw : w = v := eq_of_heq hs.2; rwa [← hvw]
    have hbij_W :
        ∑ W ∈ S_W.filter (fun W ↦ labelFn W = β), ofForest (complementForest G W) =
          ∑ f ∈ Fintype.piFinset branchPool, ofForest (complementForest G (mkW f)) := by
      refine Finset.sum_bij (fun W _ p ↦ graftBranchSlice W p) ?_ ?_ ?_ ?_
      · intro W hW; rw [Fintype.mem_piFinset]; intro p
        rcases ((hW_char W).mp hW).2 p with ⟨hb0, hempty⟩ | ⟨i', hbi', hWp⟩
        · simp [branchPool, hb0, hempty]
        · simp [branchPool, hbi', hWp]
      · intro W₁ hW₁ W₂ hW₂ hslice
        have h1 := ((hW_char W₁).mp hW₁).1; have h2 := ((hW_char W₂).mp hW₂).1
        ext x; rcases x with ⟨⟩ | ⟨p, v⟩
        · simp [h1, h2]
        · rw [← mem_graftBranchSlice, ← mem_graftBranchSlice, congrFun hslice p]
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        refine ⟨mkW f, (hW_char (mkW f)).mpr ⟨Finset.mem_insert_self _ _, fun p ↦ ?_⟩,
          funext fun p ↦ hmkW_slice f p⟩
        have hfp := hf p; rw [hmkW_slice]
        rcases Fin.eq_zero_or_eq_succ (β p.1 p.2) with hb0 | ⟨i', hbi'⟩
        · left; exact ⟨hb0, by simpa [branchPool, hb0] using hfp⟩
        · right; refine ⟨i', hbi', ?_⟩; simpa [branchPool, hbi'] using hfp
      · intro W hW; have h1 := ((hW_char W).mp hW).1
        have hEq : mkW (fun p ↦ graftBranchSlice W p) = W := by
          ext x; rcases x with ⟨⟩ | ⟨p, v⟩
          · simp [mkW, h1]
          · simp only [mkW, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
              Finset.mem_map, true_and]
            refine ⟨fun h ↦ ?_, fun hv ↦ Or.inr ⟨p, v, mem_graftBranchSlice.mpr hv, rfl⟩⟩
            rcases h with h0 | ⟨q, w, hw, hqw⟩
            · cases h0
            · have hs := Sigma.mk.inj_iff.mp (Sum.inr.inj hqw); cases hs.1
              exact (eq_of_heq hs.2) ▸ mem_graftBranchSlice.mp hw
        rw [hEq]
    rw [hbij_W]
    have hterm_prod : ∀ f ∈ Fintype.piFinset branchPool,
        ofForest (complementForest G (mkW f)) =
          ∏ p : ι, if f p = ∅ then ofTree (T p).toRootedTree
            else ofForest (complementForest (T p) (f p)) := fun f hf ↦ by
      have hmkW_sub : G.IsRootedSubarborescence (mkW f) := by
        rw [graftFamily_isRootedSubarborescence_iff]
        refine ⟨Finset.mem_insert_self _ _, fun p ↦ ?_⟩
        rw [hmkW_slice]; have hfp := (Fintype.mem_piFinset.mp hf) p
        rcases Fin.eq_zero_or_eq_succ (β p.1 p.2) with hb0 | ⟨i', hbi'⟩
        · left; simpa [branchPool, hb0] using hfp
        · right; have hmem' : f p ∈ rootedSubarborescencesOf (t' i') (T p) := by
            simpa [branchPool, hbi'] using hfp
          exact (mem_rootedSubarborescencesOf.mp hmem').1
      rw [graftFamily_complementForest T hmkW_sub, ofForest_multiset_bind_eq_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hmkW_slice]; split_ifs
      · exact ofForest_singleton _
      · rfl
    rw [Finset.sum_congr rfl hterm_prod]
    rw [← Finset.prod_univ_sum branchPool fun p S ↦
      if S = ∅ then ofTree (T p).toRootedTree else ofForest (complementForest (T p) S)]
    have hp_factor : ∀ p : ι,
        (∑ S ∈ branchPool p, if S = ∅ then ofTree (T p).toRootedTree
          else ofForest (complementForest (T p) S)) =
          pruningOpt (t p.1) (targetOpt (β p.1 p.2)) := fun ⟨j, c⟩ ↦ by
      rcases Fin.eq_zero_or_eq_succ (β j c) with hb0 | ⟨i', hbi'⟩
      · simp [branchPool, targetOpt, hb0, pruningOpt_none, T, toRootedTree_toArborescence]
      · simp only [branchPool, targetOpt, hbi', Fin.cases_succ, pruningOpt_some]
        have hempty : ∅ ∉ rootedSubarborescencesOf (t' i') (T ⟨j, c⟩) := fun h ↦
          Finset.notMem_empty _ (mem_rootedSubarborescencesOf.mp h).1.root_mem
        have hsum_eq :
            (∑ S ∈ rootedSubarborescencesOf (t' i') (T ⟨j, c⟩),
              if S = ∅ then ofTree (T ⟨j, c⟩).toRootedTree
              else ofForest (complementForest (T ⟨j, c⟩) S)) =
              ∑ S ∈ rootedSubarborescencesOf (t' i') (T ⟨j, c⟩),
                ofForest (complementForest (T ⟨j, c⟩) S) :=
          Finset.sum_congr rfl fun S hS ↦ ite_eq_right fun he : S = ∅ ↦ hempty (he ▸ hS)
        rw [hsum_eq, ← pruning_toRootedTree_eq_sum (T ⟨j, c⟩) (t' i')]
        simp [T, toRootedTree_toArborescence]
    rw [Finset.prod_congr rfl fun p _ ↦ hp_factor p, Fintype.prod_sigma]
  rw [Finset.sum_congr rfl hbeta_term]
  have hmaps_mat : ∀ β ∈ validBeta, matOfBeta β ∈ treeAssignments t' k' t k := fun β hβ ↦ by
    rw [mem_treeAssignments]; have hβ' := (Finset.mem_filter.mp hβ).2
    refine ⟨fun i j hpos ↦ ?_, fun j ↦ ?_, fun i ↦ (hβ' i).1⟩
    · simp only [matOfBeta, Matrix.of_apply] at hpos
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos; exact (hβ' i).2 j c (Finset.mem_filter.mp hc).2
    · simp only [matOfBeta, Matrix.of_apply]
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := β j) (s := Finset.univ) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_mat]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hfiber_val : ∀ β ∈ validBeta.filter (fun β ↦ matOfBeta β = m),
      (∏ j : Fin n, ∏ c : Fin (k j), pruningOpt (t j) (targetOpt (β j c))) =
        ∏ j : Fin n, ∏ i : Fin (n' + 1), pruningOpt (t j) (targetOpt i) ^ (m i j) := fun β hβ ↦ by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_fiberwise_of_maps_to (g := β j) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.prod_const]
    congr 1; simpa [matOfBeta] using
      congrArg (fun M : Matrix (Fin (n' + 1)) (Fin n) ℕ ↦ M i j) (Finset.mem_filter.mp hβ).2
  rw [Finset.sum_congr rfl hfiber_val, Finset.sum_const]
  have hcard_fiber : #(validBeta.filter fun β ↦ matOfBeta β = m) =
      ∏ j : Fin n, Nat.multinomial Finset.univ (fun i ↦ m i j) := by
    have hm_ass : IsTreeAssignment t' k' t k m := mem_treeAssignments.mp hm
    let fiberJ : ∀ j : Fin n, Finset (Fin (k j) → Fin (n' + 1)) := fun j ↦
      Finset.univ.filter fun βⱼ ↦ ∀ i : Fin (n' + 1),
        #(Finset.univ.filter fun c : Fin (k j) ↦ βⱼ c = i) = m i j
    have hfilt_eq : validBeta.filter (fun β ↦ matOfBeta β = m) = Fintype.piFinset fiberJ := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiberJ,
        validBeta]
      refine ⟨fun ⟨_, hmat⟩ j i ↦ ?_, fun hfib ↦ ⟨fun i' ↦ ⟨?_, fun j c hc ↦ ?_⟩, ?_⟩⟩
      · simpa [matOfBeta] using congrArg (fun M : Matrix (Fin (n' + 1)) (Fin n) ℕ ↦ M i j) hmat
      · rw [← hm_ass.2.2 i']; exact Finset.sum_congr rfl fun j _ ↦ hfib j i'.succ
      · have hpos : 0 < m i'.succ j := by
          rw [← hfib j i'.succ]
          exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
        exact hm_ass.1 i' j hpos
      · ext i j; simp [matOfBeta, hfib j i]
    rw [hfilt_eq, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦
      card_fun_fiber_eq_multinomial (fun i ↦ m i j) (hm_ass.2.1 j)
  rw [hcard_fiber]
  change (∏ j : Fin n, Nat.multinomial Finset.univ (fun i ↦ m i j)) •
      ∏ j : Fin n, ∏ i : Fin (n' + 1), pruningOpt (t j) (targetOpt i) ^ (m i j) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_prod, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1; rw [natCast_multinomial_eq, (mem_treeAssignments.mp hm).2.1 j]

/-- Nonemptiness of `treeAssignments t' k' t k` characterizes the subtree order between
`graft (∑ i, k' i • {t' i})` and `graft (∑ j, k j • {t j})`. -/
theorem nonempty_treeAssignments_iff_le {n' n : ℕ} (t' : Fin n' → RootedTree)
    (ht' : Function.Injective t') (k' : Fin n' → ℕ) (t : Fin n → RootedTree)
    (ht : Function.Injective t) (k : Fin n → ℕ) :
    (treeAssignments t' k' t k).Nonempty ↔
      graft (∑ i, k' i • ({t' i} : Multiset RootedTree)) ≤
        graft (∑ j, k j • ({t j} : Multiset RootedTree)) := by
  let lhs := graft (∑ j, k j • ({t j} : Multiset RootedTree))
  let rhs := graft (∑ i, k' i • ({t' i} : Multiset RootedTree))
  let ones : BSeriesMap := fun _ ↦ 1
  have hones_nonneg : ∀ (u : RootedTree) (o : Option RootedTree),
      0 ≤ forestEval ones (pruningOpt u o) := fun u o ↦ by
    cases o with
    | none => simp [pruningOpt_none, forestEval_ofTree, ones]
    | some u' => rw [pruningOpt_some, pruning_def, map_sum]
                 exact Finset.sum_nonneg fun W _ ↦ by simp [forestEval_ofForest, ones]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have heval_pos : 0 < forestEval ones (pruning lhs rhs) := by
      rw [pruning_graft_sum_smul t' ht' k' t ht k, map_sum]
      refine Finset.sum_pos' (fun m' _ ↦ ?_) ⟨m, hm, ?_⟩
      · rw [map_prod]; refine Finset.prod_nonneg fun j _ ↦ ?_
        rw [map_smul, map_prod, smul_eq_mul]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
          (Finset.prod_nonneg fun i _ ↦ by rw [map_pow]; exact pow_nonneg (hones_nonneg (t j) _) _)
      · rw [map_prod]; refine Finset.prod_pos fun j _ ↦ ?_
        rw [map_smul, map_prod, smul_eq_mul]
        refine mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
          (Finset.prod_pos fun i _ ↦ ?_)
        rw [map_pow]
        rcases Nat.eq_zero_or_pos (m i j) with hm0 | hmpos
        · simp [hm0]
        · refine pow_pos ?_ _
          induction i using Fin.cases with
          | zero => simp [Fin.cases_zero, pruningOpt_none, forestEval_ofTree, ones]
          | succ i' =>
            simp only [Fin.cases_succ, pruningOpt_some]
            obtain ⟨W, hW⟩ := (le_iff_nonempty_rootedSubarborescencesOf (t' i')
              (t j).toArborescence).mp (by simpa [toRootedTree_toArborescence] using
                (mem_treeAssignments.mp hm).1 i' j hmpos)
            rw [pruning_def, map_sum]
            exact Finset.sum_pos' (fun W' _ ↦ by simp [forestEval_ofForest, ones])
              ⟨W, hW, by simp [forestEval_ofForest, ones]⟩
    by_contra hnot
    rw [pruning_eq_zero_of_not_le hnot, map_zero] at heval_pos; exact lt_irrefl 0 heval_pos
  · obtain ⟨W, hW⟩ := (le_iff_nonempty_rootedSubarborescencesOf rhs lhs.toArborescence).mp
      (by simpa [toRootedTree_toArborescence] using hle)
    have heval_pos : 0 < forestEval ones (pruning lhs rhs) := by
      rw [pruning_def, map_sum]
      exact Finset.sum_pos' (fun W' _ ↦ by simp [forestEval_ofForest, ones])
        ⟨W, hW, by simp [forestEval_ofForest, ones]⟩
    rw [pruning_graft_sum_smul t' ht' k' t ht k] at heval_pos
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, map_zero] at heval_pos; exact lt_irrefl 0 heval_pos

/-! ### Butcher Composition Product, Identity Character, and Right Inverse -/

/-- The Butcher composition product `ab ∈ BSeriesMap` of `a, b : BSeriesMap`. -/
def butcherMul (a b : BSeriesMap) : BSeriesMap
  | none => b none
  | some t => b none * a (some t) + ∑ t' ∈ subtreesOf t, b (some t') * forestEval a (pruning t t')

/-- Definitional unfolding of `butcherMul`. -/
theorem butcherMul_def (a b : BSeriesMap) :
    butcherMul a b = fun
      | none => b none
      | some t => b none * a (some t) +
          ∑ t' ∈ subtreesOf t, b (some t') * forestEval a (pruning t t') := by rfl

@[simp, grind =] theorem butcherMul_none (a b : BSeriesMap) : butcherMul a b none = b none := by
  rfl

@[simp, grind =] theorem butcherMul_some (a b : BSeriesMap) (t : RootedTree) :
    butcherMul a b (some t) =
      b none * a (some t) + ∑ t' ∈ subtreesOf t, b (some t') * forestEval a (pruning t t') := by
  rfl

/-- The identity character `butcherId : BSeriesMap`, mapping `none ↦ 1` and `some _ ↦ 0`. -/
def butcherId : BSeriesMap | none => 1 | some _ => 0

/-- Definitional unfolding of `butcherId`. -/
theorem butcherId_def : butcherId = fun | none => 1 | some _ => 0 := by rfl

@[simp, grind =] theorem butcherId_none : butcherId none = 1 := by rfl

@[simp, grind =] theorem butcherId_some (t : RootedTree) : butcherId (some t) = 0 := by rfl

/-- `butcherId` belongs to `butcherSpace`. -/
theorem butcherId_mem_butcherSpace : butcherId ∈ butcherSpace := by
  rw [mem_butcherSpace, butcherId_none]

/-- The right-inverse character `a⁻¹` of `a : BSeriesMap`, defined by well-founded recursion on
`t.order`. -/
def butcherInv (a : BSeriesMap) : BSeriesMap
  | none => 1
  | some t =>
    WellFounded.fix (measure RootedTree.order).wf
      (fun u rec ↦
        -a (some u) -
          ∑ t' ∈ ((subtreesOf u).erase u).attach,
            rec t'.1 (order_lt_of_lt (lt_of_le_of_ne
              (mem_subtreesOf.mp (Finset.mem_erase.mp t'.2).2)
              (Finset.mem_erase.mp t'.2).1)) * forestEval a (pruning u t'.1))
      t

@[simp, grind =] theorem butcherInv_none (a : BSeriesMap) : butcherInv a none = 1 := by rfl

/-- Recursive defining equation for `butcherInv a (some t)`. -/
theorem butcherInv_some (a : BSeriesMap) (t : RootedTree) :
    butcherInv a (some t) =
      -a (some t) -
        ∑ t' ∈ (subtreesOf t).erase t, butcherInv a (some t') * forestEval a (pruning t t') := by
  change WellFounded.fix (measure RootedTree.order).wf _ t = _
  conv_lhs => rw [WellFounded.fix_eq]
  congr 1
  exact Finset.sum_attach ((subtreesOf t).erase t)
    fun t' ↦ butcherInv a (some t') * forestEval a (pruning t t')

/-- The Butcher product `butcherMul a b` lies in `butcherSpace` whenever `b ∈ butcherSpace`. -/
theorem butcherMul_mem_butcherSpace (a : BSeriesMap) {b : BSeriesMap} (hb : b ∈ butcherSpace) :
    butcherMul a b ∈ butcherSpace := by
  rw [mem_butcherSpace, butcherMul_none]; exact mem_butcherSpace.mp hb

/-- The right-inverse character `butcherInv a` always belongs to `butcherSpace`. -/
theorem butcherInv_mem_butcherSpace (a : BSeriesMap) : butcherInv a ∈ butcherSpace := by
  rw [mem_butcherSpace, butcherInv_none]

private lemma forestEval_butcherId_of_mem_support_pruning {t t' : RootedTree} (hne : t' ≠ t) :
    forestEval butcherId (pruning t t') = 0 := by
  rw [pruning_def, map_sum, Finset.sum_eq_zero]; intro W hW
  rw [forestEval_ofForest]; obtain ⟨hW', rfl⟩ := mem_rootedSubarborescencesOf.mp hW
  have hne_order : ((t.toArborescence).inducedArborescence W hW').toRootedTree.order ≠ t.order := by
    intro heq; rw [order_toRootedTree, Fintype.card_coe, ← card_vertex t] at heq
    have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (by simpa [card_vertex] using heq)
    apply hne; trans t.toArborescence.toRootedTree
    · exact (nonempty_arborescenceEquiv_iff _ _).mp
        ⟨{ toEquiv := ⟨fun w ↦ w.1, fun v ↦ ⟨v, hWuniv ▸ Finset.mem_univ v⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩, map_edge_iff' := by intro u v; simp }⟩
    · exact toRootedTree_toArborescence t
  have hfo_pos : 0 < forestOrder (complementForest t.toArborescence W) := by
    have := forestOrder_complementForest_add_card t.toArborescence hW'
    have hcard : #W = ((t.toArborescence).inducedArborescence W hW').toRootedTree.order := by
      rw [order_toRootedTree, Fintype.card_coe]
    have hlt : #W ≤ Fintype.card t.Vertex := Finset.card_le_univ W
    have hcard_t : Fintype.card t.Vertex = t.order := card_vertex t; omega
  have hne0 : complementForest t.toArborescence W ≠ 0 := fun h0 ↦ by
    rw [h0, forestOrder_zero] at hfo_pos; exact Nat.lt_irrefl 0 hfo_pos
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne0
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨u, hu, butcherId_some u⟩)

/-- Left identity law: `butcherMul butcherId b = b` for every `b : BSeriesMap`. -/
@[simp] theorem butcherId_butcherMul (b : BSeriesMap) : butcherMul butcherId b = b := by
  ext x; rcases x with _ | t; · simp
  rw [butcherMul_some, butcherId_some, mul_zero, zero_add]
  rw [← Finset.add_sum_erase (subtreesOf t)
    (fun t' ↦ b (some t') * forestEval butcherId (pruning t t')) (mem_subtreesOf.mpr le_rfl),
    pruning_self, map_one, mul_one]
  rw [Finset.sum_eq_zero fun t' ht' ↦ by
    rw [forestEval_butcherId_of_mem_support_pruning (Finset.mem_erase.mp ht').1, mul_zero],
    add_zero]

/-- Right identity law: `butcherMul a butcherId = a` for every `a ∈ butcherSpace`. -/
theorem butcherMul_butcherId {a : BSeriesMap} (ha : a ∈ butcherSpace) :
    butcherMul a butcherId = a := by
  ext x; rcases x with _ | t
  · exact (mem_butcherSpace.mp ha).symm
  · simp [butcherMul_some]

/-- Right inverse law: `butcherMul a (butcherInv a) = butcherId` for every `a : BSeriesMap`. -/
@[simp] theorem butcherMul_butcherInv (a : BSeriesMap) :
    butcherMul a (butcherInv a) = butcherId := by
  ext x; rcases x with _ | t; · simp
  rw [butcherMul_some, butcherInv_none, one_mul, butcherId_some]
  rw [← Finset.add_sum_erase (subtreesOf t)
    (fun t' ↦ butcherInv a (some t') * forestEval a (pruning t t')) (mem_subtreesOf.mpr le_rfl),
    pruning_self, map_one, mul_one, butcherInv_some]
  ring

/-- Uniqueness of the right inverse in `butcherSpace`. -/
theorem eq_butcherInv_of_butcherMul_eq_butcherId {a b : BSeriesMap}
    (h : butcherMul a b = butcherId) : b = butcherInv a := by
  ext x; rcases x with _ | t
  · simpa [butcherMul_none, butcherId_none, butcherInv_none] using congrFun h none
  · suffices ∀ n : ℕ, ∀ u : RootedTree, u.order ≤ n → b (some u) = butcherInv a (some u) from
      this t.order t le_rfl
    intro n; induction n with
    | zero => intro u hu; exact (Nat.not_lt_zero _ ((order_pos u).trans_le hu)).elim
    | succ n ih =>
      intro u hu
      have hb0 : b none = 1 := by simpa using congrFun h none
      have hmul := congrFun h (some u)
      rw [butcherMul_some, hb0, one_mul, butcherId_some] at hmul
      rw [← Finset.add_sum_erase (subtreesOf u)
        (fun t' ↦ b (some t') * forestEval a (pruning u t')) (mem_subtreesOf.mpr le_rfl),
        pruning_self, map_one, mul_one] at hmul
      have hsum : ∑ t' ∈ (subtreesOf u).erase u, b (some t') * forestEval a (pruning u t') =
          ∑ t' ∈ (subtreesOf u).erase u, butcherInv a (some t') * forestEval a (pruning u t') :=
        Finset.sum_congr rfl fun t' ht' ↦ by
          obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht'
          have hlt := order_lt_of_lt (lt_of_le_of_ne (mem_subtreesOf.mp hsub) hne)
          rw [ih t' (Nat.lt_succ_iff.mp (hlt.trans_le hu))]
      rw [hsum] at hmul; rw [butcherInv_some]; linarith

end PaperLib.NumericalAnalysis.BSeries
