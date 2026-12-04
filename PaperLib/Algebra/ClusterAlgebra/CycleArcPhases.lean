module

public import PaperLib.Algebra.ClusterAlgebra.CycleArcZip

/-!
# Cycle-Arc Tail Reduction: Orientation and Zipping Phases

This module packages the orientation step (Step 1) and the two mutation zipping phases
(Phase 1 via `cycle_zip_down` and Phase 2 via `triangle_tail_zip`) of the cycle-arc tail
reduction for skew-symmetric, mutation-`1`-bounded exchange matrices.

## References

- S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*,
  Invent. Math. 154 (2003), no. 1, 63–121, Section 9 (Proposition 9.3).
-/

public section

namespace PaperLib.ClusterAlgebra

open scoped Matrix

private lemma skew_symm_ph {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

/-- **Cycle-Arc Tail Reduction (Phases 1 and 2)**: Orients the pure path tail away from `c 0`
(producing `B₀ = matMutWord B w₀` with the same diagram graph) and then applies Phase 1 and
Phase 2 mutations `w_main` producing `B' = matMutWord B₀ w_main` with exact adjacency
characterization on every vertex. -/
theorem cycle_arc_tail_phases {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {L s : ℕ} (hL : 3 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (t : Fin s → K) (ht_inj : Function.Injective t)
    (hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j)
    (hcyc : ∀ i : Fin L, B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1)
    (ht0 : ∀ hs : 0 < s, B (c ⟨0, by omega⟩) (t ⟨0, hs⟩) ≠ 0)
    (htstep : ∀ i : Fin s, ∀ hi : i.val + 1 < s, B (t i) (t ⟨i.val + 1, hi⟩) ≠ 0)
    (hc0_adj : ∀ x : K, B (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩)
    (hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (ht_adj : ∀ i : Fin s, ∀ x : K, B (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩) :
    let c0 : K := c ⟨0, by omega⟩
    let c1 : K := c ⟨1, by omega⟩
    let c2 : K := c ⟨2, by omega⟩
    let u : K := if h : 3 < L then c ⟨3, h⟩ else c0
    let S : Set K := {x | x = c0 ∨ (∃ i : Fin L, 3 ≤ i.val ∧ x = c i) ∨ x ∈ Set.range t}
    ∃ w₀ w_main : List K,
      let B₀ := matMutWord B w₀
      let B' := matMutWord B₀ w_main
      TauCeti.diagramGraph B₀ = TauCeti.diagramGraph B ∧
      (∀ i : Fin L, B₀ (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1) ∧
      (∀ hs : 0 < s, B₀ c0 (t ⟨0, hs⟩) = 1) ∧
      (∀ i : Fin s, ∀ hi : i.val + 1 < s, B₀ (t i) (t ⟨i.val + 1, hi⟩) = 1) ∧
      (∀ x y, x ∉ S → y ∉ S → ¬(x = c1 ∧ y = c2) → ¬(x = c2 ∧ y = c1) → B' x y = B₀ x y) ∧
      B' c1 c2 = 0 ∧
      (∀ x : K, B' c1 x ≠ 0 ↔ (B₀ c1 x ≠ 0 ∧ x ≠ c0 ∧ x ≠ c2) ∨ x = u) ∧
      (∀ x : K, B' u x ≠ 0 ↔
        x = c1 ∨
        x = (if hs : 0 < s then t ⟨0, hs⟩ else c2) ∨
        (∃ _ : 3 < L, x = (if h4 : 4 < L then c ⟨4, h4⟩ else c0))) ∧
      (∀ i : Fin L, 4 ≤ i.val → ∀ x : K, B' (c i) x ≠ 0 ↔
        x = c ⟨i.val - 1, by omega⟩ ∨
        x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c0)) ∧
      (∀ hL4 : 3 < L, ∀ x : K, B' c0 x ≠ 0 ↔ x = c ⟨L - 1, by omega⟩) ∧
      (∀ i : Fin s, ∀ x : K, B' (t i) x ≠ 0 ↔
        (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = u) ∨
        (if hi : i.val + 1 < s then x = t ⟨i.val + 1, hi⟩ else x = c2)) := by
  intro c0 c1 c2 u S
  -- Step 1: Orient the tail `c 0 -> t 0 -> ... -> t (s - 1)` using `exists_orient_path_tail`.
  let tailFull : Fin (s + 1) → K := fun i ↦
    if h : i.val < s then t ⟨s - 1 - i.val, by omega⟩ else c0
  have htf_inj : Function.Injective tailFull := by
    intro i j hij
    dsimp [tailFull] at hij
    split_ifs at hij with hi hj
    · ext; have := congrArg Fin.val (ht_inj hij); simp at this; omega
    · exact absurd hij.symm (hdisj _ _)
    · exact absurd hij (hdisj _ _)
    · ext; omega
  have htf_adj : ∀ i : Fin s, ∀ x : K, B (tailFull i.castSucc) x ≠ 0 ↔
      x = tailFull i.succ ∨ (0 < i.val ∧ x = tailFull ⟨i.val - 1, by omega⟩) := by
    intro i x
    have hi : i.val < s := i.isLt
    have h1' : tailFull i.castSucc = t ⟨s - 1 - i.val, by omega⟩ := by
      simp [tailFull, hi]
    rw [h1', ht_adj ⟨s - 1 - i.val, by omega⟩ x]
    dsimp only [tailFull]
    constructor
    · rintro (hprev | ⟨hnext, rfl⟩)
      · left
        split_ifs at hprev with hpos
        · have hlt : i.val + 1 < s := by omega
          simp only [Fin.val_succ, hlt, ↓reduceDIte]
          rw [hprev]; congr 1
        · have heq : ¬(i.val + 1 < s) := by omega
          simp only [Fin.val_succ, heq, ↓reduceDIte]
          exact hprev
      · right
        have hpos : 0 < i.val := by omega
        have hlt : i.val - 1 < s := by omega
        refine ⟨hpos, ?_⟩
        simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · rintro (hsucc | ⟨hpos, hprev⟩)
      · left
        by_cases hlt : i.val + 1 < s
        · simp only [Fin.val_succ, hlt, ↓reduceDIte] at hsucc
          have hpos' : 0 < s - 1 - i.val := by omega
          simp only [hpos', ↓reduceDIte]
          rw [hsucc]; congr 1
        · simp only [Fin.val_succ, hlt, ↓reduceDIte] at hsucc
          have hpos' : ¬(0 < s - 1 - i.val) := by omega
          simp only [hpos', ↓reduceDIte]; exact hsucc
      · right
        have hlt : i.val - 1 < s := by omega
        simp only [hlt, ↓reduceDIte] at hprev
        refine ⟨by omega, ?_⟩
        rw [hprev]; congr 1; ext; dsimp; omega
  obtain ⟨w₀, _, hw₀_dir, hw₀_other, hG₀⟩ :=
    exists_orient_path_tail s hSkew (h1b []) tailFull htf_inj
      (fun i x ↦ by
        rw [htf_adj i x]
        exact or_congr_right ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨h, hx⟩⟩)
      (fun _ ↦ -1) (fun _ ↦ Or.inr rfl)
  let B₀ := matMutWord B w₀
  have hSk₀ : B₀ᵀ = -B₀ := matMutWord_skew hSkew w₀
  have h1b₀ : IsMutationOneBounded B₀ := isMutationOneBounded_matMutWord h1b w₀
  have hB₀_adj_iff : ∀ u v : K, B₀ u v ≠ 0 ↔ B u v ≠ 0 := fun u v ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₀, hG₀, diagramGraph_adj_iff_ne_zero hSkew]
  have hB₀_eq_c : ∀ i j : Fin L, B₀ (c i) (c j) = B (c i) (c j) := fun i j ↦
    hw₀_other (c i) (c j) (fun a h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hdisj i ⟨s - 1 - a.val, by omega⟩ (by simpa [tailFull, a.isLt] using h1)
      · exact hdisj j ⟨s - 1 - a.val, by omega⟩ (by simpa [tailFull, a.isLt] using h2))
  have hB₀_cyc : ∀ i : Fin L,
      B₀ (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 := fun i ↦
    (hB₀_eq_c i _).trans (hcyc i)
  have hB₀_t0 : ∀ hs : 0 < s, B₀ c0 (t ⟨0, hs⟩) = 1 := fun hs ↦ by
    have hd := hw₀_dir ⟨s - 1, by omega⟩
    have h1' : tailFull (⟨s - 1, by omega⟩ : Fin s).castSucc = t ⟨0, hs⟩ := by
      simp only [tailFull, Fin.val_castSucc, show s - 1 < s by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    have h2' : tailFull (⟨s - 1, by omega⟩ : Fin s).succ = c0 := by
      simp [tailFull, show ¬(s - 1 + 1 < s) by omega]
    rw [h1', h2'] at hd
    rw [skew_symm_ph hSk₀, show B₀ (t ⟨0, hs⟩) c0 = -1 from hd]; ring
  have hB₀_tstep : ∀ i : Fin s, ∀ hi : i.val + 1 < s,
      B₀ (t i) (t ⟨i.val + 1, hi⟩) = 1 := fun i hi ↦ by
    have hd := hw₀_dir ⟨s - 2 - i.val, by omega⟩
    have h1' : tailFull (⟨s - 2 - i.val, by omega⟩ : Fin s).castSucc = t ⟨i.val + 1, hi⟩ := by
      simp only [tailFull, Fin.val_castSucc, show s - 2 - i.val < s by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    have h2' : tailFull (⟨s - 2 - i.val, by omega⟩ : Fin s).succ = t i := by
      simp only [tailFull, Fin.val_succ, show s - 2 - i.val + 1 < s by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    rw [h1', h2'] at hd
    rw [skew_symm_ph hSk₀, show B₀ (t ⟨i.val + 1, hi⟩) (t i) = -1 from hd]; ring
  -- Step 2: Mutate `c 0`, then apply `cycle_zip_down` (`L ≥ 4`) and `triangle_tail_zip` (`s ≥ 1`).
  let B₁ := TauCeti.matrixMutation (Function.Embedding.refl K) B₀ c0
  have hSk₁ : B₁ᵀ = -B₁ := matMutWord_skew hSk₀ [c0]
  have h1b₁ : IsMutationOneBounded B₁ := isMutationOneBounded_matMutWord h1b₀ [c0]
  have h1₀ : ∀ i j, |B₀ i j| ≤ 1 := h1b₀ []
  let ot : Option K := if hs : 0 < s then some (t ⟨0, hs⟩) else none
  have hot_some : ∀ t₀, ot = some t₀ ↔ ∃ hs : 0 < s, t₀ = t ⟨0, hs⟩ := fun t₀ ↦ by
    dsimp only [ot]; split_ifs with hs
    · exact ⟨fun h ↦ ⟨hs, (Option.some.inj h).symm⟩, fun ⟨_, h⟩ ↦ congrArg some h.symm⟩
    · exact ⟨fun h ↦ absurd h (by simp), fun ⟨h, _⟩ ↦ absurd h hs⟩
  have hB₀_c0_c1 : B₀ c0 c1 = 1 := by
    have h := hB₀_cyc ⟨0, by omega⟩
    simpa [c0, c1, Nat.mod_eq_of_lt (by omega : 1 < L)] using h
  have hB₀_c1_c2 : B₀ c1 c2 = 1 := by
    have h := hB₀_cyc ⟨1, by omega⟩
    simpa [c1, c2, Nat.mod_eq_of_lt (by omega : 2 < L)] using h
  have hB₀_clast_c0 : B₀ (c ⟨L - 1, by omega⟩) c0 = 1 := by
    have h := hB₀_cyc ⟨L - 1, by omega⟩
    have hmod : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
    simpa [c0, hmod] using h
  have hB₀_c0_zero : ∀ x, x ≠ c1 → x ≠ c ⟨L - 1, by omega⟩ → ot ≠ some x → B₀ c0 x = 0 := by
    intro x h1' h2' h3'; by_contra hne
    rcases (hc0_adj x).mp ((hB₀_adj_iff _ _).mp hne) with rfl | rfl | ⟨hs, rfl⟩
    · exact h1' rfl
    · exact h2' rfl
    · exact h3' ((hot_some _).mpr ⟨hs, rfl⟩)
  have hB₀_x_c0_zero : ∀ x, x ≠ c1 → x ≠ c ⟨L - 1, by omega⟩ → ot ≠ some x → B₀ x c0 = 0 :=
    fun x h1' h2' h3' ↦ by
      rw [skew_symm_ph hSk₀]; exact neg_eq_zero.mpr (hB₀_c0_zero x h1' h2' h3')
  -- Build the exact word `w_main` from `B₀` and characterize `B' = matMutWord B₀ w_main`.
  have hc1_not_S : c1 ∉ S := by
    rintro (h | ⟨i, hi, h⟩ | ⟨j, h⟩)
    · exact hc_inj.ne (show (⟨1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ by
        intro e; have := congrArg Fin.val e; simp at this) h
    · exact hc_inj.ne (show (⟨1, by omega⟩ : Fin L) ≠ i by
        intro e; have := congrArg Fin.val e; simp at this; omega) h
    · exact hdisj ⟨1, by omega⟩ j h.symm
  have hc2_not_S : c2 ∉ S := by
    rintro (h | ⟨i, hi, h⟩ | ⟨j, h⟩)
    · exact hc_inj.ne (show (⟨2, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ by
        intro e; have := congrArg Fin.val e; simp at this) h
    · exact hc_inj.ne (show (⟨2, by omega⟩ : Fin L) ≠ i by
        intro e; have := congrArg Fin.val e; simp at this; omega) h
    · exact hdisj ⟨2, by omega⟩ j h.symm
  have hc12 : c1 ≠ c2 := hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc01 : c0 ≠ c1 := hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  have hc02 : c0 ≠ c2 := hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
  -- Phase 1: from `B₀`, mutate `c0` and (if `L ≥ 4`) zip down `c (L-1), ..., c 3`.
  have h_phase1 : ∃ w₁ : List K,
      let M := matMutWord B₀ w₁
      (∀ x y, x ∉ S → y ∉ S → ¬(x = c1 ∧ y = c2) → ¬(x = c2 ∧ y = c1) → M x y = B₀ x y) ∧
      M c1 c2 = 0 ∧
      M c1 u = 1 ∧
      M u c2 = 1 ∧
      (∀ x : K, M c1 x ≠ 0 ↔ (B₀ c1 x ≠ 0 ∧ x ≠ c0 ∧ x ≠ c2) ∨ x = u) ∧
      (∀ hs : 0 < s, M c2 (t ⟨0, hs⟩) = 1 ∧ M (t ⟨0, hs⟩) u = 1) ∧
      (∀ i : Fin s, ∀ hi : i.val + 1 < s, M (t i) (t ⟨i.val + 1, hi⟩) = 1) ∧
      (∀ i : Fin s, ∀ x : K, M (t i) x ≠ 0 ↔
        (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = u ∨ x = c2) ∨
        ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩) ∧
      (∀ i : Fin L, 3 ≤ i.val → ∀ x : K, M (c i) x ≠ 0 ↔
        if i.val = 3 then
          x = c1 ∨ x = c2 ∨
            x = (if h : 4 < L then c ⟨4, h⟩ else c0) ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩
        else
          x = c ⟨i.val - 1, by omega⟩ ∨
            x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c0)) ∧
      (∀ x : K, M c0 x ≠ 0 ↔
        if h : 3 < L then x = c ⟨L - 1, by omega⟩
        else x = c1 ∨ x = c2 ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩) := by
    by_cases hL3 : L = 3
    · -- L = 3: just mutate `[c0]`!
      refine ⟨[c0], ?_⟩
      dsimp only [matMutWord_cons, matMutWord_nil]
      have hclast : c ⟨L - 1, by omega⟩ = c2 := by congr 1; ext; dsimp; omega
      have hu_eq : u = c0 := by simp [u, hL3]
      have hB₀_c2c0 : B₀ c2 c0 = 1 := by rwa [← hclast]
      have hB₀_c0_zero' : ∀ x, x ≠ c1 → x ≠ c2 → ot ≠ some x → B₀ c0 x = 0 := fun x h1 h2 h3 ↦
        hB₀_c0_zero x h1 (hclast ▸ h2) h3
      have hB₀_x_c0_zero' : ∀ x, x ≠ c1 → x ≠ c2 → ot ≠ some x → B₀ x c0 = 0 := fun x h1 h2 h3 ↦
        hB₀_x_c0_zero x h1 (hclast ▸ h2) h3
      have hB₁_c1c2 : B₁ c1 c2 = 0 := by
        dsimp only [B₁]
        rw [matMut_apply_1b h1₀ c0 c1 c2 hc01.symm hc02.symm, hB₀_c1_c2,
          skew_symm_ph hSk₀ c0 c1, hB₀_c0_c1, skew_symm_ph hSk₀ c2 c0, hB₀_c2c0]; decide
      have hB₁_c1c0 : B₁ c1 c0 = 1 := by
        simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
          ↓reduceIte]
        rw [skew_symm_ph hSk₀, hB₀_c0_c1]; ring
      have hB₁_c0c2 : B₁ c0 c2 = 1 := by
        simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
          ↓reduceIte]
        rw [skew_symm_ph hSk₀, hB₀_c2c0]; ring
      have hB₁_ot : ∀ hs : 0 < s, B₁ c2 (t ⟨0, hs⟩) = 1 ∧ B₁ (t ⟨0, hs⟩) c0 = 1 := fun hs ↦ by
        have h0_c2 : B₀ c2 (t ⟨0, hs⟩) = 0 := by
          rw [skew_symm_ph hSk₀]; apply neg_eq_zero.mpr; by_contra hne
          rcases (ht_adj ⟨0, hs⟩ c2).mp ((hB₀_adj_iff _ _).mp hne) with h1 | ⟨_, h2⟩
          · simp only [Nat.lt_irrefl, ↓reduceDIte] at h1; exact hc02.symm h1
          · exact hdisj ⟨2, by omega⟩ _ h2
        refine ⟨?_, ?_⟩
        · dsimp only [B₁]
          rw [matMut_apply_1b h1₀ c0 c2 (t ⟨0, hs⟩) hc02.symm (hdisj _ _).symm, h0_c2,
            hB₀_c2c0, hB₀_t0 hs]; decide
        · simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
            ↓reduceIte]
          rw [skew_symm_ph hSk₀, hB₀_t0 hs]; ring
      have hB₁_other : ∀ x y, x ≠ c0 → y ≠ c0 →
          ¬(x = c1 ∧ y = c2) → ¬(x = c2 ∧ y = c1) →
          (∀ hs : 0 < s, ¬(x = c2 ∧ y = t ⟨0, hs⟩) ∧ ¬(x = t ⟨0, hs⟩ ∧ y = c2)) →
          B₁ x y = B₀ x y := by
        intro x y hxc0 hyc0 h12 h21 hot_xy
        by_cases hx : x ≠ c1 ∧ x ≠ c2 ∧ ot ≠ some x
        · exact matMut_eq_of_zero c0 x y hxc0 hyc0 (Or.inl (hB₀_x_c0_zero' x hx.1 hx.2.1 hx.2.2))
        · by_cases hy : y ≠ c1 ∧ y ≠ c2 ∧ ot ≠ some y
          · exact matMut_eq_of_zero c0 x y hxc0 hyc0 (Or.inr (hB₀_c0_zero' y hy.1 hy.2.1 hy.2.2))
          · have h_add0 : (if B₀ x c0 = 1 ∧ B₀ c0 y = 1 then (1 : ℤ)
                else if B₀ x c0 = -1 ∧ B₀ c0 y = -1 then -1 else 0) = 0 := by
              have hxv : x = c1 ∨ x = c2 ∨ ot = some x := by
                by_cases h1' : x = c1; · exact Or.inl h1'
                by_cases h2' : x = c2; · exact Or.inr (Or.inl h2')
                by_cases h3' : ot = some x; · exact Or.inr (Or.inr h3')
                exact absurd ⟨h1', h2', h3'⟩ hx
              have hyv : y = c1 ∨ y = c2 ∨ ot = some y := by
                by_cases h1' : y = c1; · exact Or.inl h1'
                by_cases h2' : y = c2; · exact Or.inr (Or.inl h2')
                by_cases h3' : ot = some y; · exact Or.inr (Or.inr h3')
                exact absurd ⟨h1', h2', h3'⟩ hy
              rcases hxv with hx' | hx' | hxot <;> rcases hyv with hy' | hy' | hyot
              · rw [hx', hy', skew_symm_ph hSk₀ c0 c1, hB₀_c0_c1]; decide
              · exact absurd ⟨hx', hy'⟩ h12
              · obtain ⟨hs, hy'⟩ := (hot_some _).mp hyot
                rw [hx', hy', skew_symm_ph hSk₀ c0 c1, hB₀_c0_c1, hB₀_t0 hs]; decide
              · exact absurd ⟨hx', hy'⟩ h21
              · rw [hx', hy', skew_symm_ph hSk₀ c2 c0, hB₀_c2c0]; decide
              · obtain ⟨hs, hy'⟩ := (hot_some _).mp hyot
                exact absurd ⟨hx', hy'⟩ (hot_xy hs).1
              · obtain ⟨hs, hx'⟩ := (hot_some _).mp hxot
                rw [hx', hy', skew_symm_ph hSk₀ c0 _, hB₀_t0 hs, hB₀_c0_c1]; decide
              · obtain ⟨hs, hx'⟩ := (hot_some _).mp hxot
                exact absurd ⟨hx', hy'⟩ (hot_xy hs).2
              · have hxy : x = y := Option.some.inj (hxot.symm.trans hyot)
                obtain ⟨hs, hy'⟩ := (hot_some _).mp hyot
                rw [hxy, hy', skew_symm_ph hSk₀ c0 _, hB₀_t0 hs]; decide
            dsimp only [B₁]
            rw [matMut_apply_1b h1₀ c0 x y hxc0 hyc0, h_add0, add_zero]
      refine ⟨?_, hB₁_c1c2, ?_, ?_, ?_, fun hs ↦ ?_, ?_, ?_, fun i hi ↦ absurd hi (by omega), ?_⟩
      · intro x y hx hy h12 h21
        exact hB₁_other x y (fun h ↦ hx (Or.inl h)) (fun h ↦ hy (Or.inl h)) h12 h21
          (fun hs ↦ ⟨fun h ↦ hy (Or.inr (Or.inr ⟨⟨0, hs⟩, h.2.symm⟩)),
            fun h ↦ hx (Or.inr (Or.inr ⟨⟨0, hs⟩, h.1.symm⟩))⟩)
      · exact hu_eq.symm ▸ hB₁_c1c0
      · exact hu_eq.symm ▸ hB₁_c0c2
      · intro x; rw [hu_eq]
        by_cases hxc0 : x = c0
        · subst x
          change B₁ c1 c0 ≠ 0 ↔ _
          simp [hB₁_c1c0]
        · by_cases hxc2 : x = c2
          · subst x
            change B₁ c1 c2 ≠ 0 ↔ _
            simp [hB₁_c1c2, hc02.symm]
          · change B₁ c1 x ≠ 0 ↔ _
            rw [hB₁_other c1 x hc01.symm hxc0 (fun h ↦ hxc2 h.2) (fun h ↦ hc12 h.1)
              (fun hs ↦ ⟨fun h ↦ hc12 h.1, fun h ↦ hdisj ⟨1, by omega⟩ _ h.1⟩)]
            simp [hxc0, hxc2]
      · rw [hu_eq]; exact hB₁_ot hs
      · intro i hi
        change B₁ (t i) (t ⟨i.val + 1, hi⟩) = 1
        rw [hB₁_other (t i) (t ⟨i.val + 1, hi⟩) (hdisj _ _).symm (hdisj _ _).symm
          (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
          (fun hs ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hdisj _ _ h.2.symm⟩)]
        exact hB₀_tstep i hi
      · intro i x; rw [hu_eq]
        by_cases hi0 : 0 < i.val
        · simp only [hi0, ↓reduceDIte]
          by_cases hxc0 : x = c0
          · subst x
            have hz : B₁ (t i) c0 = 0 := by
              simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
                or_true, ↓reduceIte, neg_eq_zero]
              apply hB₀_x_c0_zero' (t i) (hdisj _ _).symm (hdisj _ _).symm
              intro h; obtain ⟨hs, ht_eq⟩ := (hot_some _).mp h
              have := congrArg Fin.val (ht_inj ht_eq); simp at this; omega
            change B₁ (t i) c0 ≠ 0 ↔ _
            simp only [hz, ne_eq, not_true_eq_false, false_iff, not_or, not_exists]
            exact ⟨hdisj _ _, fun _ ↦ hdisj _ _⟩
          · change B₁ (t i) x ≠ 0 ↔ _
            rw [hB₁_other (t i) x (hdisj _ _).symm hxc0
              (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
              (fun hs ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ by
                have := congrArg Fin.val (ht_inj h.1); simp at this; omega⟩)]
            rw [hB₀_adj_iff, ht_adj i x]; simp [hi0]
        · have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
          have hi_eq : i = ⟨0, hs0⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          by_cases hxc0 : x = c0
          · subst x; change B₁ (t ⟨0, hs0⟩) c0 ≠ 0 ↔ _; simp [(hB₁_ot hs0).2]
          · by_cases hxc2 : x = c2
            · subst x; change B₁ (t ⟨0, hs0⟩) c2 ≠ 0 ↔ _
              simp [skew_symm_ph hSk₁ c2 _, (hB₁_ot hs0).1]
            · change B₁ (t ⟨0, hs0⟩) x ≠ 0 ↔ _
              rw [hB₁_other (t ⟨0, hs0⟩) x (hdisj _ _).symm hxc0
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun hs ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hxc2 h.2⟩)]
              rw [hB₀_adj_iff, ht_adj ⟨0, hs0⟩ x]
              simp only [Nat.lt_irrefl, ↓reduceDIte, show x ≠ c ⟨0, by omega⟩ from hxc0,
                hxc0, hxc2, or_false, false_or]
      · intro x
        simp only [show ¬(3 < L) by omega, ↓reduceDIte]
        change B₁ c0 x ≠ 0 ↔ _
        simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
          ↓reduceIte, neg_ne_zero]
        rw [hB₀_adj_iff, hc0_adj x, hclast]
    · -- L ≥ 4: mutate `c0`, then run `cycle_zip_down` on `c 3, ..., c (L - 1)`!
      have hL4 : 4 ≤ L := by omega
      let r := L - 4
      have hrL : r + 4 = L := by omega
      let z : Fin (r + 1) → K := fun i ↦ c ⟨i.val + 3, by omega⟩
      have hz_inj : Function.Injective z := fun i j h ↦ by
        have := congrArg Fin.val (hc_inj h); ext; dsimp at this; omega
      have hz_top : z ⟨r, by omega⟩ = c ⟨L - 1, by omega⟩ := by
        dsimp only [z]; congr 1; ext; dsimp; omega
      have hz_0 : z 0 = c ⟨3, by omega⟩ := by dsimp only [z]; rfl
      have hu_eq : u = z 0 := by simp [u, show 3 < L by omega, hz_0]
      have hclast_ne_c0 : z ⟨r, by omega⟩ ≠ c0 := hc_inj.ne (by
        intro e; have := congrArg Fin.val e; simp at this)
      have hclast_ne_c1 : z ⟨r, by omega⟩ ≠ c1 := hc_inj.ne (by
        intro e; have := congrArg Fin.val e; simp at this)
      have hclast_ne_c2 : z ⟨r, by omega⟩ ≠ c2 := hc_inj.ne (by
        intro e; have := congrArg Fin.val e; simp at this)
      have hB₀_ztop_c0 : B₀ (z ⟨r, by omega⟩) c0 = 1 := hz_top ▸ hB₀_clast_c0
      have hB₀_ztop_c1 : B₀ (z ⟨r, by omega⟩) c1 = 0 := by
        by_contra hne
        rcases (hcarc_adj ⟨L - 1, by omega⟩ (show 3 ≤ L - 1 by omega) c1).mp
            ((hB₀_adj_iff _ _).mp (hz_top ▸ hne)) with h | h
        · have := congrArg Fin.val (hc_inj h); simp at this; omega
        · have hval := congrArg Fin.val (hc_inj h)
          dsimp only [c1] at hval
          rw [show (L - 1 + 1) % L = 0 by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]] at hval
          omega
      have hB₀_ztop_ot : ∀ t₀, ot = some t₀ → B₀ (z ⟨r, by omega⟩) t₀ = 0 := fun t₀ ht₀ ↦ by
        obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
        by_contra hne
        rcases (hcarc_adj ⟨L - 1, by omega⟩ (show 3 ≤ L - 1 by omega) _).mp
            ((hB₀_adj_iff _ _).mp (hz_top ▸ hne)) with h | h
        · exact hdisj _ _ h.symm
        · exact hdisj _ _ h.symm
      have hB₁_c1c0 : B₁ c1 c0 = 1 := by
        simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
          ↓reduceIte]
        rw [skew_symm_ph hSk₀, hB₀_c0_c1]; ring
      have hB₁_c0ztop : B₁ c0 (z ⟨r, by omega⟩) = 1 := by
        simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
          ↓reduceIte]
        rw [skew_symm_ph hSk₀, hB₀_ztop_c0]; ring
      have hB₁_ztop_c1 : B₁ (z ⟨r, by omega⟩) c1 = 1 := by
        dsimp only [B₁]
        rw [matMut_apply_1b h1₀ c0 (z ⟨r, by omega⟩) c1 hclast_ne_c0 hc01.symm,
          hB₀_ztop_c1, hB₀_ztop_c0, hB₀_c0_c1]; decide
      have hB₁_ot : ∀ t₀, ot = some t₀ →
          B₁ t₀ c0 = 1 ∧ B₁ (z ⟨r, by omega⟩) t₀ = 1 := fun t₀ ht₀ ↦ by
        obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
        refine ⟨?_, ?_⟩
        · simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
            ↓reduceIte]
          rw [skew_symm_ph hSk₀, hB₀_t0 hs]; ring
        · dsimp only [B₁]
          rw [matMut_apply_1b h1₀ c0 (z ⟨r, by omega⟩) (t ⟨0, hs⟩) hclast_ne_c0 (hdisj _ _).symm,
            hB₀_ztop_ot _ ht₀, hB₀_ztop_c0, hB₀_t0 hs]; decide
      have hB₁_other : ∀ x y, x ≠ c0 → y ≠ c0 →
          ¬(x = z ⟨r, by omega⟩ ∧ y = c1) → ¬(x = c1 ∧ y = z ⟨r, by omega⟩) →
          (∀ t₀, ot = some t₀ →
            ¬(x = z ⟨r, by omega⟩ ∧ y = t₀) ∧ ¬(x = t₀ ∧ y = z ⟨r, by omega⟩)) →
          B₁ x y = B₀ x y := by
        intro x y hxc0 hyc0 hz1 h1z hot_xy
        by_cases hx : x ≠ c1 ∧ x ≠ z ⟨r, by omega⟩ ∧ ot ≠ some x
        · exact matMut_eq_of_zero c0 x y hxc0 hyc0
            (Or.inl (hB₀_x_c0_zero x hx.1 (hz_top ▸ hx.2.1) hx.2.2))
        · by_cases hy : y ≠ c1 ∧ y ≠ z ⟨r, by omega⟩ ∧ ot ≠ some y
          · exact matMut_eq_of_zero c0 x y hxc0 hyc0
              (Or.inr (hB₀_c0_zero y hy.1 (hz_top ▸ hy.2.1) hy.2.2))
          · have h_add0 : (if B₀ x c0 = 1 ∧ B₀ c0 y = 1 then (1 : ℤ)
                else if B₀ x c0 = -1 ∧ B₀ c0 y = -1 then -1 else 0) = 0 := by
              have hxv : x = c1 ∨ x = z ⟨r, by omega⟩ ∨ ot = some x := by
                by_cases h1' : x = c1; · exact Or.inl h1'
                by_cases h2' : x = z ⟨r, by omega⟩; · exact Or.inr (Or.inl h2')
                by_cases h3' : ot = some x; · exact Or.inr (Or.inr h3')
                exact absurd ⟨h1', h2', h3'⟩ hx
              have hyv : y = c1 ∨ y = z ⟨r, by omega⟩ ∨ ot = some y := by
                by_cases h1' : y = c1; · exact Or.inl h1'
                by_cases h2' : y = z ⟨r, by omega⟩; · exact Or.inr (Or.inl h2')
                by_cases h3' : ot = some y; · exact Or.inr (Or.inr h3')
                exact absurd ⟨h1', h2', h3'⟩ hy
              rcases hxv with hx' | hx' | hxot <;> rcases hyv with hy' | hy' | hyot
              · rw [hx', hy', skew_symm_ph hSk₀ c0 c1, hB₀_c0_c1]; decide
              · exact absurd ⟨hx', hy'⟩ h1z
              · obtain ⟨hs, hy'⟩ := (hot_some _).mp hyot
                rw [hx', hy', skew_symm_ph hSk₀ c0 c1, hB₀_c0_c1, hB₀_t0 hs]; decide
              · exact absurd ⟨hx', hy'⟩ hz1
              · rw [hx', hy', skew_symm_ph hSk₀ _ c0, hB₀_ztop_c0]; decide
              · exact absurd ⟨hx', rfl⟩ (hot_xy y hyot).1
              · obtain ⟨hs, hx'⟩ := (hot_some _).mp hxot
                rw [hx', hy', skew_symm_ph hSk₀ c0 _, hB₀_t0 hs, hB₀_c0_c1]; decide
              · exact absurd ⟨rfl, hy'⟩ (hot_xy x hxot).2
              · have hxy : x = y := Option.some.inj (hxot.symm.trans hyot)
                obtain ⟨hs, hy'⟩ := (hot_some _).mp hyot
                rw [hxy, hy', skew_symm_ph hSk₀ c0 _, hB₀_t0 hs]; decide
            dsimp only [B₁]
            rw [matMut_apply_1b h1₀ c0 x y hxc0 hyc0, h_add0, add_zero]
      have hB₁_c1c2 : B₁ c1 c2 = 1 := by
        rw [hB₁_other c1 c2 hc01.symm hc02.symm
          (fun h ↦ hclast_ne_c1 h.1.symm) (fun h ↦ hclast_ne_c2 h.2.symm)
          (fun t₀ ht₀ ↦ ⟨fun h ↦ hclast_ne_c1 h.1.symm, fun h ↦ by
            obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
        exact hB₀_c1_c2
      have hB₁_c2z0 : B₁ c2 (z 0) = 1 := by
        have h23 : B₀ c2 (z 0) = 1 := by
          have h := hB₀_cyc ⟨2, by omega⟩
          simpa [c2, z, Nat.mod_eq_of_lt (by omega : 3 < L)] using h
        rw [hB₁_other c2 (z 0) hc02.symm
          (hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this))
          (fun h ↦ hclast_ne_c2 h.1.symm) (fun h ↦ hc12 h.1.symm)
          (fun t₀ ht₀ ↦ ⟨fun h ↦ hclast_ne_c2 h.1.symm, fun h ↦ by
            obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
        exact h23
      have hB₁_zstep : ∀ i : Fin r, B₁ (z i.castSucc) (z i.succ) = 1 := fun i ↦ by
        have hstep : B₀ (z i.castSucc) (z i.succ) = 1 := by
          have h := hB₀_cyc ⟨i.val + 3, by omega⟩
          have hmod : (i.val + 3 + 1) % L = i.val + 1 + 3 := by
            rw [Nat.mod_eq_of_lt (by omega)]
          simpa [z, hmod] using h
        have hne1 : ∀ j : Fin (r + 1), z j ≠ c1 := fun j ↦ hc_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this)
        have hne0 : ∀ j : Fin (r + 1), z j ≠ c0 := fun j ↦ hc_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this)
        rw [hB₁_other (z i.castSucc) (z i.succ) (hne0 _) (hne0 _)
          (fun h ↦ hne1 _ h.2) (fun h ↦ hne1 _ h.1)
          (fun t₀ ht₀ ↦ by
            obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀
            exact ⟨fun h ↦ hdisj _ _ h.2, fun h ↦ hdisj _ _ h.1⟩)]
        exact hstep
      have hB₁_ot_c2 : ∀ t₀, ot = some t₀ → B₁ c2 t₀ = 0 := fun t₀ ht₀ ↦ by
        obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
        rw [hB₁_other c2 (t ⟨0, hs⟩) hc02.symm (hdisj _ _).symm
          (fun h ↦ hclast_ne_c2 h.1.symm) (fun h ↦ hc12 h.1.symm)
          (fun t₁ ht₁ ↦ ⟨fun h ↦ hclast_ne_c2 h.1.symm, fun h ↦ hdisj _ _ h.2.symm⟩)]
        rw [skew_symm_ph hSk₀]; apply neg_eq_zero.mpr; by_contra hne
        rcases (ht_adj ⟨0, hs⟩ c2).mp ((hB₀_adj_iff _ _).mp hne) with h1 | ⟨_, h2⟩
        · simp only [Nat.lt_irrefl, ↓reduceDIte] at h1; exact hc02.symm h1
        · exact hdisj _ _ h2
      have hB₁_ot_zlt : ∀ t₀, ot = some t₀ → ∀ i : Fin r, B₁ (z i.castSucc) t₀ = 0 :=
        fun t₀ ht₀ i ↦ by
          obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
          have hi_ne_top : z i.castSucc ≠ z ⟨r, by omega⟩ := hz_inj.ne (by
            intro e; have := congrArg Fin.val e; simp at this; omega)
          rw [hB₁_other (z i.castSucc) (t ⟨0, hs⟩)
            (hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this))
            (hdisj _ _).symm
            (fun h ↦ hi_ne_top h.1) (fun h ↦ hc_inj.ne (by
              intro e; have := congrArg Fin.val e; simp at this) h.1)
            (fun t₁ ht₁ ↦ ⟨fun h ↦ hi_ne_top h.1, fun h ↦ hdisj _ _ h.2.symm⟩)]
          by_contra hne
          rcases (hcarc_adj ⟨i.val + 3, by omega⟩ (show 3 ≤ i.val + 3 by omega) _).mp
              ((hB₀_adj_iff _ _).mp hne) with h | h
          · exact hdisj _ _ h.symm
          · exact hdisj _ _ h.symm
      have hB₁_z_top_adj : ∀ x : K, B₁ (z ⟨r, by omega⟩) x ≠ 0 ↔
          x = (if h : 0 < r then z ⟨r - 1, by omega⟩ else c2) ∨
          x = c0 ∨ x = c1 ∨ ot = some x := by
        intro x
        by_cases hxc0 : x = c0
        · subst x; simp [skew_symm_ph hSk₁ c0 _, hB₁_c0ztop]
        · by_cases hxc1 : x = c1
          · subst x; simp [hB₁_ztop_c1]
          · by_cases hxot : ot = some x
            · simp [hxot, (hB₁_ot x hxot).2]
            · rw [hB₁_other (z ⟨r, by omega⟩) x hclast_ne_c0 hxc0
                (fun h ↦ hxc1 h.2) (fun h ↦ hclast_ne_c1 h.1)
                (fun t₀ ht₀ ↦ ⟨fun h ↦ hxot (h.2 ▸ ht₀), fun h ↦ by
                  obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
              rw [hB₀_adj_iff, hz_top, hcarc_adj ⟨L - 1, by omega⟩ (show 3 ≤ L - 1 by omega) x]
              have hmod : (L - 1 + 1) % L = 0 := by
                rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
              simp only [hmod]
              change x = c ⟨L - 1 - 1, by omega⟩ ∨ x = c0 ↔ _
              simp only [hxc0, hxc1, hxot, or_false]
              split_ifs with hr0
              · have heq : c ⟨L - 1 - 1, by omega⟩ = z ⟨r - 1, by omega⟩ := by
                  dsimp only [z]; congr 1; ext; dsimp; omega
                rw [heq]
              · have heq : c ⟨L - 1 - 1, by omega⟩ = c2 := by
                  dsimp only [c2]; congr 1; ext; dsimp; omega
                rw [heq]
      have hB₁_z_lt_adj : ∀ i : Fin r, ∀ x : K, B₁ (z i.castSucc) x ≠ 0 ↔
          x = (if h : 0 < i.val then z ⟨i.val - 1, by omega⟩ else c2) ∨ x = z i.succ := by
        intro i x
        have hi_ne_top : z i.castSucc ≠ z ⟨r, by omega⟩ := hz_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this; omega)
        have hi_ne_0 : z i.castSucc ≠ c0 := hc_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this)
        have hi_ne_1 : z i.castSucc ≠ c1 := hc_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this)
        by_cases hxc0 : x = c0
        · subst x
          have hz0 : B₁ (z i.castSucc) c0 = 0 := by
            simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
              or_true, ↓reduceIte, neg_eq_zero]
            exact hB₀_x_c0_zero _ hi_ne_1 (hz_top ▸ hi_ne_top)
              (fun h ↦ by obtain ⟨_, he⟩ := (hot_some _).mp h; exact hdisj _ _ he)
          simp only [hz0, ne_eq, not_true_eq_false, false_iff, not_or]
          refine ⟨?_, hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)⟩
          split_ifs
          · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
          · exact hc02
        · rw [hB₁_other (z i.castSucc) x hi_ne_0 hxc0
            (fun h ↦ hi_ne_top h.1) (fun h ↦ hi_ne_1 h.1)
            (fun t₀ ht₀ ↦ ⟨fun h ↦ hi_ne_top h.1, fun h ↦ by
              obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
          rw [hB₀_adj_iff]
          have hcarc_i := hcarc_adj ⟨i.val + 3, by omega⟩ (show 3 ≤ i.val + 3 by omega) x
          change B (c ⟨i.val + 3, by omega⟩) x ≠ 0 ↔ _
          rw [hcarc_i]
          have hmod : (i.val + 3 + 1) % L = i.val + 1 + 3 := by
            rw [Nat.mod_eq_of_lt (by omega)]
          have h2' : c ⟨(i.val + 3 + 1) % L, Nat.mod_lt _ (by omega)⟩ = z i.succ := by
            dsimp [z]; congr 1; ext; dsimp; exact hmod
          rw [h2']
          split_ifs with hi0
          · have h1' : c ⟨i.val + 3 - 1, by omega⟩ = z ⟨i.val - 1, by omega⟩ := by
              dsimp [z]; congr 1; ext; dsimp; omega
            rw [h1']
          · have h1' : c ⟨i.val + 3 - 1, by omega⟩ = c2 := by
              dsimp [c2]; congr 1; ext; dsimp; omega
            rw [h1']
      obtain ⟨h_pres, h_c1c2', h_c1c0', h_ot', h_c1z0', h_z0c2', h_zstep', h_ztop_c0',
          h_z0_adj', h_zsucc_adj'⟩ :=
        cycle_zip_down r hSk₁ h1b₁ c1 c2 c0 ot z hz_inj hc12 hc01.symm hc02.symm
          (fun i ↦ hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this))
          (fun i ↦ hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this))
          (fun i ↦ hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this))
          (fun t₀ ht₀ ↦ by
            obtain ⟨_, rfl⟩ := (hot_some t₀).mp ht₀
            exact ⟨(hdisj _ _).symm, (hdisj _ _).symm, (hdisj _ _).symm,
              fun i ↦ (hdisj _ _).symm⟩)
          hB₁_c1c2 hB₁_c1c0 hB₁_c0ztop hB₁_ztop_c1 hB₁_c2z0 hB₁_zstep
          (fun t₀ ht₀ ↦ (hB₁_ot t₀ ht₀).1) (fun t₀ ht₀ ↦ (hB₁_ot t₀ ht₀).2)
          hB₁_ot_c2 hB₁_ot_zlt hB₁_z_top_adj hB₁_z_lt_adj
      refine ⟨c0 :: ((List.finRange (r + 1)).reverse).map z, ?_⟩
      dsimp only [matMutWord_cons]
      have hSkM := matMutWord_skew hSk₁ (((List.finRange (r + 1)).reverse).map z)
      have hc0_not_z : c0 ∉ Set.range z := fun ⟨i, hi⟩ ↦
        hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this) hi
      have hc1_not_z : c1 ∉ Set.range z := fun ⟨i, hi⟩ ↦
        hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this) hi
      have hc2_not_z : c2 ∉ Set.range z := fun ⟨i, hi⟩ ↦
        hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this) hi
      refine ⟨?_, h_c1c2', hu_eq.symm ▸ h_c1z0', hu_eq.symm ▸ h_z0c2', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy h12 h21
        have hxz : x ∉ Set.range z := fun ⟨i, hi⟩ ↦
          hx (Or.inr (Or.inl ⟨⟨i.val + 3, by omega⟩, show 3 ≤ i.val + 3 by omega, hi.symm⟩))
        have hyz : y ∉ Set.range z := fun ⟨i, hi⟩ ↦
          hy (Or.inr (Or.inl ⟨⟨i.val + 3, by omega⟩, show 3 ≤ i.val + 3 by omega, hi.symm⟩))
        have hxc0 : x ≠ c0 := fun h ↦ hx (Or.inl h)
        have hyc0 : y ≠ c0 := fun h ↦ hy (Or.inl h)
        rw [h_pres x y hxz hyz h12 h21 (fun h ↦ hyc0 h.2) (fun h ↦ hxc0 h.1)
          (fun t₀ ht₀ ↦ by
            obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
            exact ⟨fun h ↦ hxc0 h.1, fun h ↦ hyc0 h.2,
              fun h ↦ hy (Or.inr (Or.inr ⟨⟨0, hs⟩, h.2.symm⟩)),
              fun h ↦ hx (Or.inr (Or.inr ⟨⟨0, hs⟩, h.1.symm⟩))⟩)]
        exact hB₁_other x y hxc0 hyc0
          (fun h ↦ hxz ⟨⟨r, by omega⟩, h.1.symm⟩) (fun h ↦ hyz ⟨⟨r, by omega⟩, h.2.symm⟩)
          (fun t₀ _ ↦
            ⟨fun h ↦ hxz ⟨⟨r, by omega⟩, h.1.symm⟩, fun h ↦ hyz ⟨⟨r, by omega⟩, h.2.symm⟩⟩)
      · intro x; rw [hu_eq]
        by_cases hxz : x ∈ Set.range z
        · rcases hxz with ⟨j, rfl⟩
          rw [skew_symm_ph hSkM, neg_ne_zero]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj
            rw [h_z0_adj' c1]; simp
          · have hj : j = (⟨j.val - 1, by omega⟩ : Fin r).succ := by ext; dsimp; omega
            rw [hj, h_zsucc_adj' ⟨j.val - 1, by omega⟩ c1]
            have h1' : c1 ≠ z (⟨j.val - 1, by omega⟩ : Fin r).castSucc := hc_inj.ne (by
              intro e; have := congrArg Fin.val e; simp at this)
            have h2' : c1 ≠
                (if h : j.val - 1 + 1 < r then z ⟨j.val - 1 + 2, by omega⟩ else c0) := by
              split_ifs
              · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
              · exact hc01.symm
            have hB₀_c1zj : B₀ c1 (z ((⟨j.val - 1, by omega⟩ : Fin r).succ)) = 0 := by
              rw [skew_symm_ph hSk₀]; apply neg_eq_zero.mpr; by_contra hne
              rcases (hcarc_adj ⟨j.val - 1 + 1 + 3, by omega⟩
                  (show 3 ≤ j.val - 1 + 1 + 3 by omega) c1).mp
                  ((hB₀_adj_iff _ _).mp hne) with h | h
              · have := congrArg Fin.val (hc_inj h); simp at this
              · have hval := congrArg Fin.val (hc_inj h)
                dsimp only [c1] at hval
                by_cases hlt : j.val - 1 + 1 + 3 + 1 < L
                · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                · rw [show j.val - 1 + 1 + 3 + 1 = L by omega, Nat.mod_self] at hval; omega
            have hne0 : z (⟨j.val - 1, by omega⟩ : Fin r).succ ≠ z 0 := hz_inj.ne (by
              intro e; have hval := congrArg Fin.val e
              simp only [Fin.val_succ, Fin.val_zero] at hval; omega)
            simp only [h1', h2', or_self, hB₀_c1zj, ne_eq, not_true_eq_false, false_and, hne0]
        · by_cases hxc0 : x = c0
          · subst x
            have hne : c0 ≠ z 0 := fun h ↦ hc0_not_z ⟨0, h.symm⟩
            change matMutWord B₁ (((List.finRange (r + 1)).reverse).map z) c1 c0 ≠ 0 ↔ _
            simp only [h_c1c0', ne_eq, not_true_eq_false, and_false, false_and, false_or, hne]
          · by_cases hxc2 : x = c2
            · subst x
              have hne : c2 ≠ z 0 := fun h ↦ hc2_not_z ⟨0, h.symm⟩
              change matMutWord B₁ (((List.finRange (r + 1)).reverse).map z) c1 c2 ≠ 0 ↔ _
              simp only [h_c1c2', ne_eq, not_true_eq_false, and_false, false_or, hne]
            · rw [h_pres c1 x hc1_not_z hxz (fun h ↦ hxc2 h.2) (fun h ↦ hc12 h.1)
                (fun h ↦ hxc0 h.2) (fun h ↦ hc01.symm h.1)
                (fun t₀ ht₀ ↦ ⟨fun h ↦ hc01.symm h.1, fun h ↦ by
                  obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1,
                  fun h ↦ hc12 h.1, fun h ↦ by
                    obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
              rw [hB₁_other c1 x hc01.symm hxc0
                (fun h ↦ hc1_not_z ⟨⟨r, by omega⟩, h.1.symm⟩)
                (fun h ↦ hxz ⟨⟨r, by omega⟩, h.2.symm⟩)
                (fun t₀ ht₀ ↦ ⟨fun h ↦ hc1_not_z ⟨⟨r, by omega⟩, h.1.symm⟩, fun h ↦ by
                  obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
              have hxne : x ≠ z 0 := fun h ↦ hxz ⟨0, h.symm⟩
              simp [hxc0, hxc2, hxne]
      · intro hs; rw [hu_eq]
        have h := h_ot' (t ⟨0, hs⟩) ((hot_some _).mpr ⟨hs, rfl⟩)
        exact ⟨h.2.1, h.2.2⟩
      · intro i hi
        have hti_not_z : ∀ j : Fin s, t j ∉ Set.range z := fun j ⟨a, ha⟩ ↦ hdisj _ _ ha
        rw [h_pres (t i) (t ⟨i.val + 1, hi⟩) (hti_not_z _) (hti_not_z _)
          (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
          (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
          (fun t₀ ht₀ ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hdisj _ _ h.2.symm,
            fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hdisj _ _ h.2.symm⟩)]
        rw [hB₁_other (t i) (t ⟨i.val + 1, hi⟩) (hdisj _ _).symm (hdisj _ _).symm
          (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
          (fun t₀ _ ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hdisj _ _ h.2.symm⟩)]
        exact hB₀_tstep i hi
      · intro i x; rw [hu_eq]
        have hti_not_z : t i ∉ Set.range z := fun ⟨a, ha⟩ ↦ hdisj _ _ ha
        by_cases hxz : x ∈ Set.range z
        · rcases hxz with ⟨j, rfl⟩
          rw [skew_symm_ph hSkM, neg_ne_zero]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj
            rw [h_z0_adj' (t i)]
            have h1' : t i ≠ c1 := (hdisj _ _).symm
            have h2' : t i ≠ c2 := (hdisj _ _).symm
            have h3' : t i ≠ (if h : 0 < r then z ⟨1, by omega⟩ else c0) := by
              split_ifs <;> exact (hdisj _ _).symm
            simp only [h1', h2', h3', false_or, hot_some]
            by_cases hi0 : 0 < i.val
            · simp only [hi0, ↓reduceDIte]
              constructor
              · rintro ⟨hs, heq⟩; exfalso
                have := congrArg Fin.val (ht_inj heq); simp at this; omega
              · rintro (h | ⟨_, h⟩) <;> exact absurd h (hdisj _ _)
            · have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
              have hi_eq : i = ⟨0, hs0⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq]
              simp only [Nat.lt_irrefl, ↓reduceDIte, true_or, iff_true]
              exact ⟨hs0, trivial⟩
          · have hj : j = (⟨j.val - 1, by omega⟩ : Fin r).succ := by ext; dsimp; omega
            rw [hj, h_zsucc_adj' ⟨j.val - 1, by omega⟩ (t i)]
            have h1' : t i ≠ z (⟨j.val - 1, by omega⟩ : Fin r).castSucc := (hdisj _ _).symm
            have h2' : t i ≠
                (if h : j.val - 1 + 1 < r then z ⟨j.val - 1 + 2, by omega⟩ else c0) := by
              split_ifs <;> exact (hdisj _ _).symm
            simp only [h1', h2', or_self, false_iff, not_or, not_exists]
            refine ⟨?_, fun _ ↦ hdisj _ _⟩
            split_ifs
            · exact hdisj _ _
            · rw [not_or]
              exact ⟨hz_inj.ne (by
                  intro e; have hval := congrArg Fin.val e
                  simp only [Fin.val_succ, Fin.val_zero] at hval; omega),
                hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)⟩
        · by_cases hi0 : 0 < i.val
          · simp only [hi0, ↓reduceDIte]
            by_cases hxc0 : x = c0
            · subst x
              rw [h_pres (t i) c0 hti_not_z hc0_not_z
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun t₀ ht₀ ↦ by
                  obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
                  have hne : t i ≠ t ⟨0, hs⟩ := fun h ↦ by
                    have := congrArg Fin.val (ht_inj h); simp at this; omega
                  exact ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hne h.1,
                    fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hne h.1⟩)]
              have hz : B₁ (t i) c0 = 0 := by
                simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
                or_true, ↓reduceIte, neg_eq_zero]
                exact hB₀_x_c0_zero (t i) (hdisj _ _).symm (hdisj _ _).symm
                  (fun h ↦ by
                    obtain ⟨hs, he⟩ := (hot_some _).mp h
                    have := congrArg Fin.val (ht_inj he); simp at this; omega)
              simp only [hz, ne_eq, not_true_eq_false, false_iff, not_or, not_exists]
              exact ⟨hdisj _ _, fun _ ↦ hdisj _ _⟩
            · rw [h_pres (t i) x hti_not_z hxz
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun t₀ ht₀ ↦ by
                  obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
                  have hne : t i ≠ t ⟨0, hs⟩ := fun h ↦ by
                    have := congrArg Fin.val (ht_inj h); simp at this; omega
                  exact ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hne h.1,
                    fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hne h.1⟩)]
              rw [hB₁_other (t i) x (hdisj _ _).symm hxc0
                (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                (fun t₀ ht₀ ↦ by
                  obtain ⟨hs, rfl⟩ := (hot_some t₀).mp ht₀
                  have hne : t i ≠ t ⟨0, hs⟩ := fun h ↦ by
                    have := congrArg Fin.val (ht_inj h); simp at this; omega
                  exact ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hne h.1⟩)]
              rw [hB₀_adj_iff, ht_adj i x]; simp [hi0]
          · have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
            have hi_eq : i = ⟨0, hs0⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq]
            simp only [Nat.lt_irrefl, ↓reduceDIte]
            by_cases hxc2 : x = c2
            · subst x
              have hval := (h_ot' _ ((hot_some _).mpr ⟨hs0, rfl⟩)).2.1
              have hval' : matMutWord B₁ (((List.finRange (r + 1)).reverse).map z)
                  (t ⟨0, hs0⟩) c2 ≠ 0 := by
                rw [skew_symm_ph hSkM, hval]; decide
              change matMutWord B₁ (((List.finRange (r + 1)).reverse).map z)
                (t ⟨0, hs0⟩) c2 ≠ 0 ↔ _
              simp only [or_true, true_or]; exact iff_true_intro hval'
            · by_cases hxc0 : x = c0
              · subst x
                have hval := (h_ot' _ ((hot_some _).mpr ⟨hs0, rfl⟩)).1
                have hne : c0 ≠ z 0 := fun h ↦ hc0_not_z ⟨0, h.symm⟩
                change matMutWord B₁ (((List.finRange (r + 1)).reverse).map z)
                  (t ⟨0, hs0⟩) c0 ≠ 0 ↔ _
                simp only [hval, ne_eq, not_true_eq_false, hne, hc02, or_self, false_or,
                  false_iff, not_exists]
                intro _; exact hdisj _ _
              · have ht0_not_z : t ⟨0, hs0⟩ ∉ Set.range z := fun ⟨a, ha⟩ ↦ hdisj _ _ ha
                rw [h_pres (t ⟨0, hs0⟩) x ht0_not_z hxz
                  (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                  (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                  (fun t₀ ht₀ ↦ ⟨fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hxc0 h.2,
                    fun h ↦ hdisj _ _ h.1.symm, fun h ↦ hxc2 h.2⟩)]
                rw [hB₁_other (t ⟨0, hs0⟩) x (hdisj _ _).symm hxc0
                  (fun h ↦ hdisj _ _ h.1.symm) (fun h ↦ hdisj _ _ h.1.symm)
                  (fun t₀ _ ↦ ⟨fun h ↦ hdisj _ _ h.1.symm,
                    fun h ↦ hxz ⟨⟨r, by omega⟩, h.2.symm⟩⟩)]
                rw [hB₀_adj_iff, ht_adj ⟨0, hs0⟩ x]
                have hxne : x ≠ z 0 := fun h ↦ hxz ⟨0, h.symm⟩
                simp only [Nat.lt_irrefl, ↓reduceDIte, show x ≠ c ⟨0, by omega⟩ from hxc0,
                  hxc2, hxne, or_self, false_or]
      · intro i hi x
        by_cases hi3 : i.val = 3
        · have hi_eq : c i = z 0 := by dsimp [z]; congr 1; ext; dsimp; omega
          simp only [hi3, ↓reduceIte, hi_eq]
          rw [h_z0_adj' x, show (ot = some x) ↔ ∃ hs : 0 < s, x = t ⟨0, hs⟩ from hot_some x]
          by_cases h4L : 4 < L
          · have hr0 : 0 < r := by omega
            simp only [hr0, h4L, ↓reduceDIte]; rfl
          · have hr0 : ¬(0 < r) := by omega
            simp only [hr0, h4L, ↓reduceDIte]
        · have hi_eq : c i = z (⟨i.val - 4, by omega⟩ : Fin r).succ := by
            dsimp [z]; congr 1; ext; dsimp; omega
          simp only [hi3, ↓reduceIte, hi_eq]
          rw [h_zsucc_adj' ⟨i.val - 4, by omega⟩ x]
          have hprev : z (⟨i.val - 4, by omega⟩ : Fin r).castSucc = c ⟨i.val - 1, by omega⟩ := by
            dsimp [z]; congr 1; ext; dsimp; omega
          rw [hprev]
          by_cases hlt : i.val + 1 < L
          · have hlt' : i.val - 4 + 1 < r := by omega
            simp only [hlt, hlt', ↓reduceDIte]
            have hnext : z ⟨i.val - 4 + 2, by omega⟩ = c ⟨i.val + 1, hlt⟩ := by
              dsimp [z]; congr 1; ext; dsimp; omega
            rw [hnext]
          · have hlt' : ¬(i.val - 4 + 1 < r) := by omega
            simp only [hlt, hlt', ↓reduceDIte]
      · intro x
        simp only [show 3 < L by omega, ↓reduceDIte]
        by_cases hxz : x ∈ Set.range z
        · rcases hxz with ⟨j, rfl⟩
          rw [skew_symm_ph hSkM, neg_ne_zero]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj
            rw [h_z0_adj' c0]
            by_cases hr0 : 0 < r
            · have h0z1 : c0 ≠ z ⟨1, by omega⟩ := hc_inj.ne (by
                intro e; have := congrArg Fin.val e; simp at this)
              have hz0_last : z 0 ≠ c ⟨L - 1, by omega⟩ := hc_inj.ne (by
                intro e; have hval := congrArg Fin.val e; dsimp only at hval; omega)
              simp only [hr0, ↓reduceDIte, hc01, hc02, h0z1, hot_some, false_or]
              exact ⟨fun ⟨_, h⟩ ↦ absurd h (hdisj _ _), fun h ↦ absurd h hz0_last⟩
            · simp only [hr0, ↓reduceDIte, true_or, or_true, true_iff]
              dsimp [z]; congr 1; ext; dsimp; omega
          · have hj : j = (⟨j.val - 1, by omega⟩ : Fin r).succ := by ext; dsimp; omega
            rw [hj, h_zsucc_adj' ⟨j.val - 1, by omega⟩ c0]
            by_cases hjr : j.val = r
            · have hlt : ¬(j.val - 1 + 1 < r) := by omega
              simp only [hlt, ↓reduceDIte, or_true, true_iff]
              dsimp [z]; congr 1; ext; dsimp; omega
            · have hlt : j.val - 1 + 1 < r := by omega
              have h0_prev : c0 ≠ z (⟨j.val - 1, by omega⟩ : Fin r).castSucc := hc_inj.ne (by
                intro e; have := congrArg Fin.val e; simp at this)
              have h0_next : c0 ≠ z ⟨j.val - 1 + 2, by omega⟩ := hc_inj.ne (by
                intro e; have := congrArg Fin.val e; simp at this)
              have hne_last : z (⟨j.val - 1, by omega⟩ : Fin r).succ ≠ c ⟨L - 1, by omega⟩ :=
                hc_inj.ne (by
                  intro e; have hval := congrArg Fin.val e
                  simp only [Fin.val_succ] at hval; omega)
              simp only [hlt, ↓reduceDIte, h0_prev, h0_next, or_self, false_iff]
              exact hne_last
        · have hxne : x ≠ c ⟨L - 1, by omega⟩ := fun h ↦ hxz ⟨⟨r, by omega⟩, hz_top.trans h.symm⟩
          simp only [hxne, iff_false, not_not]
          by_cases hxc1 : x = c1
          · subst x; rw [skew_symm_ph hSkM, h_c1c0', neg_zero]
          · by_cases hxot : ot = some x
            · rw [skew_symm_ph hSkM, (h_ot' x hxot).1, neg_zero]
            · rw [h_pres c0 x hc0_not_z hxz
                (fun h ↦ hc01 h.1) (fun h ↦ hc02 h.1)
                (fun h ↦ hc01 h.1) (fun h ↦ hxc1 h.2)
                (fun t₀ ht₀ ↦ ⟨fun h ↦ hxot (h.2 ▸ ht₀), fun h ↦ by
                  obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1,
                  fun h ↦ hc02 h.1, fun h ↦ by
                    obtain ⟨_, rfl⟩ := (hot_some _).mp ht₀; exact hdisj _ _ h.1⟩)]
              simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
                true_or, ↓reduceIte, neg_eq_zero]
              exact hB₀_c0_zero x hxc1 hxne hxot
  -- Phase 2: apply `triangle_tail_zip` if `s > 0`, else no further mutations.
  obtain ⟨w₁, h1_out, h1_c1c2, h1_c1u, h1_uc2, h1_c1adj, h1_ot, h1_tstep, h1_tadj,
      h1_carc, h1_c0adj⟩ := h_phase1
  let M := matMutWord B₀ w₁
  have hSkM : Mᵀ = -M := matMutWord_skew hSk₀ w₁
  have h1bM : IsMutationOneBounded M := isMutationOneBounded_matMutWord h1b₀ w₁
  have h_phase2 : ∃ w₂ : List K,
      let B' := matMutWord M w₂
      (∀ x y, x ∉ S → y ∉ S → ¬(x = c1 ∧ y = c2) → ¬(x = c2 ∧ y = c1) → B' x y = B₀ x y) ∧
      B' c1 c2 = 0 ∧
      (∀ x : K, B' c1 x ≠ 0 ↔ (B₀ c1 x ≠ 0 ∧ x ≠ c0 ∧ x ≠ c2) ∨ x = u) ∧
      -- Exact adjacency of EVERY vertex in `S` in `B'`:
      (∀ x : K, B' u x ≠ 0 ↔
        x = c1 ∨
        x = (if hs : 0 < s then t ⟨0, hs⟩ else c2) ∨
        (∃ h : 3 < L, x = (if h4 : 4 < L then c ⟨4, h4⟩ else c0))) ∧
      (∀ i : Fin L, 4 ≤ i.val → ∀ x : K, B' (c i) x ≠ 0 ↔
        x = c ⟨i.val - 1, by omega⟩ ∨
        x = (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c0)) ∧
      (∀ hL4 : 3 < L, ∀ x : K, B' c0 x ≠ 0 ↔ x = c ⟨L - 1, by omega⟩) ∧
      (∀ i : Fin s, ∀ x : K, B' (t i) x ≠ 0 ↔
        (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = u) ∨
        (if hi : i.val + 1 < s then x = t ⟨i.val + 1, hi⟩ else x = c2)) := by
    cases s with
    | zero =>
      refine ⟨[], ?_⟩
      dsimp only [matMutWord_nil]
      refine ⟨h1_out, h1_c1c2, h1_c1adj, ?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩
      · intro x
        by_cases h3L : 3 < L
        · have hu' : u = c ⟨3, h3L⟩ := by simp [u, h3L]
          rw [hu', h1_carc ⟨3, h3L⟩ le_rfl x]
          simp only [↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, h3L, exists_true_left,
            IsEmpty.exists_iff, or_false]
        · have hu' : u = c0 := by simp [u, h3L]
          rw [hu', h1_c0adj x]
          simp only [h3L, ↓reduceDIte, Nat.lt_irrefl, IsEmpty.exists_iff, or_false]
      · intro i hi x
        rw [h1_carc i (by omega) x]; simp [show i.val ≠ 3 by omega]
      · intro h3L x; rw [h1_c0adj x]; simp [h3L]
    | succ s' =>
      have hu_ne_c2 : u ≠ c2 := by
        dsimp only [u]; split_ifs
        · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
        · exact hc02
      have hu_ne_t : ∀ i : Fin (s' + 1), t i ≠ u := fun i ↦ by
        dsimp only [u]; split_ifs <;> exact (hdisj _ _).symm
      have hc2_ne_t : ∀ i : Fin (s' + 1), t i ≠ c2 := fun i ↦ (hdisj _ _).symm
      obtain ⟨h2_pres, h2_uc2, h2_ut0, h2_tstep, h2_tlast, h2_tadj⟩ :=
        triangle_tail_zip s' hSkM h1bM u c2 hu_ne_c2 t ht_inj hu_ne_t hc2_ne_t
          h1_uc2 (h1_ot (Nat.succ_pos s')).1 (h1_ot (Nat.succ_pos s')).2
          (fun i ↦ h1_tstep i.castSucc (by dsimp; omega))
          (fun i x ↦ by
            rw [h1_tadj i x]
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · simp [hi0, show 0 < i.val by omega])
      refine ⟨(List.finRange (s' + 1)).map t, ?_⟩
      dsimp only
      have hSk2 := matMutWord_skew hSkM ((List.finRange (s' + 1)).map t)
      have hc_not_t : ∀ i : Fin L, c i ∉ Set.range t := fun i ⟨j, hj⟩ ↦ hdisj i j hj.symm
      have hu_not_t : u ∉ Set.range t := fun ⟨j, hj⟩ ↦ hu_ne_t j hj
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy h12 h21
        have hxt : x ∉ Set.range t := fun h ↦ hx (Or.inr (Or.inr h))
        have hyt : y ∉ Set.range t := fun h ↦ hy (Or.inr (Or.inr h))
        have hxu : x ≠ u := fun h ↦ hx (by
          dsimp only [u] at h; split_ifs at h with h3L
          · exact Or.inr (Or.inl ⟨⟨3, h3L⟩, le_rfl, h⟩)
          · exact Or.inl h)
        have hyu : y ≠ u := fun h ↦ hy (by
          dsimp only [u] at h; split_ifs at h with h3L
          · exact Or.inr (Or.inl ⟨⟨3, h3L⟩, le_rfl, h⟩)
          · exact Or.inl h)
        rw [h2_pres x y hxt hyt (fun h ↦ hxu h.1) (fun h ↦ hyu h.2)]
        exact h1_out x y hx hy h12 h21
      · rw [h2_pres c1 c2 (hc_not_t _) (hc_not_t _)
          (fun h ↦ hc1_not_S (by
            dsimp only [u] at h; split_ifs at h with h3L
            · exact Or.inr (Or.inl ⟨⟨3, h3L⟩, le_rfl, h.1⟩)
            · exact Or.inl h.1))
          (fun h ↦ hc12 h.1)]
        exact h1_c1c2
      · intro x
        by_cases hxt : x ∈ Set.range t
        · rcases hxt with ⟨j, rfl⟩
          rw [skew_symm_ph hSk2, neg_ne_zero, h2_tadj j c1]
          have hc1_ne_u : c1 ≠ u := by
            dsimp only [u]; split_ifs
            · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
            · exact hc01.symm
          have hB₀_c1tj : B₀ c1 (t j) = 0 := by
            rw [skew_symm_ph hSk₀]; apply neg_eq_zero.mpr; by_contra hne
            rcases (ht_adj j c1).mp ((hB₀_adj_iff _ _).mp hne) with h1 | ⟨_, h2⟩
            · split_ifs at h1
              · exact hdisj _ _ h1
              · exact hc01.symm h1
            · exact hdisj _ _ h2
          simp only [hB₀_c1tj, ne_eq, not_true_eq_false, false_and, false_or, hu_ne_t j, iff_false,
            not_or]
          constructor
          · split_ifs
            · exact hc1_ne_u
            · exact hdisj _ _
          · split_ifs
            · exact hdisj _ _
            · exact hc12
        · rw [h2_pres c1 x (hc_not_t _) hxt
            (fun h ↦ hc1_not_S (by
              dsimp only [u] at h; split_ifs at h with h3L
              · exact Or.inr (Or.inl ⟨⟨3, h3L⟩, le_rfl, h.1⟩)
              · exact Or.inl h.1))
            (fun h ↦ hc12 h.1)]
          exact h1_c1adj x
      · intro x
        simp only [Nat.succ_pos, ↓reduceDIte]
        by_cases hxt : x ∈ Set.range t
        · rcases hxt with ⟨j, rfl⟩
          rw [skew_symm_ph hSk2, neg_ne_zero, h2_tadj j u]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj; simp
          · simp only [hj0, ↓reduceIte]
            have h1' : u ≠ t ⟨j.val - 1, by omega⟩ := (hu_ne_t _).symm
            have h3' : t j ≠ c1 := (hdisj _ _).symm
            have h4' : t j ≠ t ⟨0, Nat.succ_pos s'⟩ := fun h ↦ hj0 (by
              have hval := congrArg Fin.val (ht_inj h); exact hval)
            have h5' : ¬∃ h : 3 < L, t j = (if h4 : 4 < L then c ⟨4, h4⟩ else c0) := by
              rintro ⟨_, h⟩; split_ifs at h <;> exact hdisj _ _ h.symm
            simp only [h1', h3', h4', h5', false_or, or_false, iff_false]
            split_ifs
            · exact (hu_ne_t _).symm
            · exact hu_ne_c2
        · by_cases hxc2 : x = c2
          · subst x
            have h1' : c2 ≠ c1 := hc12.symm
            have h2' : c2 ≠ t ⟨0, Nat.succ_pos s'⟩ := (hc2_ne_t _).symm
            have h3' : ¬∃ h : 3 < L, c2 = (if h4 : 4 < L then c ⟨4, h4⟩ else c0) := by
              rintro ⟨_, h⟩; split_ifs at h
              · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this) h
              · exact hc02.symm h
            simp only [h2_uc2, ne_eq, not_true_eq_false, h1', h2', h3', or_self]
          · rw [h2_pres u x hu_not_t hxt (fun h ↦ hxc2 h.2) (fun h ↦ hu_ne_c2 h.1)]
            by_cases h3L : 3 < L
            · have hu' : u = c ⟨3, h3L⟩ := by simp [u, h3L]
              rw [hu', h1_carc ⟨3, h3L⟩ le_rfl x]
              have hne : x ≠ t ⟨0, Nat.succ_pos s'⟩ := fun h ↦ hxt ⟨0, h.symm⟩
              simp only [↓reduceIte, hxc2, h3L, exists_true_left, false_or, hne,
                Nat.succ_pos, or_false]
            · have hu' : u = c0 := by simp [u, h3L]
              rw [hu', h1_c0adj x]
              have hne : x ≠ t ⟨0, Nat.succ_pos s'⟩ := fun h ↦ hxt ⟨0, h.symm⟩
              simp only [h3L, ↓reduceDIte, hxc2, hne, Nat.succ_pos, exists_true_left,
                IsEmpty.exists_iff, or_false]
      · intro i hi x
        have hci_ne_u : c i ≠ u := by
          dsimp only [u]; split_ifs
          · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this; omega)
          · exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this; omega)
        have hci_ne_c2 : c i ≠ c2 := hc_inj.ne (by
          intro e; have := congrArg Fin.val e; simp at this; omega)
        by_cases hxt : x ∈ Set.range t
        · rcases hxt with ⟨j, rfl⟩
          rw [skew_symm_ph hSk2, neg_ne_zero, h2_tadj j (c i)]
          have h3' : t j ≠ c ⟨i.val - 1, by omega⟩ := (hdisj _ _).symm
          have h4' : t j ≠ (if h : i.val + 1 < L then c ⟨i.val + 1, h⟩ else c0) := by
            split_ifs <;> exact (hdisj _ _).symm
          simp only [h3', h4', or_self, iff_false, not_or]
          constructor
          · split_ifs
            · exact hci_ne_u
            · exact hdisj _ _
          · split_ifs
            · exact hdisj _ _
            · exact hci_ne_c2
        · rw [h2_pres (c i) x (hc_not_t i) hxt (fun h ↦ hci_ne_u h.1) (fun h ↦ hci_ne_c2 h.1)]
          rw [h1_carc i (by omega) x]; simp [show i.val ≠ 3 by omega]
      · intro h3L x
        have hc0_ne_u : c0 ≠ u := by
          simp only [u, h3L, ↓reduceDIte]
          exact hc_inj.ne (by intro e; have := congrArg Fin.val e; simp at this)
        by_cases hxt : x ∈ Set.range t
        · rcases hxt with ⟨j, rfl⟩
          rw [skew_symm_ph hSk2, neg_ne_zero, h2_tadj j c0]
          have h3' : t j ≠ c ⟨L - 1, by omega⟩ := (hdisj _ _).symm
          simp only [h3', iff_false, not_or]
          constructor
          · split_ifs
            · exact hc0_ne_u
            · exact hdisj _ _
          · split_ifs
            · exact hdisj _ _
            · exact hc02
        · rw [h2_pres c0 x (hc_not_t _) hxt (fun h ↦ hc0_ne_u h.1) (fun h ↦ hc02 h.1)]
          rw [h1_c0adj x]; simp [h3L]
      · intro i x
        rw [h2_tadj i x]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · simp [hi0, show 0 < i.val by omega]
  obtain ⟨w₂, h2⟩ := h_phase2
  refine ⟨w₀, w₁ ++ w₂, ?_⟩
  dsimp only
  rw [matMutWord_append]
  exact ⟨hG₀, hB₀_cyc, hB₀_t0, hB₀_tstep, h2⟩

end PaperLib.ClusterAlgebra
