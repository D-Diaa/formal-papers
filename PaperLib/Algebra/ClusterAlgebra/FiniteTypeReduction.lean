module

public import PaperLib.Algebra.ClusterAlgebra.Deg2BranchFull
public import PaperLib.Algebra.ClusterAlgebra.TreeExtensionSpan
public import PaperLib.Algebra.ClusterAlgebra.CycleObstructions

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction of Connected Mutation-1-Bounded Matrices to Simply-Laced Dynkin Orientations

This module completes the forward direction of the Fomin--Zelevinsky finite-type classification
for connected skew-symmetric exchange matrices.

## Main results

* `PaperLib.ClusterAlgebra.exists_tree_of_isMutationOneBounded`: every connected, skew-symmetric,
  mutation-1-bounded integer matrix `B` on a nonempty finite index type `K` is mutation-equivalent
  to a matrix whose diagram graph is a tree.
* `PaperLib.ClusterAlgebra.exists_dynkin_orientation_of_isMutationOneBounded`: every such `B` is
  mutation-equivalent (up to relabeling) to a skew-symmetric quiver orientation of the Cartan
  matrix of a valid simply-laced Dynkin diagram (`A_n`, `D_n`, `E_6`, `E_7`, or `E_8`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Theorem 1.8 and Section 9 (Proposition 9.3, Lemmas 9.6–9.8).
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix

private lemma skew_symm_fm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B i j = -B j i := by
  have h := congrFun (congrFun hSkew j) i
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma skew_diag_fm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i : K) :
    B i i = 0 := by
  have := skew_symm_fm hSkew i i; omega

private lemma edgeCard_congr_fm {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; convert rfl

section LeftArcReduction

private lemma reduce_left_cycle_arc {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hp_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) ≠ 0)
    (hv0_range : ∀ z : K, B v₀ z ≠ 0 → z ∈ Set.range p)
    {i₁ : ℕ} (hi₁_pos : 0 < i₁) (hi₁_le : i₁ ≤ m)
    (h0 : B v₀ (p ⟨0, by omega⟩) ≠ 0) (hi₁ : B v₀ (p ⟨i₁, by omega⟩) ≠ 0)
    (hmid : ∀ k : Fin (m + 1), 0 < k.val → k.val < i₁ →
      B v₀ (p k) = 0 ∧
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p k, hp_ne k⟩ ≤ 2)
    (hbr0 : ∀ x : {x : K // x ≠ v₀},
      x ∈ treeBranch ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀})
        ⟨p ⟨1, by omega⟩, hp_ne _⟩ ⟨p ⟨0, by omega⟩, hp_ne _⟩ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x ≤ 2) :
    ∃ w : List K,
      let B' := matMutWord B w
      ((TauCeti.diagramGraph B').induce {x : K | x ≠ v₀}).IsTree ∧
      (TauCeti.diagramGraph B').degree v₀ + 1 = (TauCeti.diagramGraph B).degree v₀ := by
  classical
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  have hpV_inj : Function.Injective pV := fun a b h ↦ hp_inj (congrArg Subtype.val h)
  have hT_adj : ∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0 :=
    fun x y ↦ diagramGraph_adj_iff_ne_zero hSkew
  have hpV_step : ∀ i : Fin m, T.Adj (pV i.castSucc) (pV i.succ) :=
    fun i ↦ (hT_adj _ _).mpr (hp_step i)
  have hdegT : ∀ x : V, T.degree x =
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x := fun _ ↦ by convert rfl
  let L := i₁ + 2
  let c : Fin L → K := fun k ↦
    if h0 : k.val = 0 then p ⟨0, by omega⟩
    else if h1 : k.val = 1 then v₀
    else p ⟨i₁ + 2 - k.val, by have := k.isLt; dsimp [L] at this; omega⟩
  have hc0 : c ⟨0, by omega⟩ = p ⟨0, by omega⟩ := by
    simp only [c, ↓reduceDIte]
  have hc1 : c ⟨1, by omega⟩ = v₀ := by
    simp only [c, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
  have hc_ge2 : ∀ (k : Fin L) (hk : 2 ≤ k.val),
      c k = p ⟨i₁ + 2 - k.val, by have := k.isLt; dsimp [L] at this; omega⟩ := fun k hk ↦ by
    have h0' : k.val ≠ 0 := by omega
    have h1' : k.val ≠ 1 := by omega
    simp only [c, h0', h1', ↓reduceDIte]
  have hc_inj : Function.Injective c := by
    intro a b hab
    have haL := a.isLt; have hbL := b.isLt; dsimp [L] at haL hbL
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · by_cases hb1 : b.val = 1
      · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, show b = ⟨1, by omega⟩ from Fin.ext hb1,
          hc0, hc1] at hab
        exact absurd hab (hp_ne _)
      · have hca : c a = p ⟨0, by omega⟩ := by rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hc0]
        rw [hca, hc_ge2 b (by omega)] at hab
        have := congrArg Fin.val (hp_inj hab); dsimp at this; omega
    · by_cases ha1 : a.val = 1
      · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, show b = ⟨0, by omega⟩ from Fin.ext hb0,
          hc1, hc0] at hab
        exact absurd hab.symm (hp_ne _)
      · have hcb : c b = p ⟨0, by omega⟩ := by rw [show b = ⟨0, by omega⟩ from Fin.ext hb0, hc0]
        rw [hc_ge2 a (by omega), hcb] at hab
        have := congrArg Fin.val (hp_inj hab); dsimp at this; omega
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (by omega)
      · have hca : c a = v₀ := by rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, hc1]
        rw [hca, hc_ge2 b (by omega)] at hab
        exact absurd hab.symm (hp_ne _)
      · have hcb : c b = v₀ := by rw [show b = ⟨1, by omega⟩ from Fin.ext hb1, hc1]
        rw [hc_ge2 a (by omega), hcb] at hab
        exact absurd hab (hp_ne _)
      · rw [hc_ge2 a (by omega), hc_ge2 b (by omega)] at hab
        have := congrArg Fin.val (hp_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hB_symm_ne : ∀ x y : K, B x y ≠ 0 ↔ B y x ≠ 0 := fun x y ↦ by
    rw [skew_symm_fm hSkew x y]; simp
  have hchordless : ∀ a b : Fin L,
      B (c a) (c b) ≠ 0 ↔ (a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val := by
    have hdir : ∀ a b : Fin L, a.val < b.val →
        (B (c a) (c b) ≠ 0 ↔ a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val = L - 1)) := by
      intro a b hab
      have haL := a.isLt; have hbL := b.isLt; dsimp [L] at haL hbL
      by_cases ha0 : a.val = 0
      · have hca : c a = p ⟨0, by omega⟩ := by rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hc0]
        rw [hca]
        by_cases hb1 : b.val = 1
        · have hcb : c b = v₀ := by rw [show b = ⟨1, by omega⟩ from Fin.ext hb1, hc1]
          rw [hcb]
          constructor
          · intro _; left; omega
          · intro _; exact (hB_symm_ne _ _).mpr h0
        · rw [hc_ge2 b (by omega)]
          constructor
          · intro hne
            have hch := path_no_chord hTree pV hpV_inj hpV_step ((hT_adj _ _).mpr hne)
            dsimp at hch; right; dsimp [L]; omega
          · intro h
            have hrb : (⟨i₁ + 2 - b.val, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp [L] at h ⊢; omega)
            rw [hrb]; exact hp_step ⟨0, by omega⟩
      · by_cases ha1 : a.val = 1
        · have hca : c a = v₀ := by rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, hc1]
          rw [hca, hc_ge2 b (by omega)]
          constructor
          · intro hne
            by_cases hb2 : b.val = 2
            · left; omega
            · exfalso
              exact hne
                (hmid ⟨i₁ + 2 - b.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
          · intro h
            have hrb : (⟨i₁ + 2 - b.val, by omega⟩ : Fin (m + 1)) = ⟨i₁, by omega⟩ :=
              Fin.ext (by dsimp [L] at h ⊢; omega)
            rw [hrb]; exact hi₁
        · rw [hc_ge2 a (by omega), hc_ge2 b (by omega)]
          constructor
          · intro hne
            have hch := path_no_chord hTree pV hpV_inj hpV_step ((hT_adj _ _).mpr hne)
            dsimp at hch; left; omega
          · intro h
            have hstep' := hp_step ⟨i₁ + 2 - b.val, by omega⟩
            have heq1 : (⟨i₁ + 2 - a.val, by omega⟩ : Fin (m + 1)) =
                (⟨i₁ + 2 - b.val, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
            rw [heq1]; exact (hB_symm_ne _ _).mpr hstep'
    intro a b
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · rw [hdir a b hlt]
      have haL := a.isLt; have hbL := b.isLt
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [show b.val + 1 = L by omega, Nat.mod_self]; omega
      · rintro (h | h)
        · left
          have : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · by_cases hb' : b.val + 1 = L
          · rw [hb', Nat.mod_self] at h; right; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · have hab : a = b := Fin.ext heq
      subst hab
      simp only [skew_diag_fm hSkew, ne_eq, not_true_eq_false, false_iff, not_or]
      have haL := a.isLt
      have hne : (a.val + 1) % L ≠ a.val := by
        by_cases h' : a.val + 1 = L
        · rw [h', Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨hne, hne⟩
    · rw [hB_symm_ne, hdir b a hgt]
      have haL := a.isLt; have hbL := b.isLt
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · left; rw [show a.val + 1 = L by omega, Nat.mod_self]; omega
      · rintro (h | h)
        · by_cases ha' : a.val + 1 = L
          · rw [ha', Nat.mod_self] at h; right; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · left
          have : (b.val + 1) % L = b.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
  have hcyc_eq := chordless_cycle_cyclic hSkew h1b (by omega : 3 ≤ L) c hc_inj hchordless
  let σ : ℤ := B (c ⟨0, by omega⟩) (c ⟨1 % L, Nat.mod_lt _ (by omega)⟩)
  have hσ_ne : σ ≠ 0 := by
    have := (hchordless ⟨0, by omega⟩ ⟨1 % L, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
    exact this
  have hσ_le : |σ| ≤ 1 := h1b [] _ _
  have hσ : σ = 1 ∨ σ = -1 := by
    have h1 := abs_le.mp hσ_le; omega
  have hbr0_card : armCard T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) ≤ Fintype.card V := by
    rw [armCard_eq_card_filter]; exact Finset.card_le_univ _
  obtain ⟨s, tV, htV_inj, htV_br, htV_rng, htV_c0, htV_adj, _⟩ :=
    extract_path_tail hTree (Fintype.card V) (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩)
      (hpV_step ⟨0, by omega⟩).symm hbr0_card
      (fun x hx ↦ by rw [hdegT]; exact hbr0 x hx)
  let t : Fin s → K := fun j ↦ (tV j).val
  have ht_inj : Function.Injective t := fun a b h ↦ htV_inj (Subtype.ext h)
  have htV_not_p : ∀ (j : Fin s) (r : Fin (m + 1)), pV r ≠ tV j := fun j r h ↦ by
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this] at h; exact (htV_br j).2 h.symm
    · have hpr : pV r ∈ treeBranch T (pV ⟨0, by omega⟩) (pV ⟨1, by omega⟩) := by
        by_cases hr1 : r.val = 1
        · have : r = ⟨1, by omega⟩ := Fin.ext hr1
          rw [this]; exact mem_treeBranch_self (hpV_step ⟨0, by omega⟩)
        · exact path_mem_treeBranch_right pV hpV_inj hpV_step ⟨0, by omega⟩ (by dsimp; omega)
            r (by dsimp; omega)
      exact treeBranch_adj_disjoint hTree (hpV_step ⟨0, by omega⟩) (tV j) (h ▸ hpr) (htV_br j).1
  have hdisj : ∀ i : Fin L, ∀ j : Fin s, c i ≠ t j := fun i j h ↦ by
    by_cases hi0 : i.val = 0
    · rw [show c i = p ⟨0, by omega⟩ by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hc0]] at h
      exact htV_not_p j ⟨0, by omega⟩ (Subtype.ext h)
    · by_cases hi1 : i.val = 1
      · rw [show c i = v₀ by rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hc1]] at h
        exact (tV j).2 h.symm
      · rw [hc_ge2 i (by omega)] at h
        exact htV_not_p j ⟨i₁ + 2 - i.val, by omega⟩ (Subtype.ext h)
  have ht0 : ∀ hs : 0 < s, B (c ⟨0, by omega⟩) (t ⟨0, hs⟩) ≠ 0 := fun hs ↦ by
    rw [hc0]
    exact (hT_adj (pV ⟨0, by omega⟩) (tV ⟨0, hs⟩)).mp ((htV_c0 _).mpr (Or.inr ⟨hs, rfl⟩))
  have htstep : ∀ i : Fin s, ∀ hi : i.val + 1 < s, B (t i) (t ⟨i.val + 1, hi⟩) ≠ 0 :=
    fun i hi ↦ (hT_adj (tV i) (tV ⟨i.val + 1, hi⟩)).mp ((htV_adj i _).mpr (Or.inr ⟨hi, rfl⟩))
  have hc0_adj : ∀ x : K, B (c ⟨0, by omega⟩) x ≠ 0 ↔
      x = c ⟨1, by omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨ ∃ hs : 0 < s, x = t ⟨0, hs⟩ := by
    intro x
    rw [hc0, hc1, hc_ge2 ⟨L - 1, by omega⟩ (by dsimp [L]; omega)]
    have hL1 : (⟨i₁ + 2 - (L - 1), by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [L]; omega)
    rw [hL1]
    by_cases hxv : x = v₀
    · subst hxv
      simp only [true_or, iff_true]
      exact (hB_symm_ne _ _).mpr h0
    · have hiff := (hT_adj (pV ⟨0, by omega⟩) ⟨x, hxv⟩).symm.trans (htV_c0 ⟨x, hxv⟩)
      rw [hiff]
      constructor
      · rintro (h | ⟨hs, h⟩)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr ⟨hs, congrArg Subtype.val h⟩)
      · rintro (rfl | rfl | ⟨hs, rfl⟩)
        · exact absurd rfl hxv
        · exact Or.inl rfl
        · exact Or.inr ⟨hs, rfl⟩
  have hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro i hi x
    let r : Fin (m + 1) := ⟨i₁ + 2 - i.val, by omega⟩
    have hr_lt : r.val + 1 < m + 1 := by dsimp [r]; omega
    have hci : c i = p r := hc_ge2 i (by omega)
    have hprev : c ⟨i.val - 1, by omega⟩ = p ⟨r.val + 1, hr_lt⟩ := by
      rw [hc_ge2 ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
      exact congrArg p (Fin.ext (by dsimp [r]; omega))
    have hnext : c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = p ⟨r.val - 1, by omega⟩ := by
      by_cases hiL : i.val + 1 = L
      · have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hiL, Nat.mod_self])
        rw [hmod, hc0]; exact congrArg p (Fin.ext (by dsimp [r, L]; omega))
      · have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        rw [hmod, hc_ge2 ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
        exact congrArg p (Fin.ext (by dsimp [r]; omega))
    rw [hci, hprev, hnext]
    have hrmid := hmid r (by dsimp [r, L]; omega) (by dsimp [r]; omega)
    by_cases hxv : x = v₀
    · rw [hxv]
      have h0' : B (p r) v₀ = 0 := by rw [skew_symm_fm hSkew, hrmid.1]; rfl
      simp only [h0', ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨(hp_ne _).symm, (hp_ne _).symm⟩
    · have h2 : (⟨r.val, by dsimp [r]; omega⟩ : Fin m).castSucc = r := Fin.ext rfl
      have h3 : (⟨r.val, by dsimp [r]; omega⟩ : Fin m).succ = ⟨r.val + 1, hr_lt⟩ :=
        Fin.ext rfl
      have h4 : (⟨r.val - 1, by dsimp [r]; omega⟩ : Fin m).castSucc = ⟨r.val - 1, by omega⟩ :=
        Fin.ext rfl
      have h5 : (⟨r.val - 1, by dsimp [r]; omega⟩ : Fin m).succ = r :=
        Fin.ext (by dsimp [r, L]; omega)
      have ha1 : T.Adj (pV r) (pV ⟨r.val + 1, hr_lt⟩) := by
        simpa only [h2, h3] using hpV_step ⟨r.val, by dsimp [r]; omega⟩
      have ha2 : T.Adj (pV r) (pV ⟨r.val - 1, by omega⟩) := by
        simpa only [h4, h5] using (hpV_step ⟨r.val - 1, by dsimp [r]; omega⟩).symm
      have hne12 : pV ⟨r.val + 1, hr_lt⟩ ≠ pV ⟨r.val - 1, by omega⟩ :=
        hpV_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega)
      have hadj := deg_le_two_adj_iff (by rw [hdegT]; exact hrmid.2) ha1 ha2 hne12 ⟨x, hxv⟩
      rw [← hT_adj (pV r) ⟨x, hxv⟩, hadj]
      exact ⟨fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val),
        fun h ↦ h.imp Subtype.ext Subtype.ext⟩
  have ht_adj : ∀ i : Fin s, ∀ x : K, B (t i) x ≠ 0 ↔
      (if h : 0 < i.val then x = t ⟨i.val - 1, by omega⟩ else x = c ⟨0, by omega⟩) ∨
      ∃ hi : i.val + 1 < s, x = t ⟨i.val + 1, hi⟩ := by
    intro i x
    by_cases hxv : x = v₀
    · rw [hxv]
      have hzero : B (t i) v₀ = 0 := by
        by_contra hne
        obtain ⟨r, hr⟩ := hv0_range (t i) ((hB_symm_ne _ _).mp hne)
        exact htV_not_p i r (Subtype.ext hr)
      simp only [hzero, ne_eq, not_true_eq_false, false_iff, not_or]
      refine ⟨?_, fun ⟨hi, h⟩ ↦ (tV ⟨i.val + 1, hi⟩).2 h.symm⟩
      split_ifs
      · exact (tV _).2.symm
      · rw [hc0]; exact (hp_ne _).symm
    · have hiff := (hT_adj (tV i) ⟨x, hxv⟩).symm.trans (htV_adj i ⟨x, hxv⟩)
      rw [hiff, hc0]
      constructor
      · rintro (h | ⟨hi, h⟩)
        · left; split_ifs at h ⊢ <;> exact congrArg Subtype.val h
        · right; exact ⟨hi, congrArg Subtype.val h⟩
      · rintro (h | ⟨hi, h⟩)
        · left; split_ifs at h ⊢ <;> exact Subtype.ext h
        · right; exact ⟨hi, Subtype.ext h⟩
  obtain ⟨w, hcard, _, htree'⟩ := cycle_arc_tail_reduce_pm hSkew h1b (by omega : 3 ≤ L)
    σ hσ c hc_inj t ht_inj hdisj hcyc_eq ht0 htstep hc0_adj hcarc_adj ht_adj
  rw [hc1] at htree'
  have hTree' : ((TauCeti.diagramGraph (matMutWord B w)).induce {x : K | x ≠ v₀}).IsTree :=
    htree' hTree
  have he1 := edgeCard_eq_induce_add_degree (TauCeti.diagramGraph B) v₀
  have he2 := edgeCard_eq_induce_add_degree (TauCeti.diagramGraph (matMutWord B w)) v₀
  have ht1 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).edgeFinset.card + 1 =
      Fintype.card ↥({x : K | x ≠ v₀} : Set K) := by
    have h := hTree.card_edgeFinset
    have hcongr := edgeCard_congr_fm (G₁ := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}) rfl
    omega
  have ht2 : ((TauCeti.diagramGraph (matMutWord B w)).induce {x : K | x ≠ v₀}).edgeFinset.card + 1 =
      Fintype.card ↥({x : K | x ≠ v₀} : Set K) := by
    have h := hTree'.card_edgeFinset
    have hcongr := edgeCard_congr_fm
      (G₁ := (TauCeti.diagramGraph (matMutWord B w)).induce {x : K | x ≠ v₀}) rfl
    omega
  have hcard' : (TauCeti.diagramGraph (matMutWord B w)).edgeFinset.card + 1 =
      (TauCeti.diagramGraph B).edgeFinset.card := hcard
  refine ⟨w, hTree', ?_⟩
  omega

end LeftArcReduction


section ForwardMain

/-- Single-vertex matrix mutation preserves connectedness of the diagram graph of a skew-symmetric
integer matrix. -/
theorem connected_matMut {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} (hSkew : Bᵀ = -B)
    (hConn : (TauCeti.diagramGraph B).Connected) (k : K) :
    (TauCeti.diagramGraph (TauCeti.matrixMutation (Function.Embedding.refl K) B k)).Connected := by
  let B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  have hSk' : B'ᵀ = -B' := by
    simpa [B', matMutWord_cons, matMutWord_nil] using matMutWord_skew hSkew [k]
  have hadj_reach : ∀ x y : K, (TauCeti.diagramGraph B).Adj x y →
      (TauCeti.diagramGraph B').Reachable x y := by
    intro x y hxy
    have hBxy : B x y ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp hxy
    by_cases hxk : x = k
    · subst hxk
      refine SimpleGraph.Adj.reachable ((diagramGraph_adj_iff_ne_zero hSk').mpr ?_)
      simp only [B', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      exact neg_ne_zero.mpr hBxy
    · by_cases hyk : y = k
      · subst hyk
        refine SimpleGraph.Adj.reachable ((diagramGraph_adj_iff_ne_zero hSk').mpr ?_)
        simp only [B', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
          ↓reduceIte]
        exact neg_ne_zero.mpr hBxy
      · by_cases hB'xy : B' x y ≠ 0
        · exact SimpleGraph.Adj.reachable ((diagramGraph_adj_iff_ne_zero hSk').mpr hB'xy)
        · push Not at hB'xy
          have hcond : ¬(x = k ∨ y = k) := fun h ↦ h.elim hxk hyk
          have hform : B' x y = B x y + (B x k)⁺ * (B k y)⁺ - (B x k)⁻ * (B k y)⁻ := by
            simp only [B', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hcond,
              ↓reduceIte]
          have hBxk : B x k ≠ 0 := by
            intro h0; rw [h0] at hform; simp at hform
            exact hBxy (hform.symm.trans hB'xy)
          have hBky : B k y ≠ 0 := by
            intro h0; rw [h0] at hform; simp at hform
            exact hBxy (hform.symm.trans hB'xy)
          have h1 : (TauCeti.diagramGraph B').Adj x k :=
            (diagramGraph_adj_iff_ne_zero hSk').mpr (by
              simp only [B', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
                ↓reduceIte]
              exact neg_ne_zero.mpr hBxk)
          have h2 : (TauCeti.diagramGraph B').Adj k y :=
            (diagramGraph_adj_iff_ne_zero hSk').mpr (by
              simp only [B', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
                ↓reduceIte]
              exact neg_ne_zero.mpr hBky)
          exact h1.reachable.trans h2.reachable
  exact {
    preconnected := fun u v ↦ by
      obtain ⟨w⟩ := hConn u v
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hstep _ ih => exact (hadj_reach _ _ hstep).trans ih
    nonempty := hConn.nonempty
  }

/-- Mutating along a word preserves connectedness of the diagram graph of a skew-symmetric
integer matrix. -/
theorem connected_matMutWord {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} (hSkew : Bᵀ = -B)
    (hConn : (TauCeti.diagramGraph B).Connected) (w : List K) :
    (TauCeti.diagramGraph (matMutWord B w)).Connected := by
  induction w generalizing B with
  | nil => simpa [matMutWord_nil] using hConn
  | cons k ws ih =>
    simp only [matMutWord_cons]
    have hSk' : (TauCeti.matrixMutation (Function.Embedding.refl K) B k)ᵀ =
        -(TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
      simpa [matMutWord_cons, matMutWord_nil] using matMutWord_skew hSkew [k]
    exact ih hSk' (connected_matMut hSkew hConn k)

private lemma isTree_of_deg_le_one_extension {K : Type*} [Fintype K]
    {G : SimpleGraph K} [DecidableRel G.Adj] (hConn : G.Connected)
    (v₀ : K) (hTree : (G.induce {x : K | x ≠ v₀}).IsTree)
    (hdeg : G.degree v₀ ≤ 1) : G.IsTree := by
  classical
  have : Nonempty K := ⟨v₀⟩
  let V := ↥({x : K | x ≠ v₀} : Set K)
  have hcardV : Fintype.card V + 1 = Fintype.card K := by
    have h1 := Fintype.card_subtype_compl (fun x : K ↦ x = v₀)
    simp only [Fintype.card_unique] at h1
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨v₀⟩
    change Fintype.card {x : K // ¬ x = v₀} + 1 = Fintype.card K; omega
  by_cases hV : IsEmpty V
  · have hcardK : Fintype.card K = 1 := by
      have h0 : Fintype.card V = 0 := Fintype.card_eq_zero; omega
    have hE0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he; rcases e with ⟨a, b⟩
      have hab := G.mem_edgeFinset.mp he
      exact hab.ne (Fintype.card_le_one_iff.mp (by omega) a b)
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hConn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      edgeCard_congr_fm (G₁ := G) rfl]
    omega
  · rw [not_isEmpty_iff] at hV
    have hdeg_pos : 1 ≤ G.degree v₀ := by
      obtain ⟨u, hu⟩ := hV
      obtain ⟨w⟩ := hConn v₀ u
      cases w with
      | nil => exact absurd rfl hu
      | cons hstep _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hstep⟩
    have hdeg1 : G.degree v₀ = 1 := by omega
    have he := edgeCard_eq_induce_add_degree G v₀
    have ht := hTree.card_edgeFinset
    have hcongr := edgeCard_congr_fm (G₁ := G.induce {x : K | x ≠ v₀}) rfl
    have hG_card : G.edgeFinset.card + 1 = Fintype.card K := by
      have hcongrG := edgeCard_congr_fm (G₁ := G) rfl
      dsimp only [V] at hcardV
      omega
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hConn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      edgeCard_congr_fm (G₁ := G) rfl]
    exact hG_card

/-- If removing a vertex `v₀` from the diagram graph of a connected skew-symmetric
mutation-`1`-bounded matrix `B` leaves a tree, then `B` is mutation-equivalent to a matrix
whose diagram graph is a tree. -/
theorem exists_tree_of_tree_extension {K : Type*} [Finite K] [DecidableEq K]
    (v₀ : K) {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  cases nonempty_fintype K
  classical
  suffices hmain : ∀ d : ℕ, ∀ B : Matrix K K ℤ,
      Bᵀ = -B → IsMutationOneBounded B → (TauCeti.diagramGraph B).Connected →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree →
      (TauCeti.diagramGraph B).degree v₀ = d →
      ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree by
    exact hmain ((TauCeti.diagramGraph B).degree v₀) B hSkew h1b hConn hTree rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro B hSkew h1b hConn hTree hdeg_eq
    by_cases hd1 : d ≤ 1
    · exact ⟨[], by
        rw [matMutWord_nil]
        exact isTree_of_deg_le_one_extension hConn v₀ hTree (by omega)⟩
    · have hd2 : 2 ≤ (TauCeti.diagramGraph B).degree v₀ := by omega
      have hcard2 : 1 < ((TauCeti.diagramGraph B).neighborFinset v₀).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
      have h2 : ∃ a b : K, a ≠ b ∧ B v₀ a ≠ 0 ∧ B v₀ b ≠ 0 :=
        ⟨a, b, hab,
          (diagramGraph_adj_iff_ne_zero hSkew).mp
            (((TauCeti.diagramGraph B).mem_neighborFinset _ _).mp ha),
          (diagramGraph_adj_iff_ne_zero hSkew).mp
            (((TauCeti.diagramGraph B).mem_neighborFinset _ _).mp hb)⟩
      obtain ⟨m, p, hm1, hp_inj, hp_ne, hp_step, hB0, hBm, hv0_rng⟩ :=
        linear_span_of_tree_extension hSkew h1b v₀ hTree h2
      let V := {x : K // x ≠ v₀}
      let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
      let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
      have hpV_inj : Function.Injective pV := fun x y h ↦ hp_inj (congrArg Subtype.val h)
      have hT_adj : ∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0 :=
        fun x y ↦ diagramGraph_adj_iff_ne_zero hSkew
      have hpV_step : ∀ i : Fin m, T.Adj (pV i.castSucc) (pV i.succ) :=
        fun i ↦ (hT_adj _ _).mpr (hp_step i)
      -- Simply-laced Dynkin structure on T
      let embV : V ↪ K := Function.Embedding.subtype _
      have hBsub_sk : (B.submatrix embV embV)ᵀ = -(B.submatrix embV embV) := by
        ext x y; exact skew_symm_fm hSkew y.val x.val
      have hBsub_1b := isMutationOneBounded_submatrix_emb embV h1b
      have hBsub_G : TauCeti.diagramGraph (B.submatrix embV embV) = T := by
        ext x y
        simp only [T, TauCeti.diagramGraph_adj, SimpleGraph.induce_adj, Matrix.submatrix_apply]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mpr h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mp h1, h2, h3⟩⟩
      have hBsub_tree : (TauCeti.diagramGraph (B.submatrix embV embV)).IsTree := by
        rwa [hBsub_G]
      obtain ⟨t, ht_val, ht_sl, ⟨φ⟩⟩ :=
        exists_dynkin_of_isTree_of_isMutationOneBounded hBsub_sk hBsub_tree hBsub_1b
      have hφ' : T ≃g TauCeti.diagramGraph t.cartanMatrix := by rwa [hBsub_G] at φ
      obtain ⟨hdeg_le, hdeg_uniq, harms⟩ := simplyLaced_dynkin_tree_structure ht_val ht_sl hφ'
      have hdeg_le' : ∀ x : V, ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x ≤ 3 :=
        fun x ↦ by convert hdeg_le x using 1
      have hdeg_uniq' : ∀ x y : V,
          ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x = 3 →
          ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree y = 3 → x = y := by
        intro x y hx hy; exact hdeg_uniq x y (by convert hx using 1) (by convert hy using 1)
      have harms' : ∀ b u₁ u₂ u₃ : V,
          ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₁ →
          ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₂ →
          ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₃ →
          u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
          let T' := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
          let a₁ := armCard T' b u₁
          let a₂ := armCard T' b u₂
          let a₃ := armCard T' b u₃
          ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
          (a₁ + a₂ + a₃ ≤ 7 ∧
            ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
             (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
             (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))) := harms
      -- Reversed path p_rev
      let p_rev : Fin (m + 1) → K := fun i ↦ p ⟨m - i.val, by omega⟩
      have hp_rev_inj : Function.Injective p_rev := fun x y h ↦ by
        have := congrArg Fin.val (hp_inj h); dsimp at this; exact Fin.ext (by omega)
      have hp_rev_ne : ∀ i : Fin (m + 1), p_rev i ≠ v₀ := fun i ↦ hp_ne _
      have hp_rev_step : ∀ i : Fin m, B (p_rev i.castSucc) (p_rev i.succ) ≠ 0 := fun i ↦ by
        change B (p ⟨m - i.castSucc.val, by omega⟩) (p ⟨m - i.succ.val, by omega⟩) ≠ 0
        rw [skew_symm_fm hSkew, neg_ne_zero]
        have h1 : (⟨m - i.succ.val, by omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - i.val, by omega⟩ : Fin m).castSucc := Fin.ext (by dsimp; omega)
        have h2 : (⟨m - i.castSucc.val, by omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - i.val, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hp_step ⟨m - 1 - i.val, by omega⟩
      have hv0_rng_rev : ∀ z : K, B v₀ z ≠ 0 → z ∈ Set.range p_rev := fun z hz ↦ by
        obtain ⟨r, rfl⟩ := hv0_rng z hz
        exact ⟨⟨m - r.val, by omega⟩, congrArg p (Fin.ext (by dsimp; omega))⟩
      -- Helper to recurse after reducing deg(v0) by 1
      have hstep_ih : ∀ (w₁ : List K),
          ((TauCeti.diagramGraph (matMutWord B w₁)).induce {x : K | x ≠ v₀}).IsTree →
          (TauCeti.diagramGraph (matMutWord B w₁)).degree v₀ + 1 =
            (TauCeti.diagramGraph B).degree v₀ →
          ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
        intro w₁ hT₁ hd₁
        obtain ⟨w₂, hw₂⟩ := ih (TauCeti.diagramGraph (matMutWord B w₁) |>.degree v₀) (by omega)
          (matMutWord B w₁) (matMutWord_skew hSkew w₁) (isMutationOneBounded_matMutWord h1b w₁)
          (connected_matMutWord hSkew hConn w₁) hT₁ rfl
        exact ⟨w₁ ++ w₂, by rwa [matMutWord_append]⟩
      -- Case split: is there an interior neighbor of v0 along p?
      by_cases hint : ∃ k : Fin (m + 1), 0 < k.val ∧ k.val < m ∧ B v₀ (p k) ≠ 0
      · -- d >= 3: pick smallest interior index i1 and largest interior index i2
        let S : Finset (Fin (m + 1)) :=
          Finset.univ.filter (fun k ↦ 0 < k.val ∧ k.val < m ∧ B v₀ (p k) ≠ 0)
        have hS_ne : S.Nonempty := by
          obtain ⟨k, hk0, hkm, hBk⟩ := hint
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, hkm, hBk⟩⟩
        let k₁ := S.min' hS_ne
        let k₂ := S.max' hS_ne
        have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hS_ne
        have hk₂_mem : k₂ ∈ S := Finset.max'_mem S hS_ne
        have hk₁_spec := (Finset.mem_filter.mp hk₁_mem).2
        have hk₂_spec := (Finset.mem_filter.mp hk₂_mem).2
        have hk12 : k₁.val ≤ k₂.val := Finset.min'_le S k₂ hk₂_mem
        have hmid1 : ∀ k : Fin (m + 1), 0 < k.val → k.val < k₁.val → B v₀ (p k) = 0 := by
          intro k hk0 hkk; by_contra hne
          have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, by omega, hne⟩
          have := Finset.min'_le S k hmem; change k₁.val ≤ k.val at this; omega
        have hmid2 : ∀ k : Fin (m + 1), k₂.val < k.val → k.val < m → B v₀ (p k) = 0 := by
          intro k hkk hkm; by_contra hne
          have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hkm, hne⟩
          have := Finset.le_max' S k hmem; change k.val ≤ k₂.val at this; omega
        -- Check whether the left arc (0..k1) has any degree-3 vertex
        by_cases hL : (∀ k : Fin (m + 1), 0 < k.val → k.val < k₁.val →
            T.degree (pV k) ≤ 2) ∧
            (∀ x : V, x ∈ treeBranch T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) → T.degree x ≤ 2)
        · obtain ⟨w₁, hT₁, hd₁⟩ := reduce_left_cycle_arc hSkew h1b v₀ hTree hm1 p hp_inj hp_ne
            hp_step hv0_rng hk₁_spec.1 (by omega) hB0 hk₁_spec.2.2
            (fun k hk0 hkk ↦ ⟨hmid1 k hk0 hkk, by convert hL.1 k hk0 hkk using 1⟩)
            (fun x hx ↦ by convert hL.2 x hx using 1)
          exact hstep_ih w₁ hT₁ hd₁
        · -- Unique deg-3 vertex b lies in left arc => right arc (k2..m) has NO deg-3 vertex!
          have hb_left : ∃ b : V, T.degree b = 3 ∧
              ((∃ k : Fin (m + 1), 0 < k.val ∧ k.val < k₁.val ∧ b = pV k) ∨
               b ∈ treeBranch T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩)) := by
            by_contra hno; apply hL; constructor
            · intro k hk0 hkk; have hle := hdeg_le (pV k); by_contra hgt
              exact hno ⟨pV k, by omega, Or.inl ⟨k, hk0, hkk, rfl⟩⟩
            · intro x hx; have hle := hdeg_le x; by_contra hgt
              exact hno ⟨x, by omega, Or.inr hx⟩
          obtain ⟨b, hb3, hb_inL⟩ := hb_left
          have hb_not_R_mid : ∀ r : Fin (m + 1), 0 < r.val → r.val < m - k₂.val →
              T.degree (⟨p_rev r, hp_rev_ne r⟩ : V) ≤ 2 := by
            intro r hr0 hrm; have hle := hdeg_le ⟨p_rev r, hp_rev_ne r⟩; by_contra hgt
            have heq : (⟨p_rev r, hp_rev_ne r⟩ : V) = b := hdeg_uniq _ b (by omega) hb3
            have hidx_gt : k₁.val < m - r.val := by omega
            rcases hb_inL with ⟨k, _, hkk, hbk⟩ | hb_br
            · rw [hbk] at heq
              have := congrArg Fin.val (hpV_inj heq); dsimp at this; omega
            · have hpr_mem : pV ⟨m - r.val, by omega⟩ ∈
                  treeBranch T (pV ⟨0, by omega⟩) (pV ⟨1, by omega⟩) :=
                path_mem_treeBranch_right pV hpV_inj hpV_step ⟨0, by omega⟩ (by dsimp; omega)
                  ⟨m - r.val, by omega⟩ (by dsimp; omega)
              have hpr_b : b ∈ treeBranch T (pV ⟨0, by omega⟩) (pV ⟨1, by omega⟩) := by
                have hsub : pV ⟨m - r.val, by omega⟩ = (⟨p_rev r, hp_rev_ne r⟩ : V) := rfl
                rw [← heq, ← hsub]; exact hpr_mem
              exact treeBranch_adj_disjoint hTree (hpV_step ⟨0, by omega⟩) b hpr_b hb_br
          have hb_not_R_br : ∀ x : V,
              x ∈ treeBranch T ⟨p_rev ⟨1, by omega⟩, hp_rev_ne _⟩
                ⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ → T.degree x ≤ 2 := by
            intro x hx; have hle := hdeg_le x; by_contra hgt
            have heq : x = b := hdeg_uniq x b (by omega) hb3
            rw [heq] at hx
            have hx' : b ∈ treeBranch T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
              have h1 : (⟨p_rev ⟨1, by omega⟩, hp_rev_ne _⟩ : V) = pV ⟨m - 1, by omega⟩ := rfl
              have h2 : (⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ : V) = pV ⟨m, by omega⟩ :=
                Subtype.ext (congrArg p (Fin.ext (by simp)))
              rwa [h1, h2] at hx
            rcases hb_inL with ⟨k, _, hkk, hbk⟩ | hb_br
            · rw [hbk] at hx'
              have hstep_end : T.Adj (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
                have h := hpV_step ⟨m - 1, by omega⟩
                rwa [show (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ from
                  Fin.ext (by dsimp; omega)] at h
              exact treeBranch_adj_disjoint hTree hstep_end (pV k) hx'
                (path_mem_treeBranch_left pV hpV_inj hpV_step ⟨m, by omega⟩ (by dsimp; omega) k
                  (by dsimp; omega))
            · exact path_end_branches_disjoint hTree hm1 pV hpV_inj hpV_step b hb_br hx'
          obtain ⟨w₁, hT₁, hd₁⟩ := reduce_left_cycle_arc hSkew h1b v₀ hTree hm1 p_rev hp_rev_inj
            hp_rev_ne hp_rev_step hv0_rng_rev (by omega : 0 < m - k₂.val) (by omega)
            (by simp only [p_rev, Nat.sub_zero]; exact hBm)
            (by dsimp [p_rev]; rw [show (⟨m - (m - k₂.val), by omega⟩ : Fin (m + 1)) = k₂ from
                  Fin.ext (by dsimp; omega)]; exact hk₂_spec.2.2)
            (fun r hr0 hrm ↦ ⟨hmid2 ⟨m - r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega),
              by convert hb_not_R_mid r hr0 hrm using 1⟩)
            (fun x hx ↦ by convert hb_not_R_br x hx using 1)
          exact hstep_ih w₁ hT₁ hd₁
      · -- d = 2: no interior neighbor of v0 on p
        have hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩ := by
          intro z; constructor
          · intro hz
            obtain ⟨r, rfl⟩ := hv0_rng z hz
            by_cases hr0 : r.val = 0
            · exact Or.inl (congrArg p (Fin.ext hr0))
            · by_cases hrm : r.val = m
              · exact Or.inr (congrArg p (Fin.ext hrm))
              · exact absurd ⟨r, by omega, by omega, hz⟩ hint
          · rintro (rfl | rfl)
            · exact hB0
            · exact hBm
        by_cases hj_ex : ∃ j : Fin (m + 1), 0 < j.val ∧ j.val < m ∧
            ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p j, hp_ne j⟩ = 3
        · obtain ⟨j, hj0, hjm, hb_deg⟩ := hj_ex
          exact exists_tree_of_deg2_branch hSkew h1b hConn v₀ hTree (by omega) p hp_inj hp_ne
            hp_step hv0_adj hdeg_le' hdeg_uniq' harms' j hj0 hjm hb_deg
        · -- No interior vertex has deg 3; left/right end branches are disjoint
          have hmid_all : ∀ k : Fin (m + 1), 0 < k.val → k.val < m →
              B v₀ (p k) = 0 ∧
              ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p k, hp_ne k⟩ ≤ 2 := by
            intro k hk0 hkm
            refine ⟨by by_contra hne; exact hint ⟨k, hk0, hkm, hne⟩, ?_⟩
            have hle : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
                ⟨p k, hp_ne k⟩ ≤ 3 := by convert hdeg_le' (pV k) using 1
            by_contra hgt
            exact hj_ex ⟨k, hk0, hkm, by omega⟩
          by_cases hbr0 : ∀ x : V,
              x ∈ treeBranch T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) → T.degree x ≤ 2
          · obtain ⟨w₁, hT₁, hd₁⟩ := reduce_left_cycle_arc hSkew h1b v₀ hTree hm1 p hp_inj hp_ne
              hp_step hv0_rng (by omega : 0 < m) le_rfl hB0 hBm hmid_all
              (fun x hx ↦ by convert hbr0 x hx using 1)
            exact hstep_ih w₁ hT₁ hd₁
          · have hbr_m : ∀ x : V,
                x ∈ treeBranch T ⟨p_rev ⟨1, by omega⟩, hp_rev_ne _⟩
                  ⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ → T.degree x ≤ 2 := by
              push Not at hbr0
              obtain ⟨b, hb_br, hb_gt⟩ := hbr0
              have hb3 : T.degree b = 3 := by have := hdeg_le b; omega
              intro x hx; have hle := hdeg_le x; by_contra hgt
              have heq : x = b := hdeg_uniq x b (by omega) hb3
              rw [heq] at hx
              have hx' : b ∈ treeBranch T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
                have h1 : (⟨p_rev ⟨1, by omega⟩, hp_rev_ne _⟩ : V) = pV ⟨m - 1, by omega⟩ := rfl
                have h2 : (⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ : V) = pV ⟨m, by omega⟩ :=
                  Subtype.ext (congrArg p (Fin.ext (by simp)))
                rwa [h1, h2] at hx
              exact path_end_branches_disjoint hTree hm1 pV hpV_inj hpV_step b hb_br hx'
            obtain ⟨w₁, hT₁, hd₁⟩ := reduce_left_cycle_arc hSkew h1b v₀ hTree hm1 p_rev hp_rev_inj
              hp_rev_ne hp_rev_step hv0_rng_rev (by omega : 0 < m) le_rfl
              (by simp only [p_rev, Nat.sub_zero]; exact hBm)
              (by simp only [p_rev, Nat.sub_self]; exact hB0)
              (fun r hr0 hrm ↦ hmid_all ⟨m - r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega))
              (fun x hx ↦ by convert hbr_m x hx using 1)
            exact hstep_ih w₁ hT₁ hd₁

/-- Every connected, skew-symmetric, mutation-`1`-bounded integer matrix on a nonempty finite index
type is mutation-equivalent to a matrix whose diagram graph is a tree. -/
theorem exists_tree_of_isMutationOneBounded {K : Type*} [Nonempty K] [Finite K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  cases nonempty_fintype K
  suffices hmain : ∀ (n : ℕ) {K : Type _} [Nonempty K] [Fintype K] [DecidableEq K],
      Fintype.card K = n → ∀ {B : Matrix K K ℤ},
      Bᵀ = -B → IsMutationOneBounded B → (TauCeti.diagramGraph B).Connected →
      ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree by
    exact hmain (Fintype.card K) rfl hSkew h1b hConn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K _ _ _ hcard B hSkew h1b hConn
    classical
    by_cases hn1 : n ≤ 1
    · refine ⟨[], ?_⟩
      rw [matMutWord_nil]
      have hE0 : (TauCeti.diagramGraph B).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; rcases e with ⟨a, b⟩
        have hab := (TauCeti.diagramGraph B).mem_edgeFinset.mp he
        exact hab.ne (Fintype.card_le_one_iff.mp (by omega) a b)
      have hpos : 0 < Fintype.card K := Fintype.card_pos
      exact isTree_of_connected_and_edgeCard hConn (by omega)
    · obtain ⟨v₀, hConn_sub⟩ := exists_noncut_vertex hConn (by omega : 2 ≤ Fintype.card K)
      let V := {x : K // x ≠ v₀}
      let emb : V ↪ K := Function.Embedding.subtype _
      have hV_ne : Nonempty V := hConn_sub.nonempty
      have hcardV : Fintype.card V + 1 = Fintype.card K := by
        have h1 := Fintype.card_subtype_compl (fun x : K ↦ x = v₀)
        simp only [Fintype.card_unique] at h1
        have hpos : 0 < Fintype.card K := Fintype.card_pos
        change Fintype.card {x : K // ¬ x = v₀} + 1 = Fintype.card K; omega
      have hBsub_sk : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
        ext x y; exact skew_symm_fm hSkew y.val x.val
      have hBsub_1b := isMutationOneBounded_submatrix_emb emb h1b
      have hBsub_G : TauCeti.diagramGraph (B.submatrix emb emb) =
          (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀} := by
        ext x y
        simp only [TauCeti.diagramGraph_adj, SimpleGraph.induce_adj, Matrix.submatrix_apply]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mpr h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mp h1, h2, h3⟩⟩
      have hBsub_conn : (TauCeti.diagramGraph (B.submatrix emb emb)).Connected := by
        rwa [hBsub_G]
      obtain ⟨w₀, hw₀⟩ := ih (Fintype.card V) (by omega) rfl hBsub_sk hBsub_1b hBsub_conn
      let w₁ : List K := w₀.map emb
      have hsub_eq : (matMutWord B w₁).submatrix emb emb = matMutWord (B.submatrix emb emb) w₀ :=
        matMutWord_submatrix_emb emb B w₀
      have hTree1 : ((TauCeti.diagramGraph (matMutWord B w₁)).induce {x : K | x ≠ v₀}).IsTree := by
        have hG1 : TauCeti.diagramGraph ((matMutWord B w₁).submatrix emb emb) =
            (TauCeti.diagramGraph (matMutWord B w₁)).induce {x : K | x ≠ v₀} := by
          ext x y
          simp only [TauCeti.diagramGraph_adj, SimpleGraph.induce_adj, Matrix.submatrix_apply]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mpr h1, h2, h3⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨Subtype.coe_ne_coe.mp h1, h2, h3⟩⟩
        rw [← hG1, hsub_eq]; exact hw₀
      obtain ⟨w₂, hw₂⟩ := exists_tree_of_tree_extension v₀ (matMutWord_skew hSkew w₁)
        (isMutationOneBounded_matMutWord h1b w₁) (connected_matMutWord hSkew hConn w₁) hTree1
      exact ⟨w₁ ++ w₂, by rwa [matMutWord_append]⟩

/-- **Forward Direction of Fomin--Zelevinsky Finite-Type Classification**: every connected,
skew-symmetric, mutation-`1`-bounded integer matrix `B` on a nonempty finite index type `K` is
mutation-equivalent (up to relabeling) to a quiver orientation of the Cartan matrix of a valid
simply-laced Dynkin diagram (`A_n`, `D_n`, `E_6`, `E_7`, or `E_8`). -/
theorem exists_dynkin_orientation_of_isMutationOneBounded {K : Type*} [Nonempty K] [Finite K]
    [DecidableEq K] {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected) :
    ∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      ∃ (e : K ≃ Fin t.rank) (w : List K) (B' : Matrix (Fin t.rank) (Fin t.rank) ℤ),
        matMutWord B w = B'.submatrix e e ∧
        B'ᵀ = -B' ∧ (∀ i : Fin t.rank, B' i i = 0) ∧
        ∀ i j : Fin t.rank, i ≠ j → (B' i j).natAbs = (-t.cartanMatrix i j).toNat := by
  cases nonempty_fintype K
  obtain ⟨w, hTree⟩ := exists_tree_of_isMutationOneBounded hSkew h1b hConn
  let B₁ := matMutWord B w
  have hSk₁ : B₁ᵀ = -B₁ := matMutWord_skew hSkew w
  have h1b₁ : IsMutationOneBounded B₁ := isMutationOneBounded_matMutWord h1b w
  obtain ⟨t, ht_val, ht_sl, ⟨φ⟩⟩ := exists_dynkin_of_isTree_of_isMutationOneBounded hSk₁ hTree h1b₁
  let e : K ≃ Fin t.rank := φ.toEquiv
  let B' : Matrix (Fin t.rank) (Fin t.rank) ℤ := B₁.submatrix e.symm e.symm
  have hB₁_eq : B₁ = B'.submatrix e e := by
    ext x y; simp [B', Matrix.submatrix_apply]
  have hSk' : B'ᵀ = -B' := by
    ext i j; exact skew_symm_fm hSk₁ (e.symm j) (e.symm i)
  have hdiag' : ∀ i : Fin t.rank, B' i i = 0 := fun i ↦ skew_diag_fm hSk' i
  have hsym := (TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht_val).mpr ht_sl
  have hC_symm : ∀ a b : Fin t.rank, t.cartanMatrix a b = t.cartanMatrix b a :=
    fun a b ↦ congrFun (congrFun ht_sl.isSymm_cartanMatrix b) a
  refine ⟨t, ht_val, ht_sl, e, w, B', hB₁_eq, hSk', hdiag', fun i j hne ↦ ?_⟩
  have h1 : |B' i j| ≤ 1 := h1b₁ [] (e.symm i) (e.symm j)
  have hB'_ne_iff : B' i j ≠ 0 ↔ t.cartanMatrix i j ≠ 0 := by
    have hφ_adj : (TauCeti.diagramGraph B₁).Adj (e.symm i) (e.symm j) ↔
        (TauCeti.diagramGraph t.cartanMatrix).Adj i j := by
      have h := φ.map_rel_iff (a := e.symm i) (b := e.symm j)
      have hi : φ (e.symm i) = i := e.apply_symm_apply i
      have hj : φ (e.symm j) = j := e.apply_symm_apply j
      rw [hi, hj] at h
      exact h.symm
    rw [diagramGraph_adj_iff_ne_zero hSk₁, TauCeti.diagramGraph_adj] at hφ_adj
    change B₁ (e.symm i) (e.symm j) ≠ 0 ↔ _
    rw [hφ_adj]
    constructor
    · rintro ⟨_, h1, _⟩; exact h1
    · intro h; exact ⟨hne, h, by rw [← hC_symm i j]; exact h⟩
  have hC_ent : t.cartanMatrix i j = 0 ∨ t.cartanMatrix i j = -1 := hsym hne
  rcases hC_ent with h0 | hm1
  · have hB0 : B' i j = 0 := by by_contra hne'; exact (hB'_ne_iff.mp hne') h0
    simp [hB0, h0]
  · have hBne : B' i j ≠ 0 := hB'_ne_iff.mpr (by omega)
    have h1' := abs_le.mp h1
    have : B' i j = 1 ∨ B' i j = -1 := by omega
    rcases this with h | h <;> simp [h, hm1]

end ForwardMain

end PaperLib.ClusterAlgebra
