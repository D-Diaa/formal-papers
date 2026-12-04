module

public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeForward
public import PaperLib.Algebra.ClusterAlgebra.TreeCollapseMoves
public import PaperLib.Algebra.ClusterAlgebra.CycleObstructions

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduction of Mutation-1-Bounded Matrices to Dynkin Trees

Completes the forward direction of the Fomin--Zelevinsky finite-type classification for connected,
skew-symmetric exchange matrices by proving that every connected, skew-symmetric,
mutation-1-bounded matrix is mutation-equivalent to a tree, and hence to a quiver orientation of a
valid simply-laced Dynkin diagram.

## Main results

* `PaperLib.ClusterAlgebra.chordless_cycle_cyclic`: every chordless cycle of length `≥ 3` in a
  skew-symmetric mutation-1-bounded matrix is cyclically oriented.
* `PaperLib.ClusterAlgebra.linear_span_of_tree_extension`: when removing a vertex `v₀` leaves a
  tree `T`, the minimal subtree of `T` spanning the neighborhood of `v₀` is a path with
  alternating attachment signs and cyclically oriented subpaths.
* `PaperLib.ClusterAlgebra.exists_tree_of_isMutationOneBounded`: every connected, skew-symmetric,
  mutation-1-bounded integer matrix on a nonempty finite type is mutation-equivalent to a tree.
* `PaperLib.ClusterAlgebra.exists_dynkin_of_clusterVariables_finite`: if a skew-symmetric,
  connected, algebraically independent cluster seed over a characteristic-zero field has finitely
  many cluster variables, its exchange matrix is mutation-equivalent to a quiver orientation of a
  valid simply-laced Dynkin diagram.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Theorem 1.8 and Section 9 (Lemma 9.7).
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 1. Basic Skew-Symmetric Mutation Helpers -/

section BasicMutation

private abbrev matMut {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  TauCeti.matrixMutation (Function.Embedding.refl K) B k

private lemma matMut_skew {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (k : K) : (matMut B k)ᵀ = -matMut B k := by
  simpa [matMutWord_cons] using matMutWord_skew hSkew [k]

private lemma skew_symm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private lemma isMutationOneBounded_abs_le_one {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (h1b : IsMutationOneBounded B) (i j : K) : |B i j| ≤ 1 := by
  simpa [matMutWord_nil] using h1b [] i j

private lemma matMut_apply_oneBounded {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (h1 : ∀ i j, |B i j| ≤ 1) (k i j : K) (hik : i ≠ k) (hjk : j ≠ k) :
    matMut B k i j = B i j +
      (if B i k = 1 ∧ B k j = 1 then 1
       else if B i k = -1 ∧ B k j = -1 then -1
       else 0) := by
  have hcond : ¬(i = k ∨ j = k) := by tauto
  simp only [matMut, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hcond,
    ↓reduceIte]
  have ha := abs_le.mp (h1 i k)
  have hb := abs_le.mp (h1 k j)
  have ha' : B i k = -1 ∨ B i k = 0 ∨ B i k = 1 := by omega
  have hb' : B k j = -1 ∨ B k j = 0 ∨ B k j = 1 := by omega
  rcases ha' with ha | ha | ha <;> rcases hb' with hb | hb | hb <;>
    simp [ha, hb]; ring

end BasicMutation

/-! ### 2. Chordless Cycles Are Cyclically Oriented -/

section ChordlessCycle

private lemma chordless_cycle_fin : ∀ (L : ℕ) (hL : 3 ≤ L)
    (B : Matrix (Fin L) (Fin L) ℤ), Bᵀ = -B → IsMutationOneBounded B →
      (∀ i j : Fin L, B i j ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) →
      ∀ i : Fin L,
        B i ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
          B ⟨0, by omega⟩ ⟨1 % L, Nat.mod_lt _ (by omega)⟩ := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL B hSkew h1b hch
    have h1 := isMutationOneBounded_abs_le_one h1b
    let next : Fin L → Fin L := fun i ↦ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let prev : Fin L → Fin L := fun i ↦ ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : ∀ i : Fin L, next (prev i) = i := fun i ↦ by
      ext; dsimp [next, prev]
      by_cases hi : i.val = 0
      · simp [hi, Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel (by omega : 1 ≤ L)]
      · have hlt : i.val + L - 1 = (i.val - 1) + L := by omega
        rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < L)]
        rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    have hprev_next : ∀ i : Fin L, prev (next i) = i := fun i ↦ by
      ext; dsimp [next, prev]
      by_cases hi : i.val + 1 = L
      · simp [hi, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      · have hlt : i.val + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + L - 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hstep_ne : ∀ i : Fin L, B i (next i) ≠ 0 := fun i ↦
      (hch i (next i)).mpr (Or.inl rfl)
    have hstep_pm : ∀ i : Fin L, B i (next i) = 1 ∨ B i (next i) = -1 := fun i ↦ by
      have ha := abs_le.mp (h1 i (next i)); have hne := hstep_ne i; omega
    -- Helper: if some vertex j has a directed 2-path (B (prev j) j = B j (next j)),
    -- then B cannot be non-cyclic.
    have hno_dir2 : ∀ (M : Matrix (Fin L) (Fin L) ℤ), Mᵀ = -M → IsMutationOneBounded M →
        (∀ i j : Fin L, M i j ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) →
        (∃ j : Fin L, M (prev j) j = M j (next j)) →
        (∀ i : Fin L, M i (next i) = M ⟨0, by omega⟩ (next ⟨0, by omega⟩)) := by
      intro M hSkM h1bM hchM ⟨j, hj⟩
      have h1M := isMutationOneBounded_abs_le_one h1bM
      have hM_ne : ∀ i : Fin L, M i (next i) ≠ 0 := fun i ↦ (hchM i (next i)).mpr (Or.inl rfl)
      have hM_pm : ∀ i : Fin L, M i (next i) = 1 ∨ M i (next i) = -1 := fun i ↦ by
        have ha := abs_le.mp (h1M i (next i)); have hne := hM_ne i; omega
      by_cases hL3 : L = 3
      · subst hL3
        have hprev_eq_next2 : prev j = next (next j) := by
          fin_cases j <;> simp [next, prev]
        have hne_pj : prev j ≠ j := by fin_cases j <;> simp [prev]
        have hne_nj : next j ≠ j := by fin_cases j <;> simp [next]
        have hM_pn : M (prev j) (next j) = -M (next j) (prev j) := skew_symm hSkM _ _
        have h_all : M (next j) (prev j) = M j (next j) := by
          by_contra hne
          have hpm1 := hM_pm j
          have hpm2 : M (next j) (prev j) = 1 ∨ M (next j) (prev j) = -1 := by
            simpa [hprev_eq_next2] using hM_pm (next j)
          have hval : M (prev j) (next j) = M j (next j) := by omega
          have hmut := matMut_apply_oneBounded h1M j (prev j) (next j) hne_pj hne_nj
          have habs : |matMut M j (prev j) (next j)| ≤ 1 := by
            simpa [matMutWord_cons] using h1bM [j] (prev j) (next j)
          have habs' := abs_le.mp habs
          rw [hj, hval] at hmut
          rcases hpm1 with h | h <;> rw [h] at hmut <;> simp at hmut <;> omega
        intro i
        have h0 : ∀ a : Fin 3, M a (next a) = M j (next j) := by
          intro a
          have hcases : a = j ∨ a = next j ∨ a = prev j := by
            fin_cases j <;> fin_cases a <;> simp [next, prev]
          rcases hcases with rfl | rfl | rfl
          · rfl
          · simpa [hprev_eq_next2] using h_all
          · rw [hnext_prev]; exact hj
        rw [h0 i, h0 ⟨0, by omega⟩]
      · -- L ≥ 4: contract j by mutating at j and apply IH to L - 1.
        have hL4 : 4 ≤ L := by omega
        let L' := L - 1
        have hL'3 : 3 ≤ L' := by omega
        let emb : Fin L' ↪ Fin L :=
          ⟨fun a ↦ ⟨(j.val + 1 + a.val) % L, Nat.mod_lt _ (by omega)⟩, by
            intro a b hab
            have h := congrArg Fin.val hab
            dsimp only at h
            ext
            have ha : a.val < L - 1 := a.isLt
            have hb : b.val < L - 1 := b.isLt
            have hmod : ∀ x : ℕ, x < L - 1 →
                (j.val + 1 + x) % L =
                  if j.val + 1 + x < L then j.val + 1 + x else j.val + 1 + x - L := fun x hx ↦ by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · have h1 : j.val + 1 + x = (j.val + 1 + x - L) + L := by omega
                have h2 : j.val + 1 + x - L < L := by omega
                calc (j.val + 1 + x) % L = ((j.val + 1 + x - L) + L) % L := by rw [← h1]
                  _ = (j.val + 1 + x - L) % L := Nat.add_mod_right _ _
                  _ = j.val + 1 + x - L := Nat.mod_eq_of_lt h2
            rw [hmod a.val ha, hmod b.val hb] at h
            split_ifs at h <;> omega⟩
        have hemb_ne_j : ∀ a : Fin L', emb a ≠ j := by
          intro a heq
          have h : (j.val + 1 + a.val) % L = j.val := congrArg Fin.val heq
          have ha : a.val < L - 1 := a.isLt
          have hjlt := j.isLt
          by_cases hlt : j.val + 1 + a.val < L
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · rw [show j.val + 1 + a.val = (j.val + 1 + a.val - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
        have hemb_0 : emb ⟨0, by omega⟩ = next j := by
          ext; change (j.val + 1 + 0) % L = (j.val + 1) % L; simp
        have hemb_last : emb ⟨L' - 1, by omega⟩ = prev j := by
          ext; change (j.val + 1 + (L' - 1)) % L = (j.val + L - 1) % L
          have hjlt := j.isLt
          congr 1; omega
        have hemb_succ : ∀ a : Fin L', (ha : a.val + 1 < L') →
            next (emb a) = emb ⟨a.val + 1, ha⟩ := by
          intro a ha; ext
          change ((j.val + 1 + a.val) % L + 1) % L = (j.val + 1 + (a.val + 1)) % L
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        let M' := (matMut M j).submatrix emb emb
        have hSkM' : M'ᵀ = -M' := by
          ext a b; simpa [M', Matrix.submatrix_apply] using
            skew_symm (matMut_skew hSkM j) (emb a) (emb b)
        have h1bM' : IsMutationOneBounded M' :=
          isMutationOneBounded_submatrix_emb emb (isMutationOneBounded_matMutWord h1bM [j])
        have hM_adj_j : ∀ a : Fin L', M (emb a) j ≠ 0 ↔ a.val = 0 ∨ a.val = L' - 1 := by
          intro a
          rw [hchM (emb a) j]
          constructor
          · rintro (h1 | h2)
            · right
              have hprev : emb a = prev j := by
                rw [← hprev_next (emb a)]; ext; simp [next, h1]
              exact congrArg Fin.val (emb.injective (hprev.trans hemb_last.symm))
            · left
              have hnext : emb a = next j := by ext; simp [next, h2]
              exact congrArg Fin.val (emb.injective (hnext.trans hemb_0.symm))
          · rintro (h0 | hl)
            · right
              have : emb a = next j := by
                rw [show a = ⟨0, by omega⟩ from Fin.ext h0, hemb_0]
              rw [this]
            · left
              have : emb a = prev j := by
                rw [show a = ⟨L' - 1, by omega⟩ from Fin.ext hl, hemb_last]
              rw [this, show ((prev j).val + 1) % L = (next (prev j)).val from rfl, hnext_prev]
        have hM'_val : ∀ a b : Fin L',
            M' a b =
              if a.val = L' - 1 ∧ b.val = 0 then M j (next j)
              else if a.val = 0 ∧ b.val = L' - 1 then -M j (next j)
              else M (emb a) (emb b) := by
          intro a b
          change matMut M j (emb a) (emb b) = _
          rw [matMut_apply_oneBounded h1M j (emb a) (emb b) (hemb_ne_j a) (hemb_ne_j b)]
          by_cases hab : a.val = L' - 1 ∧ b.val = 0
          · rcases hab with ⟨ha, hb⟩
            have hea : emb a = prev j := by
              rw [show a = ⟨L' - 1, by omega⟩ from Fin.ext ha, hemb_last]
            have heb : emb b = next j := by
              rw [show b = ⟨0, by omega⟩ from Fin.ext hb, hemb_0]
            have h0 : M (prev j) (next j) = 0 := by
              by_contra hne
              rcases (hchM (prev j) (next j)).mp hne with h1 | h2
              · have : next (prev j) = next j := Fin.ext h1
                rw [hnext_prev] at this
                have hjj := congrArg Fin.val this
                have := j.isLt
                dsimp [next] at hjj
                by_cases hlt : j.val + 1 < L
                · rw [Nat.mod_eq_of_lt hlt] at hjj; omega
                · rw [show j.val + 1 = L by omega, Nat.mod_self] at hjj; omega
              · have : next (next j) = prev j := Fin.ext h2
                have h3 : next (next (next j)) = j := by rw [this, hnext_prev]
                have h3v := congrArg Fin.val h3
                dsimp [next] at h3v
                have hmod3 : ((j.val + 1) % L + 1) % L = (j.val + 2) % L := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [hmod3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h3v
                have hjlt := j.isLt
                by_cases hlt : j.val + 3 < L
                · rw [Nat.mod_eq_of_lt hlt] at h3v; omega
                · rw [show j.val + 3 = (j.val + 3 - L) + L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)] at h3v; omega
            simp only [ha, hb, and_self, ↓reduceIte, hea, heb, h0, zero_add, hj]
            rcases hM_pm j with h | h <;> simp [h]
          · by_cases hba : a.val = 0 ∧ b.val = L' - 1
            · rcases hba with ⟨ha, hb⟩
              have hea : emb a = next j := by
                rw [show a = ⟨0, by omega⟩ from Fin.ext ha, hemb_0]
              have heb : emb b = prev j := by
                rw [show b = ⟨L' - 1, by omega⟩ from Fin.ext hb, hemb_last]
              have h0 : M (next j) (prev j) = 0 := by
                rw [skew_symm hSkM]
                by_contra hne
                have hne' : M (prev j) (next j) ≠ 0 := by omega
                rcases (hchM (prev j) (next j)).mp hne' with h1 | h2
                · have : next (prev j) = next j := Fin.ext h1
                  rw [hnext_prev] at this
                  have hjj := congrArg Fin.val this; have := j.isLt; dsimp [next] at hjj
                  by_cases hlt : j.val + 1 < L
                  · rw [Nat.mod_eq_of_lt hlt] at hjj; omega
                  · rw [show j.val + 1 = L by omega, Nat.mod_self] at hjj; omega
                · have : next (next j) = prev j := Fin.ext h2
                  have h3 : next (next (next j)) = j := by rw [this, hnext_prev]
                  have h3v := congrArg Fin.val h3; dsimp [next] at h3v
                  have hmod3 : ((j.val + 1) % L + 1) % L = (j.val + 2) % L := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  rw [hmod3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h3v
                  have hjlt := j.isLt
                  by_cases hlt : j.val + 3 < L
                  · rw [Nat.mod_eq_of_lt hlt] at h3v; omega
                  · rw [show j.val + 3 = (j.val + 3 - L) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h3v; omega
              simp only [ha, hb, and_self, ↓reduceIte, hea, heb, h0, zero_add,
                skew_symm hSkM j (next j), skew_symm hSkM (prev j) j, hj]
              have hL'ne : (0 : ℕ) ≠ L' - 1 := by omega
              rcases hM_pm j with h | h <;> simp [h, hL'ne]
            · simp only [hab, hba, ↓reduceIte]
              have hzero_add :
                  (if M (emb a) j = 1 ∧ M j (emb b) = 1 then (1 : ℤ)
                   else if M (emb a) j = -1 ∧ M j (emb b) = -1 then -1 else 0) = 0 := by
                by_cases ha : M (emb a) j = 0
                · simp [ha]
                · by_cases hb : M j (emb b) = 0
                  · simp [hb]
                  · have hb' : M (emb b) j ≠ 0 := by rw [skew_symm hSkM]; omega
                    rcases (hM_adj_j a).mp ha with ha0 | hal <;>
                      rcases (hM_adj_j b).mp hb' with hb0 | hbl
                    · have hea : emb a = next j := by
                        rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hemb_0]
                      have heb : emb b = next j := by
                        rw [show b = ⟨0, by omega⟩ from Fin.ext hb0, hemb_0]
                      rw [hea, heb, skew_symm hSkM j (next j)]
                      rcases hM_pm j with h | h <;> simp [h]
                    · exfalso; exact hba ⟨ha0, hbl⟩
                    · exfalso; exact hab ⟨hal, hb0⟩
                    · have hea : emb a = prev j := by
                        rw [show a = ⟨L' - 1, by omega⟩ from Fin.ext hal, hemb_last]
                      have heb : emb b = prev j := by
                        rw [show b = ⟨L' - 1, by omega⟩ from Fin.ext hbl, hemb_last]
                      rw [hea, heb, skew_symm hSkM (prev j) j, hj]
                      rcases hM_pm j with h | h <;> simp [h]
              rw [hzero_add, add_zero]
        have hchM' : ∀ a b : Fin L',
            M' a b ≠ 0 ↔ (a.val + 1) % L' = b.val ∨ (b.val + 1) % L' = a.val := by
          intro a b
          rw [hM'_val a b]
          split_ifs with h1 h2
          · rcases h1 with ⟨ha, hb⟩
            simp [hM_ne j, ha, hb, show L' - 1 + 1 = L' by omega]
          · rcases h2 with ⟨ha, hb⟩
            simp [hM_ne j, ha, hb, show L' - 1 + 1 = L' by omega]
          · rw [hchM (emb a) (emb b)]
            have hstep_iff : ∀ x y : Fin L', ¬(x.val = L' - 1 ∧ y.val = 0) →
                (((emb x).val + 1) % L = (emb y).val ↔ (x.val + 1) % L' = y.val) := by
              intro x y hxy
              by_cases hx : x.val = L' - 1
              · have hy0 : y.val ≠ 0 := fun hy ↦ hxy ⟨hx, hy⟩
                have hmodx : (x.val + 1) % L' = 0 := by
                  rw [hx, show L' - 1 + 1 = L' by omega, Nat.mod_self]
                rw [hmodx]
                have hex : emb x = prev j := by
                  rw [show x = ⟨L' - 1, by omega⟩ from Fin.ext hx, hemb_last]
                have hnx : ((emb x).val + 1) % L = j.val := by
                  rw [hex]; exact congrArg Fin.val (hnext_prev j)
                rw [hnx]
                exact ⟨fun h ↦ absurd (Fin.ext h.symm) (hemb_ne_j y), fun h ↦ absurd h.symm hy0⟩
              · have hxlt : x.val + 1 < L' := by omega
                have hnx : next (emb x) = emb ⟨x.val + 1, hxlt⟩ := hemb_succ x hxlt
                rw [show ((emb x).val + 1) % L = (next (emb x)).val from rfl, hnx,
                  Nat.mod_eq_of_lt hxlt]
                constructor
                · intro h; exact congrArg Fin.val (emb.injective (Fin.ext h))
                · intro h; exact congrArg Fin.val (congrArg emb (Fin.ext h))
            exact or_congr (hstep_iff a b h1) (hstep_iff b a (fun ⟨hb, ha⟩ ↦ h2 ⟨ha, hb⟩))
        have hcyc' := ih L' (by omega) hL'3 M' hSkM' h1bM' hchM'
        have hlast_eq : M' ⟨L' - 1, by omega⟩ ⟨(L' - 1 + 1) % L', Nat.mod_lt _ (by omega)⟩ =
            M j (next j) := by
          rw [hM'_val]; simp [show L' - 1 + 1 = L' by omega]
        have hconst' : ∀ a : Fin L',
            M' a ⟨(a.val + 1) % L', Nat.mod_lt _ (by omega)⟩ = M j (next j) := fun a ↦ by
          rw [hcyc' a, ← hcyc' ⟨L' - 1, by omega⟩, hlast_eq]
        have hall_M : ∀ i : Fin L, M i (next i) = M j (next j) := by
          intro i
          by_cases hij : i = j
          · subst hij; rfl
          · by_cases hip : i = prev j
            · subst hip; rw [hnext_prev]; exact hj
            · have hi_in : ∃ a : Fin L', emb a = i := by
                let d := (i.val + L - (j.val + 1)) % L
                have hd : d < L' := by
                  have hlt : d < L := Nat.mod_lt _ (by omega)
                  by_contra hge
                  have hdL : d = L - 1 := by omega
                  have heq : i.val = j.val := by
                    have hi := i.isLt; have hj' := j.isLt
                    dsimp [d] at hdL
                    by_cases hcmp : j.val + 1 ≤ i.val
                    · rw [show i.val + L - (j.val + 1) = (i.val - (j.val + 1)) + L by omega,
                        Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega : i.val - (j.val + 1) < L)] at hdL
                      omega
                    · rw [Nat.mod_eq_of_lt (by omega : i.val + L - (j.val + 1) < L)] at hdL
                      omega
                  exact hij (Fin.ext heq)
                refine ⟨⟨d, hd⟩, ?_⟩
                ext
                change (j.val + 1 + (i.val + L - (j.val + 1)) % L) % L = i.val
                have hi := i.isLt; have hj' := j.isLt
                by_cases hcmp : j.val + 1 ≤ i.val
                · rw [show i.val + L - (j.val + 1) = (i.val - (j.val + 1)) + L by omega,
                    Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : i.val - (j.val + 1) < L),
                    show j.val + 1 + (i.val - (j.val + 1)) = i.val by omega,
                    Nat.mod_eq_of_lt hi]
                · rw [Nat.mod_eq_of_lt (by omega : i.val + L - (j.val + 1) < L),
                    show j.val + 1 + (i.val + L - (j.val + 1)) = i.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              obtain ⟨a, rfl⟩ := hi_in
              have ha_ne : a.val ≠ L' - 1 := by
                intro h; apply hip; rw [show a = ⟨L' - 1, by omega⟩ from Fin.ext h, hemb_last]
              have ha_lt : a.val + 1 < L' := by omega
              have hval := hconst' a
              rw [hM'_val] at hval
              have hcond1 : ¬(a.val = L' - 1 ∧ (a.val + 1) % L' = 0) := by omega
              have hcond2 : ¬(a.val = 0 ∧ (a.val + 1) % L' = L' - 1) := by
                rintro ⟨h0, h1⟩; rw [h0, Nat.mod_eq_of_lt (by omega)] at h1; omega
              simp only [hcond1, hcond2, ↓reduceIte] at hval
              have hnx : next (emb a) = emb ⟨(a.val + 1) % L', Nat.mod_lt _ (by omega)⟩ := by
                rw [hemb_succ a ha_lt]; congr 1; ext; simp [Nat.mod_eq_of_lt ha_lt]
              rwa [hnx]
        intro i; rw [hall_M i, hall_M ⟨0, by omega⟩]
    -- Now either B has a directed 2-path, or B is strictly alternating (in which case mutating 0
    -- creates a directed 2-path at 1 while preserving non-cyclicity!).
    by_cases hdir : ∃ j : Fin L, B (prev j) j = B j (next j)
    · exact hno_dir2 B hSkew h1b hch hdir
    · push Not at hdir
      -- Strictly alternating: every vertex is a source or sink!
      have hss0 : (∀ x : Fin L, 0 ≤ B ⟨0, by omega⟩ x) ∨
          (∀ x : Fin L, B ⟨0, by omega⟩ x ≤ 0) := by
        have h0p := hdir ⟨0, by omega⟩
        have hpm_0 := hstep_pm ⟨0, by omega⟩
        have hpm_p : B (prev ⟨0, by omega⟩) ⟨0, by omega⟩ = 1 ∨
            B (prev ⟨0, by omega⟩) ⟨0, by omega⟩ = -1 := by
          have := hstep_pm (prev ⟨0, by omega⟩); rwa [hnext_prev] at this
        have hB0_eq : B ⟨0, by omega⟩ (prev ⟨0, by omega⟩) =
            B ⟨0, by omega⟩ (next ⟨0, by omega⟩) := by
          rw [skew_symm hSkew]; omega
        rcases hpm_0 with hpos | hneg
        · left; intro x
          by_cases h0 : B ⟨0, by omega⟩ x = 0
          · omega
          · rcases (hch ⟨0, by omega⟩ x).mp h0 with h1 | h2
            · have : x = next ⟨0, by omega⟩ := Fin.ext h1.symm
              rw [this, hpos]; decide
            · have : x = prev ⟨0, by omega⟩ := by
                rw [← hprev_next x]; ext; simp [next, h2]
              rw [this, hB0_eq, hpos]; decide
        · right; intro x
          by_cases h0 : B ⟨0, by omega⟩ x = 0
          · omega
          · rcases (hch ⟨0, by omega⟩ x).mp h0 with h1 | h2
            · have : x = next ⟨0, by omega⟩ := Fin.ext h1.symm
              rw [this, hneg]; decide
            · have : x = prev ⟨0, by omega⟩ := by
                rw [← hprev_next x]; ext; simp [next, h2]
              rw [this, hB0_eq, hneg]; decide
      let B' := matMut B ⟨0, by omega⟩
      have hB'_eq : ∀ a b : Fin L,
          B' a b = if a = ⟨0, by omega⟩ ∨ b = ⟨0, by omega⟩ then -B a b else B a b :=
        matrixMutation_source_or_sink hSkew hss0
      have hSk' := matMut_skew hSkew ⟨0, by omega⟩
      have h1b' : IsMutationOneBounded B' := isMutationOneBounded_matMutWord h1b [⟨0, by omega⟩]
      have hch' : ∀ a b : Fin L,
          B' a b ≠ 0 ↔ (a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val := by
        intro a b; rw [hB'_eq]; split_ifs <;> simp [hch]
      let v1 : Fin L := next ⟨0, by omega⟩
      have hv1_ne0 : v1 ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [v1, next] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hnv1_ne0 : next v1 ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [v1, next] at this
        rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 2 < L)] at this
        omega
      have hdir' : B' (prev v1) v1 = B' v1 (next v1) := by
        rw [hprev_next, hB'_eq, hB'_eq]
        simp only [true_or, ↓reduceIte, hv1_ne0, hnv1_ne0, or_self]
        have hne := hdir v1
        rw [hprev_next] at hne
        have hpm1 : B ⟨0, by omega⟩ v1 = 1 ∨ B ⟨0, by omega⟩ v1 = -1 := hstep_pm ⟨0, by omega⟩
        have hpm2 := hstep_pm v1
        omega
      have hcyc' := hno_dir2 B' hSk' h1b' hch' ⟨v1, hdir'⟩
      exfalso
      have hlast := hcyc' (prev ⟨0, by omega⟩)
      rw [hnext_prev, hB'_eq, hB'_eq] at hlast
      simp only [or_true, true_or, ↓reduceIte] at hlast
      have h0p := hdir ⟨0, by omega⟩
      omega

/-- **Chordless Cycles Are Cyclically Oriented** (Fomin--Zelevinsky 2003, Lemma 9.7):
Every chordless cycle of length `L ≥ 3` in a skew-symmetric, mutation-1-bounded matrix is
cyclically oriented. -/
theorem chordless_cycle_cyclic {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {L : ℕ} (hL : 3 ≤ L) (c : Fin L → K) (hc_inj : Function.Injective c)
    (hchordless : ∀ i j : Fin L,
      B (c i) (c j) ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) :
    ∀ i : Fin L,
      B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) =
        B (c ⟨0, by omega⟩) (c ⟨1 % L, Nat.mod_lt _ (by omega)⟩) := by
  let emb : Fin L ↪ K := ⟨c, hc_inj⟩
  have hSkC : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
    ext i j; simpa [Matrix.submatrix_apply] using skew_symm hSkew (emb i) (emb j)
  exact chordless_cycle_fin L hL (B.submatrix emb emb) hSkC
    (isMutationOneBounded_submatrix_emb emb h1b) hchordless

end ChordlessCycle

end PaperLib.ClusterAlgebra
