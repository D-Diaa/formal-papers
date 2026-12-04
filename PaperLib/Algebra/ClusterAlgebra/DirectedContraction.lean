module

public import PaperLib.Algebra.ClusterAlgebra.TreeMutationReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Degree-2 Path Contraction and Cycle Obstructions

This module establishes the directed degree-2 path contraction reduction for skew-symmetric,
mutation-1-bounded exchange matrices and uses it to rule out two infinite families of forbidden
induced submatrices:

* `PaperLib.ClusterAlgebra.contract_directed_deg2` and `contract_directed_path`: mutating along
  a directed degree-2 path contracts it to a single directed edge while preserving skew-symmetry,
  mutation-1-boundedness, and all other matrix entries.
* `PaperLib.ClusterAlgebra.not_isMutationOneBounded_three_cycle_fan`: three internally disjoint
  cyclically oriented cycles sharing a common directed edge cannot be mutation-1-bounded.
* `PaperLib.ClusterAlgebra.not_isMutationOneBounded_C_ge7_leaves_0_3`: a cyclically oriented
  cycle of length `L ≥ 7` with leaves attached at vertices at distance `3` cannot be
  mutation-1-bounded.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Section 9 (Lemmas 9.6–9.8 and Proposition 9.3).
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 1. Negation and Directed Degree-2 Contraction -/

section Contraction

private abbrev matMut' {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  TauCeti.matrixMutation (Function.Embedding.refl K) B k

private lemma skew_symm' {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private lemma posPart_neg_int (a : ℤ) : (-a)⁺ = a⁻ := by
  simp only [posPart_def, negPart_def]

private lemma negPart_neg_int (a : ℤ) : (-a)⁻ = a⁺ := by
  simp only [posPart_def, negPart_def, neg_neg]

private lemma matMut_neg {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K) :
    matMut' (-B) k = -(matMut' B k) := by
  ext i j
  simp only [matMut', TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
    Matrix.neg_apply]
  split_ifs
  · rfl
  · rw [posPart_neg_int, posPart_neg_int, negPart_neg_int, negPart_neg_int]
    ring

private lemma matMutWord_neg {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (w : List K) :
    matMutWord (-B) w = -(matMutWord B w) := by
  induction w generalizing B with
  | nil => simp [matMutWord_nil]
  | cons k ws ih =>
    simp only [matMutWord_cons]
    have hstep : TauCeti.matrixMutation (Function.Embedding.refl K) (-B) k =
        -(TauCeti.matrixMutation (Function.Embedding.refl K) B k) := matMut_neg B k
    rw [hstep, ih]

private lemma isMutationOneBounded_neg_dc {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (h1b : IsMutationOneBounded B) : IsMutationOneBounded (-B) := by
  intro w i j
  rw [matMutWord_neg, Matrix.neg_apply, abs_neg]
  exact h1b w i j

/-- Mutating a degree-2 vertex `w` on a directed 2-path `x -> w -> y` (with `B x w = B w y = σ`,
`B x y = 0`) and restricting to `{z // z ≠ w}` contracts `w` into a single edge `B' x y = σ`
leaving all other entries unchanged. -/
theorem contract_directed_deg2 {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {x w y : K} (hxw : x ≠ w) (hwy : w ≠ y)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hB_xw : B x w = σ) (hB_wy : B w y = σ) (hB_xy : B x y = 0)
    (hw_adj : ∀ z : K, B w z ≠ 0 → z = x ∨ z = y) :
    let B' : Matrix {z : K // z ≠ w} {z : K // z ≠ w} ℤ :=
      (TauCeti.matrixMutation (Function.Embedding.refl K) B w).submatrix Subtype.val Subtype.val
    B'ᵀ = -B' ∧ IsMutationOneBounded B' ∧
      B' ⟨x, hxw⟩ ⟨y, hwy.symm⟩ = σ ∧
      ∀ a b : {z : K // z ≠ w},
        ¬((a.val = x ∧ b.val = y) ∨ (a.val = y ∧ b.val = x)) → B' a b = B a.val b.val := by
  intro B'
  have hSkW : (matMut' B w)ᵀ = -(matMut' B w) := by
    simpa [matMutWord_cons] using matMutWord_skew hSkew [w]
  have hSk' : B'ᵀ = -B' := by
    ext a b; simpa [B', Matrix.submatrix_apply] using skew_symm' hSkW a.val b.val
  have h1bW : IsMutationOneBounded (matMut' B w) := isMutationOneBounded_matMutWord h1b [w]
  have h1b' : IsMutationOneBounded B' :=
    isMutationOneBounded_submatrix_emb ⟨Subtype.val, Subtype.val_injective⟩ h1bW
  have hB_wx : B w x = -σ := by rw [skew_symm' hSkew, hB_xw]
  have hB_yw : B y w = -σ := by rw [skew_symm' hSkew, hB_wy]
  have hxy' : B' ⟨x, hxw⟩ ⟨y, hwy.symm⟩ = σ := by
    simp only [B', Matrix.submatrix_apply, TauCeti.matrixMutation_apply,
      Function.Embedding.refl_apply, hxw, hwy.symm, or_self, ↓reduceIte, hB_xy, hB_xw, hB_wy]
    rcases hσ with rfl | rfl <;> decide
  refine ⟨hSk', h1b', hxy', fun a b hne ↦ ?_⟩
  simp only [B', Matrix.submatrix_apply, TauCeti.matrixMutation_apply,
    Function.Embedding.refl_apply, a.2, b.2, or_self, ↓reduceIte]
  by_cases ha : B a.val w = 0
  · simp [ha]
  · by_cases hb : B w b.val = 0
    · simp [hb]
    · have hwa : B w a.val ≠ 0 := by rw [skew_symm' hSkew]; omega
      rcases hw_adj a.val hwa with hax | hay <;> rcases hw_adj b.val hb with hbx | hby
      · rw [hax, hbx, hB_xw, hB_wx]
        rcases hσ with rfl | rfl <;> simp
      · exact absurd (Or.inl ⟨hax, hby⟩) hne
      · exact absurd (Or.inr ⟨hay, hbx⟩) hne
      · rw [hay, hby, hB_yw, hB_wy]
        rcases hσ with rfl | rfl <;> simp

/-- Inductively contract a directed degree-2 path `x -> q 0 -> ... -> q m` (`m` contractions on
`q 0, ..., q (m - 1)`), yielding a skew-symmetric, mutation-1-bounded matrix on the remaining
vertices where `B' x (q m) = σ` and all other entries are preserved. -/
theorem contract_directed_path {K : Type*} [DecidableEq K] :
    ∀ (m : ℕ) {B : Matrix K K ℤ},
      Bᵀ = -B → IsMutationOneBounded B →
      ∀ (x : K) (q : Fin (m + 1) → K)
        (hq_inj : Function.Injective q) (hqx : ∀ i : Fin (m + 1), q i ≠ x),
        ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) →
        B x (q ⟨0, by omega⟩) = σ →
        (∀ i : Fin m, B (q i.castSucc) (q i.succ) = σ) →
        (∀ i : Fin m, B x (q i.succ) = 0) →
        (∀ i : Fin m, ∀ z : K, B (q i.castSucc) z ≠ 0 →
          z = (if h : 0 < i.val then q ⟨i.val - 1, by omega⟩ else x) ∨ z = q i.succ) →
        ∃ B' : Matrix {z : K // ∀ i : Fin m, z ≠ q i.castSucc}
            {z : K // ∀ i : Fin m, z ≠ q i.castSucc} ℤ,
          B'ᵀ = -B' ∧ IsMutationOneBounded B' ∧
          B' ⟨x, fun i ↦ (hqx i.castSucc).symm⟩
             ⟨q ⟨m, by omega⟩, fun i ↦ hq_inj.ne (by
                intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩ = σ ∧
          ∀ a b : {z : K // ∀ i : Fin m, z ≠ q i.castSucc},
            ¬((a.val = x ∧ b.val = q ⟨m, by omega⟩) ∨
              (a.val = q ⟨m, by omega⟩ ∧ b.val = x)) →
            B' a b = B a.val b.val := by
  intro m
  induction m generalizing K with
  | zero =>
    intro B hSkew h1b x q _ hqx σ _ hBx0 _ _ _
    refine ⟨B.submatrix Subtype.val Subtype.val, ?_, ?_, ?_, fun a b _ ↦ rfl⟩
    · ext a b; simpa [Matrix.submatrix_apply] using skew_symm' hSkew a.val b.val
    · exact isMutationOneBounded_submatrix_emb ⟨Subtype.val, Subtype.val_injective⟩ h1b
    · simpa [Matrix.submatrix_apply] using hBx0
  | succ m ih =>
    intro B hSkew h1b x q hq_inj hqx σ hσ hBx0 hq_step hBx_zero hq_adj
    have hxw : x ≠ q ⟨0, by omega⟩ := (hqx ⟨0, by omega⟩).symm
    have hwy : q ⟨0, by omega⟩ ≠ q ⟨1, by omega⟩ :=
      hq_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hstep0 : B (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) = σ := hq_step ⟨0, by omega⟩
    have hzero0 : B x (q ⟨1, by omega⟩) = 0 := hBx_zero ⟨0, by omega⟩
    have hw_adj : ∀ z : K,
        B (q ⟨0, by omega⟩) z ≠ 0 → z = x ∨ z = q ⟨1, by omega⟩ := by
      intro z hz
      simpa using hq_adj ⟨0, by omega⟩ z hz
    let K₁ := {z : K // z ≠ q ⟨0, by omega⟩}
    let B₁ : Matrix K₁ K₁ ℤ :=
      (TauCeti.matrixMutation (Function.Embedding.refl K) B (q ⟨0, by omega⟩)).submatrix
        Subtype.val Subtype.val
    have hdeg2 :=
      contract_directed_deg2 hSkew h1b hxw hwy hσ hBx0 hstep0 hzero0 hw_adj
    have hSk1 : B₁ᵀ = -B₁ := hdeg2.1
    have h1b1 : IsMutationOneBounded B₁ := hdeg2.2.1
    have hB1_xy : B₁ ⟨x, hxw⟩ ⟨q ⟨1, by omega⟩, hwy.symm⟩ = σ := hdeg2.2.2.1
    have hB1_other : ∀ a b : K₁,
        ¬((a.val = x ∧ b.val = q ⟨1, by omega⟩) ∨
          (a.val = q ⟨1, by omega⟩ ∧ b.val = x)) → B₁ a b = B a.val b.val := hdeg2.2.2.2
    let x₁ : K₁ := ⟨x, hxw⟩
    let q₁ : Fin (m + 1) → K₁ := fun i ↦
      ⟨q i.succ, hq_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)⟩
    have hq₁_inj : Function.Injective q₁ := fun a b h ↦ by
      have : q a.succ = q b.succ := congrArg Subtype.val h
      exact Fin.succ_injective _ (hq_inj this)
    have hq₁x : ∀ i : Fin (m + 1), q₁ i ≠ x₁ := fun i h ↦
      hqx i.succ (congrArg Subtype.val h)
    have hB1_x0 : B₁ x₁ (q₁ ⟨0, by omega⟩) = σ := hB1_xy
    have hB1_step : ∀ i : Fin m, B₁ (q₁ i.castSucc) (q₁ i.succ) = σ := fun i ↦ by
      have hne : ¬((q i.succ.castSucc = x ∧ q i.succ.succ = q ⟨1, by omega⟩) ∨
          (q i.succ.castSucc = q ⟨1, by omega⟩ ∧ q i.succ.succ = x)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hqx _ h
        · exact hqx _ h
      rw [hB1_other (q₁ i.castSucc) (q₁ i.succ) hne]
      exact hq_step i.succ
    have hB1_zero : ∀ i : Fin m, B₁ x₁ (q₁ i.succ) = 0 := fun i ↦ by
      have hne : ¬((x = x ∧ q i.succ.succ = q ⟨1, by omega⟩) ∨
          (x = q ⟨1, by omega⟩ ∧ q i.succ.succ = x)) := by
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · have := congrArg Fin.val (hq_inj h); simp at this
        · exact hqx _ h.symm
      rw [hB1_other x₁ (q₁ i.succ) hne]
      exact hBx_zero i.succ
    have hB1_adj : ∀ i : Fin m, ∀ z : K₁, B₁ (q₁ i.castSucc) z ≠ 0 →
        z = (if h : 0 < i.val then q₁ ⟨i.val - 1, by omega⟩ else x₁) ∨
        z = q₁ i.succ := by
      intro i z hz
      by_cases hzx : z.val = x
      · by_cases hi0 : 0 < i.val
        · have hne : ¬((q i.succ.castSucc = x ∧ z.val = q ⟨1, by omega⟩) ∨
              (q i.succ.castSucc = q ⟨1, by omega⟩ ∧ z.val = x)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hqx _ h
            · have := congrArg Fin.val (hq_inj h); simp at this; omega
          rw [hB1_other (q₁ i.castSucc) z hne] at hz
          rcases hq_adj i.succ z.val hz with h1 | h2
          · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte] at h1
            exact absurd (hzx.symm.trans h1) (hqx _).symm
          · exact absurd (hzx.symm.trans h2) (hqx _).symm
        · left; simp only [hi0, ↓reduceDIte]; exact Subtype.ext hzx
      · have hne : ¬((q i.succ.castSucc = x ∧ z.val = q ⟨1, by omega⟩) ∨
            (q i.succ.castSucc = q ⟨1, by omega⟩ ∧ z.val = x)) := by
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hqx _ h
          · exact hzx h
        rw [hB1_other (q₁ i.castSucc) z hne] at hz
        rcases hq_adj i.succ z.val hz with h1 | h2
        · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte] at h1
          by_cases hi0 : 0 < i.val
          · left; simp only [hi0, ↓reduceDIte]; apply Subtype.ext; dsimp [q₁]
            rw [h1]; congr 1; ext; dsimp; omega
          · have : z.val = q ⟨0, by omega⟩ := by
              rw [h1]; congr 1; ext; dsimp; omega
            exact absurd this z.2
        · right; exact Subtype.ext h2
    obtain ⟨B₂, hSk2, h1b2, hB2_xm, hB2_other⟩ :=
      ih hSk1 h1b1 x₁ q₁ hq₁_inj hq₁x hσ hB1_x0 hB1_step hB1_zero hB1_adj
    let S := {z : K // ∀ i : Fin (m + 1), z ≠ q i.castSucc}
    let S₂ := {z : K₁ // ∀ i : Fin m, z ≠ q₁ i.castSucc}
    let emb : S ↪ S₂ :=
      ⟨fun z ↦ ⟨⟨z.val, z.2 ⟨0, by omega⟩⟩,
          fun i h ↦ z.2 i.succ (congrArg Subtype.val h)⟩,
        fun a b h ↦ Subtype.ext (congrArg (fun u ↦ u.val.val) h)⟩
    let B' : Matrix S S ℤ := B₂.submatrix emb emb
    refine ⟨B', ?_, ?_, ?_, fun a b hne ↦ ?_⟩
    · ext a b; simpa [B', Matrix.submatrix_apply] using skew_symm' hSk2 (emb a) (emb b)
    · exact isMutationOneBounded_submatrix_emb emb h1b2
    · exact hB2_xm
    · have hne2 : ¬(((emb a).val = x₁ ∧ (emb b).val = q₁ ⟨m, by omega⟩) ∨
          ((emb a).val = q₁ ⟨m, by omega⟩ ∧ (emb b).val = x₁)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact hne (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      have hstep2 : B' a b = B₁ (emb a).val (emb b).val := hB2_other (emb a) (emb b) hne2
      rw [hstep2]
      by_cases hm0 : m = 0
      · subst hm0
        exact hB1_other (emb a).val (emb b).val hne
      · have hne1 : ¬((a.val = x ∧ b.val = q ⟨1, by omega⟩) ∨
            (a.val = q ⟨1, by omega⟩ ∧ b.val = x)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact b.2 ⟨1, by omega⟩ h2
          · exact a.2 ⟨1, by omega⟩ h1
        exact hB1_other (emb a).val (emb b).val hne1

end Contraction

/-! ### 2. Forbidden Three-Cycle Fan and `C_L` (`L ≥ 7`) with Distance-3 Leaves -/

section ForbiddenSubgraphs

private abbrev FanVert (m₀ m₁ m₂ : ℕ) :=
  Fin 2 ⊕ Fin (m₀ + 1) ⊕ Fin (m₁ + 1) ⊕ Fin (m₂ + 1)

private abbrev fanP0 {m₀ m₁ m₂ : ℕ} (i : Fin (m₀ + 1)) : FanVert m₀ m₁ m₂ :=
  Sum.inr (Sum.inl i)

private abbrev fanP1 {m₀ m₁ m₂ : ℕ} (i : Fin (m₁ + 1)) : FanVert m₀ m₁ m₂ :=
  Sum.inr (Sum.inr (Sum.inl i))

private abbrev fanP2 {m₀ m₁ m₂ : ℕ} (i : Fin (m₂ + 1)) : FanVert m₀ m₁ m₂ :=
  Sum.inr (Sum.inr (Sum.inr i))

private abbrev FanV1 (m₀ m₁ m₂ : ℕ) :=
  {z : FanVert m₀ m₁ m₂ // ∀ i : Fin m₀, z ≠ fanP0 i.castSucc}

private abbrev FanV2 (m₀ m₁ m₂ : ℕ) :=
  {z : FanV1 m₀ m₁ m₂ //
    ∀ i : Fin m₁, z ≠ ⟨fanP1 i.castSucc, fun _ h ↦ by cases h⟩}

private abbrev FanV3 (m₀ m₁ m₂ : ℕ) :=
  {z : FanV2 m₀ m₁ m₂ //
    ∀ i : Fin m₂, z ≠ ⟨⟨fanP2 i.castSucc, fun _ h ↦ by cases h⟩,
      fun _ h ↦ by have := congrArg Subtype.val h; cases this⟩}

/-- Three internally disjoint cyclically oriented cycles sharing a common directed edge `v₀ -> b`
cannot appear as an induced submatrix of a skew-symmetric, mutation-1-bounded matrix. -/
theorem not_isMutationOneBounded_three_cycle_fan {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {v₀ b : K} (hv₀b : v₀ ≠ b)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hBv₀b : B v₀ b = σ)
    {m₀ m₁ m₂ : ℕ}
    (q₀ : Fin (m₀ + 1) → K) (q₁ : Fin (m₁ + 1) → K) (q₂ : Fin (m₂ + 1) → K)
    (hq₀_inj : Function.Injective q₀) (hq₁_inj : Function.Injective q₁)
    (hq₂_inj : Function.Injective q₂)
    (hq₀_vb : ∀ i, q₀ i ≠ v₀ ∧ q₀ i ≠ b)
    (hq₁_vb : ∀ i, q₁ i ≠ v₀ ∧ q₁ i ≠ b)
    (hq₂_vb : ∀ i, q₂ i ≠ v₀ ∧ q₂ i ≠ b)
    (hdisj01 : ∀ i j, q₀ i ≠ q₁ j) (hdisj02 : ∀ i j, q₀ i ≠ q₂ j)
    (hdisj12 : ∀ i j, q₁ i ≠ q₂ j)
    (hB_bq0 : B b (q₀ ⟨0, by omega⟩) = σ) (hB_q0v : B (q₀ ⟨m₀, by omega⟩) v₀ = σ)
    (hB_q0s : ∀ i : Fin m₀, B (q₀ i.castSucc) (q₀ i.succ) = σ)
    (hB_bq1 : B b (q₁ ⟨0, by omega⟩) = σ) (hB_q1v : B (q₁ ⟨m₁, by omega⟩) v₀ = σ)
    (hB_q1s : ∀ i : Fin m₁, B (q₁ i.castSucc) (q₁ i.succ) = σ)
    (hB_bq2 : B b (q₂ ⟨0, by omega⟩) = σ) (hB_q2v : B (q₂ ⟨m₂, by omega⟩) v₀ = σ)
    (hB_q2s : ∀ i : Fin m₂, B (q₂ i.castSucc) (q₂ i.succ) = σ)
    (hno_v0_q0 : ∀ i : Fin m₀, B v₀ (q₀ i.castSucc) = 0)
    (hno_v0_q1 : ∀ i : Fin m₁, B v₀ (q₁ i.castSucc) = 0)
    (hno_v0_q2 : ∀ i : Fin m₂, B v₀ (q₂ i.castSucc) = 0)
    (hno_b_q0 : ∀ i : Fin m₀, B b (q₀ i.succ) = 0)
    (hno_b_q1 : ∀ i : Fin m₁, B b (q₁ i.succ) = 0)
    (hno_b_q2 : ∀ i : Fin m₂, B b (q₂ i.succ) = 0)
    (hno_q0_q0 : ∀ i j : Fin (m₀ + 1), i.val + 1 < j.val → B (q₀ i) (q₀ j) = 0)
    (hno_q1_q1 : ∀ i j : Fin (m₁ + 1), i.val + 1 < j.val → B (q₁ i) (q₁ j) = 0)
    (hno_q2_q2 : ∀ i j : Fin (m₂ + 1), i.val + 1 < j.val → B (q₂ i) (q₂ j) = 0)
    (hno_01 : ∀ i j, B (q₀ i) (q₁ j) = 0)
    (hno_02 : ∀ i j, B (q₀ i) (q₂ j) = 0)
    (hno_12 : ∀ i j, B (q₁ i) (q₂ j) = 0) : False := by
  let f : FanVert m₀ m₁ m₂ → K := fun
    | Sum.inl 0 => v₀
    | Sum.inl 1 => b
    | Sum.inr (Sum.inl i) => q₀ i
    | Sum.inr (Sum.inr (Sum.inl i)) => q₁ i
    | Sum.inr (Sum.inr (Sum.inr i)) => q₂ i
  have hf_inj : Function.Injective f := by
    intro a c hac
    rcases a with a | a | a | a <;> rcases c with c | c | c | c <;> dsimp [f] at hac
    · fin_cases a <;> fin_cases c
      · rfl
      · exact absurd hac hv₀b
      · exact absurd hac.symm hv₀b
      · rfl
    · fin_cases a
      · exact absurd hac.symm (hq₀_vb c).1
      · exact absurd hac.symm (hq₀_vb c).2
    · fin_cases a
      · exact absurd hac.symm (hq₁_vb c).1
      · exact absurd hac.symm (hq₁_vb c).2
    · fin_cases a
      · exact absurd hac.symm (hq₂_vb c).1
      · exact absurd hac.symm (hq₂_vb c).2
    · fin_cases c
      · exact absurd hac (hq₀_vb a).1
      · exact absurd hac (hq₀_vb a).2
    · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (hq₀_inj hac)
    · exact absurd hac (hdisj01 a c)
    · exact absurd hac (hdisj02 a c)
    · fin_cases c
      · exact absurd hac (hq₁_vb a).1
      · exact absurd hac (hq₁_vb a).2
    · exact absurd hac.symm (hdisj01 c a)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x))) (hq₁_inj hac)
    · exact absurd hac (hdisj12 a c)
    · fin_cases c
      · exact absurd hac (hq₂_vb a).1
      · exact absurd hac (hq₂_vb a).2
    · exact absurd hac.symm (hdisj02 c a)
    · exact absurd hac.symm (hdisj12 c a)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inr x))) (hq₂_inj hac)
  let M₀ : Matrix (FanVert m₀ m₁ m₂) (FanVert m₀ m₁ m₂) ℤ :=
    if σ = 1 then B.submatrix f f else -(B.submatrix f f)
  have hSkM0 : M₀ᵀ = -M₀ := by
    ext a c
    by_cases h1 : σ = 1
    · simp only [M₀, h1, ↓reduceIte, Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.submatrix_apply]
      exact skew_symm' hSkew (f a) (f c)
    · simp only [M₀, h1, ↓reduceIte, Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.submatrix_apply]
      have := skew_symm' hSkew (f a) (f c); omega
  have h1bM0 : IsMutationOneBounded M₀ := by
    have hsub := isMutationOneBounded_submatrix_emb ⟨f, hf_inj⟩ h1b
    by_cases h1 : σ = 1
    · simpa [M₀, h1] using hsub
    · simpa [M₀, h1] using isMutationOneBounded_neg_dc hsub
  have hM0_val : ∀ a c : FanVert m₀ m₁ m₂, M₀ a c = σ * B (f a) (f c) := fun a c ↦ by
    rcases hσ with rfl | rfl <;> simp [M₀]
  have hM0_eq : ∀ a c : FanVert m₀ m₁ m₂,
      B (f a) (f c) = σ → M₀ a c = 1 := fun a c h ↦ by
    rw [hM0_val, h]; rcases hσ with rfl | rfl <;> decide
  have hM0_zero : ∀ a c : FanVert m₀ m₁ m₂,
      B (f a) (f c) = 0 → M₀ a c = 0 := fun a c h ↦ by
    rw [hM0_val, h, mul_zero]
  have hM0_zero_symm : ∀ a c : FanVert m₀ m₁ m₂,
      B (f c) (f a) = 0 → M₀ a c = 0 := fun a c h ↦ by
    rw [hM0_val, skew_symm' hSkew, h]; simp
  let v0V : FanVert m₀ m₁ m₂ := Sum.inl 0
  let bV : FanVert m₀ m₁ m₂ := Sum.inl 1
  let p0 : Fin (m₀ + 1) → FanVert m₀ m₁ m₂ := fanP0
  let p1 : Fin (m₁ + 1) → FanVert m₀ m₁ m₂ := fanP1
  let p2 : Fin (m₂ + 1) → FanVert m₀ m₁ m₂ := fanP2
  obtain ⟨M₁, hSk1, h1b1, hM1_b0, hM1_other⟩ :=
    contract_directed_path m₀ hSkM0 h1bM0 bV p0
      (fun _ _ h ↦ by injection h with h; injection h)
      (fun i h ↦ by simp [p0, bV, fanP0] at h) (Or.inl rfl)
      (hM0_eq bV (p0 ⟨0, by omega⟩) hB_bq0)
      (fun i ↦ hM0_eq (p0 i.castSucc) (p0 i.succ) (hB_q0s i))
      (fun i ↦ hM0_zero bV (p0 i.succ) (hno_b_q0 i))
      (fun i z hz ↦ by
        rcases z with z | z | z | z
        · fin_cases z
          · exact absurd (hM0_zero_symm (p0 i.castSucc) v0V (hno_v0_q0 i)) hz
          · by_cases hi0 : 0 < i.val
            · have hi_succ : (⟨i.val - 1, by omega⟩ : Fin m₀).succ = i.castSucc := by
                ext; dsimp; omega
              have := hno_b_q0 ⟨i.val - 1, by omega⟩
              rw [hi_succ] at this
              exact absurd (hM0_zero_symm (p0 i.castSucc) bV this) hz
            · left; simp [hi0, bV]
        · by_cases hlt : i.val + 1 < z.val
          · exact absurd (hM0_zero (p0 i.castSucc) (p0 z) (hno_q0_q0 i.castSucc z hlt)) hz
          · by_cases hgt : z.val + 1 < i.val
            · exact absurd (hM0_zero_symm (p0 i.castSucc) (p0 z) (hno_q0_q0 z i.castSucc hgt)) hz
            · by_cases heq : z.val = i.val
              · have : z = i.castSucc := Fin.ext heq
                rw [this] at hz
                have hd : M₀ (p0 i.castSucc) (p0 i.castSucc) = 0 := by
                  have := skew_symm' hSkM0 (p0 i.castSucc) (p0 i.castSucc); omega
                exact absurd hd hz
              · by_cases hsucc : z.val = i.val + 1
                · right; exact congrArg p0 (Fin.ext hsucc)
                · have hhi : 0 < i.val := by omega
                  left; simp only [hhi, ↓reduceDIte]
                  exact congrArg p0 (Fin.ext (by dsimp; omega))
        · exact absurd (hM0_zero (p0 i.castSucc) (p1 z) (hno_01 i.castSucc z)) hz
        · exact absurd (hM0_zero (p0 i.castSucc) (p2 z) (hno_02 i.castSucc z)) hz)
  let v0₁ : FanV1 m₀ m₁ m₂ := ⟨v0V, fun _ h ↦ by simp [v0V, fanP0] at h⟩
  let b₁ : FanV1 m₀ m₁ m₂ := ⟨bV, fun _ h ↦ by simp [bV, fanP0] at h⟩
  let e0₁ : FanV1 m₀ m₁ m₂ := ⟨p0 ⟨m₀, by omega⟩, fun i h ↦ by
    injection h with h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega⟩
  let p1₁ : Fin (m₁ + 1) → FanV1 m₀ m₁ m₂ := fun i ↦
    ⟨p1 i, fun _ h ↦ by simp [p1, fanP1, fanP0] at h⟩
  let p2₁ : Fin (m₂ + 1) → FanV1 m₀ m₁ m₂ := fun i ↦
    ⟨p2 i, fun _ h ↦ by simp [p2, fanP2, fanP0] at h⟩
  have hM1_eq0 : ∀ a c : FanV1 m₀ m₁ m₂,
      a.val ≠ p0 ⟨m₀, by omega⟩ → c.val ≠ p0 ⟨m₀, by omega⟩ →
      M₁ a c = M₀ a.val c.val := fun a c ha hc ↦
    hM1_other a c (by
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hc h
      · exact ha h)
  obtain ⟨M₂, hSk2, h1b2, hM2_b1, hM2_other⟩ :=
    contract_directed_path m₁ hSk1 h1b1 b₁ p1₁
      (fun _ _ h ↦ by
        have := congrArg Subtype.val h; injection this with h; injection h with h; injection h)
      (fun i h ↦ by have := congrArg Subtype.val h; simp [p1₁, b₁, p1, bV, fanP1] at this)
      (Or.inl rfl)
      (by rw [hM1_eq0 b₁ (p1₁ ⟨0, by omega⟩) (by simp [b₁, bV, p0, fanP0])
            (by simp [p1₁, p1, p0, fanP1, fanP0])]
          exact hM0_eq bV (p1 ⟨0, by omega⟩) hB_bq1)
      (fun i ↦ by
        rw [hM1_eq0 (p1₁ i.castSucc) (p1₁ i.succ)
          (by simp [p1₁, p1, p0, fanP1, fanP0]) (by simp [p1₁, p1, p0, fanP1, fanP0])]
        exact hM0_eq (p1 i.castSucc) (p1 i.succ) (hB_q1s i))
      (fun i ↦ by
        rw [hM1_eq0 b₁ (p1₁ i.succ) (by simp [b₁, bV, p0, fanP0])
          (by simp [p1₁, p1, p0, fanP1, fanP0])]
        exact hM0_zero bV (p1 i.succ) (hno_b_q1 i))
      (fun i z hz ↦ by
        have hM1_z : M₁ (p1₁ i.castSucc) z = M₀ (p1 i.castSucc) z.val :=
          hM1_other (p1₁ i.castSucc) z (by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [p1₁, p1, bV, p0, fanP1, fanP0] at h)
        rw [hM1_z] at hz
        rcases hzv : z.val with zv | zv | zv | zv
        · rw [hzv] at hz
          fin_cases zv
          · exact absurd (hM0_zero_symm (p1 i.castSucc) v0V (hno_v0_q1 i)) hz
          · by_cases hi0 : 0 < i.val
            · have hi_succ : (⟨i.val - 1, by omega⟩ : Fin m₁).succ = i.castSucc := by
                ext; dsimp; omega
              have := hno_b_q1 ⟨i.val - 1, by omega⟩
              rw [hi_succ] at this
              exact absurd (hM0_zero_symm (p1 i.castSucc) bV this) hz
            · left; simp only [hi0, ↓reduceDIte]; exact Subtype.ext hzv
        · rw [hzv] at hz
          exact absurd (hM0_zero_symm (p1 i.castSucc) (p0 zv) (hno_01 zv i.castSucc)) hz
        · rw [hzv] at hz
          by_cases hlt : i.val + 1 < zv.val
          · exact absurd (hM0_zero (p1 i.castSucc) (p1 zv) (hno_q1_q1 i.castSucc zv hlt)) hz
          · by_cases hgt : zv.val + 1 < i.val
            · exact absurd (hM0_zero_symm (p1 i.castSucc) (p1 zv) (hno_q1_q1 zv i.castSucc hgt)) hz
            · by_cases heq : zv.val = i.val
              · have : zv = i.castSucc := Fin.ext heq
                rw [this] at hz
                have hd : M₀ (p1 i.castSucc) (p1 i.castSucc) = 0 := by
                  have := skew_symm' hSkM0 (p1 i.castSucc) (p1 i.castSucc); omega
                exact absurd hd hz
              · by_cases hsucc : zv.val = i.val + 1
                · right; exact Subtype.ext (hzv.trans (congrArg p1 (Fin.ext hsucc)))
                · have hhi : 0 < i.val := by omega
                  left; simp only [hhi, ↓reduceDIte]
                  exact Subtype.ext (hzv.trans (congrArg p1 (Fin.ext (by dsimp; omega))))
        · rw [hzv] at hz
          exact absurd (hM0_zero (p1 i.castSucc) (p2 zv) (hno_12 i.castSucc zv)) hz)
  let v0₂ : FanV2 m₀ m₁ m₂ := ⟨v0₁, fun _ h ↦ by
    have := congrArg Subtype.val h; simp [v0₁, v0V, fanP1] at this⟩
  let b₂ : FanV2 m₀ m₁ m₂ := ⟨b₁, fun _ h ↦ by
    have := congrArg Subtype.val h; simp [b₁, bV, fanP1] at this⟩
  let e0₂ : FanV2 m₀ m₁ m₂ := ⟨e0₁, fun _ h ↦ by
    have := congrArg Subtype.val h; simp [e0₁, p0, fanP0, fanP1] at this⟩
  let e1₂ : FanV2 m₀ m₁ m₂ := ⟨p1₁ ⟨m₁, by omega⟩, fun i h ↦ by
    have := congrArg Subtype.val h; injection this with h; injection h with h; injection h with h
    have := congrArg Fin.val h; dsimp at this; omega⟩
  let p2₂ : Fin (m₂ + 1) → FanV2 m₀ m₁ m₂ := fun i ↦
    ⟨p2₁ i, fun _ h ↦ by
      have := congrArg Subtype.val h; simp [p2₁, p2, fanP2, fanP1] at this⟩
  obtain ⟨M₃, hSk3, h1b3, hM3_b2, hM3_other⟩ :=
    contract_directed_path m₂ hSk2 h1b2 b₂ p2₂
      (fun _ _ h ↦ by
        have := congrArg (fun u ↦ u.val.val) h
        injection this with h; injection h with h; injection h)
      (fun i h ↦ by
        have := congrArg (fun u ↦ u.val.val) h
        simp [p2₂, p2₁, b₂, b₁, p2, bV, fanP2] at this)
      (Or.inl rfl)
      (by rw [hM2_other b₂ (p2₂ ⟨0, by omega⟩) (by
            rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
              (have := congrArg Subtype.val h
               simp [p2₂, p2₁, b₂, b₁, p1₁, p2, p1, bV, fanP1, fanP2] at this))]
          rw [hM1_eq0 b₁ (p2₁ ⟨0, by omega⟩) (by simp [b₁, bV, p0, fanP0])
            (by simp [p2₁, p2, p0, fanP2, fanP0])]
          exact hM0_eq bV (p2 ⟨0, by omega⟩) hB_bq2)
      (fun i ↦ by
        rw [hM2_other (p2₂ i.castSucc) (p2₂ i.succ) (by
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
            (have := congrArg Subtype.val h
             simp [p2₂, p2₁, b₁, p1₁, p2, p1, bV, fanP1, fanP2] at this))]
        rw [hM1_eq0 (p2₁ i.castSucc) (p2₁ i.succ)
          (by simp [p2₁, p2, p0, fanP2, fanP0]) (by simp [p2₁, p2, p0, fanP2, fanP0])]
        exact hM0_eq (p2 i.castSucc) (p2 i.succ) (hB_q2s i))
      (fun i ↦ by
        rw [hM2_other b₂ (p2₂ i.succ) (by
          rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
            (have := congrArg Subtype.val h
             simp [p2₂, p2₁, b₂, b₁, p1₁, p2, p1, bV, fanP1, fanP2] at this))]
        rw [hM1_eq0 b₁ (p2₁ i.succ) (by simp [b₁, bV, p0, fanP0])
          (by simp [p2₁, p2, p0, fanP2, fanP0])]
        exact hM0_zero bV (p2 i.succ) (hno_b_q2 i))
      (fun i z hz ↦ by
        have hM2_z : M₂ (p2₂ i.castSucc) z = M₀ (p2 i.castSucc) z.val.val := by
          rw [hM2_other (p2₂ i.castSucc) z (by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
              (have := congrArg Subtype.val h
               simp [p2₂, p2₁, b₁, p1₁, p2, p1, bV, fanP1, fanP2] at this))]
          exact hM1_other (p2₁ i.castSucc) z.val (by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [p2₁, p2, bV, p0, fanP2, fanP0] at h)
        rw [hM2_z] at hz
        rcases hzv : z.val.val with zv | zv | zv | zv
        · rw [hzv] at hz
          fin_cases zv
          · exact absurd (hM0_zero_symm (p2 i.castSucc) v0V (hno_v0_q2 i)) hz
          · by_cases hi0 : 0 < i.val
            · have hi_succ : (⟨i.val - 1, by omega⟩ : Fin m₂).succ = i.castSucc := by
                ext; dsimp; omega
              have := hno_b_q2 ⟨i.val - 1, by omega⟩
              rw [hi_succ] at this
              exact absurd (hM0_zero_symm (p2 i.castSucc) bV this) hz
            · left; simp only [hi0, ↓reduceDIte]; exact Subtype.ext (Subtype.ext hzv)
        · rw [hzv] at hz
          exact absurd (hM0_zero_symm (p2 i.castSucc) (p0 zv) (hno_02 zv i.castSucc)) hz
        · rw [hzv] at hz
          exact absurd (hM0_zero_symm (p2 i.castSucc) (p1 zv) (hno_12 zv i.castSucc)) hz
        · rw [hzv] at hz
          by_cases hlt : i.val + 1 < zv.val
          · exact absurd (hM0_zero (p2 i.castSucc) (p2 zv) (hno_q2_q2 i.castSucc zv hlt)) hz
          · by_cases hgt : zv.val + 1 < i.val
            · exact absurd (hM0_zero_symm (p2 i.castSucc) (p2 zv) (hno_q2_q2 zv i.castSucc hgt)) hz
            · by_cases heq : zv.val = i.val
              · have : zv = i.castSucc := Fin.ext heq
                rw [this] at hz
                have hd : M₀ (p2 i.castSucc) (p2 i.castSucc) = 0 := by
                  have := skew_symm' hSkM0 (p2 i.castSucc) (p2 i.castSucc); omega
                exact absurd hd hz
              · by_cases hsucc : zv.val = i.val + 1
                · right; exact Subtype.ext (Subtype.ext (hzv.trans (congrArg p2 (Fin.ext hsucc))))
                · have hhi : 0 < i.val := by omega
                  left; simp only [hhi, ↓reduceDIte]
                  exact Subtype.ext (Subtype.ext (hzv.trans
                    (congrArg p2 (Fin.ext (by dsimp; omega))))) )
  let v0₃ : FanV3 m₀ m₁ m₂ := ⟨v0₂, fun _ h ↦ by
    have := congrArg (fun u ↦ u.val.val) h; simp [v0₂, v0₁, v0V, fanP2] at this⟩
  let b₃ : FanV3 m₀ m₁ m₂ := ⟨b₂, fun _ h ↦ by
    have := congrArg (fun u ↦ u.val.val) h; simp [b₂, b₁, bV, fanP2] at this⟩
  let e0₃ : FanV3 m₀ m₁ m₂ := ⟨e0₂, fun _ h ↦ by
    have := congrArg (fun u ↦ u.val.val) h; simp [e0₂, e0₁, p0, fanP0, fanP2] at this⟩
  let e1₃ : FanV3 m₀ m₁ m₂ := ⟨e1₂, fun _ h ↦ by
    have := congrArg (fun u ↦ u.val.val) h; simp [e1₂, p1₁, p1, fanP1, fanP2] at this⟩
  let e2₃ : FanV3 m₀ m₁ m₂ := ⟨p2₂ ⟨m₂, by omega⟩, fun i h ↦ by
    have := congrArg (fun u ↦ u.val.val) h
    injection this with h; injection h with h; injection h with h
    have := congrArg Fin.val h; dsimp at this; omega⟩
  let g : Fin 5 → FanV3 m₀ m₁ m₂ := ![v0₃, b₃, e0₃, e1₃, e2₃]
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hval := congrArg (fun u : FanV3 m₀ m₁ m₂ ↦ u.val.val.val) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | simp [g, v0₃, b₃, e0₃, e1₃, e2₃, v0₂, b₂, e0₂, e1₂,
        v0₁, b₁, e0₁, v0V, bV, p0, p1, p2, p1₁, p2₁, p2₂, fanP0, fanP1, fanP2] at hval
  let E : Matrix (Fin 5) (Fin 5) ℤ := M₃.submatrix g g
  have hSkE : Eᵀ = -E := by
    ext i j; simpa [E, Matrix.submatrix_apply] using skew_symm' hSk3 (g i) (g j)
  have h1bE : IsMutationOneBounded E :=
    @isMutationOneBounded_submatrix_emb (FanV3 m₀ m₁ m₂) (Fin 5)
      (@Subtype.instDecidableEq _ _
        (@Subtype.instDecidableEq _ _ (@Subtype.instDecidableEq _ _ inferInstance)))
      inferInstance ⟨g, hg_inj⟩ M₃ h1b3
  have hM3_to_M0 : ∀ a c : FanV3 m₀ m₁ m₂,
      ¬(a.val.val.val = bV ∧
        (c.val.val.val = p0 ⟨m₀, by omega⟩ ∨ c.val.val.val = p1 ⟨m₁, by omega⟩ ∨
          c.val.val.val = p2 ⟨m₂, by omega⟩)) →
      ¬(c.val.val.val = bV ∧
        (a.val.val.val = p0 ⟨m₀, by omega⟩ ∨ a.val.val.val = p1 ⟨m₁, by omega⟩ ∨
          a.val.val.val = p2 ⟨m₂, by omega⟩)) →
      M₃ a c = M₀ a.val.val.val c.val.val.val := by
    intro a c h1 h2
    rw [hM3_other a c (by
      rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact h1 ⟨congrArg (fun u ↦ u.val.val) ha,
          Or.inr (Or.inr (congrArg (fun u ↦ u.val.val) hc))⟩
      · exact h2 ⟨congrArg (fun u ↦ u.val.val) hc,
          Or.inr (Or.inr (congrArg (fun u ↦ u.val.val) ha))⟩)]
    rw [hM2_other a.val c.val (by
      rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact h1 ⟨congrArg Subtype.val ha, Or.inr (Or.inl (congrArg Subtype.val hc))⟩
      · exact h2 ⟨congrArg Subtype.val hc, Or.inr (Or.inl (congrArg Subtype.val ha))⟩)]
    exact hM1_other a.val.val c.val.val (by
      rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact h1 ⟨ha, Or.inl hc⟩
      · exact h2 ⟨hc, Or.inl ha⟩)
  have hE01 : E 0 1 = 1 := by
    change M₃ v0₃ b₃ = 1
    rw [hM3_to_M0 v0₃ b₃ (by simp [v0₃, v0₂, v0₁, v0V, bV])
      (by simp [v0₃, v0₂, v0₁, v0V, p0, p1, p2, fanP0, fanP1, fanP2])]
    exact hM0_eq v0V bV hBv₀b
  have hE12 : E 1 2 = 1 := by
    change M₃ b₃ e0₃ = 1
    rw [hM3_other b₃ e0₃ (by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
        (have := congrArg (fun u ↦ u.val.val) h
         simp [e0₃, e0₂, e0₁, b₃, b₂, b₁, p2₂, p2₁, p0, p2, bV, fanP0, fanP2]
           at this))]
    rw [hM2_other b₂ e0₂ (by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
        (have := congrArg Subtype.val h
         simp [e0₂, e0₁, b₂, b₁, p1₁, p0, p1, bV, fanP0, fanP1] at this))]
    exact hM1_b0
  have hE20 : E 2 0 = 1 := by
    change M₃ e0₃ v0₃ = 1
    rw [hM3_to_M0 e0₃ v0₃ (by simp [e0₃, e0₂, e0₁, p0, fanP0, bV])
      (by simp [v0₃, v0₂, v0₁, v0V, bV])]
    exact hM0_eq (p0 ⟨m₀, by omega⟩) v0V hB_q0v
  have hE13 : E 1 3 = 1 := by
    change M₃ b₃ e1₃ = 1
    rw [hM3_other b₃ e1₃ (by
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
        (have := congrArg (fun u ↦ u.val.val) h
         simp [e1₃, e1₂, b₃, b₂, b₁, p1₁, p2₂, p2₁, p1, p2, bV, fanP1, fanP2]
           at this))]
    exact hM2_b1
  have hE30 : E 3 0 = 1 := by
    change M₃ e1₃ v0₃ = 1
    rw [hM3_to_M0 e1₃ v0₃ (by simp [e1₃, e1₂, p1₁, p1, fanP1, bV])
      (by simp [v0₃, v0₂, v0₁, v0V, bV])]
    exact hM0_eq (p1 ⟨m₁, by omega⟩) v0V hB_q1v
  have hE14 : E 1 4 = 1 := hM3_b2
  have hE40 : E 4 0 = 1 := by
    change M₃ e2₃ v0₃ = 1
    rw [hM3_to_M0 e2₃ v0₃ (by simp [e2₃, p2₂, p2₁, p2, fanP2, bV])
      (by simp [v0₃, v0₂, v0₁, v0V, bV])]
    exact hM0_eq (p2 ⟨m₂, by omega⟩) v0V hB_q2v
  have hE23 : E 2 3 = 0 := by
    change M₃ e0₃ e1₃ = 0
    rw [hM3_to_M0 e0₃ e1₃ (by simp [e0₃, e0₂, e0₁, p0, fanP0, bV])
      (by simp [e1₃, e1₂, p1₁, p1, fanP1, bV])]
    exact hM0_zero (p0 ⟨m₀, by omega⟩) (p1 ⟨m₁, by omega⟩) (hno_01 _ _)
  have hE24 : E 2 4 = 0 := by
    change M₃ e0₃ e2₃ = 0
    rw [hM3_to_M0 e0₃ e2₃ (by simp [e0₃, e0₂, e0₁, p0, fanP0, bV])
      (by simp [e2₃, p2₂, p2₁, p2, fanP2, bV])]
    exact hM0_zero (p0 ⟨m₀, by omega⟩) (p2 ⟨m₂, by omega⟩) (hno_02 _ _)
  have hE34 : E 3 4 = 0 := by
    change M₃ e1₃ e2₃ = 0
    rw [hM3_to_M0 e1₃ e2₃ (by simp [e1₃, e1₂, p1₁, p1, fanP1, bV])
      (by simp [e2₃, p2₂, p2₁, p2, fanP2, bV])]
    exact hM0_zero (p1 ⟨m₁, by omega⟩) (p2 ⟨m₂, by omega⟩) (hno_12 _ _)
  exact not_isMutationOneBounded_E5_fan hSkE
    ⟨hE01, hE12, hE20, hE13, hE30, hE14, hE40⟩ ⟨hE23, hE24, hE34⟩ h1bE

/-- A cyclically oriented cycle of length `L ≥ 7` with two leaves attached at vertices `c 0` and
`c 3` (and no other edges among these `L + 2` vertices) cannot be mutation-1-bounded. -/
theorem not_isMutationOneBounded_C_ge7_leaves_0_3 {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {L : ℕ} (hL : 7 ≤ L)
    (c : Fin L → K) (hc_inj : Function.Injective c)
    (l₀ l₃ : K) (hl03 : l₀ ≠ l₃)
    (hl0_not : ∀ i : Fin L, l₀ ≠ c i) (hl3_not : ∀ i : Fin L, l₃ ≠ c i)
    (hcyc : ∀ i : Fin L, B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1)
    (hl0_adj : B (c ⟨0, by omega⟩) l₀ ≠ 0) (hl3_adj : B (c ⟨3, by omega⟩) l₃ ≠ 0)
    (hno_cc : ∀ i j : Fin L,
      B (c i) (c j) ≠ 0 → (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val)
    (hno_l0 : ∀ i : Fin L, i.val ≠ 0 → B (c i) l₀ = 0)
    (hno_l3 : ∀ i : Fin L, i.val ≠ 3 → B (c i) l₃ = 0)
    (hno_l03 : B l₀ l₃ = 0) : False := by
  let f : Fin (L + 2) → K := fun i ↦
    if h : i.val < L then c ⟨i.val, h⟩
    else if i.val = L then l₀ else l₃
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab with ha hb haL hbL hbL'
    · exact Fin.ext (by simpa using congrArg Fin.val (hc_inj hab))
    · exact absurd hab.symm (hl0_not _)
    · exact absurd hab.symm (hl3_not _)
    · exact absurd hab (hl0_not _)
    · exact Fin.ext (by omega)
    · exact absurd hab hl03
    · exact absurd hab (hl3_not _)
    · exact absurd hab.symm hl03
    · exact Fin.ext (by omega)
  let M : Matrix (Fin (L + 2)) (Fin (L + 2)) ℤ := B.submatrix f f
  have hSkM : Mᵀ = -M := by
    ext i j; simpa [M, Matrix.submatrix_apply] using skew_symm' hSkew (f i) (f j)
  have h1bM : IsMutationOneBounded M := isMutationOneBounded_submatrix_emb ⟨f, hf_inj⟩ h1b
  have hM_cc : ∀ i j : Fin L,
      M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = B (c i) (c j) := fun i j ↦ by
    simp [M, f, i.isLt, j.isLt]
  have hM_l0 : ∀ i : Fin L,
      M ⟨i.val, by omega⟩ ⟨L, by omega⟩ = B (c i) l₀ := fun i ↦ by
    simp [M, f, i.isLt]
  have hM_l3 : ∀ i : Fin L,
      M ⟨i.val, by omega⟩ ⟨L + 1, by omega⟩ = B (c i) l₃ := fun i ↦ by
    simp [M, f, i.isLt]
  let m := L - 7
  let x : Fin (L + 2) := ⟨3, by omega⟩
  let q : Fin (m + 1) → Fin (L + 2) := fun i ↦ ⟨i.val + 4, by omega⟩
  obtain ⟨M', hSk', h1b', hM'_x, hM'_other⟩ :=
    contract_directed_path m hSkM h1bM x q
      (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [q] at this; omega))
      (fun i h ↦ by have := congrArg Fin.val h; dsimp [q, x] at this; omega)
      (Or.inl rfl)
      (by
        have h34 := hcyc ⟨3, by omega⟩
        have hidx : (⟨(3 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨4, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hidx] at h34
        simpa [x, q, hM_cc ⟨3, by omega⟩ ⟨4, by omega⟩] using h34)
      (fun i ↦ by
        have hi_lt : i.val < m := i.isLt
        have hst := hcyc ⟨i.val + 4, by omega⟩
        have hidx : (⟨(i.val + 4 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨i.val + 5, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hidx] at hst
        simpa [q, hM_cc ⟨i.val + 4, by omega⟩ ⟨i.val + 5, by omega⟩] using hst)
      (fun i ↦ by
        have hi_lt : i.val < m := i.isLt
        rw [show M x (q i.succ) = B (c ⟨3, by omega⟩) (c ⟨i.val + 5, by omega⟩) from
          hM_cc ⟨3, by omega⟩ ⟨i.val + 5, by omega⟩]
        by_contra hne
        rcases hno_cc ⟨3, by omega⟩ ⟨i.val + 5, by omega⟩ hne with h1 | h2
        · dsimp at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · dsimp at h2; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)
      (fun i z hz ↦ by
        have hi_lt : i.val < m := i.isLt
        have hi4 : i.val + 4 < L := by omega
        by_cases hzL : z.val < L
        · have hzB : B (c ⟨i.val + 4, hi4⟩) (c ⟨z.val, hzL⟩) ≠ 0 := by
            simpa [q, hM_cc ⟨i.val + 4, hi4⟩ ⟨z.val, hzL⟩] using hz
          rcases hno_cc ⟨i.val + 4, hi4⟩ ⟨z.val, hzL⟩ hzB with h1 | h2
          · right; ext; dsimp [q] at h1 ⊢; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · left; dsimp at h2
            have hzval : z.val = i.val + 3 := by
              by_cases hzlast : z.val + 1 = L
              · rw [hzlast, Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            split_ifs with hi0
            · ext; dsimp [q]; omega
            · ext; dsimp [x]; omega
        · have hz_lt : z.val < L + 2 := z.isLt
          by_cases hzEq : z.val = L
          · have hz_eq : z = ⟨L, by omega⟩ := Fin.ext hzEq
            have h0 : M (q i.castSucc) z = B (c ⟨i.val + 4, hi4⟩) l₀ := by
              rw [hz_eq]; exact hM_l0 ⟨i.val + 4, hi4⟩
            exact absurd (h0.trans (hno_l0 ⟨i.val + 4, hi4⟩ (by dsimp; omega))) hz
          · have hz_eq : z = ⟨L + 1, by omega⟩ := Fin.ext (show z.val = L + 1 by omega)
            have h0 : M (q i.castSucc) z = B (c ⟨i.val + 4, hi4⟩) l₃ := by
              rw [hz_eq]; exact hM_l3 ⟨i.val + 4, hi4⟩
            exact absurd (h0.trans (hno_l3 ⟨i.val + 4, hi4⟩ (by dsimp; omega))) hz)
  let S := {z : Fin (L + 2) // ∀ i : Fin m, z ≠ q i.castSucc}
  have hmem : ∀ v : ℕ, (hv : v < L + 2) → (v ≤ 3 ∨ L - 3 ≤ v) →
      ∀ i : Fin m, (⟨v, hv⟩ : Fin (L + 2)) ≠ q i.castSucc := fun v hv hcond i heq ↦ by
    have := congrArg Fin.val heq; dsimp [q] at this; omega
  let g : Fin 9 → S :=
    ![⟨⟨0, by omega⟩, hmem 0 (by omega) (Or.inl (by omega))⟩,
      ⟨⟨1, by omega⟩, hmem 1 (by omega) (Or.inl (by omega))⟩,
      ⟨⟨2, by omega⟩, hmem 2 (by omega) (Or.inl (by omega))⟩,
      ⟨⟨3, by omega⟩, hmem 3 (by omega) (Or.inl (by omega))⟩,
      ⟨⟨L - 3, by omega⟩, hmem (L - 3) (by omega) (Or.inr (by omega))⟩,
      ⟨⟨L - 2, by omega⟩, hmem (L - 2) (by omega) (Or.inr (by omega))⟩,
      ⟨⟨L - 1, by omega⟩, hmem (L - 1) (by omega) (Or.inr (by omega))⟩,
      ⟨⟨L, by omega⟩, hmem L (by omega) (Or.inr (by omega))⟩,
      ⟨⟨L + 1, by omega⟩, hmem (L + 1) (by omega) (Or.inr (by omega))⟩]
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hv := congrArg (fun u : S ↦ u.val.val) hab
    fin_cases a <;> fin_cases b <;> simp [g] at hv ⊢ <;> omega
  let N : Matrix (Fin 9) (Fin 9) ℤ := M'.submatrix g g
  have hSkN : Nᵀ = -N := by
    ext i j; simpa [N, Matrix.submatrix_apply] using skew_symm' hSk' (g i) (g j)
  have h1bN : IsMutationOneBounded N := isMutationOneBounded_submatrix_emb ⟨g, hg_inj⟩ h1b'
  have hN34 : N 3 4 = 1 := by
    change M' (g 3) (g 4) = 1
    have hq_end : (⟨q ⟨m, by omega⟩, fun i h ↦ by
        have := congrArg Fin.val h; dsimp [q] at this; omega⟩ : S) = g 4 := by
      apply Subtype.ext; apply Fin.ext; dsimp [q, g, m]; omega
    rw [← hq_end]; exact hM'_x
  have hN_other : ∀ i j : Fin 9, ¬((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) →
      N i j = M (g i).val (g j).val := fun i j hij ↦ by
    apply hM'_other (g i) (g j)
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · apply hij; left
      have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
      dsimp [x, q, m] at h1v h2v
      constructor <;> [fin_cases i; fin_cases j] <;> simp [g] at h1v h2v ⊢ <;> omega
    · apply hij; right
      have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
      dsimp [x, q, m] at h1v h2v
      constructor <;> [fin_cases i; fin_cases j] <;> simp [g] at h1v h2v ⊢ <;> omega
  have hcyc_step : ∀ a b : ℕ, (ha : a < L) → (hb : b < L) → (a + 1) % L = b →
      M ⟨a, by omega⟩ ⟨b, by omega⟩ = 1 := fun a b ha hb hmod ↦ by
    rw [hM_cc ⟨a, ha⟩ ⟨b, hb⟩]
    have hst := hcyc ⟨a, ha⟩
    have hidx : (⟨(a + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨b, hb⟩ := Fin.ext hmod
    rwa [hidx] at hst
  have hN_cyc : N 0 1 = 1 ∧ N 1 2 = 1 ∧ N 2 3 = 1 ∧ N 3 4 = 1 ∧
      N 4 5 = 1 ∧ N 5 6 = 1 ∧ N 6 0 = 1 := by
    refine ⟨?_, ?_, ?_, hN34, ?_, ?_, ?_⟩
    · rw [hN_other 0 1 (by decide)]
      exact hcyc_step 0 1 (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
    · rw [hN_other 1 2 (by decide)]
      exact hcyc_step 1 2 (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
    · rw [hN_other 2 3 (by decide)]
      exact hcyc_step 2 3 (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
    · rw [hN_other 4 5 (by decide)]
      exact hcyc_step (L - 3) (L - 2) (by omega) (by omega)
        (by rw [show L - 3 + 1 = L - 2 by omega, Nat.mod_eq_of_lt (by omega)])
    · rw [hN_other 5 6 (by decide)]
      exact hcyc_step (L - 2) (L - 1) (by omega) (by omega)
        (by rw [show L - 2 + 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)])
    · rw [hN_other 6 0 (by decide)]
      exact hcyc_step (L - 1) 0 (by omega) (by omega)
        (by rw [show L - 1 + 1 = L by omega, Nat.mod_self])
  have hN_G : ∀ i j : Fin 9, N i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)] :
        List (Fin 9 × Fin 9)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)] :
        List (Fin 9 × Fin 9)) := by
    let EList : List (Fin 9 × Fin 9) :=
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)]
    have hSk_iff : ∀ a b : Fin 9, N a b ≠ 0 ↔ N b a ≠ 0 := fun a b ↦ by
      rw [skew_symm' hSkN]; exact neg_ne_zero
    have hSkM_iff : ∀ a b : Fin (L + 2), M a b ≠ 0 ↔ M b a ≠ 0 := fun a b ↦ by
      rw [skew_symm' hSkM]; exact neg_ne_zero
    have hN07 : N 0 7 ≠ 0 := by
      rw [hN_other 0 7 (by decide)]
      have h0 : (g 0).val = ⟨0, by omega⟩ := rfl
      have h7 : (g 7).val = ⟨L, by omega⟩ := rfl
      rw [h0, h7, hM_l0 ⟨0, by omega⟩]
      exact hl0_adj
    have hN38 : N 3 8 ≠ 0 := by
      rw [hN_other 3 8 (by decide)]
      have h3 : (g 3).val = ⟨3, by omega⟩ := rfl
      have h8 : (g 8).val = ⟨L + 1, by omega⟩ := rfl
      rw [h3, h8, hM_l3 ⟨3, by omega⟩]
      exact hl3_adj
    have hfwd_edge : ∀ a b : Fin 9, (a, b) ∈ EList → N a b ≠ 0 := by
      intro a b hab
      simp only [EList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hN_cyc.1]
      · simp [hN_cyc.2.1]
      · simp [hN_cyc.2.2.1]
      · simp [hN_cyc.2.2.2.1]
      · simp [hN_cyc.2.2.2.2.1]
      · simp [hN_cyc.2.2.2.2.2.1]
      · simp [hN_cyc.2.2.2.2.2.2]
      · exact hN07
      · exact hN38
    have hg_val : ∀ k : Fin 9, (g k).val.val =
        if k.val ≤ 3 then k.val
        else if k.val ≤ 6 then L - (7 - k.val) else L + (k.val - 7) := by
      intro k; fin_cases k <;> simp [g]
    have hstep_mem : ∀ a b : Fin 9, a.val ≤ 6 → b.val ≤ 6 →
        ((g a).val.val + 1) % L = (g b).val.val → (a, b) ∈ EList := by
      intro a b ha hb hmod
      have hva := hg_val a; have hvb := hg_val b
      simp only [show a.val ≤ 6 from ha, show b.val ≤ 6 from hb, ↓reduceIte] at hva hvb
      rw [hva, hvb] at hmod
      by_cases ha6 : a.val = 6
      · have hmod' : (L - 1 + 1) % L = if b.val ≤ 3 then b.val else L - (7 - b.val) := by
          simpa [ha6] using hmod
        rw [show L - 1 + 1 = L by omega, Nat.mod_self] at hmod'
        have hb0 : b.val = 0 := by split_ifs at hmod' <;> omega
        have : a = 6 := Fin.ext ha6; have : b = 0 := Fin.ext hb0; subst_vars; decide
      · have hlt : (if a.val ≤ 3 then a.val else L - (7 - a.val)) + 1 < L := by
          split_ifs <;> omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        have hba : b.val = a.val + 1 := by split_ifs at hmod <;> omega
        have ha_lt : a.val < 6 := by omega
        have h9 : a.val + 1 < 9 := by omega
        have hb_eq : b = ⟨a.val + 1, h9⟩ := Fin.ext hba
        rw [hb_eq]
        fin_cases a <;> dsimp at ha_lt <;> first | omega | (simp [EList])
    intro i j
    constructor
    · intro hne
      by_cases h34 : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
      · rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · rw [hN_other i j h34] at hne
        have hvi := hg_val i; have hvj := hg_val j
        by_cases hiL : (g i).val.val < L <;> by_cases hjL : (g j).val.val < L
        · have hi6 : i.val ≤ 6 := by split_ifs at hvi <;> omega
          have hj6 : j.val ≤ 6 := by split_ifs at hvj <;> omega
          have hBne : B (c ⟨(g i).val.val, hiL⟩) (c ⟨(g j).val.val, hjL⟩) ≠ 0 := by
            simpa [hM_cc ⟨(g i).val.val, hiL⟩ ⟨(g j).val.val, hjL⟩] using hne
          rcases hno_cc ⟨(g i).val.val, hiL⟩ ⟨(g j).val.val, hjL⟩ hBne with h1 | h2
          · exact Or.inl (hstep_mem i j hi6 hj6 h1)
          · exact Or.inr (hstep_mem j i hj6 hi6 h2)
        · have hj78 : j.val = 7 ∨ j.val = 8 := by have := j.isLt; split_ifs at hvj <;> omega
          rcases hj78 with hj7 | hj8
          · have hgj : (g j).val = ⟨L, by omega⟩ := Fin.ext (by rw [hvj]; simp [hj7])
            rw [hgj] at hne
            have h0 : B (c ⟨(g i).val.val, hiL⟩) l₀ ≠ 0 := by
              simpa [hM_l0 ⟨(g i).val.val, hiL⟩] using hne
            have hgi0 : (g i).val.val = 0 := by
              by_contra hne0; exact h0 (hno_l0 ⟨(g i).val.val, hiL⟩ hne0)
            have hi0 : i.val = 0 := by split_ifs at hvi <;> omega
            have : i = 0 := Fin.ext hi0; have : j = 7 := Fin.ext hj7; subst_vars; decide
          · have hgj : (g j).val = ⟨L + 1, by omega⟩ := Fin.ext (by rw [hvj]; simp [hj8])
            rw [hgj] at hne
            have h0 : B (c ⟨(g i).val.val, hiL⟩) l₃ ≠ 0 := by
              simpa [hM_l3 ⟨(g i).val.val, hiL⟩] using hne
            have hgi3 : (g i).val.val = 3 := by
              by_contra hne3; exact h0 (hno_l3 ⟨(g i).val.val, hiL⟩ hne3)
            have hi3 : i.val = 3 := by split_ifs at hvi <;> omega
            have : i = 3 := Fin.ext hi3; have : j = 8 := Fin.ext hj8; subst_vars; decide
        · rw [hSkM_iff] at hne
          have hi78 : i.val = 7 ∨ i.val = 8 := by have := i.isLt; split_ifs at hvi <;> omega
          rcases hi78 with hi7 | hi8
          · have hgi : (g i).val = ⟨L, by omega⟩ := Fin.ext (by rw [hvi]; simp [hi7])
            rw [hgi] at hne
            have h0 : B (c ⟨(g j).val.val, hjL⟩) l₀ ≠ 0 := by
              simpa [hM_l0 ⟨(g j).val.val, hjL⟩] using hne
            have hgj0 : (g j).val.val = 0 := by
              by_contra hne0; exact h0 (hno_l0 ⟨(g j).val.val, hjL⟩ hne0)
            have hj0 : j.val = 0 := by split_ifs at hvj <;> omega
            have : j = 0 := Fin.ext hj0; have : i = 7 := Fin.ext hi7; subst_vars; decide
          · have hgi : (g i).val = ⟨L + 1, by omega⟩ := Fin.ext (by rw [hvi]; simp [hi8])
            rw [hgi] at hne
            have h0 : B (c ⟨(g j).val.val, hjL⟩) l₃ ≠ 0 := by
              simpa [hM_l3 ⟨(g j).val.val, hjL⟩] using hne
            have hgj3 : (g j).val.val = 3 := by
              by_contra hne3; exact h0 (hno_l3 ⟨(g j).val.val, hjL⟩ hne3)
            have hj3 : j.val = 3 := by split_ifs at hvj <;> omega
            have : j = 3 := Fin.ext hj3; have : i = 8 := Fin.ext hi8; subst_vars; decide
        · exfalso
          have hi78 : i.val = 7 ∨ i.val = 8 := by have := i.isLt; split_ifs at hvi <;> omega
          have hj78 : j.val = 7 ∨ j.val = 8 := by have := j.isLt; split_ifs at hvj <;> omega
          have hM00 : M ⟨L, by omega⟩ ⟨L, by omega⟩ = 0 := by
            have := skew_symm' hSkM ⟨L, by omega⟩ ⟨L, by omega⟩; omega
          have hM11 : M ⟨L + 1, by omega⟩ ⟨L + 1, by omega⟩ = 0 := by
            have := skew_symm' hSkM ⟨L + 1, by omega⟩ ⟨L + 1, by omega⟩; omega
          have hM01 : M ⟨L, by omega⟩ ⟨L + 1, by omega⟩ = 0 := by simp [M, f, hno_l03]
          have hM10 : M ⟨L + 1, by omega⟩ ⟨L, by omega⟩ = 0 := by
            rw [skew_symm' hSkM, hM01]; rfl
          rcases hi78 with hi7 | hi8 <;> rcases hj78 with hj7 | hj8
          · rw [show (g i).val = ⟨L, by omega⟩ from Fin.ext (by rw [hvi]; simp [hi7]),
                show (g j).val = ⟨L, by omega⟩ from Fin.ext (by rw [hvj]; simp [hj7])] at hne
            exact hne hM00
          · rw [show (g i).val = ⟨L, by omega⟩ from Fin.ext (by rw [hvi]; simp [hi7]),
                show (g j).val = ⟨L + 1, by omega⟩ from
                  Fin.ext (by rw [hvj]; simp [hj8])] at hne
            exact hne hM01
          · rw [show (g i).val = ⟨L + 1, by omega⟩ from Fin.ext (by rw [hvi]; simp [hi8]),
                show (g j).val = ⟨L, by omega⟩ from Fin.ext (by rw [hvj]; simp [hj7])] at hne
            exact hne hM10
          · rw [show (g i).val = ⟨L + 1, by omega⟩ from Fin.ext (by rw [hvi]; simp [hi8]),
                show (g j).val = ⟨L + 1, by omega⟩ from
                  Fin.ext (by rw [hvj]; simp [hj8])] at hne
            exact hne hM11
    · rintro (h | h)
      · exact hfwd_edge i j h
      · exact (hSk_iff i j).mpr (hfwd_edge j i h)
  exact not_isMutationOneBounded_C7_leaves_0_3 hSkN hN_cyc hN_G h1bN

end ForbiddenSubgraphs

end PaperLib.ClusterAlgebra
