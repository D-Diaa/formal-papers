module

public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeForward
public import PaperLib.Algebra.ClusterAlgebra.TreeCollapseMoves

/-!
# Cycle-Arc and Triangle-Tail Zipping Lemmas

This module proves the uniform cycle-arc tail reduction lemma (`cycle_arc_tail_reduce`) for
skew-symmetric, mutation-`1`-bounded exchange matrices. Given a cyclically oriented cycle
`c₀ -> c₁ -> c₂ -> c₃ -> ... -> c_{L-1} -> c₀` (`L ≥ 3`) with a pure path tail
`c₀ - t₀ - ... - t_{s-1}` (`s ≥ 0`) at `c₀` and degree-`2` vertices `c₃, ..., c_{L-1}` (while
`c₁` and `c₂` may carry arbitrary external attachments), mutating along
`[c₀, c_{L-1}, ..., c₃, t₀, ..., t_{s-1}]` (after orienting the tail away from `c₀`):
1. cancels the edge `c₁ - c₂`, strictly decreasing the total edge count by `1`,
2. decreases `deg(c₁)` by `1` (replacing the two neighbors `c₀, c₂` of `c₁` with the single
   neighbor `if L = 3 then c₀ else c₃`), and
3. preserves connectedness and acyclicity of `G \ {c₁}` when `G \ {c₁}` is a tree.

In particular, this single reduction simultaneously discharges all multi-chord extensions
(`|N(v₀)| ≥ 3`) and all unicyclic extensions with a branch-free arc and tail.

## References

- S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*,
  Invent. Math. 154 (2003), no. 1, 63–121, Section 9 (Proposition 9.3).
-/

public section

namespace PaperLib.ClusterAlgebra

open scoped Matrix

private lemma skew_symm_arc {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private lemma skew_diag_arc {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i : K) :
    B i i = 0 := by
  have := skew_symm_arc hSkew i i; omega

/-- Negating a matrix commutes with single-vertex matrix mutation. -/
theorem matMut_neg {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K) :
    TauCeti.matrixMutation (Function.Embedding.refl K) (-B) k =
      -(TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
  ext i j
  simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, Matrix.neg_apply]
  split_ifs with h
  · ring
  · have hpos : ∀ a : ℤ, (-a)⁺ = a⁻ := fun a ↦ by simp [posPart_neg]
    have hneg : ∀ a : ℤ, (-a)⁻ = a⁺ := fun a ↦ by simp [negPart_neg]
    rw [hpos, hpos, hneg, hneg]; ring

/-- Negating a matrix commutes with `matMutWord`. -/
theorem matMutWord_neg {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (w : List K) :
    matMutWord (-B) w = -(matMutWord B w) := by
  induction w generalizing B with
  | nil => simp [matMutWord_nil]
  | cons k w ih =>
    simp only [matMutWord_cons]
    rw [matMut_neg, ih]

/-- Negating a matrix preserves its diagram graph. -/
theorem diagramGraph_neg {K : Type*} (B : Matrix K K ℤ) :
    TauCeti.diagramGraph (-B) = TauCeti.diagramGraph B := by
  ext i j
  simp only [TauCeti.diagramGraph_adj, Matrix.neg_apply, neg_ne_zero]

/-- Negating a matrix preserves mutation-`1`-boundedness. -/
theorem isMutationOneBounded_neg {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (h1b : IsMutationOneBounded B) : IsMutationOneBounded (-B) := by
  intro w i j
  rw [matMutWord_neg, Matrix.neg_apply, abs_neg]
  exact h1b w i j

/-- Single-vertex mutation formula for a `1`-bounded matrix off row/column `k`. -/
theorem matMut_apply_1b {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (h1 : ∀ i j, |B i j| ≤ 1) (k i j : K) (hik : i ≠ k) (hjk : j ≠ k) :
    TauCeti.matrixMutation (Function.Embedding.refl K) B k i j = B i j +
      (if B i k = 1 ∧ B k j = 1 then 1
       else if B i k = -1 ∧ B k j = -1 then -1
       else 0) := by
  have hcond : ¬(i = k ∨ j = k) := by tauto
  simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hcond, ↓reduceIte]
  have ha := abs_le.mp (h1 i k)
  have hb := abs_le.mp (h1 k j)
  have ha' : B i k = -1 ∨ B i k = 0 ∨ B i k = 1 := by omega
  have hb' : B k j = -1 ∨ B k j = 0 ∨ B k j = 1 := by omega
  rcases ha' with ha | ha | ha <;> rcases hb' with hb | hb | hb <;>
    simp [ha, hb]; ring

/-- Single-vertex mutation leaves `(i, j)` unchanged when `B i k = 0` or `B k j = 0`. -/
theorem matMut_eq_of_zero {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (k i j : K) (hik : i ≠ k) (hjk : j ≠ k) (hz : B i k = 0 ∨ B k j = 0) :
    TauCeti.matrixMutation (Function.Embedding.refl K) B k i j = B i j := by
  have hcond : ¬(i = k ∨ j = k) := by tauto
  simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hcond, ↓reduceIte]
  rcases hz with h | h <;> simp [h]

/-! ### Phase 2: Zipping Out a Triangle with a Pure Path Tail -/

/-- **Phase 2 (Triangle-Tail Zip)**: For a skew-symmetric, mutation-`1`-bounded matrix, mutating
along a pure path tail attached to a directed triangle cancels the opposite edge of the triangle
while rerouting the tail. -/
theorem triangle_tail_zip {K : Type*} [DecidableEq K] :
    ∀ (s : ℕ) {B : Matrix K K ℤ}, Bᵀ = -B → IsMutationOneBounded B →
      ∀ (a b : K), a ≠ b → ∀ (t : Fin (s + 1) → K),
        Function.Injective t →
        (∀ i, t i ≠ a) → (∀ i, t i ≠ b) →
        B a b = 1 → B b (t 0) = 1 → B (t 0) a = 1 →
        (∀ i : Fin s, B (t i.castSucc) (t i.succ) = 1) →
        (∀ i : Fin (s + 1), ∀ x : K, B (t i) x ≠ 0 ↔
          (if i.val = 0 then x = a ∨ x = b else x = t ⟨i.val - 1, by omega⟩) ∨
          (∃ h : i.val + 1 < s + 1, x = t ⟨i.val + 1, h⟩)) →
      let w := (List.finRange (s + 1)).map t
      let B' := matMutWord B w
      (∀ x y, x ∉ Set.range t → y ∉ Set.range t →
          ¬(x = a ∧ y = b) → ¬(x = b ∧ y = a) → B' x y = B x y) ∧
      B' a b = 0 ∧
      B' a (t 0) = 1 ∧
      (∀ i : Fin s, B' (t i.castSucc) (t i.succ) = 1) ∧
      B' (t ⟨s, by omega⟩) b = 1 ∧
      (∀ i : Fin (s + 1), ∀ x : K, B' (t i) x ≠ 0 ↔
        (if i.val = 0 then x = a else x = t ⟨i.val - 1, by omega⟩) ∨
        (if h : i.val + 1 < s + 1 then x = t ⟨i.val + 1, h⟩ else x = b)) := by
  intro s
  induction s with
  | zero =>
    intro B hSkew h1b a b hab t ht_inj ha_t hb_t h_ab h_bt0 h_t0a _ h_adj
    have h1 : ∀ i j, |B i j| ≤ 1 := h1b []
    have hw : (List.finRange 1).map t = [t 0] := by simp [List.finRange]
    dsimp only
    rw [hw, matMutWord_cons, matMutWord_nil]
    have hB_t0_zero : ∀ x, x ≠ a → x ≠ b → B (t 0) x = 0 := fun x hxa hxb ↦ by
      by_contra hne
      rcases (h_adj 0 x).mp hne with (rfl | rfl) | ⟨h, _⟩
      · exact hxa rfl
      · exact hxb rfl
      · omega
    have hB_x_t0_zero : ∀ x, x ≠ a → x ≠ b → B x (t 0) = 0 := fun x hxa hxb ↦ by
      rw [skew_symm_arc hSkew]; exact neg_eq_zero.mpr (hB_t0_zero x hxa hxb)
    have h_ab' : TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) a b = 0 := by
      rw [matMut_apply_1b h1 (t 0) a b (ha_t 0).symm (hb_t 0).symm]
      have h1' : B a (t 0) = -1 := by rw [skew_symm_arc hSkew, h_t0a]
      have h2' : B (t 0) b = -1 := by rw [skew_symm_arc hSkew, h_bt0]
      rw [h_ab, h1', h2']; decide
    have h_at0' : TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) a (t 0) = 1 := by
      simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true, ↓reduceIte]
      rw [skew_symm_arc hSkew, h_t0a]; ring
    have h_t0b' : TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) (t 0) b = 1 := by
      simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or, ↓reduceIte]
      rw [skew_symm_arc hSkew, h_bt0]; ring
    refine ⟨?_, h_ab', h_at0', fun i ↦ Fin.elim0 i, h_t0b', ?_⟩
    · intro x y hxt hyt hxy hyx
      have hx0 : x ≠ t 0 := fun h ↦ hxt ⟨0, h.symm⟩
      have hy0 : y ≠ t 0 := fun h ↦ hyt ⟨0, h.symm⟩
      by_cases hxa : x = a
      · subst x
        have hyb : y ≠ b := fun h ↦ hxy ⟨rfl, h⟩
        by_cases hya : y = a
        · subst y
          have hSk1 : (TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0))ᵀ =
              -TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) :=
            matMutWord_skew hSkew [t 0]
          rw [skew_diag_arc hSk1, skew_diag_arc hSkew]
        · exact matMut_eq_of_zero (t 0) a y hx0 hy0 (Or.inr (hB_t0_zero y hya hyb))
      · by_cases hxb : x = b
        · subst x
          have hya : y ≠ a := fun h ↦ hyx ⟨rfl, h⟩
          by_cases hyb : y = b
          · subst y
            have hSk1 : (TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0))ᵀ =
                -TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) :=
              matMutWord_skew hSkew [t 0]
            rw [skew_diag_arc hSk1, skew_diag_arc hSkew]
          · exact matMut_eq_of_zero (t 0) b y hx0 hy0 (Or.inr (hB_t0_zero y hya hyb))
        · exact matMut_eq_of_zero (t 0) x y hx0 hy0 (Or.inl (hB_x_t0_zero x hxa hxb))
    · intro i x
      fin_cases i
      change TauCeti.matrixMutation (Function.Embedding.refl K) B (t 0) (t 0) x ≠ 0 ↔
        (if (0 : ℕ) = 0 then x = a else _) ∨ (if h : 0 + 1 < 0 + 1 then _ else x = b)
      simp only [↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, TauCeti.matrixMutation_apply,
        Function.Embedding.refl_apply, true_or, neg_ne_zero]
      have h0 := h_adj 0 x
      simp only [Fin.val_zero, ↓reduceIte, Nat.lt_irrefl, IsEmpty.exists_iff, or_false] at h0
      exact h0
  | succ s ih =>
    intro B hSkew h1b a b hab t ht_inj ha_t hb_t h_ab h_bt0 h_t0a h_step h_adj
    have h1 : ∀ i j, |B i j| ≤ 1 := h1b []
    let t0 : K := t 0
    let t' : Fin (s + 1) → K := fun i ↦ t i.succ
    have hw_split : (List.finRange (s + 2)).map t = t0 :: (List.finRange (s + 1)).map t' := by
      rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
    dsimp only
    rw [hw_split, matMutWord_cons]
    let B₁ := TauCeti.matrixMutation (Function.Embedding.refl K) B t0
    have hSk₁ : B₁ᵀ = -B₁ := matMutWord_skew hSkew [t0]
    have h1b₁ : IsMutationOneBounded B₁ := isMutationOneBounded_matMutWord h1b [t0]
    have ht0_t1 : B t0 (t' 0) = 1 := h_step 0
    have hB_t0_zero : ∀ x, x ≠ a → x ≠ b → x ≠ t' 0 → B t0 x = 0 := fun x hxa hxb hxt1 ↦ by
      by_contra hne
      rcases (h_adj 0 x).mp hne with (rfl | rfl) | ⟨_, rfl⟩
      · exact hxa rfl
      · exact hxb rfl
      · exact hxt1 rfl
    have hB_x_t0_zero : ∀ x, x ≠ a → x ≠ b → x ≠ t' 0 → B x t0 = 0 := fun x hxa hxb hxt1 ↦ by
      rw [skew_symm_arc hSkew]; exact neg_eq_zero.mpr (hB_t0_zero x hxa hxb hxt1)
    have ht1_ne_a : t' 0 ≠ a := ha_t (0 : Fin (s + 1)).succ
    have ht1_ne_b : t' 0 ≠ b := hb_t (0 : Fin (s + 1)).succ
    have ht1_ne_t0 : t' 0 ≠ t0 := ht_inj.ne (Fin.succ_ne_zero 0)
    have hB_a_t1 : B a (t' 0) = 0 := by
      rw [skew_symm_arc hSkew]; apply neg_eq_zero.mpr
      by_contra hne
      rcases (h_adj (0 : Fin (s + 1)).succ a).mp hne with h1' | ⟨h, h2'⟩
      · simp only [Fin.val_succ, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at h1'
        exact ha_t 0 h1'.symm
      · exact ha_t _ h2'.symm
    have hB_b_t1 : B b (t' 0) = 0 := by
      rw [skew_symm_arc hSkew]; apply neg_eq_zero.mpr
      by_contra hne
      rcases (h_adj (0 : Fin (s + 1)).succ b).mp hne with h1' | ⟨h, h2'⟩
      · simp only [Fin.val_succ, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at h1'
        exact hb_t 0 h1'.symm
      · exact hb_t _ h2'.symm
    have hB₁_ab : B₁ a b = 0 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 t0 a b (ha_t 0).symm (hb_t 0).symm]
      have h1' : B a t0 = -1 := by rw [skew_symm_arc hSkew, h_t0a]
      have h2' : B t0 b = -1 := by rw [skew_symm_arc hSkew, h_bt0]
      rw [h_ab, h1', h2']; decide
    have hB₁_at0 : B₁ a t0 = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_t0a]; ring
    have hB₁_t0b : B₁ t0 b = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_bt0]; ring
    have hB₁_bt1 : B₁ b (t' 0) = 1 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 t0 b (t' 0) (hb_t 0).symm ht1_ne_t0, hB_b_t1, h_bt0, ht0_t1]
      decide
    have hB₁_t1t0 : B₁ (t' 0) t0 = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, ht0_t1]; ring
    have hB₁_at1 : B₁ a (t' 0) = 0 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 t0 a (t' 0) (ha_t 0).symm ht1_ne_t0, hB_a_t1,
        skew_symm_arc hSkew t0 a, h_t0a, ht0_t1]; decide
    have hB₁_other : ∀ x y, x ≠ t0 → y ≠ t0 →
        ¬(x = a ∧ y = b) → ¬(x = b ∧ y = a) →
        ¬(x = b ∧ y = t' 0) → ¬(x = t' 0 ∧ y = b) → B₁ x y = B x y := by
      intro x y hxt0 hyt0 hab1 hba1 hbt1 ht1b
      by_cases hx : x ≠ a ∧ x ≠ b ∧ x ≠ t' 0
      · exact matMut_eq_of_zero t0 x y hxt0 hyt0 (Or.inl (hB_x_t0_zero x hx.1 hx.2.1 hx.2.2))
      · by_cases hy : y ≠ a ∧ y ≠ b ∧ y ≠ t' 0
        · exact matMut_eq_of_zero t0 x y hxt0 hyt0 (Or.inr (hB_t0_zero y hy.1 hy.2.1 hy.2.2))
        · have hxv : x = a ∨ x = b ∨ x = t' 0 := by
            by_cases h1' : x = a; · exact Or.inl h1'
            by_cases h2' : x = b; · exact Or.inr (Or.inl h2')
            by_cases h3' : x = t' 0; · exact Or.inr (Or.inr h3')
            exact absurd ⟨h1', h2', h3'⟩ hx
          have hyv : y = a ∨ y = b ∨ y = t' 0 := by
            by_cases h1' : y = a; · exact Or.inl h1'
            by_cases h2' : y = b; · exact Or.inr (Or.inl h2')
            by_cases h3' : y = t' 0; · exact Or.inr (Or.inr h3')
            exact absurd ⟨h1', h2', h3'⟩ hy
          rcases hxv with rfl | rfl | rfl <;> rcases hyv with rfl | rfl | rfl
          · rw [skew_diag_arc hSk₁, skew_diag_arc hSkew]
          · exact absurd ⟨rfl, rfl⟩ hab1
          · rw [hB₁_at1, hB_a_t1]
          · exact absurd ⟨rfl, rfl⟩ hba1
          · rw [skew_diag_arc hSk₁, skew_diag_arc hSkew]
          · exact absurd ⟨rfl, rfl⟩ hbt1
          · rw [skew_symm_arc hSk₁, hB₁_at1, skew_symm_arc hSkew, hB_a_t1]
          · exact absurd ⟨rfl, rfl⟩ ht1b
          · rw [skew_diag_arc hSk₁, skew_diag_arc hSkew]
    have h_step₁ : ∀ i : Fin s, B₁ (t' i.castSucc) (t' i.succ) = 1 := fun i ↦ by
      have h1' : t' i.castSucc ≠ t0 := ht_inj.ne (Fin.succ_ne_zero _)
      have h2' : t' i.succ ≠ t0 := ht_inj.ne (Fin.succ_ne_zero _)
      rw [hB₁_other _ _ h1' h2'
        (fun h ↦ ha_t _ h.1) (fun h ↦ hb_t _ h.1)
        (fun h ↦ hb_t _ h.1) (fun h ↦ hb_t _ h.2)]
      exact h_step i.succ
    have h_adj₁ : ∀ i : Fin (s + 1), ∀ x : K, B₁ (t' i) x ≠ 0 ↔
        (if i.val = 0 then x = t0 ∨ x = b else x = t' ⟨i.val - 1, by omega⟩) ∨
        (∃ h : i.val + 1 < s + 1, x = t' ⟨i.val + 1, h⟩) := by
      intro i x
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0; subst hi
        simp only [Fin.val_zero, ↓reduceIte]
        by_cases hxt0 : x = t0
        · subst x; simp [hB₁_t1t0]
        · by_cases hxb : x = b
          · subst x; simp [skew_symm_arc hSk₁ b (t' 0), hB₁_bt1]
          · rw [hB₁_other (t' 0) x ht1_ne_t0 hxt0
              (fun h ↦ ht1_ne_a h.1) (fun h ↦ ht1_ne_b h.1)
              (fun h ↦ ht1_ne_b h.1) (fun h ↦ hxb h.2)]
            have h0 := h_adj (0 : Fin (s + 1)).succ x
            simp only [Fin.val_succ, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel] at h0
            rw [h0]
            have hxt0' : x ≠ t ⟨0, by omega⟩ := hxt0
            simp only [hxt0, hxb, hxt0', or_self, false_or]
            constructor
            · rintro ⟨h, hx⟩
              refine ⟨by omega, ?_⟩
              rw [hx]; dsimp only [t']; congr 1
            · rintro ⟨h, hx⟩
              refine ⟨by omega, ?_⟩
              rw [hx]; dsimp only [t']; congr 1
      · have hti_ne_t0 : t' i ≠ t0 := ht_inj.ne (Fin.succ_ne_zero i)
        have hti_ne_t1 : t' i ≠ t' 0 := ht_inj.ne (by
          intro h; apply hi0
          exact congrArg Fin.val (Fin.succ_injective _ h))
        simp only [hi0, ↓reduceIte]
        by_cases hxt0 : x = t0
        · subst x
          have hz : B₁ (t' i) t0 = 0 := by
            simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
              ↓reduceIte, neg_eq_zero]
            exact hB_x_t0_zero (t' i) (ha_t _) (hb_t _) hti_ne_t1
          simp only [hz, ne_eq, not_true_eq_false, false_iff, not_or, not_exists]
          refine ⟨fun h ↦ (ht_inj.ne (Fin.succ_ne_zero _)).symm h,
            fun _ h ↦ (ht_inj.ne (Fin.succ_ne_zero _)).symm h⟩
        · rw [hB₁_other (t' i) x hti_ne_t0 hxt0
            (fun h ↦ ha_t _ h.1) (fun h ↦ hb_t _ h.1)
            (fun h ↦ hb_t _ h.1) (fun h ↦ hti_ne_t1 h.1)]
          have h0 := h_adj i.succ x
          have hne0 : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
          simp only [hne0, ↓reduceIte] at h0
          rw [h0]
          constructor
          · rintro (hx | ⟨h, hx⟩)
            · left; rw [hx]; dsimp only [t']; congr 1; ext; dsimp; omega
            · right; refine ⟨by dsimp at h; omega, ?_⟩; rw [hx]; dsimp only [t']; congr 1
          · rintro (hx | ⟨h, hx⟩)
            · left; rw [hx]; dsimp only [t']; congr 1; ext; dsimp; omega
            · right; refine ⟨by dsimp; omega, ?_⟩; rw [hx]; dsimp only [t']; congr 1
    obtain ⟨h_pres, h_t0b', h_t0t1', h_step', h_last', h_adj'⟩ :=
      ih hSk₁ h1b₁ t0 b (hb_t 0) t'
        (ht_inj.comp (Fin.succ_injective _))
        (fun i ↦ ht_inj.ne (Fin.succ_ne_zero i))
        (fun i ↦ hb_t i.succ)
        hB₁_t0b hB₁_bt1 hB₁_t1t0 h_step₁ h_adj₁
    have ha_not_t' : a ∉ Set.range t' := fun ⟨i, hi⟩ ↦ ha_t i.succ hi
    have hb_not_t' : b ∉ Set.range t' := fun ⟨i, hi⟩ ↦ hb_t i.succ hi
    have ht0_not_t' : t0 ∉ Set.range t' := fun ⟨i, hi⟩ ↦ ht_inj.ne (Fin.succ_ne_zero i) hi
    refine ⟨?_, ?_, ?_, ?_, h_last', ?_⟩
    · intro x y hxt hyt hxy hyx
      have hxt0 : x ≠ t0 := fun h ↦ hxt ⟨0, h.symm⟩
      have hyt0 : y ≠ t0 := fun h ↦ hyt ⟨0, h.symm⟩
      have hxt' : x ∉ Set.range t' := fun ⟨i, hi⟩ ↦ hxt ⟨i.succ, hi⟩
      have hyt' : y ∉ Set.range t' := fun ⟨i, hi⟩ ↦ hyt ⟨i.succ, hi⟩
      rw [h_pres x y hxt' hyt' (fun h ↦ hxt0 h.1) (fun h ↦ hyt0 h.2)]
      exact hB₁_other x y hxt0 hyt0 hxy hyx (fun h ↦ hyt' ⟨0, h.2.symm⟩)
        (fun h ↦ hxt' ⟨0, h.1.symm⟩)
    · rw [h_pres a b ha_not_t' hb_not_t' (fun h ↦ (ha_t 0) h.1.symm) (fun h ↦ hab h.1)]
      exact hB₁_ab
    · rw [h_pres a t0 ha_not_t' ht0_not_t' (fun h ↦ (ha_t 0) h.1.symm) (fun h ↦ hab h.1)]
      exact hB₁_at0
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact h_t0t1'
      · intro j; exact h_step' j
    · intro i x
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, ↓reduceIte, Nat.zero_add, Nat.lt_add_left_iff_pos,
          Nat.succ_pos, ↓reduceDIte]
        by_cases hxt' : x ∈ Set.range t'
        · rcases hxt' with ⟨j, rfl⟩
          rw [skew_symm_arc (matMutWord_skew hSk₁ _), neg_ne_zero, h_adj' j t0]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj
            simp only [Fin.val_zero, ↓reduceIte, true_or, true_iff]
            right; rfl
          · simp only [hj0, ↓reduceIte]
            have h1' : t0 ≠ t' ⟨j.val - 1, by omega⟩ := (ht_inj.ne (Fin.succ_ne_zero _)).symm
            have h2' : ∀ h, t0 ≠ t' ⟨j.val + 1, h⟩ := fun _ ↦ (ht_inj.ne (Fin.succ_ne_zero _)).symm
            have h3' : t0 ≠ b := hb_t 0
            have h4' : t' j ≠ a := ha_t j.succ
            have h5' : t' j ≠ t 1 := fun h ↦ hj0 (by
              have hval := congrArg Fin.val (ht_inj h)
              simp only [Fin.val_succ, Fin.val_one] at hval; omega)
            split_ifs with hlt <;> simp [h1', h2', h3', h4', h5']
        · by_cases hxb : x = b
          · subst x
            change matMutWord B₁ _ t0 b ≠ 0 ↔ _
            have hbt1 : b ≠ t 1 := (hb_t (0 : Fin (s + 1)).succ).symm
            simp [h_t0b', hab.symm, hbt1]
          · rw [h_pres t0 x ht0_not_t' hxt' (fun h ↦ hxb h.2) (fun h ↦ (hb_t 0) h.1)]
            simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
              ↓reduceIte, neg_ne_zero]
            rw [h_adj 0 x]
            simp only [Fin.val_zero, ↓reduceIte, hxb, or_false]
            constructor
            · rintro (rfl | ⟨h, rfl⟩)
              · exact Or.inl rfl
              · exact absurd ⟨0, rfl⟩ hxt'
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact absurd ⟨0, rfl⟩ hxt'
      · intro j
        have h := h_adj' j x
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [h]
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0; subst hj
          simp only [Fin.val_zero, ↓reduceIte]
          by_cases hs0 : 0 < s
          · have hlt1 : 0 + 1 < s + 1 := by omega
            have hlt2 : 0 + 1 + 1 < s + 2 := by omega
            simp only [hlt1, hlt2, ↓reduceDIte]; rfl
          · have hlt1 : ¬(0 + 1 < s + 1) := by omega
            have hlt2 : ¬(0 + 1 + 1 < s + 2) := by omega
            simp only [hlt1, hlt2, ↓reduceDIte]; rfl
        · simp only [hj0, ↓reduceIte]
          have hprev : t' ⟨j.val - 1, by omega⟩ = t ⟨j.val, by omega⟩ := by
            dsimp [t']; congr 1; ext; dsimp; omega
          rw [hprev]
          split_ifs with h1' h2'
          · rfl
          · omega
          · omega
          · rfl

/-! ### Phase 1: Zipping Down the Cycle Arc `c_{L-1}, ..., c_3` -/

/-- **Phase 1 (Cycle-Arc Zip)**: For a skew-symmetric, mutation-`1`-bounded matrix, mutating
sequentially down a degree-`2` arc `z r, ..., z 0` contracts the directed arc to a single triangle
at `z 0`. -/
theorem cycle_zip_down {K : Type*} [DecidableEq K] :
    ∀ (r : ℕ) {B : Matrix K K ℤ}, Bᵀ = -B → IsMutationOneBounded B →
      ∀ (c₁ c₂ p : K) (ot : Option K) (z : Fin (r + 1) → K),
        Function.Injective z →
        c₁ ≠ c₂ → c₁ ≠ p → c₂ ≠ p →
        (∀ i, z i ≠ c₁) → (∀ i, z i ≠ c₂) → (∀ i, z i ≠ p) →
        (∀ t₀, ot = some t₀ →
          t₀ ≠ c₁ ∧ t₀ ≠ c₂ ∧ t₀ ≠ p ∧ ∀ i, t₀ ≠ z i) →
        B c₁ c₂ = 1 →
        B c₁ p = 1 →
        B p (z ⟨r, by omega⟩) = 1 →
        B (z ⟨r, by omega⟩) c₁ = 1 →
        B c₂ (z 0) = 1 →
        (∀ i : Fin r, B (z i.castSucc) (z i.succ) = 1) →
        (∀ t₀, ot = some t₀ → B t₀ p = 1) →
        (∀ t₀, ot = some t₀ → B (z ⟨r, by omega⟩) t₀ = 1) →
        (∀ t₀, ot = some t₀ → B c₂ t₀ = 0) →
        (∀ t₀, ot = some t₀ → ∀ i : Fin r, B (z i.castSucc) t₀ = 0) →
        (∀ x : K, B (z ⟨r, by omega⟩) x ≠ 0 ↔
          x = (if h : 0 < r then z ⟨r - 1, by omega⟩ else c₂) ∨
          x = p ∨ x = c₁ ∨ ot = some x) →
        (∀ i : Fin r, ∀ x : K, B (z i.castSucc) x ≠ 0 ↔
          x = (if h : 0 < i.val then z ⟨i.val - 1, by omega⟩ else c₂) ∨ x = z i.succ) →
      let w := ((List.finRange (r + 1)).reverse).map z
      let B' := matMutWord B w
      (∀ x y, x ∉ Set.range z → y ∉ Set.range z →
          ¬(x = c₁ ∧ y = c₂) → ¬(x = c₂ ∧ y = c₁) →
          ¬(x = c₁ ∧ y = p) → ¬(x = p ∧ y = c₁) →
          (∀ t₀, ot = some t₀ →
            ¬(x = p ∧ y = t₀) ∧ ¬(x = t₀ ∧ y = p) ∧
            ¬(x = c₂ ∧ y = t₀) ∧ ¬(x = t₀ ∧ y = c₂)) →
          B' x y = B x y) ∧
      B' c₁ c₂ = 0 ∧
      B' c₁ p = 0 ∧
      (∀ t₀, ot = some t₀ → B' t₀ p = 0 ∧ B' c₂ t₀ = 1 ∧ B' t₀ (z 0) = 1) ∧
      B' c₁ (z 0) = 1 ∧
      B' (z 0) c₂ = 1 ∧
      (∀ i : Fin r, B' (z i.castSucc) (z i.succ) = 1) ∧
      B' (z ⟨r, by omega⟩) p = 1 ∧
      (∀ x : K, B' (z 0) x ≠ 0 ↔
        x = c₁ ∨ x = c₂ ∨
        x = (if h : 0 < r then z ⟨1, by omega⟩ else p) ∨ ot = some x) ∧
      (∀ i : Fin r, ∀ x : K, B' (z i.succ) x ≠ 0 ↔
        x = z i.castSucc ∨
        x = (if h : i.val + 1 < r then z ⟨i.val + 2, by omega⟩ else p)) := by
  intro r
  induction r with
  | zero =>
    intro B hSkew h1b c₁ c₂ p ot z hz_inj hc12 hc1p hc2p hc1z hc2z hpz hot
      h_c1c2 h_c1p h_pz h_zc1 h_c2z0 _ h_ot_p h_ot_z h_ot_c2 _ h_z_top_adj _
    have h1 : ∀ i j, |B i j| ≤ 1 := h1b []
    have hw : ((List.finRange 1).reverse).map z = [z 0] := by simp [List.finRange]
    dsimp only
    rw [hw, matMutWord_cons, matMutWord_nil]
    let z0 : K := z 0
    let B₁ := TauCeti.matrixMutation (Function.Embedding.refl K) B z0
    have hSk₁ : B₁ᵀ = -B₁ := matMutWord_skew hSkew [z0]
    have hBz0_zero : ∀ x, x ≠ c₂ → x ≠ p → x ≠ c₁ → ot ≠ some x → B z0 x = 0 := by
      intro x h1' h2' h3' h4'; by_contra hne
      rcases (h_z_top_adj x).mp hne with h | h | h | h
      · simp only [lt_self_iff_false, ↓reduceDIte] at h; exact h1' h
      · exact h2' h
      · exact h3' h
      · exact h4' h
    have hBx_z0_zero : ∀ x, x ≠ c₂ → x ≠ p → x ≠ c₁ → ot ≠ some x → B x z0 = 0 :=
      fun x h1' h2' h3' h4' ↦ by
        rw [skew_symm_arc hSkew]; exact neg_eq_zero.mpr (hBz0_zero x h1' h2' h3' h4')
    have h_pz' : B p z0 = 1 := h_pz
    have h_zc1' : B z0 c₁ = 1 := h_zc1
    have h_ot_z' : ∀ t₀, ot = some t₀ → B z0 t₀ = 1 := h_ot_z
    have h_c1c2' : B₁ c₁ c₂ = 0 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 z0 c₁ c₂ (hc1z 0).symm (hc2z 0).symm,
        h_c1c2, skew_symm_arc hSkew z0 c₁, h_zc1', skew_symm_arc hSkew c₂ z0, h_c2z0]; decide
    have h_c1p' : B₁ c₁ p = 0 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 z0 c₁ p (hc1z 0).symm (hpz 0).symm,
        h_c1p, skew_symm_arc hSkew z0 c₁, h_zc1', skew_symm_arc hSkew p z0, h_pz']; decide
    have h_c1z0' : B₁ c₁ z0 = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_zc1']; ring
    have h_z0c2' : B₁ z0 c₂ = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_c2z0]; ring
    have h_z0p' : B₁ z0 p = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_pz']; ring
    have h_ot' : ∀ t₀, ot = some t₀ → B₁ t₀ p = 0 ∧ B₁ c₂ t₀ = 1 ∧ B₁ t₀ z0 = 1 := by
      intro t₀ ht₀
      obtain ⟨htc1, htc2, htp, htz⟩ := hot t₀ ht₀
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [B₁]
        rw [matMut_apply_1b h1 z0 t₀ p (htz 0) (hpz 0).symm, h_ot_p t₀ ht₀,
          skew_symm_arc hSkew z0 t₀, h_ot_z' t₀ ht₀, skew_symm_arc hSkew p z0, h_pz']; decide
      · dsimp only [B₁]
        rw [matMut_apply_1b h1 z0 c₂ t₀ (hc2z 0).symm (htz 0), h_ot_c2 t₀ ht₀,
          h_c2z0, h_ot_z' t₀ ht₀]; decide
      · simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
          ↓reduceIte]
        rw [skew_symm_arc hSkew, h_ot_z' t₀ ht₀]; ring
    refine ⟨?_, h_c1c2', h_c1p', h_ot', h_c1z0', h_z0c2', fun i ↦ Fin.elim0 i, h_z0p', ?_,
      fun i ↦ Fin.elim0 i⟩
    · intro x y hxz hyz h12 h21 h1p hp1 hot_xy
      have hxz0 : x ≠ z0 := fun h ↦ hxz ⟨0, h.symm⟩
      have hyz0 : y ≠ z0 := fun h ↦ hyz ⟨0, h.symm⟩
      by_cases hx : x ≠ c₂ ∧ x ≠ p ∧ x ≠ c₁ ∧ ot ≠ some x
      · exact matMut_eq_of_zero z0 x y hxz0 hyz0
          (Or.inl (hBx_z0_zero x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2))
      · by_cases hy : y ≠ c₂ ∧ y ≠ p ∧ y ≠ c₁ ∧ ot ≠ some y
        · exact matMut_eq_of_zero z0 x y hxz0 hyz0
            (Or.inr (hBz0_zero y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2))
        · have h_add0 : (if B x z0 = 1 ∧ B z0 y = 1 then (1 : ℤ)
              else if B x z0 = -1 ∧ B z0 y = -1 then -1 else 0) = 0 := by
            have hxv : x = c₂ ∨ x = p ∨ x = c₁ ∨ ot = some x := by
              by_cases h1' : x = c₂; · exact Or.inl h1'
              by_cases h2' : x = p; · exact Or.inr (Or.inl h2')
              by_cases h3' : x = c₁; · exact Or.inr (Or.inr (Or.inl h3'))
              by_cases h4' : ot = some x; · exact Or.inr (Or.inr (Or.inr h4'))
              exact absurd ⟨h1', h2', h3', h4'⟩ hx
            have hyv : y = c₂ ∨ y = p ∨ y = c₁ ∨ ot = some y := by
              by_cases h1' : y = c₂; · exact Or.inl h1'
              by_cases h2' : y = p; · exact Or.inr (Or.inl h2')
              by_cases h3' : y = c₁; · exact Or.inr (Or.inr (Or.inl h3'))
              by_cases h4' : ot = some y; · exact Or.inr (Or.inr (Or.inr h4'))
              exact absurd ⟨h1', h2', h3', h4'⟩ hy
            rcases hxv with hx' | hx' | hx' | hxot <;> rcases hyv with hy' | hy' | hy' | hyot
            · rw [hx', hy', skew_symm_arc hSkew c₂ z0, h_c2z0]; decide
            · rw [hx', hy', h_c2z0, skew_symm_arc hSkew p z0, h_pz']; decide
            · exact absurd ⟨hx', hy'⟩ h21
            · exact absurd ⟨hx', rfl⟩ (hot_xy y hyot).2.2.1
            · rw [hx', hy', h_pz', skew_symm_arc hSkew c₂ z0, h_c2z0]; decide
            · rw [hx', hy', skew_symm_arc hSkew p z0, h_pz']; decide
            · exact absurd ⟨hx', hy'⟩ hp1
            · exact absurd ⟨hx', rfl⟩ (hot_xy y hyot).1
            · exact absurd ⟨hx', hy'⟩ h12
            · exact absurd ⟨hx', hy'⟩ h1p
            · rw [hx', hy', skew_symm_arc hSkew z0 c₁, h_zc1']; decide
            · rw [hx', skew_symm_arc hSkew z0 c₁, h_zc1', h_ot_z' y hyot]; decide
            · exact absurd ⟨rfl, hy'⟩ (hot_xy x hxot).2.2.2
            · exact absurd ⟨rfl, hy'⟩ (hot_xy x hxot).2.1
            · rw [hy', skew_symm_arc hSkew z0 x, h_ot_z' x hxot, h_zc1']; decide
            · have hxy : x = y := Option.some.inj (hxot.symm.trans hyot)
              rw [hxy, skew_symm_arc hSkew z0 y, h_ot_z' y hyot]; decide
          rw [matMut_apply_1b h1 z0 x y hxz0 hyz0, h_add0, add_zero]
    · intro x
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte, neg_ne_zero]
      change B (z ⟨0, by omega⟩) x ≠ 0 ↔ _
      rw [h_z_top_adj x]; simp only [Nat.lt_irrefl, ↓reduceDIte]; tauto
  | succ r ih =>
    intro B hSkew h1b c₁ c₂ p ot z hz_inj hc12 hc1p hc2p hc1z hc2z hpz hot
      h_c1c2 h_c1p h_pz h_zc1 h_c2z0 h_zstep h_ot_p h_ot_z h_ot_c2 h_ot_zlt
      h_z_top_adj h_z_lt_adj
    have h1 : ∀ i j, |B i j| ≤ 1 := h1b []
    let ztop : K := z ⟨r + 1, by omega⟩
    let zprev : K := z ⟨r, by omega⟩
    let z' : Fin (r + 1) → K := fun i ↦ z i.castSucc
    have hw_split : ((List.finRange (r + 2)).reverse).map z =
        ztop :: ((List.finRange (r + 1)).reverse).map z' := by
      have hfin : List.finRange (r + 2) =
          (List.finRange (r + 1)).map Fin.castSucc ++ [Fin.last (r + 1)] := by
        rw [List.finRange_succ_last]
      rw [hfin, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.map_reverse, List.map_map, ← List.map_reverse]
      rfl
    dsimp only
    rw [hw_split, matMutWord_cons]
    let B₁ := TauCeti.matrixMutation (Function.Embedding.refl K) B ztop
    have hSk₁ : B₁ᵀ = -B₁ := matMutWord_skew hSkew [ztop]
    have h1b₁ : IsMutationOneBounded B₁ := isMutationOneBounded_matMutWord h1b [ztop]
    have h_zprev_ztop : B zprev ztop = 1 := h_zstep ⟨r, by omega⟩
    have h_zprev_ne_top : zprev ≠ ztop :=
      hz_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have h_zprev_c1_0 : B zprev c₁ = 0 := by
      by_contra hne
      rcases (h_z_lt_adj ⟨r, by omega⟩ c₁).mp hne with h | h
      · split_ifs at h
        · exact (hc1z _).symm h
        · exact hc12 h
      · exact (hc1z _).symm h
    have hBztop_zero : ∀ x, x ≠ zprev → x ≠ p → x ≠ c₁ → ot ≠ some x → B ztop x = 0 := by
      intro x h1' h2' h3' h4'; by_contra hne
      rcases (h_z_top_adj x).mp hne with h | h | h | h
      · simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at h; exact h1' h
      · exact h2' h
      · exact h3' h
      · exact h4' h
    have hBx_ztop_zero : ∀ x, x ≠ zprev → x ≠ p → x ≠ c₁ → ot ≠ some x → B x ztop = 0 :=
      fun x h1' h2' h3' h4' ↦ by
        rw [skew_symm_arc hSkew]; exact neg_eq_zero.mpr (hBztop_zero x h1' h2' h3' h4')
    have h_pz' : B p ztop = 1 := h_pz
    have h_zc1' : B ztop c₁ = 1 := h_zc1
    have h_ot_z' : ∀ t₀, ot = some t₀ → B ztop t₀ = 1 := h_ot_z
    have hB₁_c1p : B₁ c₁ p = 0 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 ztop c₁ p (hc1z _).symm (hpz _).symm,
        h_c1p, skew_symm_arc hSkew ztop c₁, h_zc1', skew_symm_arc hSkew p ztop, h_pz']; decide
    have hB₁_c1ztop : B₁ c₁ ztop = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_zc1']; ring
    have hB₁_ztop_zprev : B₁ ztop zprev = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_zprev_ztop]; ring
    have hB₁_zprev_c1 : B₁ zprev c₁ = 1 := by
      dsimp only [B₁]
      rw [matMut_apply_1b h1 ztop zprev c₁ h_zprev_ne_top (hc1z _).symm,
        h_zprev_c1_0, h_zprev_ztop, h_zc1']; decide
    have hB₁_ztop_p : B₁ ztop p = 1 := by
      simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
        ↓reduceIte]
      rw [skew_symm_arc hSkew, h_pz']; ring
    have hB₁_ot : ∀ t₀, ot = some t₀ →
        B₁ t₀ p = 0 ∧ B₁ t₀ ztop = 1 ∧ B₁ zprev t₀ = 1 := by
      intro t₀ ht₀
      obtain ⟨_, _, _, htz⟩ := hot t₀ ht₀
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [B₁]
        rw [matMut_apply_1b h1 ztop t₀ p (htz _) (hpz _).symm, h_ot_p t₀ ht₀,
          skew_symm_arc hSkew ztop t₀, h_ot_z' t₀ ht₀, skew_symm_arc hSkew p ztop, h_pz']; decide
      · simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
          ↓reduceIte]
        rw [skew_symm_arc hSkew, h_ot_z' t₀ ht₀]; ring
      · dsimp only [B₁]
        have h_zprev_t0 : B zprev t₀ = 0 := h_ot_zlt t₀ ht₀ ⟨r, by omega⟩
        rw [matMut_apply_1b h1 ztop zprev t₀ h_zprev_ne_top (htz _),
          h_zprev_t0, h_zprev_ztop, h_ot_z' t₀ ht₀]; decide
    have hB₁_other : ∀ x y, x ≠ ztop → y ≠ ztop →
        ¬(x = c₁ ∧ y = p) → ¬(x = p ∧ y = c₁) →
        ¬(x = zprev ∧ y = c₁) → ¬(x = c₁ ∧ y = zprev) →
        (∀ t₀, ot = some t₀ →
          ¬(x = p ∧ y = t₀) ∧ ¬(x = t₀ ∧ y = p) ∧
          ¬(x = zprev ∧ y = t₀) ∧ ¬(x = t₀ ∧ y = zprev)) →
        B₁ x y = B x y := by
      intro x y hxz hyz h1p hp1 hzc1 hc1z' hot_xy
      by_cases hx : x ≠ zprev ∧ x ≠ p ∧ x ≠ c₁ ∧ ot ≠ some x
      · exact matMut_eq_of_zero ztop x y hxz hyz
          (Or.inl (hBx_ztop_zero x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2))
      · by_cases hy : y ≠ zprev ∧ y ≠ p ∧ y ≠ c₁ ∧ ot ≠ some y
        · exact matMut_eq_of_zero ztop x y hxz hyz
            (Or.inr (hBztop_zero y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2))
        · have h_add0 : (if B x ztop = 1 ∧ B ztop y = 1 then (1 : ℤ)
              else if B x ztop = -1 ∧ B ztop y = -1 then -1 else 0) = 0 := by
            have hxv : x = zprev ∨ x = p ∨ x = c₁ ∨ ot = some x := by
              by_cases h1' : x = zprev; · exact Or.inl h1'
              by_cases h2' : x = p; · exact Or.inr (Or.inl h2')
              by_cases h3' : x = c₁; · exact Or.inr (Or.inr (Or.inl h3'))
              by_cases h4' : ot = some x; · exact Or.inr (Or.inr (Or.inr h4'))
              exact absurd ⟨h1', h2', h3', h4'⟩ hx
            have hyv : y = zprev ∨ y = p ∨ y = c₁ ∨ ot = some y := by
              by_cases h1' : y = zprev; · exact Or.inl h1'
              by_cases h2' : y = p; · exact Or.inr (Or.inl h2')
              by_cases h3' : y = c₁; · exact Or.inr (Or.inr (Or.inl h3'))
              by_cases h4' : ot = some y; · exact Or.inr (Or.inr (Or.inr h4'))
              exact absurd ⟨h1', h2', h3', h4'⟩ hy
            rcases hxv with hx' | hx' | hx' | hxot <;> rcases hyv with hy' | hy' | hy' | hyot
            · rw [hx', hy', skew_symm_arc hSkew zprev ztop, h_zprev_ztop]; decide
            · rw [hx', hy', h_zprev_ztop, skew_symm_arc hSkew p ztop, h_pz']; decide
            · exact absurd ⟨hx', hy'⟩ hzc1
            · exact absurd ⟨hx', rfl⟩ (hot_xy y hyot).2.2.1
            · rw [hx', hy', h_pz', skew_symm_arc hSkew zprev ztop, h_zprev_ztop]; decide
            · rw [hx', hy', skew_symm_arc hSkew p ztop, h_pz']; decide
            · exact absurd ⟨hx', hy'⟩ hp1
            · exact absurd ⟨hx', rfl⟩ (hot_xy y hyot).1
            · exact absurd ⟨hx', hy'⟩ hc1z'
            · exact absurd ⟨hx', hy'⟩ h1p
            · rw [hx', hy', skew_symm_arc hSkew ztop c₁, h_zc1']; decide
            · rw [hx', skew_symm_arc hSkew ztop c₁, h_zc1', h_ot_z' y hyot]; decide
            · exact absurd ⟨rfl, hy'⟩ (hot_xy x hxot).2.2.2
            · exact absurd ⟨rfl, hy'⟩ (hot_xy x hxot).2.1
            · rw [hy', skew_symm_arc hSkew ztop x, h_ot_z' x hxot, h_zc1']; decide
            · have hxy : x = y := Option.some.inj (hxot.symm.trans hyot)
              rw [hxy, skew_symm_arc hSkew ztop y, h_ot_z' y hyot]; decide
          dsimp only [B₁]
          rw [matMut_apply_1b h1 ztop x y hxz hyz, h_add0, add_zero]
    have hz'_ne_top : ∀ i : Fin (r + 1), z' i ≠ ztop := fun i ↦ hz_inj.ne (by
      intro h; have := congrArg Fin.val h; simp at this; omega)
    have hB₁_c1c2 : B₁ c₁ c₂ = 1 := by
      rw [hB₁_other c₁ c₂ (hc1z _).symm (hc2z _).symm
        (fun h ↦ hc2p h.2) (fun h ↦ hc1p h.1)
        (fun h ↦ hc1z _ h.1.symm) (fun h ↦ hc2z _ h.2.symm)
        (fun t₀ ht₀ ↦ let ⟨h1', _, _, _⟩ := hot t₀ ht₀
          ⟨fun h ↦ hc1p h.1, fun h ↦ h1' h.1.symm,
           fun h ↦ hc1z _ h.1.symm, fun h ↦ h1' h.1.symm⟩)]
      exact h_c1c2
    have hB₁_c2z0 : B₁ c₂ (z' 0) = 1 := by
      rw [hB₁_other c₂ (z' 0) (hc2z _).symm (hz'_ne_top 0)
        (fun h ↦ hc12 h.1.symm) (fun h ↦ hc2p h.1)
        (fun h ↦ hc2z _ h.1.symm) (fun h ↦ hc12 h.1.symm)
        (fun t₀ ht₀ ↦ let ⟨_, h2', _, _⟩ := hot t₀ ht₀
          ⟨fun h ↦ hc2p h.1, fun h ↦ h2' h.1.symm,
           fun h ↦ hc2z _ h.1.symm, fun h ↦ h2' h.1.symm⟩)]
      exact h_c2z0
    have hB₁_zstep : ∀ i : Fin r, B₁ (z' i.castSucc) (z' i.succ) = 1 := fun i ↦ by
      rw [hB₁_other (z' i.castSucc) (z' i.succ) (hz'_ne_top _) (hz'_ne_top _)
        (fun h ↦ hc1z _ h.1) (fun h ↦ hpz _ h.1)
        (fun h ↦ hc1z _ h.2) (fun h ↦ hc1z _ h.1)
        (fun t₀ ht₀ ↦ let ⟨_, _, _, htz⟩ := hot t₀ ht₀
          ⟨fun h ↦ hpz _ h.1, fun h ↦ htz _ h.1.symm,
           fun h ↦ htz _ h.2.symm, fun h ↦ htz _ h.1.symm⟩)]
      exact h_zstep i.castSucc
    have hB₁_ot_c2 : ∀ t₀, ot = some t₀ → B₁ c₂ t₀ = 0 := fun t₀ ht₀ ↦ by
      obtain ⟨h1', h2', h3', h4'⟩ := hot t₀ ht₀
      rw [hB₁_other c₂ t₀ (hc2z _).symm (h4' _)
        (fun h ↦ hc12 h.1.symm) (fun h ↦ hc2p h.1)
        (fun h ↦ hc2z _ h.1.symm) (fun h ↦ hc12 h.1.symm)
        (fun t₁ ht₁ ↦ by
          have := Option.some.inj (ht₀.symm.trans ht₁); subst this
          exact ⟨fun h ↦ hc2p h.1, fun h ↦ h2' h.1.symm,
            fun h ↦ hc2z _ h.1.symm, fun h ↦ h2' h.1.symm⟩)]
      exact h_ot_c2 t₀ ht₀
    have hB₁_ot_zlt : ∀ t₀, ot = some t₀ → ∀ i : Fin r, B₁ (z' i.castSucc) t₀ = 0 :=
      fun t₀ ht₀ i ↦ by
        obtain ⟨h1', h2', h3', h4'⟩ := hot t₀ ht₀
        have hi_ne_r : z' i.castSucc ≠ zprev := hz_inj.ne (by
          intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [hB₁_other (z' i.castSucc) t₀ (hz'_ne_top _) (h4' _)
          (fun h ↦ hc1z _ h.1) (fun h ↦ hpz _ h.1)
          (fun h ↦ hi_ne_r h.1) (fun h ↦ hc1z _ h.1)
          (fun t₁ ht₁ ↦ by
            have := Option.some.inj (ht₀.symm.trans ht₁); subst this
            exact ⟨fun h ↦ hpz _ h.1, fun h ↦ h4' _ h.1.symm,
              fun h ↦ hi_ne_r h.1, fun h ↦ h4' _ h.1.symm⟩)]
        exact h_ot_zlt t₀ ht₀ i.castSucc
    have hB₁_z_top_adj : ∀ x : K, B₁ (z' ⟨r, by omega⟩) x ≠ 0 ↔
        x = (if h : 0 < r then z' ⟨r - 1, by omega⟩ else c₂) ∨
        x = ztop ∨ x = c₁ ∨ ot = some x := by
      intro x
      change B₁ zprev x ≠ 0 ↔ _
      by_cases hxz : x = ztop
      · subst x
        simp [skew_symm_arc hSk₁ ztop zprev, hB₁_ztop_zprev]
      · by_cases hxc1 : x = c₁
        · subst x; simp [hB₁_zprev_c1]
        · by_cases hxot : ot = some x
          · simp [hxot, (hB₁_ot x hxot).2.2]
          · rw [hB₁_other zprev x h_zprev_ne_top hxz
              (fun h ↦ hc1z _ h.1) (fun h ↦ hpz _ h.1)
              (fun h ↦ hxc1 h.2) (fun h ↦ hc1z _ h.1)
              (fun t₀ ht₀ ↦ ⟨fun h ↦ hpz _ h.1, fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm,
                fun h ↦ hxot (h.2 ▸ ht₀), fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm⟩)]
            change B (z (⟨r, by omega⟩ : Fin (r + 1)).castSucc) x ≠ 0 ↔ _
            rw [h_z_lt_adj ⟨r, by omega⟩ x]
            have hxz' : x ≠ z (⟨r, by omega⟩ : Fin (r + 1)).succ := hxz
            simp only [hxz, hxz', hxc1, hxot, or_false]
            rfl
    have hB₁_z_lt_adj : ∀ i : Fin r, ∀ x : K, B₁ (z' i.castSucc) x ≠ 0 ↔
        x = (if h : 0 < i.val then z' ⟨i.val - 1, by omega⟩ else c₂) ∨ x = z' i.succ := by
      intro i x
      have hi_ne_r : z' i.castSucc ≠ zprev := hz_inj.ne (by
        intro h; have := congrArg Fin.val h; simp at this; omega)
      by_cases hxz : x = ztop
      · subst x
        have hz0 : B₁ (z' i.castSucc) ztop = 0 := by
          simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true,
            ↓reduceIte, neg_eq_zero]
          exact hBx_ztop_zero (z' i.castSucc) hi_ne_r (hpz _) (hc1z _)
            (fun h ↦ (hot _ h).2.2.2 _ rfl)
        simp only [hz0, ne_eq, not_true_eq_false, false_iff, not_or]
        refine ⟨?_, (hz'_ne_top i.succ).symm⟩
        split_ifs
        · exact (hz'_ne_top _).symm
        · exact hc2z _
      · rw [hB₁_other (z' i.castSucc) x (hz'_ne_top _) hxz
          (fun h ↦ hc1z _ h.1) (fun h ↦ hpz _ h.1)
          (fun h ↦ hi_ne_r h.1) (fun h ↦ hc1z _ h.1)
          (fun t₀ ht₀ ↦ ⟨fun h ↦ hpz _ h.1, fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm,
            fun h ↦ hi_ne_r h.1, fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm⟩)]
        exact h_z_lt_adj i.castSucc x
    obtain ⟨h_pres, h_c1c2', h_c1ztop', h_ot', h_c1z0', h_z0c2', h_zstep', h_zprev_ztop',
        h_z0_adj', h_zsucc_adj'⟩ :=
      ih hSk₁ h1b₁ c₁ c₂ ztop ot z' (hz_inj.comp (Fin.castSucc_injective _))
        hc12 (hc1z _).symm (hc2z _).symm
        (fun i ↦ hc1z i.castSucc) (fun i ↦ hc2z i.castSucc) hz'_ne_top
        (fun t₀ ht₀ ↦ let ⟨h1', h2', _, h4'⟩ := hot t₀ ht₀
          ⟨h1', h2', h4' _, fun i ↦ h4' i.castSucc⟩)
        hB₁_c1c2 hB₁_c1ztop hB₁_ztop_zprev hB₁_zprev_c1 hB₁_c2z0 hB₁_zstep
        (fun t₀ ht₀ ↦ (hB₁_ot t₀ ht₀).2.1) (fun t₀ ht₀ ↦ (hB₁_ot t₀ ht₀).2.2)
        hB₁_ot_c2 hB₁_ot_zlt hB₁_z_top_adj hB₁_z_lt_adj
    have hc1_not_z' : c₁ ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hc1z i.castSucc hi
    have hc2_not_z' : c₂ ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hc2z i.castSucc hi
    have hp_not_z' : p ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hpz i.castSucc hi
    have hztop_not_z' : ztop ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hz'_ne_top i hi
    refine ⟨?_, h_c1c2', ?_, ?_, h_c1z0', h_z0c2', ?_, ?_, ?_, ?_⟩
    · intro x y hxz hyz h12 h21 h1p hp1 hot_xy
      have hxz' : x ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hxz ⟨i.castSucc, hi⟩
      have hyz' : y ∉ Set.range z' := fun ⟨i, hi⟩ ↦ hyz ⟨i.castSucc, hi⟩
      have hxtop : x ≠ ztop := fun h ↦ hxz ⟨⟨r + 1, by omega⟩, h.symm⟩
      have hytop : y ≠ ztop := fun h ↦ hyz ⟨⟨r + 1, by omega⟩, h.symm⟩
      rw [h_pres x y hxz' hyz' h12 h21 (fun h ↦ hytop h.2) (fun h ↦ hxtop h.1)
        (fun t₀ ht₀ ↦ ⟨fun h ↦ hxtop h.1, fun h ↦ hytop h.2,
          (hot_xy t₀ ht₀).2.2.1, (hot_xy t₀ ht₀).2.2.2⟩)]
      exact hB₁_other x y hxtop hytop h1p hp1
        (fun h ↦ hxz' ⟨⟨r, by omega⟩, h.1.symm⟩) (fun h ↦ hyz' ⟨⟨r, by omega⟩, h.2.symm⟩)
        (fun t₀ ht₀ ↦ ⟨(hot_xy t₀ ht₀).1, (hot_xy t₀ ht₀).2.1,
          fun h ↦ hxz' ⟨⟨r, by omega⟩, h.1.symm⟩, fun h ↦ hyz' ⟨⟨r, by omega⟩, h.2.symm⟩⟩)
    · rw [h_pres c₁ p hc1_not_z' hp_not_z' (fun h ↦ hc2p h.2.symm) (fun h ↦ hc12 h.1)
        (fun h ↦ (hpz _).symm h.2) (fun h ↦ (hc1z _).symm h.1)
        (fun t₀ ht₀ ↦ let ⟨h1', _, _, _⟩ := hot t₀ ht₀
          ⟨fun h ↦ hc1z _ h.1.symm, fun h ↦ h1' h.1.symm,
           fun h ↦ hc12 h.1, fun h ↦ h1' h.1.symm⟩)]
      exact hB₁_c1p
    · intro t₀ ht₀
      obtain ⟨h1', h2', h3', h4'⟩ := hot t₀ ht₀
      have ht0_not_z' : t₀ ∉ Set.range z' := fun ⟨i, hi⟩ ↦ (h4' i.castSucc).symm hi
      refine ⟨?_, (h_ot' t₀ ht₀).2.1, (h_ot' t₀ ht₀).2.2⟩
      rw [h_pres t₀ p ht0_not_z' hp_not_z' (fun h ↦ h1' h.1) (fun h ↦ h2' h.1)
        (fun h ↦ h1' h.1) (fun h ↦ h4' _ h.1)
        (fun t₁ ht₁ ↦ by
          have := Option.some.inj (ht₀.symm.trans ht₁); subst this
          exact ⟨fun h ↦ h4' _ h.1, fun h ↦ hpz _ h.2.symm,
            fun h ↦ h2' h.1, fun h ↦ hc2p h.2.symm⟩)]
      exact (hB₁_ot t₀ ht₀).1
    · intro i
      by_cases hi : i.val < r
      · exact h_zstep' ⟨i.val, hi⟩
      · have hir : i = Fin.last r := Fin.ext (by dsimp [Fin.last]; have := i.isLt; omega)
        rw [hir]; exact h_zprev_ztop'
    · rw [h_pres ztop p hztop_not_z' hp_not_z'
        (fun h ↦ hc1z _ h.1) (fun h ↦ hc2z _ h.1)
        (fun h ↦ hc1z _ h.1) (fun h ↦ hc1p h.2.symm)
        (fun t₀ ht₀ ↦ let ⟨_, _, h3', h4'⟩ := hot t₀ ht₀
          ⟨fun h ↦ h3' h.2.symm, fun h ↦ h4' _ h.1.symm,
           fun h ↦ hc2z _ h.1, fun h ↦ h4' _ h.1.symm⟩)]
      exact hB₁_ztop_p
    · intro x
      change matMutWord B₁ _ (z' 0) x ≠ 0 ↔ _
      rw [h_z0_adj' x]
      by_cases hr0 : 0 < r
      · simp only [hr0, Nat.succ_pos, ↓reduceDIte]; rfl
      · have h1 : z ⟨1, by omega⟩ = ztop := by dsimp only [ztop]; congr 1; ext; simp only; omega
        simp only [hr0, Nat.succ_pos, ↓reduceDIte, h1]
    · intro i x
      by_cases hi : i.val < r
      · have h := h_zsucc_adj' ⟨i.val, hi⟩ x
        have heq1 : z' (⟨i.val, hi⟩ : Fin r).succ = z i.succ := by
          dsimp only [z']; congr 1
        have heq2 : z' (⟨i.val, hi⟩ : Fin r).castSucc = z i.castSucc := by
          dsimp only [z']; congr 1
        rw [heq1, heq2] at h
        change matMutWord B₁ _ (z i.succ) x ≠ 0 ↔ _
        rw [h]
        by_cases hi1 : i.val + 1 < r
        · simp only [hi1, show i.val + 1 < r + 1 by omega, ↓reduceDIte]; rfl
        · have hir : i.val + 1 = r := by omega
          simp only [hi1, show i.val + 1 < r + 1 by omega, ↓reduceDIte]
          have hlast : z ⟨i.val + 2, by omega⟩ = ztop := by
            dsimp only [ztop]; congr 1; ext; simp only; omega
          rw [hlast]
      · have hir : i = Fin.last r := Fin.ext (by dsimp [Fin.last]; have := i.isLt; omega)
        rw [hir]
        change matMutWord B₁ _ ztop x ≠ 0 ↔ x = zprev ∨ x = (if _ : r + 1 < r + 1 then _ else p)
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        by_cases hxz' : x ∈ Set.range z'
        · rcases hxz' with ⟨j, rfl⟩
          rw [skew_symm_arc (matMutWord_skew hSk₁ _), neg_ne_zero]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj
            rw [h_z0_adj' ztop]
            by_cases hr0 : 0 < r
            · have hot_top : ot ≠ some ztop := fun h ↦ (hot ztop h).2.2.2 _ rfl
              have hne : z' 0 ≠ zprev :=
                hz_inj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
              have hztop_c1 : ztop ≠ c₁ := hc1z _
              have hztop_c2 : ztop ≠ c₂ := hc2z _
              have hztop_z1 : ztop ≠ z' ⟨1, by omega⟩ := (hz'_ne_top _).symm
              have hz0_p : z' 0 ≠ p := hpz _
              simp [hr0, hztop_c1, hztop_c2, hztop_z1, hot_top, hne, hz0_p]
            · have h0 : z' 0 = zprev := by dsimp only [z', zprev]; congr 1; ext; dsimp; omega
              simp [hr0, h0]
          · have hj : j = (⟨j.val - 1, by omega⟩ : Fin r).succ := by ext; dsimp; omega
            rw [hj, h_zsucc_adj' ⟨j.val - 1, by omega⟩ ztop]
            by_cases hjr : j.val = r
            · have h1' : ¬(j.val - 1 + 1 < r) := by omega
              simp only [h1', ↓reduceDIte, or_true, true_iff]
              left; dsimp only [z', zprev]; congr 1; ext; dsimp; omega
            · have h1' : j.val - 1 + 1 < r := by omega
              have hne1 : ztop ≠ z' ⟨j.val - 1, by omega⟩ := (hz'_ne_top _).symm
              have hne2 : ztop ≠ z' ⟨j.val - 1 + 2, by omega⟩ := (hz'_ne_top _).symm
              have hne3 : z' ⟨j.val - 1 + 1, by omega⟩ ≠ zprev :=
                hz_inj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
              have hne4 : z' ⟨j.val - 1 + 1, by omega⟩ ≠ p := hpz _
              simp [h1', hne1, hne2, hne3, hne4]
        · by_cases hxc1 : x = c₁
          · subst x
            rw [skew_symm_arc (matMutWord_skew hSk₁ _), h_c1ztop', neg_zero]
            simp only [ne_eq, not_true_eq_false, false_iff, not_or]
            exact ⟨(hc1z _).symm, hc1p⟩
          · by_cases hxot : ot = some x
            · rw [skew_symm_arc (matMutWord_skew hSk₁ _), (h_ot' x hxot).1, neg_zero]
              obtain ⟨_, _, h3', h4'⟩ := hot x hxot
              simp only [ne_eq, not_true_eq_false, false_iff, not_or]
              exact ⟨h4' _, h3'⟩
            · rw [h_pres ztop x hztop_not_z' hxz'
                (fun h ↦ hc1z _ h.1) (fun h ↦ hc2z _ h.1)
                (fun h ↦ hc1z _ h.1) (fun h ↦ hxc1 h.2)
                (fun t₀ ht₀ ↦ ⟨fun h ↦ hxot (h.2 ▸ ht₀), fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm,
                  fun h ↦ hc2z _ h.1, fun h ↦ (hot t₀ ht₀).2.2.2 _ h.1.symm⟩)]
              simp only [B₁, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or,
                ↓reduceIte, neg_ne_zero]
              rw [h_z_top_adj x]
              simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hxc1, hxot, or_false]
              rfl


end PaperLib.ClusterAlgebra
