/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSpinD
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSkew

/-!
# Popov's Maximal-Parabolic Classification for Type $D_l$ ($l \ge 4$)

This module establishes the complete Popov maximal-parabolic generic multi-transitivity
classification for type $D_l$ ($l \ge 4$) over an algebraically closed field $K$ of characteristic
zero. Here `i : Fin (DynkinType.D l).rank` is 0-indexed and corresponds to the 1-indexed Bourbaki
simple-root node $p = i + 1 \in \{1, \dots, l\}$ (`i.1 + 1`), indexing the maximal parabolic
flag variety $G_D(K) / P_{\{i\}^c}(K)$:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ (DynkinType.D l).InPopovMaximalParabolicTable n (i.1 + 1)`.

All declarations live in `namespace TauCeti.PopovProof` and are completely unconditional under
standard Lean axioms
. The proof splits by Bourbaki node $p = i + 1 \in \{1, \dots, l\}$:
- **Node $p = 1$ ($i = 0$, quadric $Q^{2l-2}$)**: 3-grading with $i^* = i$; generically
  $3$-transitive via an explicit surjective Levi differential, and not generically $4$-transitive
  via injectivity of $\mathrm{ad}(X_0)^2 \colon \mathfrak{g}_1 \to \mathfrak{g}_{-1}$.
- **Interior chain nodes $2 \le p \le l - 2$ ($1 \le i < l - 2$)**: 5-grading with $i^* = i$;
  not generically $3$-transitive via a Levi-equivariant determinant pencil
  $M(c) = \det(W + c V V')$ and the even/odd skew-symmetric witnesses in `PopovSkew`.
- **Right spinor endpoint $p = l$ ($i = l - 1$)**: imported from `PopovSpinD`
  (`typeD_spinLast_three`, `typeD_spinLast_not_four`), proved there via `skewEven` and
  $\mathrm{ad}(X_0)^2$ for even $l \ge 4$ ($i^* = i$), and via a pure-Levi differential plus
  $(l + 1) \times (l + 1)$ skew-symmetric bordered determinants under the 3-grading Riccati vector
  field inside $\mathfrak{q}_{\{l-1\}^c}$ for odd $l \ge 5$ ($i^* = l - 2$).
- **Left spinor endpoint $p = l - 1$ ($i = l - 2$)**: transported from $p = l$ via the fork
  Dynkin diagram symmetry `graphPermD l`.

## Main declarations

- `TauCeti.PopovProof.popov_typeD_iff`: complete classification of generic $n$-transitivity of
  $G_D(K)$ on maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ for valid `DynkinType.D l`
  (`l ≥ 4`), matching `n ≤ 2 ∨ (DynkinType.D l).InPopovMaximalParabolicTable n (i.1 + 1)`
  (equivalently, `n ≤ 2` or `n = 3` and `i.1 + 1 ∈ {1, l - 1, l}`).
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

/-! ### Section 1: Node $1$ ($i = 0$) — Positive $n = 3$ and Negative $n = 4$ -/

section TypeDNodeOne

variable (K : Type u) [Field K]

private def dZero (l : ℕ) (ht : (DynkinType.D l).Valid) : Fin (DynkinType.D l).rank :=
  ⟨0, (DynkinType.D l).rank_pos ht⟩

private def dNodeOneX0 (l : ℕ) : TypeDMat l K :=
  mkTypeD K
    (Matrix.of fun a b ↦ if a.1 = 1 ∧ b.1 = 0 then (1 : K) else 0)
    0
    (Matrix.of fun a b ↦ if a.1 = 0 ∧ b.1 = 1 then (1 : K)
      else if a.1 = 1 ∧ b.1 = 0 then -1 else 0)
    (fun _ _ ↦ by simp)
    (fun a b ↦ by
      simp only [Matrix.of_apply]
      by_cases h1 : a.1 = 0 ∧ b.1 = 1
      · simp [h1]
      · by_cases h2 : a.1 = 1 ∧ b.1 = 0
        · simp [h2]
        · simp [h1, h2, show ¬ (b.1 = 0 ∧ a.1 = 1) by omega,
            show ¬ (b.1 = 1 ∧ a.1 = 0) by omega])

private lemma dNodeOneX0_val (l : ℕ) :
    (dNodeOneX0 K l).1 = mkTypeDMatrix K
      (Matrix.of fun a b ↦ if a.1 = 1 ∧ b.1 = 0 then (1 : K) else 0) 0
      (Matrix.of fun a b ↦ if a.1 = 0 ∧ b.1 = 1 then (1 : K)
        else if a.1 = 1 ∧ b.1 = 0 then -1 else 0) :=
  mkTypeD_val K _ _ _ _ _

private lemma dNodeOneX0_mem_grade_negOne [IsAlgClosed K] [CharZero K]
    {l : ℕ} (ht : (DynkinType.D l).Valid) :
    (typeDLieEquiv K l ht).symm (dNodeOneX0 K l) ∈
      gradeSubmodule (.D l) ht (dZero l ht) (-1) K := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  rw [typeD_mem_gradeSubmodule_iff K ht (dZero l ht) (by dsimp [dZero]; omega) (-1)]
  intro a b hne
  rw [LieEquiv.apply_symm_apply, dNodeOneX0_val]
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [dZero, mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
      mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr, Matrix.of_apply, Matrix.zero_apply,
      typeDWeight_inl, typeDWeight_inr] at hne ⊢
  all_goals split_ifs at hne ⊢ <;> first | omega | simp only [neg_zero]

private lemma typeD_nodeOne_three [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (D : DynkinType.ChevalleyDatum (.D l) ht) :
    IsGenericallyTransitiveOnFlag D K ({dZero l ht}ᶜ) 3 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let φ := typeDLieEquiv K l ht
  let i0 := dZero l ht
  have hi0 : i0.1 < l - 2 := by dsimp [i0, dZero]; omega
  have hX0 := dNodeOneX0_mem_grade_negOne K ht
  refine isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective K D
    (typeD_threeGrading_zero K ht) (typeD_hself_of_lt ht i0 hi0) (r := 1)
    (fun _ ↦ ⟨φ.symm (dNodeOneX0 K l), hX0⟩) ?_
  intro Y
  let M : TypeDMat l K := φ (Y 0).1
  have hM_g : ∀ a b, typeDWeight 1 a - typeDWeight 1 b ≠ -1 → M.1 a b = 0 :=
    (typeD_mem_gradeSubmodule_iff K ht i0 hi0 (-1) (Y 0).1).mp (Y 0).2
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let aVec : Fin l → K := fun k ↦ M.1 (.inl k) (.inl k0)
  let bVec : Fin l → K := fun k ↦ M.1 (.inr k0) (.inl k)
  let AH : Matrix (Fin l) (Fin l) K := Matrix.of fun r s ↦
    if r.1 = 0 ∧ s.1 = 0 then -(2⁻¹ : K) * (aVec k1 + bVec k1)
    else if r.1 = 1 ∧ s.1 = 1 then (2⁻¹ : K) * (aVec k1 - bVec k1)
    else if 2 ≤ r.1 ∧ s.1 = 1 then aVec r
    else if r.1 = 1 ∧ 2 ≤ s.1 then -bVec s
    else 0
  let H : TypeDMat l K := mkTypeD K AH 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hHv : H.1 = mkTypeDMatrix K AH 0 0 := mkTypeD_val K _ _ _ _ _
  have hH_levi : φ.symm H ∈ leviSubalgebra (.D l) ht i0 K := by
    rw [typeD_mem_levi_iff K ht i0 hi0]
    intro a b hne
    change (φ (φ.symm H)).1 a b = 0
    rw [φ.apply_symm_apply, hHv]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [i0, dZero, AH, mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
        mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr, Matrix.of_apply, Matrix.zero_apply,
        typeDWeight_inl, typeDWeight_inr] at hne ⊢
    all_goals split_ifs at hne ⊢ <;> first | omega | simp only [neg_zero]
  refine ⟨⟨φ.symm H, hH_levi⟩, funext fun q ↦ Subtype.ext ?_⟩
  rw [Fin.eq_zero q]
  apply EquivLike.injective φ
  change φ ⁅φ.symm H, φ.symm (dNodeOneX0 K l)⁆ = M
  rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
  have hHX_g : ∀ a b, typeDWeight 1 a - typeDWeight 1 b ≠ -1 →
      ⁅H, dNodeOneX0 K l⁆.1 a b = 0 := by
    have hm := lie_gradeSubmodule_mem K i0
      ((mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i0 _).mp hH_levi) hX0
    rw [zero_add] at hm
    intro a b hne
    have h0 := ((typeD_mem_gradeSubmodule_iff K ht i0 hi0 (-1) _).mp hm) a b hne
    simpa only [φ, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using h0
  have hcolA (k : Fin l) (hk : 1 ≤ k.1) :
      ⁅H, dNodeOneX0 K l⁆.1 (.inl k) (.inl k0) = M.1 (.inl k) (.inl k0) := by
    change (H.1 * (dNodeOneX0 K l).1 - (dNodeOneX0 K l).1 * H.1) (.inl k) (.inl k0) = aVec k
    rw [hHv, dNodeOneX0_val]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum1 : ∑ c : Fin l, AH k c * (if c.1 = 1 ∧ k0.1 = 0 then (1 : K) else 0) = AH k k1 := by
      rw [Finset.sum_eq_single k1]
      · simp [k1, k0]
      · intro c _ hck
        have hc : c.1 ≠ 1 := fun h ↦ hck (Fin.ext h)
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ c : Fin l, (if k.1 = 1 ∧ c.1 = 0 then (1 : K) else 0) * AH c k0 =
        if k.1 = 1 then AH k0 k0 else 0 := by
      rw [Finset.sum_eq_single k0]
      · simp [k0]
      · intro c _ hck
        have hc : c.1 ≠ 0 := fun h ↦ hck (Fin.ext h)
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ c : Fin l, AH k c * (if c.1 = 1 ∧ k0.1 = 0 then (1 : K) else 0)) -
      (∑ c : Fin l, (if k.1 = 1 ∧ c.1 = 0 then (1 : K) else 0) * AH c k0) = aVec k
    rw [hsum1, hsum2]
    by_cases hk1 : k.1 = 1
    · have hk_eq : k = k1 := Fin.ext hk1
      subst hk_eq
      simp only [AH, Matrix.of_apply, k1, k0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        false_and, and_true]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
    · have hk2 : 2 ≤ k.1 := by omega
      simp only [AH, Matrix.of_apply, hk1, hk2, k1, show k.1 ≠ 0 by omega, false_and,
        and_true, ↓reduceIte, sub_zero]
  have hrowC (k : Fin l) (hk : 1 ≤ k.1) :
      ⁅H, dNodeOneX0 K l⁆.1 (.inr k0) (.inl k) = M.1 (.inr k0) (.inl k) := by
    change (H.1 * (dNodeOneX0 K l).1 - (dNodeOneX0 K l).1 * H.1) (.inr k0) (.inl k) = bVec k
    rw [hHv, dNodeOneX0_val]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inl, mkTypeDMatrix_inr_inl,
      mkTypeDMatrix_inr_inr, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero]
    have hsum1 : ∑ c : Fin l, (-AH c k0) *
        (if c.1 = 0 ∧ k.1 = 1 then (1 : K) else if c.1 = 1 ∧ k.1 = 0 then -1 else 0) =
        if k.1 = 1 then -AH k0 k0 else 0 := by
      rw [Finset.sum_eq_single k0]
      · simp [k0, show k.1 ≠ 0 by omega]
      · intro c _ hck
        have hc : c.1 ≠ 0 := fun h ↦ hck (Fin.ext h)
        simp [hc, show k.1 ≠ 0 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ c : Fin l,
        (if k0.1 = 0 ∧ c.1 = 1 then (1 : K) else if k0.1 = 1 ∧ c.1 = 0 then -1 else 0) * AH c k =
        AH k1 k := by
      rw [Finset.sum_eq_single k1]
      · simp [k0, k1]
      · intro c _ hck
        have hc : c.1 ≠ 1 := fun h ↦ hck (Fin.ext h)
        simp [k0, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ c : Fin l, (-AH c k0) *
        (if c.1 = 0 ∧ k.1 = 1 then (1 : K) else if c.1 = 1 ∧ k.1 = 0 then -1 else 0)) -
      (∑ c : Fin l,
        (if k0.1 = 0 ∧ c.1 = 1 then (1 : K) else if k0.1 = 1 ∧ c.1 = 0 then -1 else 0) * AH c k) =
      bVec k
    rw [hsum1, hsum2]
    by_cases hk1 : k.1 = 1
    · have hk_eq : k = k1 := Fin.ext hk1
      subst hk_eq
      simp only [AH, Matrix.of_apply, k1, k0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        false_and, and_true]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
    · have hk2 : 2 ≤ k.1 := by omega
      simp only [AH, Matrix.of_apply, hk1, hk2, k1, show (1 : ℕ) ≠ 0 by decide,
        show k.1 ≠ 0 by omega, show ¬ (2 ≤ (1 : ℕ)) by decide,
        false_and, true_and, and_true, ↓reduceIte, zero_sub, neg_neg]
  apply Subtype.ext; ext (a | a) (b | b)
  · by_cases ha : a.1 = 0
    · rw [hHX_g _ _ (by simp only [typeDWeight_inl, ha]; split_ifs <;> omega),
        hM_g _ _ (by simp only [typeDWeight_inl, ha]; split_ifs <;> omega)]
    · by_cases hb : b.1 = 0
      · have hbe : b = k0 := Fin.ext hb
        rw [hbe]; exact hcolA a (by omega)
      · have hne : typeDWeight 1 (.inl a) - typeDWeight 1 (.inl b) ≠ -1 := by
          simp [typeDWeight_inl, show ¬ a.1 < 1 by omega, show ¬ b.1 < 1 by omega]
        rw [hHX_g _ _ hne, hM_g _ _ hne]
  · rw [hHX_g _ _ (by simp only [typeDWeight_inl, typeDWeight_inr]; split_ifs <;> omega),
      hM_g _ _ (by simp only [typeDWeight_inl, typeDWeight_inr]; split_ifs <;> omega)]
  · by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · have hne : typeDWeight 1 (.inr a) - typeDWeight 1 (.inl b) ≠ -1 := by
          simp [typeDWeight_inl, typeDWeight_inr, ha, hb]
        rw [hHX_g _ _ hne, hM_g _ _ hne]
      · have hae : a = k0 := Fin.ext ha
        rw [hae]; exact hrowC b (by omega)
    · by_cases hb : b.1 = 0
      · have hbe : b = k0 := Fin.ext hb
        rw [hbe, LieAlgebra.Orthogonal.typeD.apply_inr_inl ⁅H, dNodeOneX0 K l⁆ a k0,
          LieAlgebra.Orthogonal.typeD.apply_inr_inl M a k0, hrowC a (by omega)]
      · have hne : typeDWeight 1 (.inr a) - typeDWeight 1 (.inl b) ≠ -1 := by
          simp [typeDWeight_inl, typeDWeight_inr, show ¬ a.1 < 1 by omega, show ¬ b.1 < 1 by omega]
        rw [hHX_g _ _ hne, hM_g _ _ hne]
  · rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr ⁅H, dNodeOneX0 K l⁆ a b,
      LieAlgebra.Orthogonal.typeD.apply_inr_inr M a b]
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · have hne : typeDWeight 1 (.inl b) - typeDWeight 1 (.inl a) ≠ -1 := by
          simp [typeDWeight_inl, ha, hb]
        rw [hHX_g _ _ hne, hM_g _ _ hne]
      · have hae : a = k0 := Fin.ext ha
        rw [hae, hcolA b (by omega)]
    · have hne : typeDWeight 1 (.inl b) - typeDWeight 1 (.inl a) ≠ -1 := by
        simp only [typeDWeight_inl, show ¬ a.1 < 1 by omega, ↓reduceIte]; split_ifs <;> omega
      rw [hHX_g _ _ hne, hM_g _ _ hne]

private lemma dNodeOneX0_sq_apply {l : ℕ} (hl : 4 ≤ l) (a b : Fin l ⊕ Fin l) :
    ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1) a b =
      match a, b with
      | .inr r, .inl s => if r.1 = 0 ∧ s.1 = 0 then (2 : K) else 0
      | _, _ => 0 := by
  let k1 : Fin l := ⟨1, by omega⟩
  rw [dNodeOneX0_val]
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr,
      Matrix.of_apply, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add]
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs <;> first | omega | simp
  · have hsum1 : ∑ c : Fin l,
        (if a.1 = 0 ∧ c.1 = 1 then (1 : K) else if a.1 = 1 ∧ c.1 = 0 then -1 else 0) *
          (if c.1 = 1 ∧ b.1 = 0 then (1 : K) else 0) =
        if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single k1]
      · simp only [k1, and_true, true_and, show (1 : ℕ) ≠ 0 by decide, and_false, ↓reduceIte]
        split_ifs <;> first | omega | simp
      · intro c _ hck
        have hc : c.1 ≠ 1 := fun h ↦ hck (Fin.ext h)
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ c : Fin l,
        -(if c.1 = 1 ∧ a.1 = 0 then (1 : K) else 0) *
          (if c.1 = 0 ∧ b.1 = 1 then (1 : K) else if c.1 = 1 ∧ b.1 = 0 then -1 else 0) =
        if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single k1]
      · simp only [k1, true_and, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte]
        split_ifs <;> first | omega | simp
      · intro c _ hck
        have hc : c.1 ≠ 1 := fun h ↦ hck (Fin.ext h)
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
    split_ifs <;> norm_num
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs <;> first | omega | simp

private lemma typeD_nodeOne_not_four [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (D : DynkinType.ChevalleyDatum (.D l) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({dZero l ht}ᶜ) 4 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let φ := typeDLieEquiv K l ht
  let i0 := dZero l ht
  have hi0 : i0.1 < l - 2 := by dsimp [i0, dZero]; omega
  refine not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective K D
    (typeD_threeGrading_zero K ht) (typeD_hself_of_lt ht i0 hi0)
    ⟨φ.symm (dNodeOneX0 K l), dNodeOneX0_mem_grade_negOne K ht⟩ ?_
  intro y hy0
  let N : TypeDMat l K := φ y.1
  have hN_g : ∀ a b, typeDWeight 1 a - typeDWeight 1 b ≠ 1 → N.1 a b = 0 :=
    (typeD_mem_gradeSubmodule_iff K ht i0 hi0 1 y.1).mp y.2
  have hZ0 : ⁅dNodeOneX0 K l, ⁅dNodeOneX0 K l, N⁆⁆ = 0 := by
    have := congrArg φ hy0
    rwa [φ.map_lie, φ.map_lie, φ.apply_symm_apply, map_zero] at this
  have hZ_eq : ∀ a b, ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1 -
      (2 : K) • ((dNodeOneX0 K l).1 * N.1 * (dNodeOneX0 K l).1) +
      N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1)) a b = 0 := by
    intro a b
    have h0 : ⁅dNodeOneX0 K l, ⁅dNodeOneX0 K l, N⁆⁆.1 a b = 0 :=
      congrArg (fun M : TypeDMat l K ↦ M.1 a b) hZ0
    have hexp : ⁅dNodeOneX0 K l, ⁅dNodeOneX0 K l, N⁆⁆.1 =
        (dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1 -
          (2 : K) • ((dNodeOneX0 K l).1 * N.1 * (dNodeOneX0 K l).1) +
          N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1) := by
      change (dNodeOneX0 K l).1 * ((dNodeOneX0 K l).1 * N.1 - N.1 * (dNodeOneX0 K l).1) -
        ((dNodeOneX0 K l).1 * N.1 - N.1 * (dNodeOneX0 K l).1) * (dNodeOneX0 K l).1 = _
      ext r s
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      ring
    rw [hexp] at h0; exact h0
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  have hN_inr_inl : ∀ r s, N.1 (.inr r) (.inl s) = 0 := fun r s ↦
    hN_g (.inr r) (.inl s) (by simp only [typeDWeight_inr, typeDWeight_inl]; split_ifs <;> omega)
  have hN_inl_inl_zero : ∀ r s, r.1 ≠ 0 → N.1 (.inl r) (.inl s) = 0 := fun r s hr ↦
    hN_g (.inl r) (.inl s) (by
      simp only [typeDWeight_inl, show ¬ r.1 < 1 by omega, ↓reduceIte]
      split_ifs <;> omega)
  have hN_inl_inr_zero : ∀ r s, r.1 ≠ 0 → s.1 ≠ 0 → N.1 (.inl r) (.inr s) = 0 := fun r s hr hs ↦
    hN_g (.inl r) (.inr s) (by
      simp only [typeDWeight_inl, typeDWeight_inr, show ¬ r.1 < 1 by omega, show ¬ s.1 < 1 by omega,
        ↓reduceIte]; norm_num)
  have hXNX_inl (k : Fin l) (hk : 1 ≤ k.1) :
      ((dNodeOneX0 K l).1 * N.1 * (dNodeOneX0 K l).1) (.inl k) (.inl k0) =
        if k.1 = 1 then N.1 (.inl k0) (.inl k1) - N.1 (.inl k0) (.inr k1) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hX_inl (c : Fin l) : (dNodeOneX0 K l).1 (.inl c) (.inl k0) =
        if c = k1 then 1 else 0 := by
      rw [dNodeOneX0_val]
      simp only [mkTypeDMatrix_inl_inl, Matrix.of_apply, k0, k1, Fin.ext_iff, and_true]
    have hX_inr (c : Fin l) : (dNodeOneX0 K l).1 (.inr c) (.inl k0) =
        if c = k1 then -1 else 0 := by
      rw [dNodeOneX0_val]
      simp only [mkTypeDMatrix_inr_inl, Matrix.of_apply, k0, k1, Fin.ext_iff]
      by_cases hc : c.1 = 1 <;> simp [hc]
    simp only [hX_inl, hX_inr, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hXN_inl : ((dNodeOneX0 K l).1 * N.1) (.inl k) (.inl k1) =
        if k.1 = 1 then N.1 (.inl k0) (.inl k1) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, dNodeOneX0_val]
      simp only [mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
        Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k0]
      · simp [k0]
      · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hXN_inr : ((dNodeOneX0 K l).1 * N.1) (.inl k) (.inr k1) =
        if k.1 = 1 then N.1 (.inl k0) (.inr k1) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, dNodeOneX0_val]
      simp only [mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
        Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k0]
      · simp [k0]
      · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hXN_inl, hXN_inr]; split_ifs <;> ring
  have hXNX_inr (k : Fin l) (hk : 1 ≤ k.1) :
      ((dNodeOneX0 K l).1 * N.1 * (dNodeOneX0 K l).1) (.inr k0) (.inl k) =
        if k.1 = 1 then N.1 (.inl k0) (.inl k1) - N.1 (.inl k0) (.inr k1) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hX_inl (c : Fin l) : (dNodeOneX0 K l).1 (.inl c) (.inl k) = 0 := by
      rw [dNodeOneX0_val]
      simp only [mkTypeDMatrix_inl_inl, Matrix.of_apply,
        show k.1 ≠ 0 by omega, and_false, ↓reduceIte]
    have hX_inr (c : Fin l) : (dNodeOneX0 K l).1 (.inr c) (.inl k) =
        if c = k0 ∧ k.1 = 1 then 1 else 0 := by
      rw [dNodeOneX0_val]
      simp only [mkTypeDMatrix_inr_inl, Matrix.of_apply, k0,
        Fin.ext_iff, show k.1 ≠ 0 by omega, and_false, ↓reduceIte]
    simp only [hX_inl, hX_inr, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k0]
    · simp only [true_and]
      by_cases hk1 : k.1 = 1
      · simp only [hk1, ↓reduceIte, mul_one]
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have h1 : ∑ c : Fin l, (dNodeOneX0 K l).1 (.inr k0) (.inl c) * N.1 (.inl c) (.inr k0) =
            N.1 (.inl k1) (.inr k0) := by
          rw [dNodeOneX0_val, Finset.sum_eq_single k1]
          · simp [mkTypeDMatrix_inr_inl, k0, k1]
          · intro c _ hc
            simp [mkTypeDMatrix_inr_inl, k0, show c.1 ≠ 1 from fun h ↦ hc (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ c : Fin l, (dNodeOneX0 K l).1 (.inr k0) (.inr c) * N.1 (.inr c) (.inr k0) =
            -N.1 (.inr k1) (.inr k0) := by
          rw [dNodeOneX0_val, Finset.sum_eq_single k1]
          · simp [mkTypeDMatrix_inr_inr, k0, k1]
          · intro c _ hc
            simp [mkTypeDMatrix_inr_inr, k0, show c.1 ≠ 1 from fun h ↦ hc (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, LieAlgebra.Orthogonal.typeD.apply_inl_inr N k1 k0,
          LieAlgebra.Orthogonal.typeD.apply_inr_inr N k1 k0]
        ring
      · simp [hk1]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_zero (k : Fin l) (hk : 1 ≤ k.1) : N.1 (.inl k0) (.inl k) = 0 := by
    by_cases hk1 : k.1 = 1
    · have hke : k = k1 := Fin.ext hk1; rw [hke]
      have h0 := hZ_eq (.inl k1) (.inl k0)
      have hX2N : ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1) (.inl k1) (.inl k0) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [dNodeOneX0_sq_apply K hl]
      have hNX2 : (N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1)) (.inl k1) (.inl k0) =
          -2 * N.1 (.inl k0) (.inr k1) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [dNodeOneX0_sq_apply K hl, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k0]
        · simp only [k0, and_self, ↓reduceIte,
            LieAlgebra.Orthogonal.typeD.apply_inl_inr N k1 k0]; ring
        · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hX2N, hNX2, hXNX_inl k1 (by simp [k1])] at h0
      simp only [k1, ↓reduceIte] at h0
      have h2p : (2 : K) * N.1 (.inl k0) (.inl k1) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero
    · have h0 := hZ_eq (.inr k0) (.inl k)
      have hX2N : ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1) (.inr k0) (.inl k) =
          2 * N.1 (.inl k0) (.inl k) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [dNodeOneX0_sq_apply K hl, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single k0]
        · simp [k0]
        · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hNX2 : (N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1)) (.inr k0) (.inl k) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [dNodeOneX0_sq_apply K hl, show k.1 ≠ 0 by omega]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hX2N, hNX2, hXNX_inr k hk, hk1, ↓reduceIte] at h0
      have h2p : (2 : K) * N.1 (.inl k0) (.inl k) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero
  have hq_zero (k : Fin l) (hk : 1 ≤ k.1) : N.1 (.inl k0) (.inr k) = 0 := by
    by_cases hk1 : k.1 = 1
    · have hke : k = k1 := Fin.ext hk1; rw [hke]
      have h0 := hZ_eq (.inr k0) (.inl k1)
      have hX2N : ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1) (.inr k0) (.inl k1) =
          2 * N.1 (.inl k0) (.inl k1) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [dNodeOneX0_sq_apply K hl, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single k0]
        · simp [k0]
        · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hNX2 : (N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1)) (.inr k0) (.inl k1) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [dNodeOneX0_sq_apply K hl, k1]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hX2N, hNX2, hXNX_inr k1 (by simp [k1])] at h0
      simp only [k1, ↓reduceIte] at h0
      have h2q : (2 : K) * N.1 (.inl k0) (.inr k1) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2q).resolve_left two_ne_zero
    · have h0 := hZ_eq (.inl k) (.inl k0)
      have hX2N : ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1 * N.1) (.inl k) (.inl k0) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [dNodeOneX0_sq_apply K hl]
      have hNX2 : (N.1 * ((dNodeOneX0 K l).1 * (dNodeOneX0 K l).1)) (.inl k) (.inl k0) =
          -2 * N.1 (.inl k0) (.inr k) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [dNodeOneX0_sq_apply K hl, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k0]
        · simp only [k0, and_self, ↓reduceIte,
            LieAlgebra.Orthogonal.typeD.apply_inl_inr N k k0]; ring
        · intro c _ hc; simp [show c.1 ≠ 0 from fun h ↦ hc (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hX2N, hNX2, hXNX_inl k hk, hk1, ↓reduceIte] at h0
      have h2q : (2 : K) * N.1 (.inl k0) (.inr k) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp h2q).resolve_left two_ne_zero
  apply Subtype.ext; apply EquivLike.injective φ; rw [ZeroMemClass.coe_zero, map_zero]
  apply Subtype.ext; ext (a | a) (b | b)
  · by_cases ha : a.1 = 0
    · have hae : a = k0 := Fin.ext ha; rw [hae]
      by_cases hb : b.1 = 0
      · exact hN_g (.inl k0) (.inl b) (by simp [typeDWeight_inl, k0, hb])
      · exact hp_zero b (by omega)
    · exact hN_inl_inl_zero a b ha
  · by_cases ha : a.1 = 0
    · have hae : a = k0 := Fin.ext ha; rw [hae]
      by_cases hb : b.1 = 0
      · exact hN_g (.inl k0) (.inr b) (by simp [typeDWeight_inl, typeDWeight_inr, k0, hb])
      · exact hq_zero b (by omega)
    · by_cases hb : b.1 = 0
      · have hbe : b = k0 := Fin.ext hb
        rw [hbe, LieAlgebra.Orthogonal.typeD.apply_inl_inr N a k0, hq_zero a (by omega),
          neg_zero]; rfl
      · exact hN_inl_inr_zero a b ha hb
  · exact hN_inr_inl a b
  · rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr N a b]
    by_cases hb : b.1 = 0
    · have hbe : b = k0 := Fin.ext hb; rw [hbe]
      by_cases ha : a.1 = 0
      · rw [hN_g (.inl k0) (.inl a) (by simp [typeDWeight_inl, k0, ha]), neg_zero]; rfl
      · rw [hp_zero a (by omega), neg_zero]; rfl
    · rw [hN_inl_inl_zero b a hb, neg_zero]; rfl

end TypeDNodeOne

/-! ### Section 2: Interior Chain Nodes ($1 \le i < l - 2$) — Negative $n = 3$ -/

section TypeDInterior

variable (K : Type u) [Field K]

private abbrev TypeDZeroIdx (l p : ℕ) := Fin (l - p) ⊕ Fin (l - p)

private def typeDIotaP {l p : ℕ} (hpl : p ≤ l) (k : Fin p) : Fin l :=
  ⟨k.1, by omega⟩

private def typeDIotaQ {l p : ℕ} (hpl : p ≤ l) : TypeDZeroIdx l p → Fin l ⊕ Fin l
  | .inl r => .inl ⟨p + r.1, by omega⟩
  | .inr r => .inr ⟨p + r.1, by omega⟩

private lemma typeDWeight_sum_of_eq {l p : ℕ} (hpl : p ≤ l) (f : Fin l ⊕ Fin l → K) :
    ((∀ c, typeDWeight p c ≠ -1 → f c = 0) →
      ∑ c : Fin l ⊕ Fin l, f c = ∑ k : Fin p, f (.inr (typeDIotaP hpl k))) ∧
    ((∀ c, typeDWeight p c ≠ 1 → f c = 0) →
      ∑ c : Fin l ⊕ Fin l, f c = ∑ k : Fin p, f (.inl (typeDIotaP hpl k))) ∧
    ((∀ c, typeDWeight p c ≠ 0 → f c = 0) →
      ∑ c : Fin l ⊕ Fin l, f c = ∑ q : TypeDZeroIdx l p, f (typeDIotaQ hpl q)) := by
  have hsplit (g : Fin l → K) (h0 : ∀ r : Fin l, ¬ r.1 < p → g r = 0) :
      ∑ r : Fin l, g r = ∑ k : Fin p, g (typeDIotaP hpl k) := by
    rw [← Finset.sum_filter_of_ne (p := fun r : Fin l ↦ r.1 < p)
      (fun r _ hne ↦ by by_contra hlt; exact hne (h0 r hlt))]
    symm
    refine Finset.sum_bij (fun (k : Fin p) _ ↦ typeDIotaP hpl k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin l → ℕ) h))
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hsplit_ge (g : Fin l → K) (h0 : ∀ r : Fin l, r.1 < p → g r = 0) :
      ∑ r : Fin l, g r = ∑ t : Fin (l - p), g ⟨p + t.1, by omega⟩ := by
    rw [← Finset.sum_filter_of_ne (p := fun r : Fin l ↦ p ≤ r.1)
      (fun r _ hne ↦ by by_contra hge; exact hne (h0 r (by omega)))]
    symm
    refine Finset.sum_bij (fun (t : Fin (l - p)) _ ↦ (⟨p + t.1, by omega⟩ : Fin l))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg (Fin.val : Fin l → ℕ) h; dsimp at this; omega))
      (fun r hr ↦ ⟨⟨r.1 - p, by have := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ r : Fin l, f (.inl r) = 0 := Finset.sum_eq_zero fun r _ ↦
      hneg (.inl r) (by simp only [typeDWeight_inl]; split_ifs <;> omega)
    rw [h1, zero_add]
    exact hsplit (fun r ↦ f (.inr r)) fun r hr ↦
      hneg (.inr r) (by simp only [typeDWeight_inr, hr, ↓reduceIte]; decide)
  · rw [Fintype.sum_sum_type]
    have h2 : ∑ r : Fin l, f (.inr r) = 0 := Finset.sum_eq_zero fun r _ ↦
      hpos (.inr r) (by simp only [typeDWeight_inr]; split_ifs <;> omega)
    rw [h2, add_zero]
    exact hsplit (fun r ↦ f (.inl r)) fun r hr ↦
      hpos (.inl r) (by simp only [typeDWeight_inl, hr, ↓reduceIte]; decide)
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (hsplit_ge (fun r ↦ f (.inl r)) fun r hr ↦
        hzero (.inl r) (by simp only [typeDWeight_inl, hr, ↓reduceIte]; decide))
      (hsplit_ge (fun r ↦ f (.inr r)) fun r hr ↦
        hzero (.inr r) (by simp only [typeDWeight_inr, hr, ↓reduceIte]; decide))

private lemma typeD_interior_mk_witness {l p : ℕ} (hp2 : p + 2 ≤ l)
    (u0 : Fin p → K) (Wsub : Matrix (Fin p) (Fin p) K) (hWsub : ∀ k r, Wsub k r = -Wsub r k)
    (α β : Fin p → K) :
    ∃ X0 : TypeDMat l K,
      (∀ a b, 0 ≤ typeDWeight p a - typeDWeight p b → X0.1 a b = 0) ∧
      (∀ k r : Fin p,
        X0.1 (.inr (typeDIotaP (by omega) k)) (.inl (typeDIotaP (by omega) r)) = Wsub k r) ∧
      (∀ k r : Fin p,
        ∑ q : TypeDZeroIdx l p,
          X0.1 (.inr (typeDIotaP (by omega) k)) (typeDIotaQ (by omega) q) *
            X0.1 (typeDIotaQ (by omega) q) (.inl (typeDIotaP (by omega) r)) =
          2 * u0 k * u0 r + α k * β r + β k * α r) := by
  let s0 : Fin l := ⟨p, by omega⟩
  let s1 : Fin l := ⟨p + 1, by omega⟩
  have hs01 : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; simp [s0, s1] at this
  let AL : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦
    if a = s0 then (if hb : b.1 < p then u0 ⟨b.1, hb⟩ else 0)
    else if a = s1 then (if hb : b.1 < p then β ⟨b.1, hb⟩ else 0)
    else 0
  let CL : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦
    if ha : a.1 < p then
      if hb : b.1 < p then Wsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
      else if b = s0 then u0 ⟨a.1, ha⟩
      else if b = s1 then α ⟨a.1, ha⟩
      else 0
    else if a = s0 then (if hb : b.1 < p then -u0 ⟨b.1, hb⟩ else 0)
    else if a = s1 then (if hb : b.1 < p then -α ⟨b.1, hb⟩ else 0)
    else 0
  have hCL_skew : ∀ a b, CL a b = -CL b a := by
    intro a b
    simp only [CL, Matrix.of_apply]
    by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
    · simp only [ha, hb, ↓reduceDIte]; exact hWsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · simp only [ha, hb, ↓reduceDIte]
      by_cases hb0 : b = s0
      · simp [hb0]
      · by_cases hb1 : b = s1 <;> simp [hb0, hb1, Ne.symm hs01]
    · simp only [ha, hb, ↓reduceDIte]
      by_cases ha0 : a = s0
      · simp [ha0]
      · by_cases ha1 : a = s1 <;> simp [ha0, ha1, Ne.symm hs01]
    · simp only [ha, hb, ↓reduceDIte]
      by_cases ha0 : a = s0 <;> by_cases ha1 : a = s1 <;>
        by_cases hb0 : b = s0 <;> by_cases hb1 : b = s1 <;>
        simp [ha0, ha1, hb0, hb1]
  let X0 : TypeDMat l K := mkTypeD K AL 0 CL (fun _ _ ↦ by simp) hCL_skew
  have hX0v : X0.1 = mkTypeDMatrix K AL 0 CL := mkTypeD_val K _ _ _ _ _
  refine ⟨X0, ?_, ?_, ?_⟩
  · intro a b hge
    rw [hX0v]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
        mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr, AL, CL, Matrix.of_apply,
        Matrix.zero_apply, typeDWeight_inl, typeDWeight_inr] at hge ⊢
    all_goals split_ifs at hge ⊢
    all_goals try simp only [neg_zero]
    all_goals try omega
    all_goals (
      exfalso
      first
        | (have h := congrArg Fin.val (by assumption : _ = s0); simp [s0] at h; omega)
        | (have h := congrArg Fin.val (by assumption : _ = s1); simp [s1] at h; omega))
  · intro k r
    rw [hX0v]
    simp [mkTypeDMatrix_inr_inl, CL, typeDIotaP, k.2, r.2]
  · intro k r
    simp only [TypeDZeroIdx, Fintype.sum_sum_type]
    let q0 : Fin (l - p) := ⟨0, by omega⟩
    let q1 : Fin (l - p) := ⟨1, by omega⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by have := congrArg Fin.val h; simp [q0, q1] at this
    have hs0_eq : (⟨p + q0.1, by omega⟩ : Fin l) = s0 := Fin.ext (by simp [q0, s0])
    have hs1_eq : (⟨p + q1.1, by omega⟩ : Fin l) = s1 := Fin.ext (by simp [q1, s1])
    have hne0 (t : Fin (l - p)) (ht : t ≠ q0) : (⟨p + t.1, by omega⟩ : Fin l) ≠ s0 := fun h ↦
      ht (Fin.ext (by have := congrArg Fin.val h; simp [q0, s0] at this ⊢; omega))
    have hne1 (t : Fin (l - p)) (ht : t ≠ q1) : (⟨p + t.1, by omega⟩ : Fin l) ≠ s1 := fun h ↦
      ht (Fin.ext (by have := congrArg Fin.val h; simp [q1, s1] at this ⊢; omega))
    have hsum_pair (g : Fin (l - p) → K) (hg : ∀ t, t ≠ q0 → t ≠ q1 → g t = 0) :
        ∑ t : Fin (l - p), g t = g q0 + g q1 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin (l - p))))]
      · rw [Finset.sum_pair hq01]
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        exact hg t ht.1 ht.2
    have hterm1 : ∑ t : Fin (l - p),
        X0.1 (.inr (typeDIotaP (by omega) k)) (typeDIotaQ (by omega) (.inl t)) *
          X0.1 (typeDIotaQ (by omega) (.inl t)) (.inl (typeDIotaP (by omega) r)) =
        u0 k * u0 r + α k * β r := by
      rw [hsum_pair]
      · rw [hX0v]
        simp only [typeDIotaQ, hs0_eq, hs1_eq, mkTypeDMatrix_inr_inl,
          mkTypeDMatrix_inl_inl, CL, AL, Matrix.of_apply, typeDIotaP, k.2, r.2, ↓reduceDIte,
          show ¬ s0.1 < p by simp [s0], show ¬ s1.1 < p by simp [s1], Ne.symm hs01,
          ↓reduceIte]
      · intro t ht0 ht1
        rw [hX0v]
        simp [typeDIotaQ, mkTypeDMatrix_inl_inl, AL, hne0 t ht0, hne1 t ht1]
    have hterm2 : ∑ t : Fin (l - p),
        X0.1 (.inr (typeDIotaP (by omega) k)) (typeDIotaQ (by omega) (.inr t)) *
          X0.1 (typeDIotaQ (by omega) (.inr t)) (.inl (typeDIotaP (by omega) r)) =
        u0 k * u0 r + β k * α r := by
      rw [hsum_pair]
      · rw [hX0v]
        simp only [typeDIotaQ, hs0_eq, hs1_eq, mkTypeDMatrix_inr_inr,
          mkTypeDMatrix_inr_inl, CL, AL, Matrix.of_apply, typeDIotaP, k.2, r.2, ↓reduceDIte,
          show ¬ s0.1 < p by simp [s0], show ¬ s1.1 < p by simp [s1], Ne.symm hs01,
          ↓reduceIte]
        ring
      · intro t ht0 ht1
        rw [hX0v]
        simp [typeDIotaQ, mkTypeDMatrix_inr_inr, AL, hne0 t ht0, hne1 t ht1]
    rw [hterm1, hterm2]; ring

private lemma typeD_interior_semiInvariants [IsAlgClosed K] [CharZero K]
    {l : ℕ} (ht : (DynkinType.D l).Valid)
    (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.D l) ht ({i}ᶜ) K) :
    let p := i.1 + 1; let σ := Fin 1 × Fin d
    let vField (h : leviSubalgebra (.D l) ht i K) (x : σ → K) : σ → K :=
      fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
        lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
    ∃ (Mc : K → MvPolynomial σ K) (χ : leviSubalgebra (.D l) ht i K → (σ → K) → K),
      (∀ c h x, dirDeriv (vField h x) x (Mc c) = χ h x * MvPolynomial.eval x (Mc c)) ∧
      (∀ (u0 : Fin p → K) (Wsub : Matrix (Fin p) (Fin p) K),
          (∀ k r, Wsub k r = -Wsub r k) → ∀ (α β : Fin p → K),
        ∃ x : σ → K, ∀ c : K, MvPolynomial.eval x (Mc c) =
          (Wsub + c • Matrix.of fun k r : Fin p ↦
            2 * u0 k * u0 r + α k * β r + β k * α r).det) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let p := i.1 + 1; have hp2 : p + 2 ≤ l := by omega
  have hpl : p ≤ l := by omega
  let φ := typeDLieEquiv K l ht; let σ := Fin 1 × Fin d
  let vField (h : leviSubalgebra (.D l) ht i K) (x : σ → K) : σ → K :=
    fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
  let Xof (x : σ → K) : TypeDMat l K := φ (e (fun s ↦ x (0, s))).1
  let entryPoly (a b : Fin l ⊕ Fin l) : MvPolynomial σ K :=
    ∑ s : Fin d, MvPolynomial.C ((φ (e (Pi.single s 1)).1).1 a b) * MvPolynomial.X (0, s)
  have hlin_sum (c : Fin d → K) :
      φ (e c).1 = ∑ s : Fin d, c s • φ (e (Pi.single s 1)).1 := by
    have hc : c = ∑ s : Fin d, c s • Pi.single s (1 : K) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    let F : (Fin d → K) →ₗ[K] TypeDMat l K :=
      φ.toLinearEquiv.toLinearMap.comp ((Submodule.subtype _).comp e.toLinearMap)
    change F c = ∑ s : Fin d, c s • F (Pi.single s 1)
    refine (congrArg F hc).trans ((map_sum F _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ map_smul F (c s) _))
  have heval_entry (a b : Fin l ⊕ Fin l) (x : σ → K) :
      MvPolynomial.eval x (entryPoly a b) = (Xof x).1 a b := by
    let ev : TypeDMat l K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change MvPolynomial.eval x (entryPoly a b) = ev (φ (e (fun s ↦ x (0, s))).1)
    rw [hlin_sum, map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hderiv_entry (a b : Fin l ⊕ Fin l) (h : leviSubalgebra (.D l) ht i K) (x : σ → K) :
      dirDeriv (vField h x) x (entryPoly a b) = ⁅φ h.1, Xof x⁆.1 a b := by
    let ev : TypeDMat l K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hY : φ (e (fun s ↦ vField h x (0, s))).1 = ⁅φ h.1, Xof x⁆ := by
      have hev : e (fun s ↦ vField h x (0, s)) =
          ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆, lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ := by
        simpa only [vField] using e.apply_symm_apply _
      rw [hev]; exact φ.map_lie h.1 (e (fun s ↦ x (0, s))).1
    change dirDeriv (vField h x) x (entryPoly a b) = ev ⁅φ h.1, Xof x⁆
    rw [← hY, hlin_sum, map_sum]
    simp only [entryPoly, dirDeriv_sum, dirDeriv_C_mul, dirDeriv_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  let V : Matrix (Fin p) (TypeDZeroIdx l p) (MvPolynomial σ K) :=
    Matrix.of fun k q ↦ entryPoly (.inr (typeDIotaP hpl k)) (typeDIotaQ hpl q)
  let V' : Matrix (TypeDZeroIdx l p) (Fin p) (MvPolynomial σ K) :=
    Matrix.of fun q r ↦ entryPoly (typeDIotaQ hpl q) (.inl (typeDIotaP hpl r))
  let W : Matrix (Fin p) (Fin p) (MvPolynomial σ K) :=
    Matrix.of fun k r ↦ entryPoly (.inr (typeDIotaP hpl k)) (.inl (typeDIotaP hpl r))
  let HL (h : leviSubalgebra (.D l) ht i K) : Matrix (Fin p) (Fin p) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inr (typeDIotaP hpl a)) (.inr (typeDIotaP hpl b))
  let HQ (h : leviSubalgebra (.D l) ht i K) : Matrix (TypeDZeroIdx l p) (TypeDZeroIdx l p) K :=
    Matrix.of fun q₁ q₂ ↦ (φ h.1).1 (typeDIotaQ hpl q₁) (typeDIotaQ hpl q₂)
  let HR (h : leviSubalgebra (.D l) ht i K) : Matrix (Fin p) (Fin p) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inl (typeDIotaP hpl a)) (.inl (typeDIotaP hpl b))
  have hbr (A B : TypeDMat l K) : ⁅A, B⁆.1 = A.1 * B.1 - B.1 * A.1 := rfl
  have hW_neg (k : Fin p) : typeDWeight p (.inr (typeDIotaP hpl k)) = -1 := by
    simp [typeDWeight_inr, typeDIotaP, k.2]
  have hW_pos (k : Fin p) : typeDWeight p (.inl (typeDIotaP hpl k)) = 1 := by
    simp [typeDWeight_inl, typeDIotaP, k.2]
  have hW_zero (q : TypeDZeroIdx l p) : typeDWeight p (typeDIotaQ hpl q) = 0 := by
    rcases q with r | r <;> simp [typeDIotaQ, typeDWeight_inl, typeDWeight_inr]
  have hV_eq (h : leviSubalgebra (.D l) ht i K) (x : σ → K) :
      V.map (dirDeriv (vField h x) x) =
        HL h * V.map (MvPolynomial.eval x) - V.map (MvPolynomial.eval x) * HQ h := by
    have hlevi := (typeD_mem_levi_iff K ht i hi h.1).mp h.2; ext k q
    simp only [Matrix.map_apply, V, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HQ, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeDWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeDWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_zero]; exact hc), mul_zero])
  have hV'_eq (h : leviSubalgebra (.D l) ht i K) (x : σ → K) :
      V'.map (dirDeriv (vField h x) x) =
        HQ h * V'.map (MvPolynomial.eval x) - V'.map (MvPolynomial.eval x) * HR h := by
    have hlevi := (typeD_mem_levi_iff K ht i hi h.1).mp h.2; ext q r
    simp only [Matrix.map_apply, V', Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HQ, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeDWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_zero]; exact Ne.symm hc), zero_mul])
      ((typeDWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])
  have hW_eq (h : leviSubalgebra (.D l) ht i K) (x : σ → K) :
      W.map (dirDeriv (vField h x) x) =
        HL h * W.map (MvPolynomial.eval x) - W.map (MvPolynomial.eval x) * HR h := by
    have hlevi := (typeD_mem_levi_iff K ht i hi h.1).mp h.2; ext k r
    simp only [Matrix.map_apply, W, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeDWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeDWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])
  let Mc (c : K) : Matrix (Fin p) (Fin p) (MvPolynomial σ K) :=
    W + (MvPolynomial.C c : MvPolynomial σ K) • (V * V')
  refine ⟨fun c ↦ (Mc c).det, fun h _ ↦ (HL h).trace + (-HR h).trace, fun c h x ↦ ?_,
    fun u0 Wsub hWsub α β ↦ ?_⟩
  · refine det_semiInvariant_of_equivariant (vField h x) x (Mc c) (HL h) (-HR h) ?_
    have hVV := map_dirDeriv_mul_of_equivariant (vField h x) x V V' (HL h) (HQ h) (HR h)
      (hV_eq h x) (hV'_eq h x)
    have hcomb := map_dirDeriv_add_smul_of_equivariant (vField h x) x c W (V * V')
      (HL h) (HR h) (hW_eq h x) hVV
    simpa only [Mc, Matrix.mul_neg, sub_eq_add_neg] using hcomb
  · obtain ⟨X0, hX0_neg, hX0_W, hX0_VV⟩ := typeD_interior_mk_witness K hp2 u0 Wsub hWsub α β
    have hX0_mem : φ.symm X0 ∈ negUnipotentSubmodule (.D l) ht ({i}ᶜ) K := by
      rw [typeD_mem_negUnipotent_iff K ht i hi]
      intro a b hge; rw [φ.apply_symm_apply]; exact hX0_neg a b hge
    let x : σ → K := fun q ↦ e.symm ⟨φ.symm X0, hX0_mem⟩ q.2
    have hXof : Xof x = X0 := by
      have hx : (fun s ↦ x (0, s)) = e.symm ⟨φ.symm X0, hX0_mem⟩ := rfl
      change φ (e (fun s ↦ x (0, s))).1 = X0
      rw [hx, e.apply_symm_apply, φ.apply_symm_apply]
    refine ⟨x, fun c ↦ ?_⟩
    rw [RingHom.map_det (MvPolynomial.eval x) (Mc c)]
    congr 1; ext k r
    simp only [Mc, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, W, V, V', Matrix.of_apply, map_add, smul_eq_mul, map_mul,
      MvPolynomial.eval_C, map_sum, heval_entry, hXof, hX0_W, hX0_VV]

private lemma typeD_interior_not_three [IsAlgClosed K] [CharZero K]
    {l : ℕ} (ht : (DynkinType.D l).Valid) (D : DynkinType.ChevalleyDatum (.D l) ht)
    (i : Fin (DynkinType.D l).rank) (hge : 1 ≤ i.1) (hlt : i.1 < l - 2) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  classical
  intro hgen
  let p := i.1 + 1; have hp2 : 2 ≤ p := by omega
  let d := Fintype.card {γ : Fin (DynkinType.D l).numRoots //
    γ ∉ parabolicRoots (.D l) ht ({i}ᶜ)}
  let ord : Fin d ≃ {γ : Fin (DynkinType.D l).numRoots //
    γ ∉ parabolicRoots (.D l) ht ({i}ᶜ)} := (Fintype.equivFin _).symm
  let e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.D l) ht ({i}ᶜ) K :=
    LinearEquiv.ofBijective
      { toFun := negUnipotentVec K ord
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib])
        map_smul' := fun a c ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_smul_of_tower, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]) }
      (negUnipotentVec_bijective K ord)
  let σ := Fin 1 × Fin d
  let vField (h : leviSubalgebra (.D l) ht i K) (x : σ → K) : σ → K :=
    fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
  have havoid : ∀ W : MvPolynomial σ K, W ≠ 0 →
      ∃ x : σ → K, MvPolynomial.eval x W ≠ 0 ∧
        Function.Surjective (fun h : leviSubalgebra (.D l) ht i K ↦ vField h x) := by
    intro W hW
    obtain ⟨coords, hW_ev, hsurj⟩ := exists_fiveGrading_levi_surjective_avoiding K D
      (typeD_fiveGrading K ht i hlt) (typeD_hself_of_lt ht i hlt) ord hgen W hW
    refine ⟨fun q ↦ coords q.1 q.2, hW_ev, fun target ↦ ?_⟩
    obtain ⟨h, hh⟩ := hsurj (fun _ ↦ e (fun s ↦ target (0, s)))
    refine ⟨h, funext fun q ↦ ?_⟩
    have hh0 : (⟨⁅h.1, (e (fun s ↦ coords 0 s)).1⁆,
        lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ :
        negUnipotentSubmodule (.D l) ht ({i}ᶜ) K) = e (fun s ↦ target (0, s)) := congrFun hh 0
    change e.symm ⟨⁅h.1, (e (fun s ↦ coords 0 s)).1⁆, _⟩ q.2 = target q
    rw [hh0, e.symm_apply_apply]; exact congrArg target (Prod.ext (Fin.eq_zero q.1).symm rfl)
  obtain ⟨Mc, χ, hsemi, hmk_wit⟩ := typeD_interior_semiInvariants K ht i hlt e
  rcases Nat.even_or_odd p with heven | hodd
  · obtain ⟨hdetA, hdetB1, hdetB2⟩ := skewEven_witness_dets K heven hp2
    obtain ⟨xa, hxa⟩ := hmk_wit 0 (skewEven K heven) (skewEven_skew K heven) 0 0
    obtain ⟨xb, hxb⟩ := hmk_wit 0 (skewEven K heven) (skewEven_skew K heven)
      (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
    have haP : MvPolynomial.eval xa (Mc 1) ≠ 0 := by
      rw [hxa 1]; convert hdetA using 2; ext k r; simp
    have hbP : MvPolynomial.eval xb (Mc 1) = 0 := by
      rw [hxb 1]; simpa only [Pi.zero_apply, mul_zero, zero_mul, zero_add] using hdetB1
    have hbQ : MvPolynomial.eval xb (Mc 2) ≠ 0 := by
      rw [hxb 2]; simpa only [Pi.zero_apply, mul_zero, zero_mul, zero_add] using hdetB2
    exact false_of_semiInvariant_pair_avoiding vField havoid (Mc 1) (Mc 2) χ
      (hsemi 1) (hsemi 2) xa xb (by rw [hbP, zero_mul]; exact mul_ne_zero haP hbQ)
  · have hp3 : 3 ≤ p := by rcases hodd with ⟨r, hr⟩; omega
    obtain ⟨hdetA, hdetB1, hdetB2⟩ :=
      skewOdd_witness_dets K hodd hp3 (show (2 : K) ≠ 0 by norm_num)
    obtain ⟨xa, hxa⟩ := hmk_wit (Pi.single ⟨0, by omega⟩ 1) (skewOdd K hodd) (skewOdd_skew K hodd)
      0 0
    obtain ⟨xb, hxb⟩ := hmk_wit (Pi.single ⟨0, by omega⟩ 1) (skewOdd K hodd) (skewOdd_skew K hodd)
      (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨2, by omega⟩ 1)
    have haP : MvPolynomial.eval xa (Mc 1) ≠ 0 := by
      rw [hxa 1]; simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero] using hdetA
    have hbP : MvPolynomial.eval xb (Mc 1) = 0 := by
      rw [hxb 1]; convert hdetB1 using 2; ext k r; simp [Matrix.add_apply]; ring
    have hbQ : MvPolynomial.eval xb (Mc 2) ≠ 0 := by
      rw [hxb 2]; convert hdetB2 using 2; ext k r; simp [Matrix.add_apply]; ring
    exact false_of_semiInvariant_pair_avoiding vField havoid (Mc 1) (Mc 2) χ
      (hsemi 1) (hsemi 2) xa xb (by rw [hbP, zero_mul]; exact mul_ne_zero haP hbQ)

end TypeDInterior

/-! ### Section 3: Complete Type $D_l$ Classification Theorem -/

section TypeDClassification

private lemma graphPermD_mem_diagramSymmetry {l : ℕ} (ht : (DynkinType.D l).Valid) :
    (graphPermD l (by have := DynkinType.valid_D.mp ht; omega) :
      Equiv.Perm (Fin (DynkinType.D l).rank)) ∈ (DynkinType.D l).diagramSymmetry :=
  (DynkinType.mem_diagramSymmetry_iff (t := .D l)).mpr
    (fun i j ↦ cartanMatrix_D_graphPermD l (DynkinType.valid_D.mp ht) i j)

/-- **Popov's Type $D_l$ Maximal-Parabolic Generic Multi-Transitivity Classification**:
for every valid `DynkinType.D l` (`l ≥ 4` via `DynkinType.valid_D`), Chevalley datum
`D : DynkinType.ChevalleyDatum (.D l) ht`, algebraically closed characteristic-zero field
`K : Type u`, 0-indexed simple-root index `i : Fin (DynkinType.D l).rank` (corresponding to
Bourbaki node `i.1 + 1 ∈ {1, ..., l}`), and tuple length `n : ℕ`,
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n` holds (i.e., $G_D(K)$ acts generically
$n$-transitively on $G_D(K) / P_{\{i\}^c}(K)$) iff `n ≤ 2` or
`(DynkinType.D l).InPopovMaximalParabolicTable n (i.1 + 1)` (equivalently, `n = 3` and
`i.1 + 1 = 1 ∨ i.1 + 1 = l - 1 ∨ i.1 + 1 = l`). -/
theorem popov_typeD_iff {l : ℕ} (ht : (DynkinType.D l).Valid)
    (D : DynkinType.ChevalleyDatum (.D l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.D l).rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ (DynkinType.D l).InPopovMaximalParabolicTable n (i.1 + 1) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have hi_lt : i.1 < l := by simpa [DynkinType.rank_D] using i.2
  rw [DynkinType.inPopovMaximalParabolicTable_D]
  let iPen : Fin (DynkinType.D l).rank := ⟨l - 2, by simp only [DynkinType.rank_D]; omega⟩
  have hdLast : dLastIdx l ht = ⟨l - 1, by simp only [DynkinType.rank_D]; omega⟩ :=
    Fin.ext (by simp only [dLastIdx_val])
  have hfork (m : ℕ) :
      IsGenericallyTransitiveOnFlag D K ({iPen}ᶜ) m ↔
        IsGenericallyTransitiveOnFlag D K ({dLastIdx l ht}ᶜ) m := by
    have hσ := graphPermD_mem_diagramSymmetry ht
    have hswap : (graphPermD l (by omega) :
        Equiv.Perm (Fin (DynkinType.D l).rank)) (dLastIdx l ht) = iPen := by
      rw [hdLast]
      exact graphPermD_apply_right l (by omega)
    rw [← hswap]
    exact isGenericallyTransitiveOnFlag_diagramSymmetry_compl_singleton D K hσ (dLastIdx l ht) m
  constructor
  · intro hgen
    by_cases hn : n ≤ 2
    · exact Or.inl hn
    · by_cases hi0 : i.1 = 0
      · have hi : i = dZero l ht := Fin.ext hi0; subst hi
        have hn3 : n = 3 := by
          by_contra hne3
          exact typeD_nodeOne_not_four K ht D
            (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
        exact Or.inr ⟨hl, hn3, Or.inl (by simp [dZero])⟩
      · by_cases hiL : i.1 = l - 1
        · have hi : i = dLastIdx l ht := Fin.ext (by simp only [dLastIdx_val]; omega)
          subst hi
          have hn3 : n = 3 := by
            by_contra hne3
            exact typeD_spinLast_not_four D K
              (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
          exact Or.inr ⟨hl, hn3, Or.inr (Or.inr (by simp only [dLastIdx_val]; omega))⟩
        · by_cases hiP : i.1 = l - 2
          · have hi : i = iPen := Fin.ext hiP
            rw [hi] at hgen
            have hgenL := (hfork n).mp hgen
            have hn3 : n = 3 := by
              by_contra hne3
              exact typeD_spinLast_not_four D K
                (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgenL)
            exact Or.inr ⟨hl, hn3, Or.inr (Or.inl (by omega))⟩
          · exact absurd (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
              (typeD_interior_not_three K ht D i (by omega) (by omega))
  · rintro (hn | ⟨_, rfl, hi1 | hiP | hiL⟩)
    · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
    · have hi : i = dZero l ht := Fin.ext (by change i.1 = 0; omega)
      rw [hi]; exact typeD_nodeOne_three K ht D
    · have hi : i = iPen := Fin.ext (by change i.1 = l - 2; omega)
      rw [hi]; exact (hfork 3).mpr (typeD_spinLast_three D K)
    · have hi : i = dLastIdx l ht := Fin.ext (by rw [dLastIdx_val]; omega)
      rw [hi]; exact typeD_spinLast_three D K

end TypeDClassification

end TauCeti.PopovProof
