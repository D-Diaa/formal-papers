/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovGradeD

import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSkew

/-!
# Type $D_l$ Spinor-Endpoint Transitivity and Riccati Obstruction

This module establishes the Popov maximal-parabolic generic multi-transitivity classification at
the right spinor endpoint $i = l - 1$ (0-indexed, corresponding to Bourbaki node $l$) of type
$D_l$ ($l \ge 4$) over an algebraically closed field $K$ of characteristic $0$:
- **Even $l \ge 4$** ($i^* = i$): generically $3$-transitive via a surjective Levi differential at
  the canonical block-$J_2$ skew matrix `skewEven`, and not generically $4$-transitive via
  injectivity of $\mathrm{ad}(X_0)^2 \colon \mathfrak{g}_1 \to \mathfrak{g}_{-1}$.
- **Odd $l \ge 5$** ($i^* = l - 2$): generically $3$-transitive via a pure-Levi differential
  inside $\mathfrak{q}_{\{l-1\}^c}$, and not generically $4$-transitive via a pair of
  $(l + 1) \times (l + 1)$ skew-symmetric bordered determinants sharing the same $x$-dependent
  $\mathfrak{q}_{\{l-1\}^c}$-character under the 3-grading Riccati vector field.

All declarations live in `namespace TauCeti.PopovProof` and are completely unconditional under
standard Lean axioms
.

## Main declarations

- `dLastIdx`: the right spinor endpoint index $i = l - 1$ in `Fin (DynkinType.D l).rank` for a
  valid type-$D_l$ Dynkin diagram ($l \ge 4$).
- `dLastIdx_val`: `@[simp]` evaluation `(dLastIdx l ht).1 = l - 1`.
- `typeD_spinLast_three`: generic $3$-transitivity at the right spinor endpoint
  `{dLastIdx l ht}ᶜ` of type $D_l$ ($l \ge 4$) over any algebraically closed field of
  characteristic $0$.
- `typeD_spinLast_not_four`: failure of generic $4$-transitivity at the right spinor endpoint
  `{dLastIdx l ht}ᶜ` of type $D_l$ ($l \ge 4$) over any algebraically closed field of
  characteristic $0$.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct _root_.Matrix

-- Reducible alias matching the explicit `⟨l - 1, _⟩` index used in `PopovGradeD`, so `rw` hits
-- `PopovGradeD` lemmas directly while `dLastIdx` stays a semireducible `def` for `@[simp]`.
private abbrev dLast' (l : ℕ) (ht : (DynkinType.D l).Valid) : Fin (DynkinType.D l).rank :=
  ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩

/-- The right spinor endpoint index $i = l - 1$ (0-indexed, corresponding to Bourbaki node $l$)
in `Fin (DynkinType.D l).rank` for a valid type-$D_l$ Dynkin diagram ($l \ge 4$). -/
def dLastIdx (l : ℕ) (ht : (DynkinType.D l).Valid) : Fin (DynkinType.D l).rank :=
  dLast' l ht

/-- The underlying natural-number index of `dLastIdx l ht` is `l - 1`. -/
@[simp]
theorem dLastIdx_val (l : ℕ) (ht : (DynkinType.D l).Valid) :
    (dLastIdx l ht).1 = l - 1 := by rfl

/-! ### Section 3: Spinor Endpoint $i = l - 1$ for Even $l \ge 4$ -/

section TypeDSpinEven

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private lemma typeD_spinEven_three {l : ℕ} (ht : (DynkinType.D l).Valid) (heven : Even l)
    (D : DynkinType.ChevalleyDatum (.D l) ht) :
    IsGenericallyTransitiveOnFlag D K ({dLast' l ht}ᶜ) 3 := by
  let φ := typeDLieEquiv K l ht
  let C0 : Matrix (Fin l) (Fin l) K := skewEven K heven
  let X0 : TypeDMat l K := mkTypeD K 0 0 C0 (fun _ _ ↦ by simp) (skewEven_skew K heven)
  have hX0v : X0.1 = mkTypeDMatrix K 0 0 C0 := mkTypeD_val K _ _ _ _ _
  have hX0_g : φ.symm X0 ∈ gradeSubmodule (.D l) ht (dLast' l ht) (-1) K := by
    rw [typeD_last_mem_grade_negOne_iff K ht]
    change (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inl b) = 0) ∧
      (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inr b) = 0)
    rw [φ.apply_symm_apply, hX0v]
    exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inl], fun a b ↦ by simp [mkTypeDMatrix_inl_inr]⟩
  refine isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective K D
    (typeD_threeGrading_last K ht) (typeD_hself_of_even ht heven _) (r := 1)
    (fun _ ↦ ⟨φ.symm X0, hX0_g⟩) ?_
  intro Y
  let M : TypeDMat l K := φ (Y 0).1
  obtain ⟨hMA, hMB⟩ := (typeD_last_mem_grade_negOne_iff K ht (Y 0).1).mp (Y 0).2
  let Z : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦ M.1 (.inr a) (.inl b)
  let A : Matrix (Fin l) (Fin l) K := (2⁻¹ : K) • (C0 * Z)
  let H : TypeDMat l K := mkTypeD K A 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hHv : H.1 = mkTypeDMatrix K A 0 0 := mkTypeD_val K _ _ _ _ _
  have hH_levi : φ.symm H ∈ leviSubalgebra (.D l) ht (dLast' l ht) K := by
    rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, typeD_last_mem_grade_zero_iff K ht]
    change (∀ a b, (φ (φ.symm H)).1 (.inl a) (.inr b) = 0) ∧
      (∀ a b, (φ (φ.symm H)).1 (.inr a) (.inl b) = 0)
    rw [φ.apply_symm_apply, hHv]
    exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inr], fun a b ↦ by simp [mkTypeDMatrix_inr_inl]⟩
  refine ⟨⟨φ.symm H, hH_levi⟩, funext fun q ↦ Subtype.ext ?_⟩
  rw [Fin.eq_zero q]
  apply EquivLike.injective φ
  change φ ⁅φ.symm H, φ.symm X0⁆ = M
  rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
  have hC0_tr : C0ᵀ = -C0 := by ext a b; exact skewEven_skew K heven b a
  have hZ_tr : Zᵀ = -Z := by ext a b; exact LieAlgebra.Orthogonal.typeD.apply_inr_inl M b a
  have hC0_sq : C0 * C0 = -(1 : Matrix (Fin l) (Fin l) K) := skewEven_mul_self K heven
  have hblk : -Aᵀ * C0 - C0 * A = Z := by
    have h1 : -Aᵀ * C0 = (2⁻¹ : K) • Z := by
      calc -Aᵀ * C0 = -((2⁻¹ : K) • (Zᵀ * (C0ᵀ * C0))) := by
            simp only [A, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.neg_mul,
              Matrix.smul_mul, Matrix.mul_assoc]
        _ = (2⁻¹ : K) • Z := by
            rw [hC0_tr, hZ_tr]
            simp only [Matrix.neg_mul, hC0_sq, neg_neg, Matrix.mul_one, smul_neg]
    have h2 : -C0 * A = (2⁻¹ : K) • Z := by
      calc -C0 * A = -((2⁻¹ : K) • ((C0 * C0) * Z)) := by
            simp only [A, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_neg]
        _ = (2⁻¹ : K) • Z := by
            rw [hC0_sq]; simp only [Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_neg]
    calc -Aᵀ * C0 - C0 * A = -Aᵀ * C0 + (-C0 * A) := by
          simp only [Matrix.neg_mul, sub_eq_add_neg]
      _ = (2⁻¹ : K) • Z + (2⁻¹ : K) • Z := by rw [h1, h2]
      _ = Z := by
          ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have h2ne : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2ne]; ring
  apply Subtype.ext; ext (a | a) (b | b)
  · change (H.1 * X0.1 - X0.1 * H.1) (.inl a) (.inl b) = M.1 (.inl a) (.inl b)
    rw [hMA, hHv, hX0v]
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr]
  · change (H.1 * X0.1 - X0.1 * H.1) (.inl a) (.inr b) = M.1 (.inl a) (.inr b)
    rw [hMB, hHv, hX0v]
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inr]
  · change (H.1 * X0.1 - X0.1 * H.1) (.inr a) (.inl b) = Z a b
    rw [← hblk, hHv, hX0v]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, mkTypeDMatrix_inl_inl, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  · change (H.1 * X0.1 - X0.1 * H.1) (.inr a) (.inr b) = M.1 (.inr a) (.inr b)
    rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr M a b, hMA, neg_zero, hHv, hX0v]
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]

private lemma typeD_spinEven_not_four {l : ℕ} (ht : (DynkinType.D l).Valid) (heven : Even l)
    (D : DynkinType.ChevalleyDatum (.D l) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({dLast' l ht}ᶜ) 4 := by
  let φ := typeDLieEquiv K l ht
  let C0 : Matrix (Fin l) (Fin l) K := skewEven K heven
  let X0 : TypeDMat l K := mkTypeD K 0 0 C0 (fun _ _ ↦ by simp) (skewEven_skew K heven)
  have hX0v : X0.1 = mkTypeDMatrix K 0 0 C0 := mkTypeD_val K _ _ _ _ _
  have hX0_g : φ.symm X0 ∈ gradeSubmodule (.D l) ht (dLast' l ht) (-1) K := by
    rw [typeD_last_mem_grade_negOne_iff K ht]
    change (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inl b) = 0) ∧
      (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inr b) = 0)
    rw [φ.apply_symm_apply, hX0v]
    exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inl], fun a b ↦ by simp [mkTypeDMatrix_inl_inr]⟩
  refine not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective K D
    (typeD_threeGrading_last K ht) (typeD_hself_of_even ht heven _) ⟨φ.symm X0, hX0_g⟩ ?_
  intro y hy0
  let N : TypeDMat l K := φ y.1
  obtain ⟨hNA, hNC⟩ := (typeD_last_mem_grade_one_iff K ht y.1).mp y.2
  let B : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦ N.1 (.inl a) (.inr b)
  have hZ0 : ⁅X0, ⁅X0, N⁆⁆ = 0 := by
    have := congrArg φ hy0
    rwa [φ.map_lie, φ.map_lie, φ.apply_symm_apply, map_zero] at this
  have hX0_sq : X0.1 * X0.1 = 0 := by
    rw [hX0v]
    ext (a | a) (b | b) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type,
        mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]
  have hCBC : C0 * B * C0 = 0 := by
    ext a b
    have h0 : ⁅X0, ⁅X0, N⁆⁆.1 (.inr a) (.inl b) = 0 :=
      congrArg (fun M : TypeDMat l K ↦ M.1 (.inr a) (.inl b)) hZ0
    have hexp : ⁅X0, ⁅X0, N⁆⁆.1 = -(2 : K) • (X0.1 * N.1 * X0.1) := by
      change X0.1 * (X0.1 * N.1 - N.1 * X0.1) - (X0.1 * N.1 - N.1 * X0.1) * X0.1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_assoc N.1, hX0_sq,
        Matrix.zero_mul, Matrix.mul_zero, zero_sub, sub_zero, ← Matrix.mul_assoc]
      ext r s; simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hXNX : (X0.1 * N.1 * X0.1) (.inr a) (.inl b) = (C0 * B * C0) a b := by
      rw [hX0v]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, B, Matrix.of_apply,
        mkTypeDMatrix_inl_inl, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr, Matrix.zero_apply,
        neg_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [hexp, Matrix.smul_apply, smul_eq_mul, hXNX] at h0
    have h2 : (2 : K) * (C0 * B * C0) a b = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hB0 : B = 0 := by
    have hC0_sq : C0 * C0 = -(1 : Matrix (Fin l) (Fin l) K) := skewEven_mul_self K heven
    have hmul : C0 * (C0 * B * C0) * C0 = B := by
      calc C0 * (C0 * B * C0) * C0 = (C0 * C0) * B * (C0 * C0) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [hC0_sq]; simp
    rw [hCBC, Matrix.mul_zero, Matrix.zero_mul] at hmul
    exact hmul.symm
  apply Subtype.ext; apply EquivLike.injective φ; rw [ZeroMemClass.coe_zero, map_zero]
  apply Subtype.ext; ext (a | a) (b | b)
  · exact hNA a b
  · change B a b = 0; rw [hB0]; rfl
  · exact hNC a b
  · rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr N a b, hNA b a, neg_zero]; rfl

end TypeDSpinEven

/-! ### Section 4: Spinor Endpoint $i = l - 1$ for Odd $l \ge 5$ -/

section TypeDSpinOdd

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private def oddIota {m : ℕ} (a : Fin m) : Fin (m + 1) :=
  ⟨a.1, by omega⟩

private def oddLast (m : ℕ) : Fin (m + 1) :=
  ⟨m, by omega⟩

omit [IsAlgClosed K] [CharZero K] in
private lemma oddFin_sum {m : ℕ} (f : Fin (m + 1) → K) :
    ∑ r : Fin (m + 1), f r = (∑ a : Fin m, f (oddIota a)) + f (oddLast m) :=
  Fin.sum_univ_castSucc f

private lemma typeD_spinOdd_three {l : ℕ} (ht : (DynkinType.D l).Valid) (hodd : Odd l)
    (D : DynkinType.ChevalleyDatum (.D l) ht) :
    IsGenericallyTransitiveOnFlag D K ({dLast' l ht}ᶜ) 3 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  cases l with
  | zero => omega
  | succ m =>
    have hm4 : 4 ≤ m := by rcases hodd with ⟨r, hr⟩; omega
    have hm_even : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    let φ := typeDLieEquiv K (m + 1) ht
    let J : Matrix (Fin m) (Fin m) K := skewEven K hm_even
    let e0 : Fin m → K := Pi.single (⟨0, by omega⟩ : Fin m) 1
    let C0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦
      if ha : a.1 < m then
        if hb : b.1 < m then J ⟨a.1, ha⟩ ⟨b.1, hb⟩ else e0 ⟨a.1, ha⟩
      else if hb : b.1 < m then -e0 ⟨b.1, hb⟩ else 0
    have hC0_skew : ∀ a b, C0 a b = -C0 b a := by
      intro a b; simp only [C0, Matrix.of_apply]
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · simp only [ha, hb, ↓reduceDIte]; exact skewEven_skew K hm_even _ _
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let X0 : TypeDMat (m + 1) K := mkTypeD K 0 0 C0 (fun _ _ ↦ by simp) hC0_skew
    have hX0v : X0.1 = mkTypeDMatrix K 0 0 C0 := mkTypeD_val K _ _ _ _ _
    have hX0_mem : φ.symm X0 ∈ negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K := by
      rw [typeD_last_mem_negUnipotent_iff K ht]
      change (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inl b) = 0) ∧
        (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inr b) = 0)
      rw [φ.apply_symm_apply, hX0v]
      exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inl], fun a b ↦ by simp [mkTypeDMatrix_inl_inr]⟩
    refine isGenericallyTransitiveOnFlag_of_threeGrading_surjective K D
      (typeD_threeGrading_last K ht) (r := 1) (fun _ ↦ ⟨φ.symm X0, hX0_mem⟩) ?_
    intro Y
    let M : TypeDMat (m + 1) K := φ (Y 0).1
    obtain ⟨hMA, hMB⟩ := (typeD_last_mem_negUnipotent_iff K ht (Y 0).1).mp (Y 0).2
    let M' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ M.1 (.inr (oddIota a)) (.inl (oddIota b))
    let d : Fin m → K := fun a ↦ M.1 (.inr (oddIota a)) (.inl (oddLast m))
    let A1 : Matrix (Fin m) (Fin m) K := (2⁻¹ : K) • (J * M')
    let u : Fin m → K := fun a ↦ d a + A1 (⟨0, by omega⟩ : Fin m) a
    let i1 : Fin m := ⟨1, by omega⟩
    let S : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦
      if a = i1 then -u b else if b = i1 then -u a else 0
    have hS_tr : Sᵀ = S := by
      ext a b; simp only [Matrix.transpose_apply, S, Matrix.of_apply]
      by_cases ha : a = i1 <;> by_cases hb : b = i1
      · subst ha; subst hb; simp
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let A' : Matrix (Fin m) (Fin m) K := A1 + J * S
    let AH : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦
      if ha : a.1 < m then if hb : b.1 < m then A' ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0
    let H : TypeDMat (m + 1) K := mkTypeD K AH 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    have hHv : H.1 = mkTypeDMatrix K AH 0 0 := mkTypeD_val K _ _ _ _ _
    have hH_mem : φ.symm H ∈ parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ) := by
      rw [typeD_last_mem_parabolicIntersectOpp_odd_iff K ht hodd D]
      change (∀ a b, (φ (φ.symm H)).1 (.inr a) (.inl b) = 0) ∧
        (∀ a : Fin (m + 1), a.1 < m + 1 - 1 →
          (φ (φ.symm H)).1 (.inl a) (.inl ⟨m + 1 - 1, _⟩) = 0) ∧
        (∀ a b : Fin (m + 1), a.1 < m + 1 - 1 → b.1 < m + 1 - 1 →
          (φ (φ.symm H)).1 (.inl a) (.inr b) = 0)
      rw [φ.apply_symm_apply, hHv]
      refine ⟨fun a b ↦ by simp [mkTypeDMatrix_inr_inl], fun a ha ↦ ?_,
        fun a b _ _ ↦ by simp [mkTypeDMatrix_inl_inr]⟩
      simp [AH, mkTypeDMatrix_inl_inl]
    have hblk := typeD_last_gradeProj_blocks K ht (φ.symm H)
    have hH0_val : (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K (φ.symm H)).1 = φ.symm H := by
      apply EquivLike.injective φ; apply Subtype.ext
      have h0 := hblk.1
      have hHφ : φ (φ.symm H) = H := φ.apply_symm_apply H
      change (φ (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K (φ.symm H)).1).1 =
        (φ (φ.symm H)).1
      rw [h0, hHφ, hHv]
      ext (a | a) (b | b) <;>
        simp [mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
          mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]
    have hH1_val : (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K (φ.symm H)).1 = 0 := by
      apply EquivLike.injective φ; apply Subtype.ext
      have h1 := hblk.2.1
      have hHφ : φ (φ.symm H) = H := φ.apply_symm_apply H
      have hz0 : (φ 0).1 = 0 := by rw [map_zero]; rfl
      change (φ (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K (φ.symm H)).1).1 = (φ 0).1
      rw [h1, hHφ, hHv, hz0]
      ext (a | a) (b | b) <;>
        simp [mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr,
          mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]
    have hJ_tr : Jᵀ = -J := by ext a b; exact skewEven_skew K hm_even b a
    have hM'_tr : M'ᵀ = -M' := by
      ext a b; exact LieAlgebra.Orthogonal.typeD.apply_inr_inl M (oddIota b) (oddIota a)
    have hJ_sq : J * J = -(1 : Matrix (Fin m) (Fin m) K) := skewEven_mul_self K hm_even
    have hA'_skew : -A'ᵀ * J - J * A' = M' := by
      have hJA' : J * A' = -(2⁻¹ : K) • M' - S := by
        calc J * A' = (2⁻¹ : K) • ((J * J) * M') + (J * J) * S := by
              simp only [A', A1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
          _ = -(2⁻¹ : K) • M' - S := by
              rw [hJ_sq]; simp only [Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_smul,
                sub_eq_add_neg]
      have hATJ : A'ᵀ * J = -(2⁻¹ : K) • M' + S := by
        calc A'ᵀ * J = (2⁻¹ : K) • (M'ᵀ * (Jᵀ * J)) + Sᵀ * (Jᵀ * J) := by
              simp only [A', A1, Matrix.transpose_add, Matrix.transpose_smul,
                Matrix.transpose_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = -(2⁻¹ : K) • M' + S := by
              rw [hJ_tr, hM'_tr, hS_tr]
              simp only [Matrix.neg_mul, hJ_sq, neg_neg, Matrix.mul_one, smul_neg, neg_smul]
      rw [Matrix.neg_mul, hATJ, hJA']
      ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      have h2ne : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2ne]; ring
    have hA'_vec (a : Fin m) : -A' (⟨0, by omega⟩ : Fin m) a = d a := by
      have hJS0 : (J * S) (⟨0, by omega⟩ : Fin m) a = S i1 a := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i1]
        · have hz := skewEven_apply_zero K hm_even (by omega) i1
          simpa [J, i1] using congrArg (· * S i1 a) hz
        · intro k _ hk
          have hz := skewEven_apply_zero K hm_even (by omega) k
          simp [i1, hk] at hz; simp [J, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [A', Matrix.add_apply, hJS0, S, Matrix.of_apply, ↓reduceIte, u]; ring
    refine ⟨⟨φ.symm H, hH_mem⟩, funext fun q ↦ Subtype.ext ?_⟩
    rw [Fin.eq_zero q]
    change ⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K (φ.symm H)).1, φ.symm X0⁆ +
      (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K (φ.symm H)).1,
        φ.symm X0⁆, φ.symm X0⁆ = (Y 0).1
    have hric_eval {L : Type u} [LieRing L] [LieAlgebra K L] (a b x c : L)
        (ha : a = c) (hb : b = 0) :
        ⁅a, x⁆ + (2⁻¹ : K) • ⁅⁅b, x⁆, x⁆ = ⁅c, x⁆ := by
      rw [ha, hb, zero_lie, zero_lie, smul_zero, add_zero]
    refine (hric_eval _ _ _ _ hH0_val hH1_val).trans ?_
    apply EquivLike.injective φ
    change φ ⁅φ.symm H, φ.symm X0⁆ = M
    rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
    have hHX_inl (a b : Fin (m + 1)) :
        ⁅H, X0⁆.1 (.inr a) (.inl b) = -(AHᵀ * C0 + C0 * AH) a b := by
      change (H.1 * X0.1 - X0.1 * H.1) (.inr a) (.inl b) = _
      rw [hHv, hX0v]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, mkTypeDMatrix_inl_inl,
        mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero, neg_mul,
        Finset.sum_neg_distrib]
      ring
    have hprod_lt_lt (a b : Fin m) :
        -(AHᵀ * C0 + C0 * AH) (oddIota a) (oddIota b) = M' a b := by
      rw [← hA'_skew]
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, oddFin_sum K]
      simp only [AH, C0, oddIota, oddLast, Matrix.of_apply, Fin.is_lt, lt_irrefl, ↓reduceDIte,
        zero_mul, mul_zero, add_zero, neg_add, Fin.eta, neg_mul, Finset.sum_neg_distrib]
      ring
    have hprod_lt_last (a : Fin m) :
        -(AHᵀ * C0 + C0 * AH) (oddIota a) (oddLast m) = d a := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        oddFin_sum K, AH, C0, oddIota, oddLast, Matrix.of_apply, Fin.is_lt, lt_irrefl,
        ↓reduceDIte, mul_zero, add_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · simp only [e0, Pi.single_eq_same, mul_one]; exact hA'_vec a
      · intro k _ hk; simp [e0, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply Subtype.ext; ext (a | a) (b | b)
    · change (H.1 * X0.1 - X0.1 * H.1) (.inl a) (.inl b) = M.1 (.inl a) (.inl b)
      rw [hMA, hHv, hX0v]
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr]
    · change (H.1 * X0.1 - X0.1 * H.1) (.inl a) (.inr b) = M.1 (.inl a) (.inr b)
      rw [hMB, hHv, hX0v]
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        mkTypeDMatrix_inl_inl, mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inr]
    · by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · have hae : a = oddIota ⟨a.1, ha⟩ := Fin.ext rfl
        have hbe : b = oddIota ⟨b.1, hb⟩ := Fin.ext rfl
        rw [hae, hbe, hHX_inl, hprod_lt_lt]; rfl
      · have hae : a = oddIota ⟨a.1, ha⟩ := Fin.ext rfl
        have hbe : b = oddLast m := Fin.ext (by dsimp [oddLast]; omega)
        rw [hae, hbe, hHX_inl, hprod_lt_last]
      · have hae : a = oddLast m := Fin.ext (by dsimp [oddLast]; omega)
        have hbe : b = oddIota ⟨b.1, hb⟩ := Fin.ext rfl
        rw [hae, hbe, LieAlgebra.Orthogonal.typeD.apply_inr_inl ⁅H, X0⁆ _ _,
          LieAlgebra.Orthogonal.typeD.apply_inr_inl M _ _, hHX_inl, hprod_lt_last]
      · have hae : a = oddLast m := Fin.ext (by dsimp [oddLast]; omega)
        have hbe : b = oddLast m := Fin.ext (by dsimp [oddLast]; omega)
        rw [hae, hbe]
        have hz1 : (2 : K) * ⁅H, X0⁆.1 (.inr (oddLast m)) (.inl (oddLast m)) = 0 := by
          rw [two_mul]
          exact add_eq_zero_iff_eq_neg.mpr
            (LieAlgebra.Orthogonal.typeD.apply_inr_inl ⁅H, X0⁆ _ _)
        have hz2 : (2 : K) * M.1 (.inr (oddLast m)) (.inl (oddLast m)) = 0 := by
          rw [two_mul]
          exact add_eq_zero_iff_eq_neg.mpr (LieAlgebra.Orthogonal.typeD.apply_inr_inl M _ _)
        rw [(mul_eq_zero.mp hz1).resolve_left two_ne_zero,
          (mul_eq_zero.mp hz2).resolve_left two_ne_zero]
    · change (H.1 * X0.1 - X0.1 * H.1) (.inr a) (.inr b) = M.1 (.inr a) (.inr b)
      rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr M a b, hMA, neg_zero, hHv, hX0v]
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]

private lemma typeD_spinOdd_riccati_apply {m : ℕ} (ht : (DynkinType.D (m + 1)).Valid)
    (hodd : Odd (m + 1)) (D : DynkinType.ChevalleyDatum (.D (m + 1)) ht)
    (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ))
    (X : negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K) :
    let φ := typeDLieEquiv K (m + 1) ht
    let H := φ h.1
    let Xm := φ X.1
    let A' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ H.1 (.inl (oddIota a)) (.inl (oddIota b))
    let v : Fin m → K := fun b ↦ H.1 (.inl (oddLast m)) (.inl (oddIota b))
    let t : K := H.1 (.inl (oddLast m)) (.inl (oddLast m))
    let w : Fin m → K := fun a ↦ H.1 (.inl (oddIota a)) (.inr (oddLast m))
    let C' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ Xm.1 (.inr (oddIota a)) (.inl (oddIota b))
    let c : Fin m → K := fun a ↦ Xm.1 (.inr (oddIota a)) (.inl (oddLast m))
    let R := φ (⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1, X.1⁆ +
      (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1, X.1⁆, X.1⁆)
    (∀ a b : Fin m, R.1 (.inr (oddIota a)) (.inl (oddIota b)) =
      (-A'ᵀ * C' - C' * A') a b + v a * c b - c a * v b +
        (∑ r : Fin m, C' a r * w r) * c b + c a * (∑ r : Fin m, w r * C' r b)) ∧
    (∀ a : Fin m, R.1 (.inr (oddIota a)) (.inl (oddLast m)) =
      -(∑ r : Fin m, A' r a * c r) - t * c a + (∑ r : Fin m, w r * c r) * c a) := by
  intro φ H Xm A' v t w C' c R
  obtain ⟨hHC, hHAlast, hHBlt⟩ :=
    (typeD_last_mem_parabolicIntersectOpp_odd_iff K ht hodd D h.1).mp h.2
  obtain ⟨hXA, hXB⟩ := (typeD_last_mem_negUnipotent_iff K ht X.1).mp X.2
  have hblk := typeD_last_gradeProj_blocks K ht h.1
  let AH : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦ H.1 (.inl a) (.inl b)
  let BH : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦ H.1 (.inl a) (.inr b)
  let CX : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦ Xm.1 (.inr a) (.inl b)
  let H0 : TypeDMat (m + 1) K := φ (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1
  let H1 : TypeDMat (m + 1) K := φ (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1
  have hH0v : H0.1 = mkTypeDMatrix K AH 0 0 := hblk.1
  have hH1v : H1.1 = mkTypeDMatrix K 0 BH 0 := hblk.2.1
  have hXmv : Xm.1 = mkTypeDMatrix K 0 0 CX := by
    ext (a | a) (b | b)
    · rw [hXA a b]; simp [mkTypeDMatrix_inl_inl]
    · rw [hXB a b]; simp [mkTypeDMatrix_inl_inr]
    · simp [CX, mkTypeDMatrix_inr_inl]
    · rw [LieAlgebra.Orthogonal.typeD.apply_inr_inr Xm a b, hXA b a, neg_zero]
      simp [mkTypeDMatrix_inr_inr]
  have hR_mat (a b : Fin (m + 1)) :
      R.1 (.inr a) (.inl b) = (-AHᵀ * CX - CX * AH - CX * BH * CX) a b := by
    have hmap_gen (a b c : K ⊗[ℚ] (DynkinType.D (m + 1)).lieAlgebra ht) :
        φ (⁅a, c⁆ + (2⁻¹ : K) • ⁅⁅b, c⁆, c⁆) =
          ⁅φ a, φ c⁆ + (2⁻¹ : K) • ⁅⁅φ b, φ c⁆, φ c⁆ := by
      rw [map_add, map_smul, φ.map_lie, φ.map_lie, φ.map_lie]
    have hmap : R = ⁅H0, Xm⁆ + (2⁻¹ : K) • ⁅⁅H1, Xm⁆, Xm⁆ := hmap_gen _ _ _
    have hterm1 : ⁅H0, Xm⁆.1 (.inr a) (.inl b) = (-AHᵀ * CX - CX * AH) a b := by
      change (H0.1 * Xm.1 - Xm.1 * H0.1) (.inr a) (.inl b) = _
      rw [hH0v, hXmv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, mkTypeDMatrix_inl_inl, mkTypeDMatrix_inr_inl,
        mkTypeDMatrix_inr_inr, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero]
    have hH1X : ⁅H1, Xm⁆.1 = Matrix.fromBlocks (BH * CX) 0 0 (-(CX * BH)) := by
      change H1.1 * Xm.1 - Xm.1 * H1.1 = _
      rw [hH1v, hXmv]
      ext (r | r) (s | s) <;>
        simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, mkTypeDMatrix_inl_inl,
          mkTypeDMatrix_inl_inr, mkTypeDMatrix_inr_inl, mkTypeDMatrix_inr_inr]
    have hterm2 : ⁅⁅H1, Xm⁆, Xm⁆.1 (.inr a) (.inl b) = -(2 : K) * (CX * BH * CX) a b := by
      change (⁅H1, Xm⁆.1 * Xm.1 - Xm.1 * ⁅H1, Xm⁆.1) (.inr a) (.inl b) = _
      rw [hH1X, hXmv, Matrix.sub_apply]
      have hl1 : (Matrix.fromBlocks (BH * CX) 0 0 (-(CX * BH)) * mkTypeDMatrix K 0 0 CX)
          (.inr a) (.inl b) = -(CX * BH * CX) a b := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
          mkTypeDMatrix_inl_inl, mkTypeDMatrix_inr_inl, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
        rfl
      have hl2 : (mkTypeDMatrix K 0 0 CX * Matrix.fromBlocks (BH * CX) 0 0 (-(CX * BH)))
          (.inr a) (.inl b) = (CX * (BH * CX)) a b := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, mkTypeDMatrix_inr_inl,
          mkTypeDMatrix_inr_inr, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rfl
      rw [hl1, hl2, ← Matrix.mul_assoc]; ring
    rw [hmap]
    change ⁅H0, Xm⁆.1 (.inr a) (.inl b) + (2⁻¹ : K) * ⁅⁅H1, Xm⁆, Xm⁆.1 (.inr a) (.inl b) = _
    rw [hterm1, hterm2]
    simp only [Matrix.sub_apply]
    have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]; ring
  have hAH_last (a : Fin m) : AH (oddIota a) (oddLast m) = 0 := by
    simpa only [AH, Matrix.of_apply, oddIota, oddLast, Nat.add_sub_cancel] using
      hHAlast (oddIota a) (by simp [oddIota])
  have hBH_lt (a b : Fin m) : BH (oddIota a) (oddIota b) = 0 := by
    simpa only [BH, Matrix.of_apply, oddIota, Nat.add_sub_cancel] using
      hHBlt (oddIota a) (oddIota b) (by simp [oddIota]) (by simp [oddIota])
  have hBH_last_lt (b : Fin m) : BH (oddLast m) (oddIota b) = -w b := by
    simpa only [BH, w, Matrix.of_apply] using
      LieAlgebra.Orthogonal.typeD.apply_inl_inr H (oddLast m) (oddIota b)
  have hBH_last_last : BH (oddLast m) (oddLast m) = 0 := by
    have h2 : (2 : K) * BH (oddLast m) (oddLast m) = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr
        (LieAlgebra.Orthogonal.typeD.apply_inl_inr H (oddLast m) (oddLast m))
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hCX_last_lt (b : Fin m) : CX (oddLast m) (oddIota b) = -c b := by
    simpa only [CX, c, Matrix.of_apply] using
      LieAlgebra.Orthogonal.typeD.apply_inr_inl Xm (oddLast m) (oddIota b)
  have hCX_last_last : CX (oddLast m) (oddLast m) = 0 := by
    have h2 : (2 : K) * CX (oddLast m) (oddLast m) = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr
        (LieAlgebra.Orthogonal.typeD.apply_inr_inl Xm (oddLast m) (oddLast m))
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hBHCX_lt_lt (a b : Fin m) : (BH * CX) (oddIota a) (oddIota b) = -w a * c b := by
    rw [Matrix.mul_apply, oddFin_sum K]
    have h0 : ∑ r : Fin m, BH (oddIota a) (oddIota r) * CX (oddIota r) (oddIota b) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hBH_lt, zero_mul]
    rw [h0, zero_add, hCX_last_lt]; change w a * (-c b) = _; ring
  have hBHCX_lt_last (a : Fin m) : (BH * CX) (oddIota a) (oddLast m) = 0 := by
    rw [Matrix.mul_apply, oddFin_sum K]
    have h0 : ∑ r : Fin m, BH (oddIota a) (oddIota r) * CX (oddIota r) (oddLast m) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hBH_lt, zero_mul]
    rw [h0, zero_add, hCX_last_last, mul_zero]
  have hBHCX_last_lt (b : Fin m) :
      (BH * CX) (oddLast m) (oddIota b) = -(∑ r : Fin m, w r * C' r b) := by
    rw [Matrix.mul_apply, oddFin_sum K, hBH_last_last, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hBH_last_lt]; change (-w r) * C' r b = _; ring
  have hBHCX_last_last : (BH * CX) (oddLast m) (oddLast m) = -(∑ r : Fin m, w r * c r) := by
    rw [Matrix.mul_apply, oddFin_sum K, hBH_last_last, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hBH_last_lt]; change (-w r) * c r = _; ring
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [hR_mat, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_assoc]
    have h1 : (-AHᵀ * CX) (oddIota a) (oddIota b) = (-A'ᵀ * C') a b + v a * c b := by
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, oddFin_sum K,
        hCX_last_lt]
      change (∑ r : Fin m, -A' r a * C' r b) + (-v a) * (-c b) =
        (∑ r : Fin m, -A' r a * C' r b) + v a * c b
      ring
    have h2 : (CX * AH) (oddIota a) (oddIota b) = (C' * A') a b + c a * v b := by
      simp only [Matrix.mul_apply, oddFin_sum K]; rfl
    have h3 : (CX * (BH * CX)) (oddIota a) (oddIota b) =
        -((∑ r : Fin m, C' a r * w r) * c b) - c a * (∑ r : Fin m, w r * C' r b) := by
      rw [Matrix.mul_apply, oddFin_sum K, hBHCX_last_lt]
      have hs : ∑ r : Fin m, CX (oddIota a) (oddIota r) * (BH * CX) (oddIota r) (oddIota b) =
          -((∑ r : Fin m, C' a r * w r) * c b) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hBHCX_lt_lt]; change C' a r * (-w r * c b) = _; ring
      rw [hs]; change -((∑ r : Fin m, C' a r * w r) * c b) + c a * _ = _; ring
    rw [h1, h2, h3, Matrix.sub_apply]; ring
  · rw [hR_mat, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_assoc]
    have h1 : (-AHᵀ * CX) (oddIota a) (oddLast m) = -(∑ r : Fin m, A' r a * c r) := by
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, oddFin_sum K,
        hCX_last_last, mul_zero, add_zero, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by change (-A' r a) * c r = _; ring
    have h2 : (CX * AH) (oddIota a) (oddLast m) = t * c a := by
      rw [Matrix.mul_apply, oddFin_sum K]
      have h0 : ∑ r : Fin m, CX (oddIota a) (oddIota r) * AH (oddIota r) (oddLast m) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hAH_last, mul_zero]
      rw [h0, zero_add]; change c a * t = _; ring
    have h3 : (CX * (BH * CX)) (oddIota a) (oddLast m) = -((∑ r : Fin m, w r * c r) * c a) := by
      rw [Matrix.mul_apply, oddFin_sum K, hBHCX_last_last]
      have h0 : ∑ r : Fin m, CX (oddIota a) (oddIota r) * (BH * CX) (oddIota r) (oddLast m) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hBHCX_lt_last, mul_zero]
      rw [h0, zero_add]; change c a * _ = _; ring
    rw [h1, h2, h3]; ring

omit [IsAlgClosed K] in
private lemma typeD_spinOdd_witness_det {m : ℕ} (hm4 : 4 ≤ m) (hm_even : Even m) :
    let Cstar : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦
      if a.1 < 2 ∨ b.1 < 2 then 0
      else if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1
      else if a.1 % 2 = 1 ∧ a.1 = b.1 + 1 then -1
      else 0
    let e0 : Fin m → K := Pi.single (⟨0, by omega⟩ : Fin m) 1
    let e1 : Fin m → K := Pi.single (⟨1, by omega⟩ : Fin m) 1
    let mkS (C : Matrix (Fin m) (Fin m) K) (u v : Fin m → K) :
        Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K :=
      Matrix.of fun r s ↦ match r, s with
        | .inl a, .inl b => C a b
        | .inl a, .inr j => if j = 0 then u a else v a
        | .inr i, .inl b => if i = 0 then -u b else -v b
        | .inr _, .inr _ => 0
    (∀ a b, Cstar a b = -Cstar b a) ∧
    (mkS Cstar e0 e1).det ≠ 0 ∧ (mkS 0 e1 e0).det = 0 := by
  intro Cstar e0 e1 mkS
  refine ⟨fun a b ↦ ?_, ?_, ?_⟩
  · simp only [Cstar, Matrix.of_apply]
    by_cases h2 : a.1 < 2 ∨ b.1 < 2
    · have h2' : b.1 < 2 ∨ a.1 < 2 := h2.symm
      simp only [h2, h2', ↓reduceIte, neg_zero]
    · have h2' : ¬ (b.1 < 2 ∨ a.1 < 2) := fun h ↦ h2 h.symm
      simp only [h2, h2', ↓reduceIte]
      by_cases hab : a.1 % 2 = 0 ∧ b.1 = a.1 + 1
      · have hba1 : ¬ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1) := by omega
        have hba2 : b.1 % 2 = 1 ∧ b.1 = a.1 + 1 := by omega
        simp only [eq_true hab, eq_false hba1, eq_true hba2, ↓reduceIte, neg_neg]
      · by_cases hba : a.1 % 2 = 1 ∧ a.1 = b.1 + 1
        · have hba1 : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 := by omega
          simp only [eq_false hab, eq_true hba, eq_true hba1, ↓reduceIte]
        · have hba1 : ¬ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1) := by omega
          have hba2 : ¬ (b.1 % 2 = 1 ∧ b.1 = a.1 + 1) := by omega
          simp only [eq_false hab, eq_false hba, eq_false hba1, eq_false hba2, ↓reduceIte,
            neg_zero]
  · let f : Fin m ⊕ Fin 2 → Fin m ⊕ Fin 2
      | .inl a =>
        if a.1 = 0 then .inr 0
        else if a.1 = 1 then .inr 1
        else if h : a.1 % 2 = 0 then .inl ⟨a.1 + 1, by rcases hm_even with ⟨k, hk⟩; omega⟩
        else .inl ⟨a.1 - 1, by omega⟩
      | .inr j => if j = 0 then .inl ⟨0, by omega⟩ else .inl ⟨1, by omega⟩
    have hf_inv : Function.Involutive f := by
      rintro (a | j)
      · dsimp only [f]
        by_cases h0 : a.1 = 0
        · simp [h0, Fin.ext_iff]
        · by_cases h1 : a.1 = 1
          · simp [h1, Fin.ext_iff]
          · by_cases he : a.1 % 2 = 0
            · simp only [h0, h1, he, ↓reduceIte, ↓reduceDIte]
              simp only [show a.1 + 1 ≠ 0 by omega, show a.1 + 1 ≠ 1 by omega,
                show (a.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
            · simp only [h0, h1, he, ↓reduceIte, ↓reduceDIte]
              simp only [show a.1 - 1 ≠ 0 by omega, show a.1 - 1 ≠ 1 by omega,
                show (a.1 - 1) % 2 = 0 by omega, ↓reduceIte, ↓reduceDIte]
              exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · fin_cases j <;> simp [f]
    let π : Equiv.Perm (Fin m ⊕ Fin 2) := hf_inv.toPerm f
    have hmat : mkS Cstar e0 e1 =
        Matrix.of fun r s ↦ if s = π r then mkS Cstar e0 e1 r (π r) else 0 := by
      ext r s
      simp only [Matrix.of_apply]
      by_cases hEq : s = π r
      · subst hEq; simp
      · simp only [hEq, ↓reduceIte]
        rcases r with a | i <;> rcases s with b | j
        · simp only [mkS, Matrix.of_apply, Cstar]
          by_cases ha0 : a.1 = 0
          · simp [ha0]
          · by_cases ha1 : a.1 = 1
            · simp [ha1]
            · by_cases hb : b.1 < 2
              · simp [hb]
              · simp only [show ¬ (a.1 < 2 ∨ b.1 < 2) by omega, ↓reduceIte]
                have hne' : b ≠ (if h : a.1 % 2 = 0 then
                    ⟨a.1 + 1, by rcases hm_even with ⟨k, hk⟩; omega⟩
                    else ⟨a.1 - 1, by omega⟩) := by
                  intro heq; apply hEq
                  change Sum.inl b = f (.inl a)
                  simp only [f, ha0, ha1, ↓reduceIte]
                  split_ifs with he <;> simp [heq, he]
                split_ifs with h1 h2
                · exfalso; apply hne'; simp only [h1.1, ↓reduceDIte]; exact Fin.ext h1.2
                · exfalso; apply hne'
                  simp only [show a.1 % 2 ≠ 0 by omega, ↓reduceDIte]
                  exact Fin.ext (by dsimp; omega)
                · rfl
        · simp only [mkS, Matrix.of_apply]
          fin_cases j
          · simp only [Fin.zero_eta, ↓reduceIte, e0]
            have ha0 : a.1 ≠ 0 := by
              intro h; apply hEq; change Sum.inr 0 = f (.inl a); simp [f, h]
            exact Pi.single_eq_of_ne (fun h ↦ ha0 (congrArg Fin.val h)) _
          · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1]
            have ha1 : a.1 ≠ 1 := by
              intro h; apply hEq; change Sum.inr 1 = f (.inl a); simp [f, h]
            exact Pi.single_eq_of_ne (fun h ↦ ha1 (congrArg Fin.val h)) _
        · simp only [mkS, Matrix.of_apply]
          fin_cases i
          · simp only [Fin.zero_eta, ↓reduceIte, e0]
            have hb0 : b ≠ ⟨0, by omega⟩ :=
              fun h ↦ hEq (by change Sum.inl b = f (.inr 0); simp [f, h])
            rw [Pi.single_eq_of_ne hb0, neg_zero]
          · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1]
            have hb1 : b ≠ ⟨1, by omega⟩ :=
              fun h ↦ hEq (by change Sum.inl b = f (.inr 1); simp [f, h])
            rw [Pi.single_eq_of_ne hb1, neg_zero]
        · rfl
    rw [hmat]
    refine det_monomial_ne_zero π (fun r ↦ mkS Cstar e0 e1 r (π r)) ?_
    rintro (a | i)
    · change mkS Cstar e0 e1 (.inl a) (f (.inl a)) ≠ 0
      dsimp only [f]
      by_cases ha0 : a.1 = 0
      · have hae : a = ⟨0, by omega⟩ := Fin.ext ha0
        simp only [ha0, ↓reduceIte, mkS, Matrix.of_apply, e0]
        rw [hae, Pi.single_eq_same]
        exact one_ne_zero
      · by_cases ha1 : a.1 = 1
        · have hae : a = ⟨1, by omega⟩ := Fin.ext ha1
          simp only [ha1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mkS, Matrix.of_apply,
            show (1 : Fin 2) ≠ 0 by decide, e1]
          rw [hae, Pi.single_eq_same]
          exact one_ne_zero
        · by_cases he : a.1 % 2 = 0
          · simp only [ha0, ha1, he, ↓reduceIte, ↓reduceDIte, mkS, Matrix.of_apply, Cstar,
              show ¬ (a.1 < 2 ∨ a.1 + 1 < 2) by omega, and_self]; exact one_ne_zero
          · have hcond1 : ¬ (a.1 < 2 ∨ a.1 - 1 < 2) := by omega
            have hcond3 : a.1 % 2 = 1 ∧ a.1 = a.1 - 1 + 1 := by omega
            simp only [ha0, ha1, he, ↓reduceIte, ↓reduceDIte, mkS, Matrix.of_apply, Cstar,
              eq_false hcond1, eq_true hcond3]
            exact neg_ne_zero.mpr one_ne_zero
    · fin_cases i
      · change mkS Cstar e0 e1 (.inr 0) (.inl ⟨0, by omega⟩) ≠ 0
        simp only [mkS, Matrix.of_apply, ↓reduceIte, e0, Pi.single_eq_same]
        exact neg_ne_zero.mpr one_ne_zero
      · change mkS Cstar e0 e1 (.inr 1) (.inl ⟨1, by omega⟩) ≠ 0
        simp only [mkS, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          e1, Pi.single_eq_same]
        exact neg_ne_zero.mpr one_ne_zero
  · refine Matrix.det_eq_zero_of_row_eq_zero (.inl ⟨2, by omega⟩) fun s ↦ ?_
    rcases s with b | j
    · rfl
    · have h20 : (⟨2, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h21 : (⟨2, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      fin_cases j
      · simp only [Fin.zero_eta, mkS, Matrix.of_apply, ↓reduceIte, e1, Pi.single_eq_of_ne h21]
      · simp only [Fin.mk_one, mkS, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e0,
          Pi.single_eq_of_ne h20]

private lemma spinOddRiccati_mem {m : ℕ} (ht : (DynkinType.D (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.D (m + 1)) ht)
    (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ))
    (X : negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K) :
    ⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1, X.1⁆ +
      (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1, X.1⁆, X.1⁆ ∈
      negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K := by
  have hX : X.1 ∈ gradeSubmodule (.D (m + 1)) ht (dLast' (m + 1) ht) (-1) K :=
    (typeD_last_mem_grade_negOne_iff K ht X.1).mpr
      ((typeD_last_mem_negUnipotent_iff K ht X.1).mp X.2)
  have hm1 : ⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1, X.1⁆ ∈
      gradeSubmodule (.D (m + 1)) ht (dLast' (m + 1) ht) (-1) K :=
    lie_gradeSubmodule_mem K (dLast' (m + 1) ht)
      (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).2 hX
  have hm2 : ⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1, X.1⁆ ∈
      gradeSubmodule (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K :=
    lie_gradeSubmodule_mem K (dLast' (m + 1) ht)
      (gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).2 hX
  have hm3 : ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1, X.1⁆, X.1⁆ ∈
      gradeSubmodule (.D (m + 1)) ht (dLast' (m + 1) ht) (-1) K :=
    lie_gradeSubmodule_mem K (dLast' (m + 1) ht) hm2 hX
  exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hm1)
    (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm3))

private noncomputable def spinOddRiccatiField {m : ℕ} (ht : (DynkinType.D (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.D (m + 1)) ht)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K)
    (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ)) (x : Fin 2 × Fin d → K) :
    Fin 2 × Fin d → K :=
  fun q ↦ e.symm ⟨⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1,
      (e (fun s ↦ x (q.1, s))).1⁆ +
    (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1,
      (e (fun s ↦ x (q.1, s))).1⁆, (e (fun s ↦ x (q.1, s))).1⁆,
    spinOddRiccati_mem K ht D h (e (fun s ↦ x (q.1, s)))⟩ q.2

omit [IsAlgClosed K] [CharZero K] in
private lemma spinOdd_HMat_trace {m : ℕ} (A' : Matrix (Fin m) (Fin m) K)
    (v w ck cl : Fin m → K) (t : K) :
    let wcl : K := ∑ r : Fin m, w r * cl r
    let HMat : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K := Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b => -A' b a + ck a * w b
      | .inl a, .inr j => if j = 0 then -v a else 0
      | .inr _, .inl _ => 0
      | .inr i, .inr j =>
        if i = 0 ∧ j = 0 then -t
        else if i = 1 ∧ j = 0 then -wcl
        else if i = 1 ∧ j = 1 then -t + wcl
        else 0
    HMat.trace + HMatᵀ.trace =
      2 * (-(∑ a : Fin m, A' a a) - 2 * t + (∑ a : Fin m, w a * ck a) +
        (∑ a : Fin m, w a * cl a)) := by
  intro wcl HMat
  rw [Matrix.trace_transpose]
  have htr : HMat.trace =
      -(∑ a : Fin m, A' a a) - 2 * t + (∑ a : Fin m, w a * ck a) +
        (∑ a : Fin m, w a * cl a) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      HMat, Matrix.of_apply, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      and_self, and_false]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hcomm : ∑ a : Fin m, ck a * w a = ∑ a : Fin m, w a * ck a :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hcomm]; dsimp only [wcl]; ring
  rw [htr]; ring

omit [IsAlgClosed K] [CharZero K] in
private lemma spinOdd_block_equiv {m : ℕ} (A' Ck : Matrix (Fin m) (Fin m) K)
    (v w ck cl : Fin m → K) (t : K) :
    let wcl : K := ∑ r : Fin m, w r * cl r
    let HMat : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K := Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b => -A' b a + ck a * w b
      | .inl a, .inr j => if j = 0 then -v a else 0
      | .inr _, .inl _ => 0
      | .inr i, .inr j =>
        if i = 0 ∧ j = 0 then -t
        else if i = 1 ∧ j = 0 then -wcl
        else if i = 1 ∧ j = 1 then -t + wcl
        else 0
    let SVal : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K := Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b => Ck a b
      | .inl a, .inr j => if j = 0 then ck a else cl a
      | .inr i, .inl b => if i = 0 then -ck b else -cl b
      | .inr _, .inr _ => 0
    let DVal : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K := Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b =>
        (-A'ᵀ * Ck - Ck * A') a b + v a * ck b - ck a * v b +
          (∑ r : Fin m, Ck a r * w r) * ck b + ck a * (∑ r : Fin m, w r * Ck r b)
      | .inl a, .inr j =>
        if j = 0 then -(∑ r : Fin m, A' r a * ck r) - t * ck a + (∑ r : Fin m, w r * ck r) * ck a
        else -(∑ r : Fin m, A' r a * cl r) - t * cl a + (∑ r : Fin m, w r * cl r) * cl a
      | .inr i, .inl b =>
        if i = 0 then -(-(∑ r : Fin m, A' r b * ck r) - t * ck b + (∑ r : Fin m, w r * ck r) * ck b)
        else -(-(∑ r : Fin m, A' r b * cl r) - t * cl b + (∑ r : Fin m, w r * cl r) * cl b)
      | .inr _, .inr _ => 0
    DVal = HMat * SVal + SVal * HMatᵀ := by
  intro wcl HMat SVal DVal
  ext (a | i) (b | j)
  · simp only [DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_zero,
      zero_mul, add_zero]
    have h1 : ∑ r : Fin m, (-A' r a + ck a * w r) * Ck r b =
        (∑ r : Fin m, -A' r a * Ck r b) + ck a * (∑ r : Fin m, w r * Ck r b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 : ∑ r : Fin m, Ck a r * (-A' r b + ck b * w r) =
        -(∑ r : Fin m, Ck a r * A' r b) + (∑ r : Fin m, Ck a r * w r) * ck b := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, h2]; ring
  · fin_cases j
    · simp only [Fin.zero_eta, DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        and_self, false_and, and_false, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      have hs : ∑ r : Fin m, (-A' r a + ck a * w r) * ck r =
          -(∑ r : Fin m, A' r a * ck r) + (∑ r : Fin m, w r * ck r) * ck a := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs]; ring
    · simp only [Fin.mk_one, DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, and_self, false_and, and_false,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      have hs : ∑ r : Fin m, (-A' r a + ck a * w r) * cl r =
          -(∑ r : Fin m, A' r a * cl r) + ck a * wcl := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs]; dsimp only [wcl]; ring
  · fin_cases i
    · simp only [Fin.zero_eta, DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        and_self, false_and, and_false, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hs : ∑ r : Fin m, -ck r * (-A' r b + ck b * w r) =
          (∑ r : Fin m, A' r b * ck r) - (∑ r : Fin m, w r * ck r) * ck b := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs]; ring
    · simp only [Fin.mk_one, DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, and_self, false_and, and_false,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hs : ∑ r : Fin m, -cl r * (-A' r b + ck b * w r) =
          (∑ r : Fin m, A' r b * cl r) - ck b * wcl := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs]; dsimp only [wcl]; ring
  · simp only [DVal, HMat, SVal, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_sum_type, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

private lemma typeD_spinOdd_semiInvariants {m : ℕ} (ht : (DynkinType.D (m + 1)).Valid)
    (hodd : Odd (m + 1)) (D : DynkinType.ChevalleyDatum (.D (m + 1)) ht)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K) :
    let σ := Fin 2 × Fin d
    ∃ (P Q : MvPolynomial σ K)
      (χ : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ) → (σ → K) → K),
      (∀ h x, dirDeriv (spinOddRiccatiField K ht D e h x) x P = χ h x * MvPolynomial.eval x P) ∧
      (∀ h x, dirDeriv (spinOddRiccatiField K ht D e h x) x Q = χ h x * MvPolynomial.eval x Q) ∧
      (∀ (C0 C1 : Matrix (Fin m) (Fin m) K),
          (∀ a b, C0 a b = -C0 b a) → (∀ a b, C1 a b = -C1 b a) →
          ∀ (u0 u1 : Fin m → K),
        let mkS (C : Matrix (Fin m) (Fin m) K) (u v : Fin m → K) :
            Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K :=
          Matrix.of fun r s ↦ match r, s with
            | .inl a, .inl b => C a b
            | .inl a, .inr j => if j = 0 then u a else v a
            | .inr i, .inl b => if i = 0 then -u b else -v b
            | .inr _, .inr _ => 0
        ∃ x : σ → K, MvPolynomial.eval x P = (mkS C0 u0 u1).det ∧
          MvPolynomial.eval x Q = (mkS C1 u1 u0).det) := by
  let φ := typeDLieEquiv K (m + 1) ht
  let σ := Fin 2 × Fin d
  let entryPoly (k : Fin 2) (a b : Fin (m + 1)) : MvPolynomial σ K :=
    ∑ s : Fin d, MvPolynomial.C ((φ (e (Pi.single s 1)).1).1 (.inr a) (.inl b)) *
      MvPolynomial.X (k, s)
  have hlin_sum (c : Fin d → K) :
      φ (e c).1 = ∑ s : Fin d, c s • φ (e (Pi.single s 1)).1 := by
    have hc : c = ∑ s : Fin d, c s • Pi.single s (1 : K) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    let F : (Fin d → K) →ₗ[K] TypeDMat (m + 1) K :=
      φ.toLinearEquiv.toLinearMap.comp ((Submodule.subtype _).comp e.toLinearMap)
    change F c = ∑ s : Fin d, c s • F (Pi.single s 1)
    refine (congrArg F hc).trans ((map_sum F _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ map_smul F (c s) _))
  have heval_entry (k : Fin 2) (a b : Fin (m + 1)) (x : σ → K) :
      MvPolynomial.eval x (entryPoly k a b) = (φ (e (fun s ↦ x (k, s))).1).1 (.inr a) (.inl b) := by
    let ev : TypeDMat (m + 1) K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 (.inr a) (.inl b),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change MvPolynomial.eval x (entryPoly k a b) = ev (φ (e (fun s ↦ x (k, s))).1)
    rw [hlin_sum, map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hderiv_entry (k : Fin 2) (a b : Fin (m + 1))
      (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ)) (x : σ → K) :
      dirDeriv (spinOddRiccatiField K ht D e h x) x (entryPoly k a b) =
        (φ (⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1,
            (e (fun s ↦ x (k, s))).1⁆ +
          (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1,
            (e (fun s ↦ x (k, s))).1⁆, (e (fun s ↦ x (k, s))).1⁆)).1 (.inr a) (.inl b) := by
    let ev : TypeDMat (m + 1) K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 (.inr a) (.inl b),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let targetElem : negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K :=
      ⟨⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 0 K h.1).1,
          (e (fun s ↦ x (k, s))).1⁆ +
        (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht (dLast' (m + 1) ht) 1 K h.1).1,
          (e (fun s ↦ x (k, s))).1⁆, (e (fun s ↦ x (k, s))).1⁆,
        spinOddRiccati_mem K ht D h (e (fun s ↦ x (k, s)))⟩
    have hY : (e (fun s ↦ spinOddRiccatiField K ht D e h x (k, s))).1 = targetElem.1 :=
      congrArg Subtype.val (e.apply_symm_apply targetElem)
    change dirDeriv (spinOddRiccatiField K ht D e h x) x (entryPoly k a b) = ev (φ targetElem.1)
    rw [← hY, hlin_sum, map_sum]
    simp only [entryPoly, dirDeriv_sum, dirDeriv_C_mul, dirDeriv_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  let SMat (k l' : Fin 2) : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) (MvPolynomial σ K) :=
    Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b => entryPoly k (oddIota a) (oddIota b)
      | .inl a, .inr j => if j = 0 then entryPoly k (oddIota a) (oddLast m)
                          else entryPoly l' (oddIota a) (oddLast m)
      | .inr i, .inl b => if i = 0 then -entryPoly k (oddIota b) (oddLast m)
                          else -entryPoly l' (oddIota b) (oddLast m)
      | .inr _, .inr _ => 0
  let HMat (k l' : Fin 2) (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ))
      (x : σ → K) : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K :=
    let H := φ h.1
    let A' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ H.1 (.inl (oddIota a)) (.inl (oddIota b))
    let v : Fin m → K := fun b ↦ H.1 (.inl (oddLast m)) (.inl (oddIota b))
    let t : K := H.1 (.inl (oddLast m)) (.inl (oddLast m))
    let w : Fin m → K := fun a ↦ H.1 (.inl (oddIota a)) (.inr (oddLast m))
    let ck : Fin m → K :=
      fun a ↦ (φ (e (fun s ↦ x (k, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))
    let cl : Fin m → K :=
      fun a ↦ (φ (e (fun s ↦ x (l', s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))
    let wcl : K := ∑ r : Fin m, w r * cl r
    Matrix.of fun r s ↦ match r, s with
      | .inl a, .inl b => -A' b a + ck a * w b
      | .inl a, .inr j => if j = 0 then -v a else 0
      | .inr _, .inl _ => 0
      | .inr i, .inr j =>
        if i = 0 ∧ j = 0 then -t
        else if i = 1 ∧ j = 0 then -wcl
        else if i = 1 ∧ j = 1 then -t + wcl
        else 0
  have hS_equiv (k l' : Fin 2) (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ))
      (x : σ → K) :
      (SMat k l').map (dirDeriv (spinOddRiccatiField K ht D e h x) x) =
        HMat k l' h x * (SMat k l').map (MvPolynomial.eval x) +
        (SMat k l').map (MvPolynomial.eval x) * (HMat k l' h x)ᵀ := by
    have hrk := typeD_spinOdd_riccati_apply K ht hodd D h (e (fun s ↦ x (k, s)))
    have hrl := typeD_spinOdd_riccati_apply K ht hodd D h (e (fun s ↦ x (l', s)))
    let H := φ h.1
    let A' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ H.1 (.inl (oddIota a)) (.inl (oddIota b))
    let v : Fin m → K := fun b ↦ H.1 (.inl (oddLast m)) (.inl (oddIota b))
    let t : K := H.1 (.inl (oddLast m)) (.inl (oddLast m))
    let w : Fin m → K := fun a ↦ H.1 (.inl (oddIota a)) (.inr (oddLast m))
    let Ck : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun a b ↦ (φ (e (fun s ↦ x (k, s))).1).1 (.inr (oddIota a)) (.inl (oddIota b))
    let ck : Fin m → K :=
      fun a ↦ (φ (e (fun s ↦ x (k, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))
    let cl : Fin m → K :=
      fun a ↦ (φ (e (fun s ↦ x (l', s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))
    have hSval : (SMat k l').map (MvPolynomial.eval x) =
        Matrix.of fun r s ↦ match r, s with
          | .inl a, .inl b => Ck a b
          | .inl a, .inr j => if j = 0 then ck a else cl a
          | .inr i, .inl b => if i = 0 then -ck b else -cl b
          | .inr _, .inr _ => 0 := by
      ext (a | i) (b | j)
      · simp only [Matrix.map_apply, SMat, Matrix.of_apply, heval_entry, Ck]
      · fin_cases j <;> simp [Matrix.map_apply, SMat, heval_entry, ck, cl]
      · fin_cases i <;> simp [Matrix.map_apply, SMat, heval_entry, ck, cl]
      · simp [Matrix.map_apply, SMat]
    have hDval : (SMat k l').map (dirDeriv (spinOddRiccatiField K ht D e h x) x) =
        Matrix.of fun r s ↦ match r, s with
          | .inl a, .inl b =>
            (-A'ᵀ * Ck - Ck * A') a b + v a * ck b - ck a * v b +
              (∑ r : Fin m, Ck a r * w r) * ck b + ck a * (∑ r : Fin m, w r * Ck r b)
          | .inl a, .inr j =>
            if j = 0 then
              -(∑ r : Fin m, A' r a * ck r) - t * ck a + (∑ r : Fin m, w r * ck r) * ck a
            else -(∑ r : Fin m, A' r a * cl r) - t * cl a + (∑ r : Fin m, w r * cl r) * cl a
          | .inr i, .inl b =>
            if i = 0 then -(-(∑ r : Fin m, A' r b * ck r) - t * ck b +
              (∑ r : Fin m, w r * ck r) * ck b)
            else -(-(∑ r : Fin m, A' r b * cl r) - t * cl b + (∑ r : Fin m, w r * cl r) * cl b)
          | .inr _, .inr _ => 0 := by
      ext (a | i) (b | j)
      · simp only [Matrix.map_apply, SMat, Matrix.of_apply, hderiv_entry]; exact hrk.1 a b
      · fin_cases j
        · simp only [Fin.zero_eta, Matrix.map_apply, SMat, Matrix.of_apply, ↓reduceIte,
            hderiv_entry]
          exact hrk.2 a
        · simp only [Fin.mk_one, Matrix.map_apply, SMat, Matrix.of_apply,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hderiv_entry]
          exact hrl.2 a
      · fin_cases i
        · simp only [Fin.zero_eta, Matrix.map_apply, SMat, Matrix.of_apply, ↓reduceIte,
            dirDeriv_neg, hderiv_entry]
          exact congrArg Neg.neg (hrk.2 b)
        · simp only [Fin.mk_one, Matrix.map_apply, SMat, Matrix.of_apply,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, dirDeriv_neg, hderiv_entry]
          exact congrArg Neg.neg (hrl.2 b)
      · rw [Matrix.map_apply]
        simp only [SMat, Matrix.of_apply]
        rw [← MvPolynomial.C_0]
        exact dirDeriv_C (spinOddRiccatiField K ht D e h x) x 0
    rw [hDval, hSval]
    exact spinOdd_block_equiv K A' Ck v w ck cl t
  let χ (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ)) (x : σ → K) : K :=
    2 * (-(∑ a : Fin m, (φ h.1).1 (.inl (oddIota a)) (.inl (oddIota a))) -
      2 * (φ h.1).1 (.inl (oddLast m)) (.inl (oddLast m)) +
      (∑ a : Fin m, (φ h.1).1 (.inl (oddIota a)) (.inr (oddLast m)) *
        (φ (e (fun s ↦ x (0, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))) +
      (∑ a : Fin m, (φ h.1).1 (.inl (oddIota a)) (.inr (oddLast m)) *
        (φ (e (fun s ↦ x (1, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m))))
  have htr_01 (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ)) (x : σ → K) :
      (HMat 0 1 h x).trace + (HMat 0 1 h x)ᵀ.trace = χ h x :=
    spinOdd_HMat_trace K
      (Matrix.of fun a b ↦ (φ h.1).1 (.inl (oddIota a)) (.inl (oddIota b)))
      (fun b ↦ (φ h.1).1 (.inl (oddLast m)) (.inl (oddIota b)))
      (fun a ↦ (φ h.1).1 (.inl (oddIota a)) (.inr (oddLast m)))
      (fun a ↦ (φ (e (fun s ↦ x (0, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m)))
      (fun a ↦ (φ (e (fun s ↦ x (1, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m)))
      ((φ h.1).1 (.inl (oddLast m)) (.inl (oddLast m)))
  have htr_10 (h : parabolicIntersectOpp D K ({dLast' (m + 1) ht}ᶜ)) (x : σ → K) :
      (HMat 1 0 h x).trace + (HMat 1 0 h x)ᵀ.trace = χ h x := by
    have hsw (a b c d : K) : 2 * (-a - 2 * b + d + c) = 2 * (-a - 2 * b + c + d) := by ring
    exact (spinOdd_HMat_trace K
      (Matrix.of fun a b ↦ (φ h.1).1 (.inl (oddIota a)) (.inl (oddIota b)))
      (fun b ↦ (φ h.1).1 (.inl (oddLast m)) (.inl (oddIota b)))
      (fun a ↦ (φ h.1).1 (.inl (oddIota a)) (.inr (oddLast m)))
      (fun a ↦ (φ (e (fun s ↦ x (1, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m)))
      (fun a ↦ (φ (e (fun s ↦ x (0, s))).1).1 (.inr (oddIota a)) (.inl (oddLast m)))
      ((φ h.1).1 (.inl (oddLast m)) (.inl (oddLast m)))).trans (hsw _ _ _ _)
  refine ⟨(SMat 0 1).det, (SMat 1 0).det, χ, ?_, ?_, ?_⟩
  · intro h x
    rw [← htr_01 h x]
    exact det_semiInvariant_of_equivariant (spinOddRiccatiField K ht D e h x) x (SMat 0 1)
      (HMat 0 1 h x) (HMat 0 1 h x)ᵀ (hS_equiv 0 1 h x)
  · intro h x
    rw [← htr_10 h x]
    exact det_semiInvariant_of_equivariant (spinOddRiccatiField K ht D e h x) x (SMat 1 0)
      (HMat 1 0 h x) (HMat 1 0 h x)ᵀ (hS_equiv 1 0 h x)
  · intro C0 C1 hC0 hC1 u0 u1
    let mkC (C : Matrix (Fin m) (Fin m) K) (u : Fin m → K) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦
      if ha : a.1 < m then
        if hb : b.1 < m then C ⟨a.1, ha⟩ ⟨b.1, hb⟩ else u ⟨a.1, ha⟩
      else if hb : b.1 < m then -u ⟨b.1, hb⟩ else 0
    have hmkC_skew (C : Matrix (Fin m) (Fin m) K) (hC : ∀ a b, C a b = -C b a) (u : Fin m → K) :
        ∀ a b, mkC C u a b = -mkC C u b a := by
      intro a b; simp only [mkC, Matrix.of_apply]
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · simp only [ha, hb, ↓reduceDIte]; exact hC _ _
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let X0 : TypeDMat (m + 1) K :=
      mkTypeD K 0 0 (mkC C0 u0) (fun _ _ ↦ by simp) (hmkC_skew C0 hC0 u0)
    let X1 : TypeDMat (m + 1) K :=
      mkTypeD K 0 0 (mkC C1 u1) (fun _ _ ↦ by simp) (hmkC_skew C1 hC1 u1)
    have hX0v : X0.1 = mkTypeDMatrix K 0 0 (mkC C0 u0) := mkTypeD_val K _ _ _ _ _
    have hX1v : X1.1 = mkTypeDMatrix K 0 0 (mkC C1 u1) := mkTypeD_val K _ _ _ _ _
    have hX0_m : φ.symm X0 ∈ negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K := by
      rw [typeD_last_mem_negUnipotent_iff K ht]
      change (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inl b) = 0) ∧
        (∀ a b, (φ (φ.symm X0)).1 (.inl a) (.inr b) = 0)
      rw [φ.apply_symm_apply, hX0v]
      exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inl], fun a b ↦ by simp [mkTypeDMatrix_inl_inr]⟩
    have hX1_m : φ.symm X1 ∈ negUnipotentSubmodule (.D (m + 1)) ht ({dLast' (m + 1) ht}ᶜ) K := by
      rw [typeD_last_mem_negUnipotent_iff K ht]
      change (∀ a b, (φ (φ.symm X1)).1 (.inl a) (.inl b) = 0) ∧
        (∀ a b, (φ (φ.symm X1)).1 (.inl a) (.inr b) = 0)
      rw [φ.apply_symm_apply, hX1v]
      exact ⟨fun a b ↦ by simp [mkTypeDMatrix_inl_inl], fun a b ↦ by simp [mkTypeDMatrix_inl_inr]⟩
    let x : σ → K := fun q ↦ if q.1 = 0 then e.symm ⟨φ.symm X0, hX0_m⟩ q.2
      else e.symm ⟨φ.symm X1, hX1_m⟩ q.2
    have hx0 : φ (e (fun s ↦ x (0, s))).1 = X0 := by
      have h : (fun s ↦ x (0, s)) = e.symm ⟨φ.symm X0, hX0_m⟩ := by funext s; simp [x]
      exact (congrArg (fun v ↦ φ (e v).1) h).trans
        ((congrArg (fun z ↦ φ z.1) (e.apply_symm_apply ⟨φ.symm X0, hX0_m⟩)).trans
          (φ.apply_symm_apply X0))
    have hx1 : φ (e (fun s ↦ x (1, s))).1 = X1 := by
      have h : (fun s ↦ x (1, s)) = e.symm ⟨φ.symm X1, hX1_m⟩ := by funext s; simp [x]
      exact (congrArg (fun v ↦ φ (e v).1) h).trans
        ((congrArg (fun z ↦ φ z.1) (e.apply_symm_apply ⟨φ.symm X1, hX1_m⟩)).trans
          (φ.apply_symm_apply X1))
    refine ⟨x, ?_, ?_⟩
    · rw [RingHom.map_det (MvPolynomial.eval x) (SMat 0 1), RingHom.mapMatrix_apply]
      congr 1; ext (a | i) (b | j)
      · simp only [Matrix.map_apply, SMat, Matrix.of_apply, heval_entry, hx0, hX0v,
          mkTypeDMatrix_inr_inl, mkC, oddIota, Fin.is_lt, ↓reduceDIte]
      · fin_cases j <;> simp [Matrix.map_apply, SMat, heval_entry, hx0, hx1, hX0v, hX1v, mkC,
          oddIota, oddLast, mkTypeDMatrix_inr_inl]
      · fin_cases i <;> simp [Matrix.map_apply, SMat, heval_entry, hx0, hx1, hX0v, hX1v, mkC,
          oddIota, oddLast, mkTypeDMatrix_inr_inl]
      · simp [Matrix.map_apply, SMat]
    · rw [RingHom.map_det (MvPolynomial.eval x) (SMat 1 0), RingHom.mapMatrix_apply]
      congr 1; ext (a | i) (b | j)
      · simp only [Matrix.map_apply, SMat, Matrix.of_apply, heval_entry, hx1, hX1v,
          mkTypeDMatrix_inr_inl, mkC, oddIota, Fin.is_lt, ↓reduceDIte]
      · fin_cases j <;> simp [Matrix.map_apply, SMat, heval_entry, hx0, hx1, hX0v, hX1v, mkC,
          oddIota, oddLast, mkTypeDMatrix_inr_inl]
      · fin_cases i <;> simp [Matrix.map_apply, SMat, heval_entry, hx0, hx1, hX0v, hX1v, mkC,
          oddIota, oddLast, mkTypeDMatrix_inr_inl]
      · simp [Matrix.map_apply, SMat]

private lemma typeD_spinOdd_not_four {l : ℕ} (ht : (DynkinType.D l).Valid) (hodd : Odd l)
    (D : DynkinType.ChevalleyDatum (.D l) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({dLast' l ht}ᶜ) 4 := by
  classical
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  cases l with
  | zero => omega
  | succ m =>
    intro hgen
    have hm4 : 4 ≤ m := by rcases hodd with ⟨r, hr⟩; omega
    have hm_even : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    let iL := dLast' (m + 1) ht
    let d := Fintype.card {γ : Fin (DynkinType.D (m + 1)).numRoots //
      γ ∉ parabolicRoots (.D (m + 1)) ht ({iL}ᶜ)}
    let ord : Fin d ≃ {γ : Fin (DynkinType.D (m + 1)).numRoots //
      γ ∉ parabolicRoots (.D (m + 1)) ht ({iL}ᶜ)} := (Fintype.equivFin _).symm
    let e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.D (m + 1)) ht ({iL}ᶜ) K :=
      LinearEquiv.ofBijective
        { toFun := negUnipotentVec K ord
          map_add' := fun c₁ c₂ ↦ Subtype.ext (by
            simp only [negUnipotentVec_val, Submodule.coe_add, Pi.add_apply, add_smul,
              Finset.sum_add_distrib])
          map_smul' := fun a c ↦ Subtype.ext (by
            simp only [negUnipotentVec_val, Submodule.coe_smul_of_tower, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]) }
        (negUnipotentVec_bijective K ord)
    let σ := Fin 2 × Fin d
    have havoid : ∀ W : MvPolynomial σ K, W ≠ 0 →
        ∃ x : σ → K, MvPolynomial.eval x W ≠ 0 ∧
          Function.Surjective
            (fun h : parabolicIntersectOpp D K ({iL}ᶜ) ↦ spinOddRiccatiField K ht D e h x) := by
      intro W hW
      obtain ⟨coords, hW_ev, hsurj⟩ := exists_threeGrading_riccati_surjective_avoiding K D
        (typeD_threeGrading_last K ht) ord (r := 2) hgen W hW
      refine ⟨fun q ↦ coords q.1 q.2, hW_ev, fun target ↦ ?_⟩
      obtain ⟨h, hh⟩ := hsurj (fun k ↦ e (fun s ↦ target (k, s)))
      refine ⟨h, funext fun q ↦ ?_⟩
      have hhk := congrFun hh q.1
      have harg : (⟨⁅(gradeProj (.D (m + 1)) ht iL 0 K h.1).1, (e (fun s ↦ coords q.1 s)).1⁆ +
            (2⁻¹ : K) • ⁅⁅(gradeProj (.D (m + 1)) ht iL 1 K h.1).1, (e (fun s ↦ coords q.1 s)).1⁆,
              (e (fun s ↦ coords q.1 s)).1⁆,
            spinOddRiccati_mem K ht D h (e (fun s ↦ coords q.1 s))⟩ :
            negUnipotentSubmodule (.D (m + 1)) ht ({iL}ᶜ) K) = e (fun s ↦ target (q.1, s)) :=
        Subtype.ext (congrArg Subtype.val hhk)
      change e.symm _ q.2 = target q
      rw [harg, e.symm_apply_apply]
    obtain ⟨P, Q, χ, hP, hQ, hmk⟩ := typeD_spinOdd_semiInvariants K ht hodd D e
    obtain ⟨hCs_skew, hdet_ne, hdet_zero⟩ := typeD_spinOdd_witness_det K hm4 hm_even
    let Cstar : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦
      if a.1 < 2 ∨ b.1 < 2 then 0
      else if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1
      else if a.1 % 2 = 1 ∧ a.1 = b.1 + 1 then -1
      else 0
    let e0 : Fin m → K := Pi.single (⟨0, by omega⟩ : Fin m) 1
    let e1 : Fin m → K := Pi.single (⟨1, by omega⟩ : Fin m) 1
    obtain ⟨xa, hxaP, hxaQ⟩ := hmk Cstar 0 hCs_skew (fun _ _ ↦ by simp) e0 e1
    obtain ⟨xb, hxbP, hxbQ⟩ := hmk 0 Cstar (fun _ _ ↦ by simp) hCs_skew e1 e0
    have hsep : MvPolynomial.eval xa P * MvPolynomial.eval xb Q -
        MvPolynomial.eval xb P * MvPolynomial.eval xa Q ≠ 0 := by
      rw [hxaP, hxaQ, hxbP, hxbQ, hdet_zero, mul_zero, sub_zero]
      exact mul_ne_zero hdet_ne hdet_ne
    exact false_of_semiInvariant_pair_avoiding (spinOddRiccatiField K ht D e) havoid
      P Q χ hP hQ xa xb (sub_ne_zero.mp hsep)

end TypeDSpinOdd

/-- For any valid type-$D_l$ Chevalley datum `D` ($l \ge 4$) and any algebraically closed field
`K` of characteristic $0$, the action of the associated Chevalley group on the maximal flag variety
at the right spinor endpoint `{dLastIdx l ht}ᶜ` ($i = l - 1$) is generically $3$-transitive. -/
theorem typeD_spinLast_three {l : ℕ} {ht : (DynkinType.D l).Valid}
    (D : DynkinType.ChevalleyDatum (.D l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    IsGenericallyTransitiveOnFlag D K ({dLastIdx l ht}ᶜ) 3 := by
  rcases Nat.even_or_odd l with heven | hodd
  · exact typeD_spinEven_three K ht heven D
  · exact typeD_spinOdd_three K ht hodd D

/-- For any valid type-$D_l$ Chevalley datum `D` ($l \ge 4$) and any algebraically closed field
`K` of characteristic $0$, the action of the associated Chevalley group on the maximal flag variety
at the right spinor endpoint `{dLastIdx l ht}ᶜ` ($i = l - 1$) is not generically $4$-transitive. -/
theorem typeD_spinLast_not_four {l : ℕ} {ht : (DynkinType.D l).Valid}
    (D : DynkinType.ChevalleyDatum (.D l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({dLastIdx l ht}ᶜ) 4 := by
  rcases Nat.even_or_odd l with heven | hodd
  · exact typeD_spinEven_not_four K ht heven D
  · exact typeD_spinOdd_not_four K ht hodd D

end TauCeti.PopovProof
