/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.ArvesonPurity

import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Matrix Positivity Detection and Smith's Lemma for Operator Subsystems

This module develops matrix positivity detection, positive four-term decompositions, scalar
positivity, norm bounds on entries of positive block matrices, and Smith's lemma for concrete
operator subsystems `E : OperatorSubsystem A` inside unital complex C⋆-algebras:

1. **Positive decomposition and bridge lemmas**: every element of `E` decomposes as
   `(y 0 - y 1) + I • (y 2 - y 3)` with `0 ≤ (y i : A)`
   (`OperatorSubsystem.exists_sum_four_nonneg`), and `k`-positivity
   (`OperatorSubsystem.IsKPositive`) is monotone downward in `k`.
2. **Matrix positivity detection**: `0 ≤ M.map E.subtype` holds for `M : CStarMatrix p p E` iff
   `0 ≤ M.map Φ` for every completely positive map `Φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ`
   (`OperatorSubsystem.cstarMatrix_nonneg_iff_forall_cp_cstarMatrix`), and `0 ≤ (x : A)` iff
   `0 ≤ φ x` for all positive functionals
   (`OperatorSubsystem.nonneg_iff_forall_positive_functional`).
3. **Smith's lemma**: every `p`-positive map `Φ : E →ₗ[ℂ] CStarMatrix p p ℂ` (`[Fintype p]`) is
   completely positive (`OperatorSubsystem.isCompletelyPositive_of_isKPositive_cstarMatrix`,
   `OperatorSubsystem.isCompletelyPositive_of_isKPositive_cstarMatrix_fin`).
4. **Entry norm bound and sharpness witness**:
   `OperatorSubsystem.norm_entry_le_of_cstarMatrix_nonneg` and
   `OperatorSubsystem.isKPositive_one_and_not_two_transpose_fin_two`.

## Main declarations

- `OperatorSubsystem.exists_sum_four_nonneg`,
  `OperatorSubsystem.isCompletelyPositive_topEquiv_comp_iff`,
  `OperatorSubsystem.IsKPositive`, `OperatorSubsystem.isKPositive_def`,
  `OperatorSubsystem.isKPositive_iff`,
  `OperatorSubsystem.isCompletelyPositive_iff_forall_isKPositive`,
  `OperatorSubsystem.IsKPositive.mono`.
- `OperatorSubsystem.cstarMatrix_nonneg_iff_forall_cp_card`,
  `OperatorSubsystem.cstarMatrix_nonneg_iff_forall_cp_cstarMatrix`,
  `OperatorSubsystem.map_cstarMatrix_nonneg_of_isPositive_scalar`,
  `OperatorSubsystem.nonneg_iff_forall_positive_functional`.
- `OperatorSubsystem.isCompletelyPositive_of_isKPositive_cstarMatrix`,
  `OperatorSubsystem.isCompletelyPositive_of_isKPositive_cstarMatrix_fin`,
  `OperatorSubsystem.norm_entry_le_of_cstarMatrix_nonneg`,
  `OperatorSubsystem.isKPositive_one_and_not_two_transpose_fin_two`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace Matrix Topology

namespace OperatorSubsystem

universe u v

/-! ### 1. Positive Decomposition, `IsKPositive`, and Downward Monotonicity -/

section DecompositionAndKPositivity
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every element of an operator subsystem `E : OperatorSubsystem A` is a linear combination
`(y 0 - y 1) + I • (y 2 - y 3)` of four positive elements `y i ∈ E`. -/
theorem exists_sum_four_nonneg (E : OperatorSubsystem A) (x : E) :
    ∃ y : Fin 4 → E, (∀ i, 0 ≤ (y i : A)) ∧ x = (y 0 - y 1) + Complex.I • (y 2 - y 3) := by
  let r : E := ⟨(ℜ (x : A) : A), E.realPart_mem x.2⟩
  let im : E := ⟨(ℑ (x : A) : A), E.imaginaryPart_mem x.2⟩
  have hr_sa : IsSelfAdjoint (r : A) := (ℜ (x : A)).2
  have him_sa : IsSelfAdjoint (im : A) := (ℑ (x : A)).2
  let half : ℂ := ((2⁻¹ : ℝ) : ℂ)
  let rPos : E := half • (‖(r : A)‖ • (1 : E) + r)
  let rNeg : E := half • (‖(r : A)‖ • (1 : E) - r)
  let imPos : E := half • (‖(im : A)‖ • (1 : E) + im)
  let imNeg : E := half • (‖(im : A)‖ • (1 : E) - im)
  have hhalf_coe (u : A) (hu : 0 ≤ (2 : ℝ)⁻¹ • u) : 0 ≤ half • u := by
    change 0 ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • u
    rw [Complex.coe_smul]
    exact hu
  have hbound_add (u : A) (hu : IsSelfAdjoint u) : 0 ≤ (2 : ℝ)⁻¹ • (‖u‖ • (1 : A) + u) := by
    refine smul_nonneg (by positivity) ?_
    have h := hu.neg_algebraMap_norm_le_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    have hsub := sub_nonneg.mpr h
    rwa [sub_neg_eq_add, add_comm] at hsub
  have hbound_sub (u : A) (hu : IsSelfAdjoint u) : 0 ≤ (2 : ℝ)⁻¹ • (‖u‖ • (1 : A) - u) := by
    refine smul_nonneg (by positivity) ?_
    have h := hu.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact sub_nonneg.mpr h
  let y : Fin 4 → E := ![rPos, rNeg, imPos, imNeg]
  refine ⟨y, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hhalf_coe _ (hbound_add (r : A) hr_sa)
    · exact hhalf_coe _ (hbound_sub (r : A) hr_sa)
    · exact hhalf_coe _ (hbound_add (im : A) him_sa)
    · exact hhalf_coe _ (hbound_sub (im : A) him_sa)
  · apply Subtype.ext
    have hhalf2 : half * 2 = 1 := by
      dsimp only [half]
      norm_num
    have hy01 : ((y 0 - y 1 : E) : A) = (r : A) := by
      change half • ((‖(r : A)‖ : ℂ) • (1 : A) + (r : A)) -
          half • ((‖(r : A)‖ : ℂ) • (1 : A) - (r : A)) = (r : A)
      rw [← smul_sub]
      have hsub : ((‖(r : A)‖ : ℂ) • (1 : A) + (r : A)) -
          ((‖(r : A)‖ : ℂ) • (1 : A) - (r : A)) = (2 : ℂ) • (r : A) := by
        rw [two_smul]; abel
      rw [hsub, smul_smul, hhalf2, one_smul]
    have hy23 : ((y 2 - y 3 : E) : A) = (im : A) := by
      change half • ((‖(im : A)‖ : ℂ) • (1 : A) + (im : A)) -
          half • ((‖(im : A)‖ : ℂ) • (1 : A) - (im : A)) = (im : A)
      rw [← smul_sub]
      have hsub : ((‖(im : A)‖ : ℂ) • (1 : A) + (im : A)) -
          ((‖(im : A)‖ : ℂ) • (1 : A) - (im : A)) = (2 : ℂ) • (im : A) := by
        rw [two_smul]; abel
      rw [hsub, smul_smul, hhalf2, one_smul]
    change (x : A) = ((y 0 - y 1 : E) : A) + Complex.I • ((y 2 - y 3 : E) : A)
    rw [hy01, hy23]
    change (x : A) = (ℜ (x : A) : A) + Complex.I • (ℑ (x : A) : A)
    exact (realPart_add_I_smul_imaginaryPart (x : A)).symm

/-- Bridge between subsystem `IsCompletelyPositive` into `⊤` over `CStarMatrix n n ℂ` and raw
matrix positivity preservation. -/
theorem isCompletelyPositive_topEquiv_comp_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E : OperatorSubsystem A} (Φ : E →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositive ((topEquiv (CStarMatrix n n ℂ)).toLinearMap.comp Φ) ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map E.subtype → 0 ≤ M.map Φ := by
  refine ⟨fun h k M hM ↦ ?_, fun h k M hM ↦ ?_⟩
  · have heq : M.map Φ =
        (M.map ((topEquiv _).toLinearMap.comp Φ)).map (⊤ : OperatorSubsystem _).subtype := by
      ext i j r s; rfl
    rw [heq]; exact h k M hM
  · have heq : (M.map ((topEquiv _).toLinearMap.comp Φ)).map (⊤ : OperatorSubsystem _).subtype =
        M.map Φ := by ext i j r s; rfl
    rw [heq]; exact h k M hM

/-- A linear map `φ : E →ₗ[ℂ] F` is **`k`-positive** if its `k × k` matrix amplification
preserves positivity. -/
@[expose] def IsKPositive (k : ℕ) {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : Prop :=
  ∀ M : CStarMatrix (Fin k) (Fin k) E, 0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype

theorem isKPositive_def (k : ℕ) {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    IsKPositive k φ =
      ∀ M : CStarMatrix (Fin k) (Fin k) E, 0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype :=
  rfl

@[simp, grind =] theorem isKPositive_iff (k : ℕ) {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsKPositive k φ ↔
      ∀ M : CStarMatrix (Fin k) (Fin k) E, 0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype :=
  Iff.rfl

/-- `IsCompletelyPositive` is equivalent to `IsKPositive k` for all `k : ℕ`. -/
theorem isCompletelyPositive_iff_forall_isKPositive {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F} :
    IsCompletelyPositive φ ↔ ∀ k : ℕ, IsKPositive k φ := Iff.rfl

private lemma sum_fin_split_eq {k m : ℕ} {M : Type*} [AddCommMonoid M] (hmk : m ≤ k)
    (F : Fin k → Fin k → M) (hzero : ∀ i j : Fin k, ¬ (i.1 < m ∧ j.1 < m) → F i j = 0) :
    ∑ i : Fin k, ∑ j : Fin k, F i j =
      ∑ a : Fin m, ∑ b : Fin m, F (Fin.castLE hmk a) (Fin.castLE hmk b) := by
  let e : Fin m ⊕ Fin (k - m) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hmk))
  have he_inl (a : Fin m) : e (Sum.inl a) = Fin.castLE hmk a := by
    ext; simp [e]
  have he_inr (r : Fin (k - m)) : m ≤ (e (Sum.inr r)).1 := by
    simp [e]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hright : ∑ r : Fin (k - m), ∑ j : Fin k, F (e (Sum.inr r)) j = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦
      hzero _ _ fun ⟨h1, _⟩ ↦ absurd h1 (not_lt_of_ge (he_inr r))
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hright2 : ∑ r : Fin (k - m), F (e (Sum.inl a)) (e (Sum.inr r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦
      hzero _ _ fun ⟨_, h2⟩ ↦ absurd h2 (not_lt_of_ge (he_inr r))
  rw [hright2, add_zero]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [he_inl a, he_inl b]

/-- `k`-positivity is monotone downward (`m ≤ k → IsKPositive k φ → IsKPositive m φ`). -/
theorem IsKPositive.mono {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} {m k : ℕ} (hmk : m ≤ k) (hk : IsKPositive k φ) : IsKPositive m φ := by
  intro M hM
  let N : CStarMatrix (Fin k) (Fin k) E := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if h : i.1 < m ∧ j.1 < m then M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0
  have hN_ab (a b : Fin m) : N (Fin.castLE hmk a) (Fin.castLE hmk b) = M a b := by
    have ha : (Fin.castLE hmk a).1 < m := a.2
    have hb : (Fin.castLE hmk b).1 < m := b.2
    change (if h : (Fin.castLE hmk a).1 < m ∧ (Fin.castLE hmk b).1 < m then
      M ⟨_, h.1⟩ ⟨_, h.2⟩ else 0) = M a b
    rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hb⟩)]
    rfl
  have hN_nonneg : 0 ≤ N.map E.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    let y : Fin m → A := fun i ↦ x (Fin.castLE hmk i)
    have hsum :
        (∑ i : Fin k, ∑ j : Fin k, star (x i) * (N.map E.subtype i j) * x j) =
          ∑ a : Fin m, ∑ b : Fin m, star (y a) * (M.map E.subtype a b) * y b := by
      have h0 :
          (∑ i : Fin k, ∑ j : Fin k, star (x i) * (N.map E.subtype i j) * x j) =
            ∑ a : Fin m, ∑ b : Fin m,
              star (x (Fin.castLE hmk a)) *
                (N.map E.subtype (Fin.castLE hmk a) (Fin.castLE hmk b)) *
                x (Fin.castLE hmk b) :=
        sum_fin_split_eq hmk
          (fun i j ↦ star (x i) * (N.map E.subtype i j) * x j) fun i j hij ↦ by
            have hN0 : N i j = 0 := by
              change (if h : i.1 < m ∧ j.1 < m then M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0) = 0
              exact dite_eq_right_of_eq_false (eq_false hij)
            simp [CStarMatrix.map_apply, hN0]
      rw [h0]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [CStarMatrix.map_apply, E.subtype_apply, hN_ab a b, y]
    rw [hsum]
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM y
  have hNφ : 0 ≤ (N.map φ).map F.subtype := hk N hN_nonneg
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let x : Fin k → B := fun i ↦ if h : i.1 < m then y ⟨i.1, h⟩ else 0
  have hx_cast (a : Fin m) : x (Fin.castLE hmk a) = y a := by
    have ha : (Fin.castLE hmk a).1 < m := a.2
    dsimp only [x]
    rw [dite_eq_left_of_eq_true (eq_true ha)]
    rfl
  have hsum :
      (∑ i : Fin k, ∑ j : Fin k, star (x i) * ((N.map φ).map F.subtype i j) * x j) =
        ∑ a : Fin m, ∑ b : Fin m, star (y a) * ((M.map φ).map F.subtype a b) * y b := by
    have h0 :
        (∑ i : Fin k, ∑ j : Fin k, star (x i) * ((N.map φ).map F.subtype i j) * x j) =
          ∑ a : Fin m, ∑ b : Fin m,
            star (x (Fin.castLE hmk a)) *
              ((N.map φ).map F.subtype (Fin.castLE hmk a) (Fin.castLE hmk b)) *
              x (Fin.castLE hmk b) :=
      sum_fin_split_eq hmk
        (fun i j ↦ star (x i) * ((N.map φ).map F.subtype i j) * x j) fun i j hij ↦ by
          rcases not_and_or.mp hij with hi | hj
          · have hxi : x i = 0 := dite_eq_right_of_eq_false (eq_false hi)
            rw [hxi, star_zero, zero_mul, zero_mul]
          · have hxj : x j = 0 := dite_eq_right_of_eq_false (eq_false hj)
            rw [hxj, mul_zero]
    rw [h0]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [CStarMatrix.map_apply, F.subtype_apply, hx_cast, hN_ab]
  rw [← hsum]
  exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hNφ x

end DecompositionAndKPositivity

/-! ### 2. Matrix Positivity Detection, Scalar Positivity, and Smith's Lemma -/

section DetectionAndSmith
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cstarMatrix_map_injective {p : Type*} [Fintype p] {C₁ C₂ : Type*}
    [NonUnitalNonAssocSemiring C₁] [StarRing C₁] [Module ℂ C₁]
    [NonUnitalNonAssocSemiring C₂] [StarRing C₂] [Module ℂ C₂]
    (π : C₁ →⋆ₙₐ[ℂ] C₂) (hπ : Function.Injective π) :
    Function.Injective (CStarMatrix.mapₙₐ (n := p) π) := by
  intro M₁ M₂ h
  ext i j
  exact hπ (congrArg (fun Z : CStarMatrix p p C₂ ↦ Z i j) h)

private lemma matrix_quad_from_rep {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {p : Type*} [Fintype p] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : p ≃ Fin (Fintype.card p))
    (M : CStarMatrix p p E) (sub : E →ₗ[ℂ] A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ξ : PiLp 2 (fun _ : p ↦ H))
    (hdetect : ∀ Φ : E →ₗ[ℂ] CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ,
      (∀ (m : ℕ) (N : CStarMatrix (Fin m) (Fin m) E), 0 ≤ N.map sub → 0 ≤ N.map Φ) →
      0 ≤ M.map Φ) :
    0 ≤ ∑ i : p, ∑ j : p, ⟪ξ i, (π (sub (M i j))) (ξ j)⟫_ℂ := by
  classical
  let Φ : E →ₗ[ℂ] CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ :=
    { toFun := fun x ↦
        CStarMatrix.ofMatrix (Matrix.of fun r s ↦ ⟪ξ (e.symm r), π (sub x) (ξ (e.symm s))⟫_ℂ)
      map_add' := fun x y ↦ by
        ext r s
        change ⟪ξ (e.symm r), π (sub (x + y)) (ξ (e.symm s))⟫_ℂ = _
        rw [map_add, map_add, add_apply, inner_add_right]; rfl
      map_smul' := fun c x ↦ by
        ext r s
        change ⟪ξ (e.symm r), π (sub (c • x)) (ξ (e.symm s))⟫_ℂ = _
        rw [map_smul, map_smul, smul_apply, inner_smul_right]; rfl }
  have hΦ_cp : ∀ (m : ℕ) (N : CStarMatrix (Fin m) (Fin m) E),
      0 ≤ N.map sub → 0 ≤ N.map Φ := fun m N hN ↦ by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let η : PiLp 2 (fun _ : Fin m ↦ H) :=
      WithLp.toLp 2 fun a ↦ ∑ r : Fin (Fintype.card p), w (a, r) • ξ (e.symm r)
    have hNπ : 0 ≤ (N.map sub).map π :=
      map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) hN
    have hquad := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM ((N.map sub).map π)).mp hNπ η
    have hsum_eq :
        ∑ u : Fin m × Fin (Fintype.card p), ∑ v : Fin m × Fin (Fintype.card p),
          star (w u) * (CStarMatrix.blockNonUnitalStarAlgEquiv (N.map Φ) u v) * w v =
          ∑ a : Fin m, ∑ b : Fin m, ⟪η a, ((N.map sub).map π a b) (η b)⟫_ℂ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (∑ r : Fin (Fintype.card p), ∑ s : Fin (Fintype.card p),
        star (w (a, r)) * ⟪ξ (e.symm r), π (sub (N a b)) (ξ (e.symm s))⟫_ℂ * w (b, s)) =
        ⟪∑ r : Fin (Fintype.card p), w (a, r) • ξ (e.symm r),
          π (sub (N a b)) (∑ s : Fin (Fintype.card p), w (b, s) • ξ (e.symm s))⟫_ℂ
      simp only [inner_sum, sum_inner, map_sum, map_smul, inner_smul_left, inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Complex.star_def]; ring
    rw [hsum_eq]; exact hquad
  have hMΦ := hdetect Φ hΦ_cp
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_forall_sum_nonneg] at hMΦ
  let d : p × Fin (Fintype.card p) → ℂ := fun u ↦ if e u.1 = u.2 then 1 else 0
  have hd := hMΦ d
  have hdiag :
      ∑ u : p × Fin (Fintype.card p), ∑ v : p × Fin (Fintype.card p),
        star (d u) * (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Φ) u v) * d v =
        ∑ i : p, ∑ j : p, ⟪ξ i, (π (sub (M i j))) (ξ j)⟫_ℂ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (e i)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (e j)]
      · simp [d, Φ]
      · intro s _ hs; simp [d, Ne.symm hs]
      · intro hmem; exact absurd (Finset.mem_univ (e j)) hmem
    · intro r _ hr; simp [d, Ne.symm hr]
    · intro hmem; exact absurd (Finset.mem_univ (e i)) hmem
  rwa [hdiag] at hd

/-- **Card-level matrix positivity detection**: a `p × p` matrix over `E` is positive iff every
completely positive map `Φ : E →ₗ[ℂ] CStarMatrix (Fin |p|) (Fin |p|) ℂ` preserves its
positivity. -/
theorem cstarMatrix_nonneg_iff_forall_cp_card (E : OperatorSubsystem A)
    {p : Type*} [Fintype p] (M : CStarMatrix p p E) :
    0 ≤ M.map E.subtype ↔
      ∀ Φ : E →ₗ[ℂ] CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ,
        (∀ (m : ℕ) (N : CStarMatrix (Fin m) (Fin m) E), 0 ≤ N.map E.subtype → 0 ≤ N.map Φ) →
        0 ≤ M.map Φ := by
  classical
  refine ⟨fun hM Φ hΦ ↦ ?_, fun hdetect ↦ ?_⟩
  · let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let M' : CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) E :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
    have hM' : M'.map E.subtype = CStarMatrix.reindexₐ ℂ A e (M.map E.subtype) := by
      ext i j; rfl
    have hpos' : 0 ≤ M'.map Φ :=
      hΦ (Fintype.card p) M' (hM'.symm ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e) hM)
    have hback : M.map Φ =
        (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ)
          e).symm (M'.map Φ) := by
      ext i j r s
      rw [← CStarMatrix.reindexₐ_symm, CStarMatrix.reindexₐ_apply]
      change Φ (M i j) r s = Φ (M (e.symm (e i)) (e.symm (e j))) r s
      simp
    rw [hback]
    exact map_nonneg
      (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ)
        e).symm hpos'
  · let π := CStarAlgebra.unitalGelfandNaimarkRep A
    let mapπ := CStarMatrix.mapₙₐ (n := p) π.toNonUnitalStarAlgHom
    have hmapπ_inj : Function.Injective mapπ :=
      cstarMatrix_map_injective π.toNonUnitalStarAlgHom
        (CStarAlgebra.injective_unitalGelfandNaimarkRep A)
    have hiff : 0 ≤ M.map E.subtype ↔ 0 ≤ mapπ (M.map E.subtype) := by
      simpa only [map_zero] using
        (NonUnitalStarAlgHom.map_le_map_iff mapπ hmapπ_inj (x := 0) (y := M.map E.subtype)).symm
    rw [hiff, PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
    intro ξ
    exact matrix_quad_from_rep (Fintype.equivFin p) M E.subtype π ξ hdetect

/-- **Matrix positivity detection**: a matrix `M : CStarMatrix p p E` is positive in `M_p(A)` iff
`0 ≤ M.map Φ` for every completely positive map `Φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ`. -/
theorem cstarMatrix_nonneg_iff_forall_cp_cstarMatrix (E : OperatorSubsystem A)
    {p : Type*} [Fintype p] (M : CStarMatrix p p E) :
    0 ≤ M.map E.subtype ↔
      ∀ (k : ℕ) (Φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ),
        (∀ (m : ℕ) (N : CStarMatrix (Fin m) (Fin m) E), 0 ≤ N.map E.subtype → 0 ≤ N.map Φ) →
        0 ≤ M.map Φ := by
  classical
  refine ⟨fun hM k Φ hΦ ↦ ?_, fun h ↦ ?_⟩
  · let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let M' : CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) E :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
    have hM' : M'.map E.subtype = CStarMatrix.reindexₐ ℂ A e (M.map E.subtype) := by
      ext i j; rfl
    have hpos' : 0 ≤ M'.map Φ :=
      hΦ (Fintype.card p) M' (hM'.symm ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e) hM)
    have hback : M.map Φ =
        (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin k) (Fin k) ℂ) e).symm (M'.map Φ) := by
      ext i j r s
      rw [← CStarMatrix.reindexₐ_symm, CStarMatrix.reindexₐ_apply]
      change Φ (M i j) r s = Φ (M (e.symm (e i)) (e.symm (e j))) r s
      simp
    rw [hback]
    exact map_nonneg (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin k) (Fin k) ℂ) e).symm hpos'
  · exact (cstarMatrix_nonneg_iff_forall_cp_card E M).mpr (h (Fintype.card p))

/-- Every positive `ℂ`-linear functional `φ : E →ₗ[ℂ] ℂ` is completely positive. -/
theorem map_cstarMatrix_nonneg_of_isPositive_scalar (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ)
    (hφ : ∀ y : E, 0 ≤ (y : A) → 0 ≤ φ y) {p : Type*} [Fintype p]
    (N : CStarMatrix p p E) (hN : 0 ≤ N.map E.subtype) : 0 ≤ N.map φ := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  let y : E := ∑ i : p, ∑ j : p, (star (v i) * v j) • N i j
  have hy_coe : (y : A) = ∑ i : p, ∑ j : p, star (v i • (1 : A)) * (N.map E.subtype i j) *
      (v j • (1 : A)) := by
    change E.subtype y = _
    dsimp only [y]
    simp_rw [map_sum, map_smul, E.subtype_apply, CStarMatrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_comm]
    rfl
  have hy_nn : 0 ≤ (y : A) :=
    hy_coe ▸ CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hN (fun i ↦ v i • 1)
  have hval : φ y = ∑ i : p, ∑ j : p, star (v i) * (N.map φ i j) * v j := by
    simp only [y, map_sum, map_smul, smul_eq_mul, CStarMatrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hval ▸ hφ y hy_nn

/-- An element `x : E` is positive in `A` iff `0 ≤ φ x` for every positive functional
`φ : E →ₗ[ℂ] ℂ`. -/
theorem nonneg_iff_forall_positive_functional (E : OperatorSubsystem A) (x : E) :
    0 ≤ (x : A) ↔ ∀ φ : E →ₗ[ℂ] ℂ, (∀ y : E, 0 ≤ (y : A) → 0 ≤ φ y) → 0 ≤ φ x := by
  refine ⟨fun hx φ hφ ↦ hφ x hx, fun h ↦ ?_⟩
  let M : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x)
  have hM : 0 ≤ M.map E.subtype := by
    refine (cstarMatrix_nonneg_iff_forall_cp_cstarMatrix E M).mpr fun k Φ hΦ ↦ ?_
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_one]
    have hprod_simp (a : Fin k) :
        (∑ y_1 : Fin 1 × Fin k,
          star (v (0, a)) * CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Φ) (0, a) y_1 *
            v y_1) =
          ∑ b : Fin k, star (v (0, a)) * Φ x a b * v (0, b) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [M]
    simp_rw [hprod_simp]
    let φ : E →ₗ[ℂ] ℂ :=
      { toFun := fun y ↦ ∑ a : Fin k, ∑ b : Fin k, star (v (0, a)) * Φ y a b * v (0, b)
        map_add' := fun y₁ y₂ ↦ by
          simp only [map_add, CStarMatrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          simp only [map_smul, CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring }
    have hφ : ∀ y : E, 0 ≤ (y : A) → 0 ≤ φ y := fun y hy ↦ by
      let N : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ y)
      have hNy : N.map E.subtype =
          (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (y : A) := by
        ext i j; rfl
      have hNpos : 0 ≤ N.map Φ :=
        hΦ 1 N
          (hNy.symm ▸ map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom hy)
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at hNpos
      have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hNpos
        (fun q : Fin 1 × Fin k ↦ v (0, q.2))
      rw [Fintype.sum_prod_type] at hquad
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one] at hquad
      exact hquad
    exact h φ hφ
  have heq : M.map E.subtype =
      (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (x : A) := by ext i j; rfl
  rw [heq] at hM
  exact (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm_apply_apply (x : A) ▸
    map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm.toNonUnitalStarAlgHom hM

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_quad_smul_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : CStarMatrix ι ι A) (w : ι × κ → ℂ) (y : κ → A) :
    ∑ i : κ, ∑ j : κ, star (y i) *
        (∑ r : ι, ∑ s : ι, (star (w (r, i)) * w (s, j)) • M r s) * y j =
      ∑ r : ι, ∑ s : ι,
        star (∑ i : κ, w (r, i) • y i) * M r s * (∑ j : κ, w (s, j) • y j) := by
  have hlhs :
      (∑ i : κ, ∑ j : κ, star (y i) *
          (∑ r : ι, ∑ s : ι, (star (w (r, i)) * w (s, j)) • M r s) * y j) =
        ∑ i : κ, ∑ j : κ, ∑ r : ι, ∑ s : ι,
          (star (w (r, i)) * w (s, j)) • (star (y i) * M r s * y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hrhs :
      (∑ r : ι, ∑ s : ι,
          star (∑ i : κ, w (r, i) • y i) * M r s * (∑ j : κ, w (s, j) • y j)) =
        ∑ r : ι, ∑ s : ι, ∑ i : κ, ∑ j : κ,
          (star (w (r, i)) * w (s, j)) • (star (y i) * M r s * y j) := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (w (s, j)) (star (w (r, i)))]
  rw [hlhs, hrhs]
  calc ∑ i : κ, ∑ j : κ, ∑ r : ι, ∑ s : ι,
        (star (w (r, i)) * w (s, j)) • (star (y i) * M r s * y j)
      = ∑ i : κ, ∑ r : ι, ∑ s : ι, ∑ j : κ,
          (star (w (r, i)) * w (s, j)) • (star (y i) * M r s * y j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ r : ι, ∑ s : ι, ∑ i : κ, ∑ j : κ,
          (star (w (r, i)) * w (s, j)) • (star (y i) * M r s * y j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm

private lemma sum_diag_apply_quad {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (Φ : E →ₗ[ℂ] CStarMatrix κ κ ℂ)
    (M : CStarMatrix ι ι E) (w : ι × κ → ℂ) :
    ∑ i : κ, ∑ j : κ, Φ (∑ r : ι, ∑ s : ι, (star (w (r, i)) * w (s, j)) • M r s) i j =
      ∑ u : ι × κ, ∑ v : ι × κ,
        star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Φ) u v * w v := by
  calc ∑ i : κ, ∑ j : κ, Φ (∑ r : ι, ∑ s : ι, (star (w (r, i)) * w (s, j)) • M r s) i j
      = ∑ i : κ, ∑ j : κ, ∑ r : ι, ∑ s : ι,
          star (w (r, i)) * Φ (M r s) i j * w (s, j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r : ι, ∑ i : κ, ∑ s : ι, ∑ j : κ,
          star (w (r, i)) * CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Φ) (r, i) (s, j) *
            w (s, j) := by
          simp_rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply]
          calc ∑ i : κ, ∑ j : κ, ∑ r : ι, ∑ s : ι,
                star (w (r, i)) * Φ (M r s) i j * w (s, j)
              = ∑ i : κ, ∑ r : ι, ∑ j : κ, ∑ s : ι,
                  star (w (r, i)) * Φ (M r s) i j * w (s, j) :=
                  Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ r : ι, ∑ i : κ, ∑ j : κ, ∑ s : ι,
                  star (w (r, i)) * Φ (M r s) i j * w (s, j) := Finset.sum_comm
            _ = ∑ r : ι, ∑ i : κ, ∑ s : ι, ∑ j : κ,
                  star (w (r, i)) * Φ (M r s) i j * w (s, j) :=
                  Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ u : ι × κ, ∑ v : ι × κ,
          star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Φ) u v * w v := by
          symm
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          exact Fintype.sum_prod_type _

/-- **Smith's Lemma**: any linear map `Φ : E →ₗ[ℂ] CStarMatrix p p ℂ` (`[Fintype p]`) that
preserves positivity on `p × p` matrices over `E` is completely positive. -/
theorem isCompletelyPositive_of_isKPositive_cstarMatrix {p : Type*} [Fintype p]
    {E : OperatorSubsystem A} (Φ : E →ₗ[ℂ] CStarMatrix p p ℂ)
    (hΦ : ∀ N : CStarMatrix p p E, 0 ≤ N.map E.subtype → 0 ≤ N.map Φ) :
    ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map E.subtype → 0 ≤ M.map Φ := by
  classical
  intro k M hM
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro w
  let N : CStarMatrix p p E :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ∑ r : Fin k, ∑ s : Fin k,
      (star (w (r, i)) * w (s, j)) • M r s)
  have hN_pos : 0 ≤ N.map E.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    have hlhs :
        (∑ i : p, ∑ j : p, star (y i) * (N.map E.subtype i j) * y j) =
          ∑ i : p, ∑ j : p, star (y i) *
            (∑ r : Fin k, ∑ s : Fin k, (star (w (r, i)) * w (s, j)) • (M.map E.subtype r s)) *
            y j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change star (y i) * E.subtype (N i j) * y j = _
      dsimp only [N, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      simp_rw [map_sum, map_smul, E.subtype_apply, CStarMatrix.map_apply]
      rfl
    rw [hlhs, sum_quad_smul_matrix (M.map E.subtype) w y]
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun r ↦ ∑ i : p, w (r, i) • y i)
  have hNΦ := hΦ N hN_pos
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_forall_sum_nonneg] at hNΦ
  let d : p × p → ℂ := fun u ↦ if u.1 = u.2 then 1 else 0
  have hd := hNΦ d
  have hlhs_simp :
      ∑ u : p × p, ∑ v : p × p,
        star (d u) * (CStarMatrix.blockNonUnitalStarAlgEquiv (N.map Φ) u v) * d v =
        ∑ i : p, ∑ j : p, Φ (N i j) i j := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [d]
      · intro b _ hb; simp [d, Ne.symm hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ ha; simp [d, Ne.symm ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hlhs_simp] at hd
  have hN_diag : (∑ i : p, ∑ j : p, Φ (N i j) i j) =
      ∑ i : p, ∑ j : p, Φ (∑ r : Fin k, ∑ s : Fin k, (star (w (r, i)) * w (s, j)) • M r s) i j :=
    rfl
  rw [hN_diag, sum_diag_apply_quad Φ M w] at hd
  exact hd

/-- **Smith's Lemma (`IsKPositive` form)**: a `k`-positive map
`Φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ` is completely positive. -/
theorem isCompletelyPositive_of_isKPositive_cstarMatrix_fin {k : ℕ}
    {E : OperatorSubsystem A} (Φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (hΦ : IsKPositive k ((topEquiv (CStarMatrix (Fin k) (Fin k) ℂ)).toLinearMap.comp Φ)) :
    IsCompletelyPositive ((topEquiv (CStarMatrix (Fin k) (Fin k) ℂ)).toLinearMap.comp Φ) :=
  (isCompletelyPositive_topEquiv_comp_iff Φ).mpr
    (isCompletelyPositive_of_isKPositive_cstarMatrix Φ <| fun M hM ↦ by
      have heq : M.map Φ =
          (M.map ((topEquiv _).toLinearMap.comp Φ)).map (⊤ : OperatorSubsystem _).subtype := by
        ext i j r s; rfl
      rw [heq]
      exact hΦ M hM)

/-! ### 3. Entry Norm Bound for Positive Block Matrices -/

private lemma norm_entry_le_of_rep_nonneg {p : Type*} [Fintype p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hnorm : ∀ a : A, ‖π a‖ = ‖a‖)
    {M : CStarMatrix p p A} (hM : 0 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ i : p, ‖M i i‖ ≤ C) (i j : p) : ‖M i j‖ ≤ C := by
  classical
  by_cases hij : i = j
  · subst hij; exact hdiag i
  have hMπ : 0 ≤ M.map π :=
    map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) hM
  rw [← hnorm (M i j)]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hTv : π (M i j) v = 0
  · rw [hTv, norm_zero]; exact mul_nonneg hC (norm_nonneg v)
  let u : H := ((‖π (M i j) v‖⁻¹ : ℝ) : ℂ) • π (M i j) v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTv)]
  have huv_eq : ⟪u, π (M i j) v⟫_ℂ = (‖π (M i j) v‖ : ℂ) := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, sq]
    change ((‖π (M i j) v‖⁻¹ : ℝ) : ℂ) * ((‖π (M i j) v‖ : ℂ) * (‖π (M i j) v‖ : ℂ)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hTv]
  have huv_bound : 2 * ‖π (M i j) v‖ ≤ ‖v‖ * C + C * ‖v‖ := by
    by_cases hv0 : v = 0
    · simp [hv0]
    let v' : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    let ξ : PiLp 2 (fun _ : p ↦ H) := WithLp.toLp 2 fun r ↦
      (if r = i then u else 0) + (if r = j then -v' else 0)
    have hquad := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM (M.map π)).mp hMπ ξ
    have hquad_re := (Complex.nonneg_iff.mp hquad).1
    have hξi : ξ i = u := by simp [ξ, hij]
    have hξj : ξ j = -v' := by simp [ξ, Ne.symm hij]
    have hξ_other (r : p) (hri : r ≠ i) (hrj : r ≠ j) : ξ r = 0 := by simp [ξ, hri, hrj]
    have hinner_b (a : p) :
        (∑ b : p, ⟪ξ a, π (M a b) (ξ b)⟫_ℂ) =
          ⟪ξ a, π (M a i) u⟫_ℂ + ⟪ξ a, π (M a j) (-v')⟫_ℂ := by
      calc ∑ b : p, ⟪ξ a, π (M a b) (ξ b)⟫_ℂ
          = ∑ b ∈ ({i, j} : Finset p), ⟪ξ a, π (M a b) (ξ b)⟫_ℂ := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
              rw [hξ_other b hb.1 hb.2, map_zero, inner_zero_right]
        _ = ⟪ξ a, π (M a i) u⟫_ℂ + ⟪ξ a, π (M a j) (-v')⟫_ℂ := by
              rw [Finset.sum_pair hij, hξi, hξj]
    have hinner_a :
        (∑ a : p, (⟪ξ a, π (M a i) u⟫_ℂ + ⟪ξ a, π (M a j) (-v')⟫_ℂ)) =
          (⟪u, π (M i i) u⟫_ℂ + ⟪u, π (M i j) (-v')⟫_ℂ) +
            (⟪-v', π (M j i) u⟫_ℂ + ⟪-v', π (M j j) (-v')⟫_ℂ) := by
      calc (∑ a : p, (⟪ξ a, π (M a i) u⟫_ℂ + ⟪ξ a, π (M a j) (-v')⟫_ℂ))
          = ∑ a ∈ ({i, j} : Finset p),
              (⟪ξ a, π (M a i) u⟫_ℂ + ⟪ξ a, π (M a j) (-v')⟫_ℂ) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
              rw [hξ_other a ha.1 ha.2, inner_zero_left, inner_zero_left, add_zero]
        _ = (⟪u, π (M i i) u⟫_ℂ + ⟪u, π (M i j) (-v')⟫_ℂ) +
              (⟪-v', π (M j i) u⟫_ℂ + ⟪-v', π (M j j) (-v')⟫_ℂ) := by
              rw [Finset.sum_pair hij, hξi, hξj]
    have hsplit :
        ∑ a : p, ∑ b : p, ⟪ξ a, π (M a b) (ξ b)⟫_ℂ =
          ⟪u, π (M i i) u⟫_ℂ + ⟪-v', π (M j j) (-v')⟫_ℂ +
            (⟪u, π (M i j) (-v')⟫_ℂ + ⟪-v', π (M j i) u⟫_ℂ) := by
      simp_rw [hinner_b]
      rw [hinner_a]
      ring
    have hM_sa : IsSelfAdjoint M := .of_nonneg hM
    have hMji : M j i = star (M i j) := by
      have h := congrArg (fun Z : CStarMatrix p p A ↦ Z j i) hM_sa.star_eq
      simpa [CStarMatrix.star_apply] using h.symm
    have hconj : ⟪-v', π (M j i) u⟫_ℂ = starRingEnd ℂ ⟪u, π (M i j) (-v')⟫_ℂ := by
      rw [hMji, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    have hre_cross : (⟪u, π (M i j) (-v')⟫_ℂ + ⟪-v', π (M j i) u⟫_ℂ).re =
        -2 * (‖v‖⁻¹ * ‖π (M i j) v‖) := by
      rw [hconj, Complex.add_re, Complex.conj_re]
      have hcross_val : ⟪u, π (M i j) (-v')⟫_ℂ =
          ((-(‖v‖⁻¹ * ‖π (M i j) v‖) : ℝ) : ℂ) := by
        simp only [v', map_neg, map_smul, inner_neg_right, inner_smul_right, huv_eq]
        push_cast; ring
      rw [hcross_val, Complex.ofReal_re]
      ring
    have hii_re : (⟪u, π (M i i) u⟫_ℂ).re ≤ C := by
      calc (⟪u, π (M i i) u⟫_ℂ).re ≤ ‖⟪u, π (M i i) u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖π (M i i) u‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖π (M i i)‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((π (M i i)).le_opNorm u) (norm_nonneg u)
        _ = ‖M i i‖ := by rw [hu_norm, hnorm]; ring
        _ ≤ C := hdiag i
    have hjj_re : (⟪-v', π (M j j) (-v')⟫_ℂ).re ≤ C := by
      calc (⟪-v', π (M j j) (-v')⟫_ℂ).re ≤ ‖⟪-v', π (M j j) (-v')⟫_ℂ‖ :=
            Complex.re_le_norm _
        _ ≤ ‖-v'‖ * ‖π (M j j) (-v')‖ := norm_inner_le_norm _ _
        _ ≤ ‖-v'‖ * (‖π (M j j)‖ * ‖-v'‖) :=
            mul_le_mul_of_nonneg_left ((π (M j j)).le_opNorm (-v')) (norm_nonneg _)
        _ = ‖M j j‖ := by
            rw [norm_neg, hv'_norm, hnorm]; ring
        _ ≤ C := hdiag j
    change 0 ≤ (∑ a : p, ∑ b : p, ⟪ξ a, (M.map π a b) (ξ b)⟫_ℂ).re at hquad_re
    have hquad_re' : 0 ≤ (∑ a : p, ∑ b : p, ⟪ξ a, π (M a b) (ξ b)⟫_ℂ).re := hquad_re
    rw [hsplit, Complex.add_re, Complex.add_re, hre_cross] at hquad_re'
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hmul : 2 * (‖v‖⁻¹ * ‖π (M i j) v‖) ≤ 2 * C := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hmul hv_pos.le
    calc 2 * ‖π (M i j) v‖ = ‖v‖ * (2 * (‖v‖⁻¹ * ‖π (M i j) v‖)) := by
          field_simp [hv_pos.ne']
      _ ≤ ‖v‖ * (2 * C) := hmul'
      _ = ‖v‖ * C + C * ‖v‖ := by ring
  linarith

/-- Every entry `M i j` of a positive block matrix `M : CStarMatrix p p A` satisfies
`‖M i j‖ ≤ C` whenever all diagonal entries satisfy `‖M k k‖ ≤ C`. -/
theorem norm_entry_le_of_cstarMatrix_nonneg {p : Type*} [Fintype p]
    {M : CStarMatrix p p A} (hM : 0 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ i : p, ‖M i i‖ ≤ C) (i j : p) : ‖M i j‖ ≤ C :=
  norm_entry_le_of_rep_nonneg (CStarAlgebra.unitalGelfandNaimarkRep A)
    (CStarAlgebra.norm_unitalGelfandNaimarkRep A) hM hC hdiag i j

end DetectionAndSmith

/-! ### 4. Sharpness Witness -/

section Witness

/-- Sharpness witness for Smith's lemma: the transpose map on `CStarMatrix (Fin 2) (Fin 2) ℂ` is
`1`-positive (`IsKPositive 1`) yet not `2`-positive (`¬ IsKPositive 2`), so `p`-positivity in
`isCompletelyPositive_of_isKPositive_cstarMatrix` cannot be weakened to `1`-positivity. -/
theorem isKPositive_one_and_not_two_transpose_fin_two :
    IsKPositive 1 (mapTop (CStarMatrix.transposeLinearMap (Fin 2))) ∧
      ¬ IsKPositive 2 (mapTop (CStarMatrix.transposeLinearMap (Fin 2))) := by
  let t := mapTop (CStarMatrix.transposeLinearMap (Fin 2))
  refine ⟨fun M hM ↦ ?_, fun h2 ↦ ?_⟩
  · have hM0 : 0 ≤ (M 0 0).1 := by
      have heq : M.map (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)).subtype =
          (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)).toNonUnitalStarAlgHom
            (M 0 0).1 := by
        ext i j r s; fin_cases i; fin_cases j; rfl
      rw [heq] at hM
      exact (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm_apply_apply (M 0 0).1 ▸
        map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm.toNonUnitalStarAlgHom hM
    have ht0 : 0 ≤ CStarMatrix.transposeLinearMap (Fin 2) (M 0 0).1 :=
      (CStarMatrix.transposeLinearMap_nonneg_iff (M 0 0).1).mpr hM0
    have heq : (M.map t).map (⊤ : OperatorSubsystem _).subtype =
        (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom
          (CStarMatrix.transposeLinearMap (Fin 2) (M 0 0).1) := by
      ext i j r s; fin_cases i; fin_cases j; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom ht0
  · obtain ⟨M, hM, hnot⟩ := CStarMatrix.exists_nonneg_not_map_transposeLinearMap_fin_two_nonneg
    let N : CStarMatrix (Fin 2) (Fin 2) (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ topEquiv _ (M i j))
    have hN : N.map (⊤ : OperatorSubsystem _).subtype = M := by ext i j r s; rfl
    have hNt : (N.map t).map (⊤ : OperatorSubsystem _).subtype =
        M.map (CStarMatrix.transposeLinearMap (Fin 2)) := by ext i j r s; rfl
    exact hnot (hNt ▸ h2 N (hN.symm ▸ hM))

end Witness

end OperatorSubsystem

end
