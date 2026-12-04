/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteTracial

import PaperLib.Analysis.OperatorAlgebraClassification.TypeIAFD
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Central Partition and Zorn Exhaustion for `HasStrongCPAP`

This module proves:
* `VonNeumannAlgebra.hasStrongCPAP_of_central_proj_partition`: central-partition permanence for
  `HasStrongCPAP`.
* `VonNeumannAlgebra.hasStrongCPAP_of_forall_corner_exists_central`: Zorn exhaustion principle for
  `HasStrongCPAP` on separable Hilbert spaces.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section CentralPartitionCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_one_cstarMatrix_le (n : ℕ) :
    ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  have hsq : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ *
      ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
      ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
    calc ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ *
          ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖
        = ‖star (1 : CStarMatrix (Fin n) (Fin n) ℂ) * 1‖ :=
          (CStarRing.norm_star_mul_self).symm
      _ = ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by simp
  nlinarith [norm_nonneg (1 : CStarMatrix (Fin n) (Fin n) ℂ)]

lemma compressOp_mul_of_comm'' {z a b : H →L[ℂ] H}
    (hz : IsStarProjection z) (hza : z * a = a * z) (hzb : z * b = b * z) :
    compressOp z (a * b) = compressOp z a * compressOp z b := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_mul, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    liftCornerOp_compressOp hz]
  calc z * (a * b) * z
      = (z * a) * (b * z) := by simp only [mul_assoc]
    _ = (z * a) * (z * b) := by rw [← hzb]
    _ = ((z * z) * a) * ((z * z) * b) := by rw [hz.isIdempotentElem.eq]
    _ = (z * (a * z)) * (z * (b * z)) := by
        rw [mul_assoc z z a, hza, mul_assoc z z b, hzb]
    _ = (z * a * z) * (z * b * z) := by simp only [mul_assoc]

lemma compressOp_star'' {z a : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z (star a) = star (compressOp z a) := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_star, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    star_mul, star_mul, hz.isSelfAdjoint.star_eq, mul_assoc]

lemma compressOp_one'' {z : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z 1 = 1 := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_one hz, liftCornerOp_compressOp hz, mul_one, hz.isIdempotentElem.eq]

/-- Unital $*$-homomorphism compressing `M` to the central corner `z M z`. -/
noncomputable def centralProjHom (M : VonNeumannAlgebra H) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    M →⋆ₐ[ℂ] cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.isStarProjection) where
  toFun a := ⟨compressOp z.1 a.1,
    compressOp_mem_cornerVonNeumannAlgebra z.2 (isStarProjection_coe hz.isStarProjection) a.2⟩
  map_one' := Subtype.ext (compressOp_one'' (isStarProjection_coe hz.isStarProjection))
  map_mul' a b := Subtype.ext
    (compressOp_mul_of_comm'' (isStarProjection_coe hz.isStarProjection)
      (congrArg Subtype.val (hz.mul_comm a).symm) (congrArg Subtype.val (hz.mul_comm b).symm))
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  commutes' c := Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    simp [compressOp_apply, ← compressOp_one'' (isStarProjection_coe hz.isStarProjection)]
  map_star' a := Subtype.ext (compressOp_star'' (isStarProjection_coe hz.isStarProjection))

/-- Non-unital $*$-homomorphism lifting a corner algebra `p M p` back into `M`. -/
noncomputable def cornerLiftNonUnitalHom (M : VonNeumannAlgebra H) {p : M}
    (hp : IsStarProjection p) :
    cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) →⋆ₙₐ[ℂ] M where
  toFun S := ⟨liftCornerOp p.1 S.1, S.2⟩
  map_zero' := Subtype.ext (liftCornerOp_zero p.1)
  map_add' S T := Subtype.ext (liftCornerOp_add p.1 S.1 T.1)
  map_smul' c S := Subtype.ext (liftCornerOp_smul p.1 c S.1)
  map_mul' S T := Subtype.ext (liftCornerOp_mul p.1 S.1 T.1)
  map_star' S := Subtype.ext (liftCornerOp_star p.1 S.1)

/-- Finite sum of completely positive maps. -/
noncomputable def cpSum {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (f : Fin m → A →CP B) : A →CP B where
  toLinearMap :=
    { toFun := fun a ↦ ∑ i : Fin m, f i a
      map_add' := fun a b ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [map_smul, Finset.smul_sum] }
  map_cstarMatrix_nonneg' := fun k X hX ↦ by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hterm (i : Fin m) :
        0 ≤ ∑ r : Fin k, ∑ s : Fin k, star (v r) * f i (X r s) * v s :=
      CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((f i).map_cstarMatrix_nonneg X hX) v
    have hsplit :
        (∑ r : Fin k, ∑ s : Fin k, star (v r) * (∑ i : Fin m, f i (X r s)) * v s) =
          ∑ i : Fin m, ∑ r : Fin k, ∑ s : Fin k, star (v r) * f i (X r s) * v s := by
      have h1 :
          (∑ r : Fin k, ∑ s : Fin k, star (v r) * (∑ i : Fin m, f i (X r s)) * v s) =
            ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin m, star (v r) * f i (X r s) * v s := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
      rw [h1]
      trans ∑ r : Fin k, ∑ i : Fin m, ∑ s : Fin k, star (v r) * f i (X r s) * v s
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact Finset.sum_comm
    change 0 ≤ ∑ r : Fin k, ∑ s : Fin k, star (v r) * (∑ i : Fin m, f i (X r s)) * v s
    rw [hsplit]
    exact Finset.sum_nonneg fun i _ ↦ hterm i

/-- Partial inverse decoding block index `i` from a flattened block-matrix index `r`. -/
def blockIndexOpt {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) (r : Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) : Option (Fin (k i)) :=
  if h : (e.symm r).1 = i then some (Fin.cast (congrArg k h) (e.symm r).2) else none

@[simp] lemma blockIndexOpt_apply_eq {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) (a : Fin (k i)) :
    blockIndexOpt k e i (e ⟨i, a⟩) = some a := by
  dsimp only [blockIndexOpt]
  split_ifs with h1
  · congr 1
    refine Fin.ext ?_
    rw [Fin.val_cast]
    exact congrArg (fun p : Σ j, Fin (k j) ↦ (p.2 : ℕ)) (e.symm_apply_apply ⟨i, a⟩)
  · exact absurd (by simp) h1

lemma blockIndexOpt_eq_none_of_ne {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    {i j : Fin m} (hij : i ≠ j) (b : Fin (k j)) :
    blockIndexOpt k e i (e ⟨j, b⟩) = none := by
  dsimp only [blockIndexOpt]
  split_ifs with h1
  · exact absurd (by simpa using h1) hij.symm
  · rfl

/-- Non-unital block-diagonal embedding of `M_{k i}(ℂ)` into the direct sum matrix algebra. -/
noncomputable def embedBlockHom {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (k i)) (Fin (k i)) ℂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
        (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ where
  toFun A := CStarMatrix.ofMatrix (Matrix.of fun r s ↦
    match blockIndexOpt k e i r, blockIndexOpt k e i s with
    | some a, some b => A a b
    | _, _ => 0)
  map_zero' := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
    cases blockIndexOpt k e i r <;> cases blockIndexOpt k e i s <;> rfl
  map_add' A B := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply]
    cases blockIndexOpt k e i r <;> cases blockIndexOpt k e i s <;> simp
  map_smul' c A := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul]
    cases blockIndexOpt k e i r <;> cases blockIndexOpt k e i s <;> simp
  map_star' A := by
    ext r s
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    cases blockIndexOpt k e i r <;> cases blockIndexOpt k e i s <;> simp
  map_mul' A B := by
    ext r s
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    cases hpr : blockIndexOpt k e i r with
    | none =>
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp
    | some a =>
      cases hps : blockIndexOpt k e i s with
      | none =>
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        cases blockIndexOpt k e i t <;> simp
      | some b =>
        symm
        calc ∑ t : Fin (Fintype.card (Σ i : Fin m, Fin (k i))),
              (match some a, blockIndexOpt k e i t with
               | some a', some b' => A a' b'
               | _, _ => 0) *
              (match blockIndexOpt k e i t, some b with
               | some a', some b' => B a' b'
               | _, _ => 0)
            = ∑ p : Σ j : Fin m, Fin (k j),
              (match blockIndexOpt k e i (e p) with
               | some c => A a c * B c b
               | none => 0) := by
              rw [← e.sum_comp]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              cases blockIndexOpt k e i (e p) <;> simp
          _ = ∑ j : Fin m, ∑ c : Fin (k j),
              (match blockIndexOpt k e i (e ⟨j, c⟩) with
               | some c' => A a c' * B c' b
               | none => 0) := Fintype.sum_sigma _
          _ = ∑ c : Fin (k i), A a c * B c b := by
              rw [Finset.sum_eq_single i]
              · refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [blockIndexOpt_apply_eq]
              · intro j _ hji
                refine Finset.sum_eq_zero fun c _ ↦ ?_
                rw [blockIndexOpt_eq_none_of_ne k e hji.symm c]
              · intro hi; exact absurd (Finset.mem_univ i) hi

lemma embedBlockHom_apply_some_some {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) (A : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) (a b : Fin (k i)) :
    (embedBlockHom k e i A) (e ⟨i, a⟩) (e ⟨i, b⟩) = A a b := by
  change (match blockIndexOpt k e i (e ⟨i, a⟩), blockIndexOpt k e i (e ⟨i, b⟩) with
    | some a', some b' => A a' b' | _, _ => 0) = A a b
  rw [blockIndexOpt_apply_eq, blockIndexOpt_apply_eq]

lemma embedBlockHom_apply_ne_left {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    {i j : Fin m} (hij : i ≠ j) (A : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    (a : Fin (k j)) (s : Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) :
    (embedBlockHom k e i A) (e ⟨j, a⟩) s = 0 := by
  change (match blockIndexOpt k e i (e ⟨j, a⟩), blockIndexOpt k e i s with
    | some a', some b' => A a' b' | _, _ => 0) = 0
  rw [blockIndexOpt_eq_none_of_ne k e hij a]

lemma embedBlockHom_apply_ne_right {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    {i j : Fin m} (hij : i ≠ j) (A : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    (r : Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) (b : Fin (k j)) :
    (embedBlockHom k e i A) r (e ⟨j, b⟩) = 0 := by
  change (match blockIndexOpt k e i r, blockIndexOpt k e i (e ⟨j, b⟩) with
    | some a', some b' => A a' b' | _, _ => 0) = 0
  rw [blockIndexOpt_eq_none_of_ne k e hij b]
  cases blockIndexOpt k e i r <;> rfl

/-- Linear projection extracting the `i`-th diagonal matrix block. -/
noncomputable def projBlockLM {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
      (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ →ₗ[ℂ]
      CStarMatrix (Fin (k i)) (Fin (k i)) ℂ where
  toFun B := CStarMatrix.ofMatrix (Matrix.of fun a b ↦ B (e ⟨i, a⟩) (e ⟨i, b⟩))
  map_add' A B := by ext a b; simp [CStarMatrix.add_apply]
  map_smul' c A := by ext a b; simp [CStarMatrix.smul_apply]

lemma projBlockLM_cstarMatrix_nonneg {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) {q : ℕ} (X : CStarMatrix (Fin q) (Fin q)
      (CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
        (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ))
    (hX : 0 ≤ X) :
    0 ≤ X.map (projBlockLM k e i) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let N := Fintype.card (Σ i : Fin m, Fin (k i))
  let v' : Fin q → CStarMatrix (Fin N) (Fin N) ℂ := fun α ↦ embedBlockHom k e i (v α)
  let y' : Fin N → ℂ := fun r ↦
    match blockIndexOpt k e i r with
    | some a => y a
    | none => 0
  have hy'_apply (a : Fin (k i)) : y' (e ⟨i, a⟩) = y a := by
    dsimp only [y']; rw [blockIndexOpt_apply_eq]
  have hy'_ne {j : Fin m} (hij : i ≠ j) (b : Fin (k j)) : y' (e ⟨j, b⟩) = 0 := by
    dsimp only [y']; rw [blockIndexOpt_eq_none_of_ne k e hij b]
  have hpos := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX v') y'
  have hy_sum (f : Fin N → Fin N → ℂ) :
      (∑ r : Fin N, ∑ s : Fin N, star (y' r) * f r s * y' s) =
        ∑ a : Fin (k i), ∑ b : Fin (k i),
          star (y a) * f (e ⟨i, a⟩) (e ⟨i, b⟩) * y b := by
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hy'_apply a, hy'_apply b]
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hy'_ne hji.symm b, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hy'_ne hji.symm a, star_zero, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL (a b : Fin (k i)) (α β : Fin q) :
      (star (v' α) * X α β * v' β) (e ⟨i, a⟩) (e ⟨i, b⟩) =
        (star (v α) * projBlockLM k e i (X α β) * v β) a b := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    have hinner (x : Fin N) :
        (∑ x' : Fin N, star ((v' α) x' (e ⟨i, a⟩)) * X α β x' x) =
          ∑ x' : Fin (k i), star ((v α) x' a) * (X α β) (e ⟨i, x'⟩) x := by
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [v']; rw [embedBlockHom_apply_some_some]
      · intro j _ hji
        refine Finset.sum_eq_zero fun x' _ ↦ ?_
        dsimp only [v']
        rw [embedBlockHom_apply_ne_left k e hji.symm (v α) x' _, star_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [v']
      rw [embedBlockHom_apply_some_some]
      rfl
    · intro j _ hji
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      dsimp only [v']
      rw [embedBlockHom_apply_ne_left k e hji.symm (v β) x (e ⟨i, b⟩), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcomp_eq :
      (∑ r : Fin N, ∑ s : Fin N,
        star (y' r) * ((∑ α : Fin q, ∑ β : Fin q,
          star (v' α) * X α β * v' β) r s) * y' s) =
        ∑ a : Fin (k i), ∑ b : Fin (k i),
          star (y a) * ((∑ α : Fin q, ∑ β : Fin q,
            star (v α) * (X.map (projBlockLM k e i)) α β * v β) a b) * y b := by
    rw [hy_sum (fun r s ↦ (∑ α : Fin q, ∑ β : Fin q, star (v' α) * X α β * v' β) r s)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 2
    simp only [CStarMatrix.sum_apply, CStarMatrix.map_apply]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hL a b α β
  rw [← hcomp_eq]
  exact hpos

/-- Completely positive compression onto the `i`-th diagonal matrix block. -/
noncomputable def projBlockCP {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
      (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ →CP
      CStarMatrix (Fin (k i)) (Fin (k i)) ℂ where
  toLinearMap := projBlockLM k e i
  map_cstarMatrix_nonneg' _ X hX := projBlockLM_cstarMatrix_nonneg k e i X hX

private lemma corner_cp_diff_norm_eq {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp_cent : StarProjection.IsCentralStarProjection p)
    (x : M) (y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) (v : H) :
    ‖(cornerLiftNonUnitalHom M hp y - p * x : M).1 v‖ =
      ‖((y - centralProjHom M hp_cent x :
          cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
        cornerSubspace p.1 →L[ℂ] cornerSubspace p.1)
        ((cornerSubspace p.1).orthogonalProjectionOnto v)‖ := by
  have hp_eq : (p * x).1 = liftCornerOp p.1 (centralProjHom M hp_cent x).1 := by
    change p.1 * x.1 = liftCornerOp p.1 (compressOp p.1 x.1)
    rw [liftCornerOp_compressOp (isStarProjection_coe hp)]
    have hcomm : p.1 * x.1 = x.1 * p.1 :=
      (congrArg Subtype.val (hp_cent.mul_comm x)).symm
    have hpp : p.1 * p.1 = p.1 := congrArg Subtype.val hp.isIdempotentElem.eq
    calc p.1 * x.1 = (p.1 * p.1) * x.1 := by rw [hpp]
      _ = p.1 * (p.1 * x.1) := mul_assoc _ _ _
      _ = p.1 * (x.1 * p.1) := by rw [hcomm]
      _ = p.1 * x.1 * p.1 := (mul_assoc _ _ _).symm
  have hsub : (cornerLiftNonUnitalHom M hp y - p * x : M).1 =
      liftCornerOp p.1 (y - centralProjHom M hp_cent x).1 := by
    calc liftCornerOp p.1 y.1 - (p * x).1
        = liftCornerOp p.1 y.1 +
            (-1 : ℂ) • liftCornerOp p.1 (centralProjHom M hp_cent x).1 := by
          rw [hp_eq, neg_one_smul, sub_eq_add_neg]
      _ = liftCornerOp p.1 (y.1 + (-1 : ℂ) • (centralProjHom M hp_cent x).1) := by
          rw [← liftCornerOp_smul, ← liftCornerOp_add]
      _ = liftCornerOp p.1 (y - centralProjHom M hp_cent x).1 := by
          rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [hsub]
  rfl

private noncomputable def vectorMatrixLM (M : VonNeumannAlgebra H) (u : H) :
    M →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ where
  toFun a := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ ⟪u, a.1 u⟫_ℂ)
  map_add' a b := by ext i j; simp
  map_smul' c a := by ext i j; simp

private lemma vectorMatrixLM_cstarMatrix_nonneg (M : VonNeumannAlgebra H) (u : H)
    {q : ℕ} (X : CStarMatrix (Fin q) (Fin q) M) (hX : 0 ≤ X) :
    0 ≤ X.map (vectorMatrixLM M u) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let c : Fin q → M := fun r ↦ (v r 0 0 * y 0) • (1 : M)
  have hXnn := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX c
  have hre_nn : 0 ≤ ⟪u, (∑ r : Fin q, ∑ s : Fin q, star (c r) * X r s * c s).1 u⟫_ℂ :=
    inner_nonneg_of_nonneg hXnn u
  have hcoe_sum :
      (∑ r : Fin q, ∑ s : Fin q, star (c r) * X r s * c s).1 =
        ∑ r : Fin q, ∑ s : Fin q, (star (c r) * X r s * c s).1 := by
    change M.toStarSubalgebra.subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ map_sum M.toStarSubalgebra.subtype _ _
  have hsum_eq :
      ⟪u, (∑ r : Fin q, ∑ s : Fin q, star (c r) * X r s * c s).1 u⟫_ℂ =
        ∑ r : Fin 1, ∑ s : Fin 1, star (y r) *
          ((∑ α : Fin q, ∑ β : Fin q,
            star (v α) * vectorMatrixLM M u (X α β) * v β) r s) * y s := by
    rw [hcoe_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hterm :
        (star (c α) * X α β * c β).1 =
          (star (v α 0 0 * y 0) * (v β 0 0 * y 0)) • (X α β).1 := by
      have hM : star (c α) * X α β * c β =
          (star (v α 0 0 * y 0) * (v β 0 0 * y 0)) • X α β := by
        dsimp only [c]
        simp only [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_smul]
        congr 1; ring
      simpa only [SetLike.val_smul] using congrArg Subtype.val hM
    have hinner_term :
        ⟪u, (star (c α) * X α β * c β).1 u⟫_ℂ =
          (star (v α 0 0 * y 0) * (v β 0 0 * y 0)) * ⟪u, (X α β).1 u⟫_ℂ := by
      rw [hterm, smul_apply, inner_smul_right]
    rw [hinner_term]
    simp only [vectorMatrixLM, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.sum_univ_one,
      star_mul]
    ring
  simp only [CStarMatrix.map_apply]
  rw [← hsum_eq]
  exact hre_nn

private noncomputable def vectorMatrixCP (M : VonNeumannAlgebra H) (u : H) :
    M →CP CStarMatrix (Fin 1) (Fin 1) ℂ where
  toLinearMap := vectorMatrixLM M u
  map_cstarMatrix_nonneg' _ X hX := vectorMatrixLM_cstarMatrix_nonneg M u X hX

private lemma exists_cp_sum_block_partial {M : VonNeumannAlgebra H} {m : ℕ}
    (b : Fin m → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M)
    (hφm_1 : ∀ i, (b i).2.1 1 = 1) (hψm_1 : ∀ i, (b i).2.2.1 1 = (b i).2.2.2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ 1 = 1 ∧ Ψ 1 = ∑ i : Fin m, (b i).2.2.2 ∧
      ∀ x : M, Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
  let k : Fin m → ℕ := fun i ↦ (b i).1
  let N := Fintype.card (Σ i : Fin m, Fin (k i))
  let e := Fintype.equivFin (Σ i : Fin m, Fin (k i))
  let Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ :=
    cpSum fun i ↦
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom (embedBlockHom k e i)).comp (b i).2.1
  let Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M :=
    cpSum fun i ↦ (b i).2.2.1.comp (projBlockCP k e i)
  have hΦ1 : Φ 1 = 1 := by
    ext r s
    change (∑ i : Fin m, embedBlockHom k e i ((b i).2.1 1)) r s =
      (1 : CStarMatrix (Fin N) (Fin N) ℂ) r s
    simp only [CStarMatrix.sum_apply, hφm_1]
    obtain ⟨⟨ir, ar⟩, rfl⟩ := e.surjective r
    obtain ⟨⟨is, as⟩, rfl⟩ := e.surjective s
    rw [Finset.sum_eq_single ir]
    · by_cases hri : ir = is
      · subst hri
        rw [embedBlockHom_apply_some_some, CStarMatrix.one_apply, CStarMatrix.one_apply]
        simp
      · rw [embedBlockHom_apply_ne_right k e hri _ _ as]
        have hne : e ⟨ir, ar⟩ ≠ e ⟨is, as⟩ :=
          fun h ↦ hri (congrArg Sigma.fst (e.injective h))
        rw [CStarMatrix.one_apply]; simp [hne]
    · intro j _ hjr
      rw [embedBlockHom_apply_ne_left k e hjr 1 ar _]
    · intro hir; exact absurd (Finset.mem_univ ir) hir
  have hΨ1 : Ψ 1 = ∑ i : Fin m, (b i).2.2.2 := by
    have hproj1 (i : Fin m) : projBlockCP k e i 1 = 1 := by
      ext a b'
      change (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e ⟨i, a⟩) (e ⟨i, b'⟩) =
        (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) a b'
      simp [CStarMatrix.one_apply]
    change ∑ i : Fin m, (b i).2.2.1 (projBlockCP k e i 1) = _
    simp only [hproj1, hψm_1]
  have hcomp (x : M) : Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
    change ∑ i : Fin m, (b i).2.2.1 (projBlockCP k e i (Φ x)) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext a b'
    change (∑ j : Fin m, embedBlockHom k e j ((b j).2.1 x)) (e ⟨i, a⟩) (e ⟨i, b'⟩) =
      ((b i).2.1 x) a b'
    simp only [CStarMatrix.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [embedBlockHom_apply_some_some]
    · intro j _ hji
      rw [embedBlockHom_apply_ne_left k e hji _ a _]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨N, Φ, Ψ, hΦ1, hΨ1, hcomp⟩

private lemma exists_cp_sum_block {M : VonNeumannAlgebra H} {m : ℕ}
    (b : Fin m → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M)
    (hpm_sum : ∑ i : Fin m, (b i).2.2.2 = 1)
    (hφm_1 : ∀ i, (b i).2.1 1 = 1) (hψm_1 : ∀ i, (b i).2.2.1 1 = (b i).2.2.2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x : M, Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
  obtain ⟨N, Φ, Ψ, hΦ1, hΨ1, hcomp⟩ := exists_cp_sum_block_partial b hφm_1 hψm_1
  have hΨ1' : Ψ 1 = 1 := hΨ1.trans hpm_sum
  have hΦc : Φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΦ1]
    exact norm_one_cstarMatrix_le N
  have hΨc : Ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΨ1']
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  exact ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1', hcomp⟩

private lemma exists_cp_sum_block_two {M : VonNeumannAlgebra H}
    {k₁ k₂ : ℕ}
    (φ₁ : M →CP CStarMatrix (Fin k₁) (Fin k₁) ℂ)
    (ψ₁ : CStarMatrix (Fin k₁) (Fin k₁) ℂ →CP M) (p₁ : M)
    (φ₂ : M →CP CStarMatrix (Fin k₂) (Fin k₂) ℂ)
    (ψ₂ : CStarMatrix (Fin k₂) (Fin k₂) ℂ →CP M) (p₂ : M)
    (hsum : p₁ + p₂ = 1) (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1)
    (hψ₁ : ψ₁ 1 = p₁) (hψ₂ : ψ₂ 1 = p₂) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x : M, Ψ (Φ x) = ψ₁ (φ₁ x) + ψ₂ (φ₂ x) := by
  let b : Fin 2 → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M
    | ⟨0, _⟩ => ⟨k₁, φ₁, ψ₁, p₁⟩
    | ⟨1, _⟩ => ⟨k₂, φ₂, ψ₂, p₂⟩
  have hsum' : ∑ i : Fin 2, (b i).2.2.2 = 1 := by
    rw [Fin.sum_univ_two]; exact hsum
  have hφ' : ∀ i : Fin 2, (b i).2.1 1 = 1 := fun i ↦ by
    fin_cases i
    · exact hφ₁
    · exact hφ₂
  have hψ' : ∀ i : Fin 2, (b i).2.2.1 1 = (b i).2.2.2 := fun i ↦ by
    fin_cases i
    · exact hψ₁
    · exact hψ₂
  obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp⟩ := exists_cp_sum_block b hsum' hφ' hψ'
  refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x ↦ ?_⟩
  rw [hcomp x, Fin.sum_univ_two]

private lemma central_proj_partition_rest_step {M : VonNeumannAlgebra H}
    (F : Finset M) (V : Finset H) {ε δ : ℝ} (_hε : 0 < ε) (R : ℕ)
    (p : Fin R → M) (p_rest : M) (hsum_id : (∑ n : Fin R, p n) + p_rest = 1)
    (hrest_proj : IsStarProjection p_rest)
    (hrest_cent : StarProjection.IsCentralStarProjection p_rest) (hrest0 : p_rest ≠ 0)
    (kc : Fin R → ℕ)
    (φ_n : ∀ n : Fin R, M →CP CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ)
    (ψ_n : ∀ n : Fin R, CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ →CP M)
    (hφ_n_1 : ∀ n, φ_n n 1 = 1) (hψ_n_1 : ∀ n, ψ_n n 1 = p n)
    (hRδ : (R : ℝ) * δ < ε / 2)
    (hterm_n : ∀ (n : Fin R) (x : M), x ∈ F → ∀ v ∈ V,
      ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v‖ < δ)
    (hR_tail : ∀ v ∈ V,
      ‖p_rest.1 v‖ * (2 * (1 + ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖)) < ε / 2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x ∈ F, ∀ v ∈ V,
        ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε := by
  classical
  set C : ℝ := 1 + ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : H, p_rest.1 w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrest0 (Subtype.ext (ContinuousLinearMap.ext hall))
  let u₀ : H := ((‖p_rest.1 w₀‖⁻¹ : ℝ) : ℂ) • p_rest.1 w₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let φ_rest : M →CP CStarMatrix (Fin 1) (Fin 1) ℂ := vectorMatrixCP M u₀
  let ψ_restHom : CStarMatrix (Fin 1) (Fin 1) ℂ →⋆ₙₐ[ℂ] M :=
    { toFun := fun B ↦ (B 0 0) • p_rest
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [add_smul]
      map_smul' := fun c A ↦ by simp [smul_smul]
      map_mul' := fun A B ↦ by
        simp only [CStarMatrix.mul_apply, Fin.sum_univ_one, smul_mul_smul_comm,
          hrest_proj.isIdempotentElem.eq]
      map_star' := fun A ↦ by
        simp only [CStarMatrix.star_apply, star_smul, hrest_proj.isSelfAdjoint.star_eq] }
  let ψ_rest : CStarMatrix (Fin 1) (Fin 1) ℂ →CP M :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom ψ_restHom
  have hφ_rest_1 : φ_rest 1 = 1 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    change ⟪u₀, (1 : H →L[ℂ] H) u₀⟫_ℂ = (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
    simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
  have hψ_rest_1 : ψ_rest 1 = p_rest := by
    change ((1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0) • p_rest = p_rest
    simp
  let termCP_cast (n : Fin R) : Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M :=
    ⟨kc n, φ_n n, ψ_n n, p n⟩
  obtain ⟨N₁, Φ₁, Ψ₁, hΦ₁1, hΨ₁1, hcomp₁⟩ :=
    exists_cp_sum_block_partial termCP_cast hφ_n_1 hψ_n_1
  have hΨ₁1' : Ψ₁ 1 = ∑ n : Fin R, p n := hΨ₁1
  obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp₂⟩ :=
    exists_cp_sum_block_two Φ₁ Ψ₁ (∑ n : Fin R, p n) φ_rest ψ_rest p_rest
      hsum_id hΦ₁1 hφ_rest_1 hΨ₁1' hψ_rest_1
  have hcomp_split (x : M) :
      Ψ (Φ x) = (∑ n : Fin R, ψ_n n (φ_n n x)) + ψ_rest (φ_rest x) := by
    rw [hcomp₂ x, hcomp₁ x]
  refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x hx v hv ↦ ?_⟩
  have hdiff : ((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v =
      (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v) +
        ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) v := by
    have h1 : Ψ (Φ x) - x =
        (∑ n : Fin R, (ψ_n n (φ_n n x) - p n * x)) +
          (ψ_rest (φ_rest x) - p_rest * x) := by
      calc Ψ (Φ x) - x
          = ((∑ n : Fin R, ψ_n n (φ_n n x)) + ψ_rest (φ_rest x)) -
              ((∑ n : Fin R, p n) + p_rest) * x :=
            congrArg₂ (· - ·) (hcomp_split x) (by rw [hsum_id, one_mul])
        _ = (∑ n : Fin R, (ψ_n n (φ_n n x) - p n * x)) +
              (ψ_rest (φ_rest x) - p_rest * x) := by
            rw [add_mul, Finset.sum_mul, Finset.sum_sub_distrib]
            abel
    have h2 : (Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H) =
        (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1)) +
          ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) := by
      have hm := congrArg M.toStarSubalgebra.subtype h1
      rw [map_sub M.toStarSubalgebra.subtype (Ψ (Φ x)) x,
        map_add M.toStarSubalgebra.subtype,
        map_sum M.toStarSubalgebra.subtype] at hm
      exact hm.trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun n _ ↦ map_sub M.toStarSubalgebra.subtype _ _)
        (map_sub M.toStarSubalgebra.subtype _ _))
    have h3 := DFunLike.congr_fun h2 v
    simpa only [add_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_sum, Finset.sum_apply] using h3
  have hrest_lt : ‖((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) v‖ < ε / 2 := by
    have hsub_eq : ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) v =
        ⟪u₀, x.1 u₀⟫_ℂ • (p_rest.1 v) - x.1 (p_rest.1 v) := by
      have hcomm : (p_rest * x).1 = x.1 * p_rest.1 :=
        (congrArg Subtype.val (hrest_cent.mul_comm x)).symm
      change ((⟪u₀, x.1 u₀⟫_ℂ • p_rest).1 - (p_rest * x).1) v = _
      rw [hcomm]
      rfl
    have hnorm_in : ‖⟪u₀, x.1 u₀⟫_ℂ‖ ≤ ‖x.1‖ := by
      calc ‖⟪u₀, x.1 u₀⟫_ℂ‖
          ≤ ‖u₀‖ * ‖x.1 u₀‖ := norm_inner_le_norm u₀ (x.1 u₀)
        _ = ‖x.1 u₀‖ := by rw [hu₀_norm, one_mul]
        _ ≤ ‖x.1‖ * ‖u₀‖ := (x.1).le_opNorm u₀
        _ = ‖x.1‖ := by rw [hu₀_norm, mul_one]
    have hnorm_x : ‖x.1‖ ≤ C := by
      have hx_le : ‖x.1‖ ≤ ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖ :=
        Finset.single_le_sum (f := fun y : M ↦ ‖(y : H →L[ℂ] H)‖)
          (fun y _ ↦ norm_nonneg _) hx
      dsimp only [C]; linarith
    calc ‖((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) v‖
        = ‖⟪u₀, x.1 u₀⟫_ℂ • (p_rest.1 v) - x.1 (p_rest.1 v)‖ := by rw [hsub_eq]
      _ ≤ ‖⟪u₀, x.1 u₀⟫_ℂ • (p_rest.1 v)‖ + ‖x.1 (p_rest.1 v)‖ :=
          norm_sub_le _ _
      _ ≤ ‖⟪u₀, x.1 u₀⟫_ℂ‖ * ‖p_rest.1 v‖ + ‖x.1‖ * ‖p_rest.1 v‖ := by
          rw [norm_smul]
          exact add_le_add_right ((x.1).le_opNorm (p_rest.1 v)) _
      _ ≤ (2 * C) * ‖p_rest.1 v‖ := by
          have hnn := norm_nonneg (p_rest.1 v)
          nlinarith
      _ = ‖p_rest.1 v‖ * (2 * C) := mul_comm _ _
      _ < ε / 2 := hR_tail v hv
  have hsum_le :
      ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v‖ ≤
        (R : ℝ) * δ := by
    calc ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v‖
        ≤ ∑ n : Fin R, ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin R, δ := Finset.sum_le_sum fun n _ ↦ (hterm_n n x hx v hv).le
      _ = (R : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε
  rw [hdiff]
  have htri := norm_add_le
    (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).1) v)
    (((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).1) v)
  linarith [htri, hsum_le, hrest_lt, hRδ]

/-- Central-partition permanence for `HasStrongCPAP` on any complex Hilbert space. -/
theorem hasStrongCPAP_of_central_proj_partition {M : VonNeumannAlgebra H}
    (p : ℕ → M) (hp : ∀ n, IsStarProjection (p n))
    (hp_comm : ∀ n, (p n : H →L[ℂ] H) ∈ M.commutant)
    (horth : Pairwise fun i j ↦ p i * p j = 0) (hsup : projSupFamily p = 1)
    (hcpap : ∀ n,
      (cornerVonNeumannAlgebra M (p n).2 (isStarProjection_coe (hp n))).HasStrongCPAP) :
    M.HasStrongCPAP := by
  classical
  have hp_cent : ∀ n, StarProjection.IsCentralStarProjection (p n) := fun n ↦
    ⟨hp n, fun a ↦ Subtype.ext (mem_commutant_iff.mp (hp_comm n) a.1 a.2)⟩
  intro F V ε hε
  set C : ℝ := 1 + ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C]; linarith
  have hev_v : ∀ v ∈ V, ∀ᶠ R : ℕ in atTop,
      ‖v - ∑ n ∈ Finset.range R, (p n).1 v‖ * (2 * C) < ε / 2 := fun v _ ↦ by
    have hhas := projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth v
    rw [hsup] at hhas
    change HasSum (fun n ↦ (p n).1 v) v at hhas
    have hlim :
        Tendsto (fun R : ℕ ↦ ‖v - ∑ n ∈ Finset.range R, (p n).1 v‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hhas.tendsto_sum_nat)
    have hmul : Tendsto (fun R : ℕ ↦
        ‖v - ∑ n ∈ Finset.range R, (p n).1 v‖ * (2 * C)) atTop (𝓝 0) := by
      simpa using hlim.mul_const (2 * C)
    exact hmul.eventually (gt_mem_nhds (half_pos hε))
  have hev_all : ∀ᶠ R : ℕ in atTop, ∀ v ∈ V,
      ‖v - ∑ n ∈ Finset.range R, (p n).1 v‖ * (2 * C) < ε / 2 := by
    induction V using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    | insert v₀ s _ ih =>
      have hv₀ := hev_v v₀ (Finset.mem_insert_self v₀ s)
      have hs := ih fun v hv ↦ hev_v v (Finset.mem_insert_of_mem hv)
      exact (hv₀.and hs).mono fun R ⟨hR0, hRs⟩ v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hR0
        · exact hRs v hv'
  obtain ⟨R, hR_tail⟩ := hev_all.exists
  let p_rest : M := 1 - ∑ n : Fin R, p n
  have hfin_proj : IsStarProjection (∑ n : Fin R, p n) :=
    isStarProjection_finset_sum Finset.univ (fun n : Fin R ↦ p n)
      (fun n _ ↦ hp n.1) (fun i _ j _ hij ↦ horth (Fin.val_ne_of_ne hij))
  have hrest_proj : IsStarProjection p_rest := hfin_proj.one_sub
  have hrest_cent : StarProjection.IsCentralStarProjection p_rest :=
    ⟨hrest_proj, fun a ↦ by
      dsimp only [p_rest]
      rw [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ (hp_cent n.1).mul_comm a⟩
  have hsum_range_eq : (∑ n ∈ Finset.range R, (p n).1) = (∑ n : Fin R, p n).1 := by
    have h1 : (∑ n ∈ Finset.range R, p n) = ∑ n : Fin R, p n :=
      (Fin.sum_univ_eq_sum_range p R).symm
    have h2 := congrArg (fun x : M ↦ x.1) h1
    change M.toStarSubalgebra.subtype (∑ n ∈ Finset.range R, p n) =
      M.toStarSubalgebra.subtype (∑ n : Fin R, p n) at h2
    simpa [map_sum] using h2
  set δ : ℝ := ε / (2 * ((R : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hcorner : ∀ n : Fin R,
      ∃ (k : ℕ)
        (φ : cornerVonNeumannAlgebra M (p n.1).2 (isStarProjection_coe (hp n.1)) →CP
          CStarMatrix (Fin k) (Fin k) ℂ)
        (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP
          cornerVonNeumannAlgebra M (p n.1).2 (isStarProjection_coe (hp n.1))),
        φ.IsContractive ∧ ψ.IsContractive ∧ φ 1 = 1 ∧ ψ 1 = 1 ∧
        ∀ x ∈ F.image (centralProjHom M (hp_cent n.1)),
          ∀ w ∈ V.image (fun v ↦ (cornerSubspace (p n.1).1).orthogonalProjectionOnto v),
            ‖((ψ (φ x) : cornerSubspace (p n.1).1 →L[ℂ] cornerSubspace (p n.1).1) -
              (x : cornerSubspace (p n.1).1 →L[ℂ] cornerSubspace (p n.1).1)) w‖ < δ :=
    fun n ↦ hcpap n.1 (F.image (centralProjHom M (hp_cent n.1)))
      (V.image fun v ↦ (cornerSubspace (p n.1).1).orthogonalProjectionOnto v) hδ
  choose kc φc ψc hφc_c hψc_c hφc_1 hψc_1 happrox_c using hcorner
  let φ_n (n : Fin R) : M →CP CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ :=
    (φc n).comp (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (centralProjHom M (hp_cent n.1)).toNonUnitalStarAlgHom)
  let ψ_n (n : Fin R) : CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ →CP M :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (cornerLiftNonUnitalHom M (hp n.1))).comp (ψc n)
  have hφ_n_1 (n : Fin R) : φ_n n 1 = 1 := by
    change φc n (centralProjHom M (hp_cent n.1) 1) = 1
    rw [map_one, hφc_1 n]
  have hψ_n_1 (n : Fin R) : ψ_n n 1 = p n.1 := by
    change cornerLiftNonUnitalHom M (hp n.1) (ψc n 1) = p n.1
    rw [hψc_1 n]
    exact Subtype.ext (liftCornerOp_one (isStarProjection_coe (hp n.1)))
  have hterm_n (n : Fin R) (x : M) (hx : x ∈ F) (v : H) (hv : v ∈ V) :
      ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.1 * x).1) v‖ < δ := by
    change ‖(cornerLiftNonUnitalHom M (hp n.1)
      (ψc n (φc n (centralProjHom M (hp_cent n.1) x))) - p n.1 * x : M).1 v‖ < δ
    rw [corner_cp_diff_norm_eq (hp n.1) (hp_cent n.1) x _ v]
    exact happrox_c n _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
      (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  by_cases hrest0 : p_rest = 0
  · have hpm_sum : ∑ n : Fin R, p n.1 = 1 := by
      have hsub0 : (1 : M) - ∑ n : Fin R, p n.1 = 0 := hrest0
      exact (sub_eq_zero.mp hsub0).symm
    let b₀ (n : Fin R) : Σ k : ℕ,
        (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
        (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M :=
      ⟨kc n, φ_n n, ψ_n n, p n.1⟩
    obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp⟩ :=
      exists_cp_sum_block b₀ hpm_sum hφ_n_1 hψ_n_1
    refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x hx v hv ↦ ?_⟩
    have hdiff : ((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v =
        ∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.1 * x).1) v := by
      have h1 : Ψ (Φ x) - x = ∑ n : Fin R, (ψ_n n (φ_n n x) - p n.1 * x) := by
        rw [hcomp x, Finset.sum_sub_distrib, ← Finset.sum_mul, hpm_sum, one_mul]
      have h2 : (Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H) =
          ∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.1 * x).1) :=
        (map_sub M.toStarSubalgebra.subtype (Ψ (Φ x)) x).symm.trans
          ((congrArg M.toStarSubalgebra.subtype h1).trans
            (map_sum M.toStarSubalgebra.subtype _ _))
      have h3 := DFunLike.congr_fun h2 v
      simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply] using h3
    change ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε
    rw [hdiff]
    calc ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.1 * x).1) v‖
        ≤ ∑ n : Fin R, ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.1 * x).1) v‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin R, δ :=
          Finset.sum_le_sum fun n _ ↦ (hterm_n n x hx v hv).le
      _ = (R : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε := by
          dsimp only [δ]
          have hden : 0 < (2 * ((R : ℝ) + 1)) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith [hε]
  · have hRδ : (R : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hden : 0 < (2 * ((R : ℝ) + 1)) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [hε]
    refine central_proj_partition_rest_step F V hε R (fun n ↦ p n.1) p_rest
      (add_sub_cancel (∑ n : Fin R, p n.1) 1) hrest_proj hrest_cent hrest0
      kc φ_n ψ_n hφ_n_1 hψ_n_1 hRδ hterm_n fun v hv ↦ ?_
    have hprest_v : p_rest.1 v = v - ∑ n ∈ Finset.range R, (p n).1 v := by
      dsimp only [p_rest]
      rw [Subalgebra.coe_sub, OneMemClass.coe_one, ← hsum_range_eq]
      simp [sub_apply, sum_apply]
    simpa [hprest_v, C] using hR_tail v hv

private lemma central_proj_isCentral_of_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    (z : ι → M) (hz : ∀ i, StarProjection.IsCentralStarProjection (z i)) :
    StarProjection.IsCentralStarProjection (projSupFamily z) := by
  refine ⟨isStarProjection_projSupFamily z, fun a ↦ Subtype.ext ?_⟩
  have hP_proj := isStarProjection_projSupFamily z
  have ha_comm : ∀ i, (z i : H →L[ℂ] H) * a.1 = a.1 * (z i : H →L[ℂ] H) :=
    fun i ↦ (congrArg Subtype.val ((hz i).mul_comm a)).symm
  let U : Submodule ℂ H :=
    (⨆ i, (z i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hinv : U ≤ U.comap a.1.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage a.1.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage a.1.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change a.1 ((z i : H →L[ℂ] H) y) ∈ U
    rw [← mul_apply_eq_comp, ← ha_comm i, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨a.1 y, rfl⟩
  have hinv_star : U ≤ U.comap (star a).1.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage (star a).1.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_
      (hU_closed.preimage (star a).1.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change (star a).1 ((z i : H →L[ℂ] H) y) ∈ U
    have hsa_comm : (z i).1 * (star a).1 = (star a).1 * (z i).1 :=
      (congrArg Subtype.val ((hz i).mul_comm (star a))).symm
    rw [← mul_apply_eq_comp, ← hsa_comm, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨(star a).1 y, rfl⟩
  have hP_eq : (projSupFamily z : H →L[ℂ] H) = U.starProjection := rfl
  have hPa : (projSupFamily z : H →L[ℂ] H) * a.1 * (projSupFamily z : H →L[ℂ] H) =
      a.1 * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : a.1 (U.starProjection x) ∈ U := hinv hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have hPsa : (projSupFamily z : H →L[ℂ] H) * (star a).1 * (projSupFamily z : H →L[ℂ] H) =
      (star a).1 * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : (star a).1 (U.starProjection x) ∈ U := hinv_star hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have haP : (projSupFamily z : H →L[ℂ] H) * a.1 =
      (projSupFamily z : H →L[ℂ] H) * a.1 * (projSupFamily z : H →L[ℂ] H) := by
    have hst := congrArg star hPsa
    have hPsa_eq : star (projSupFamily z : H →L[ℂ] H) = (projSupFamily z : H →L[ℂ] H) :=
      (isStarProjection_coe hP_proj).isSelfAdjoint.star_eq
    simpa [star_mul, hPsa_eq, mul_assoc] using hst.symm
  exact (haP.trans hPa).symm

private lemma hasStrongCPAP_corner_of_eq {M : VonNeumannAlgebra H} {a b : M}
    (ha : IsStarProjection a) (hb : IsStarProjection b) (hab : a = b)
    (hcp : (cornerVonNeumannAlgebra M a.2 (isStarProjection_coe ha)).HasStrongCPAP) :
    (cornerVonNeumannAlgebra M b.2 (isStarProjection_coe hb)).HasStrongCPAP := by
  subst hab
  exact hcp

/-- **Zorn central exhaustion principle for `HasStrongCPAP`**: if every nonzero central corner of
a separable von Neumann algebra `M` contains a further nonzero central corner satisfying
`HasStrongCPAP`, then `M` itself satisfies `HasStrongCPAP`. -/
theorem hasStrongCPAP_of_forall_corner_exists_central [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hstep : ∀ z : M, z ≠ 0 → StarProjection.IsCentralStarProjection z →
      ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
        w ≠ 0 ∧ StarProjection.ProjLe w z ∧
        (cornerVonNeumannAlgebra M w.2 (isStarProjection_coe hw.isStarProjection)).HasStrongCPAP) :
    M.HasStrongCPAP := by
  classical
  let P : Set (Set M) := {S |
    (∀ z ∈ S, ∃ hz : StarProjection.IsCentralStarProjection z, z ≠ 0 ∧
      (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.isStarProjection)).HasStrongCPAP) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h ha) hb hne) (fun h ↦ (hc hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let supS : M := projSupFamily (fun x : S ↦ x.1)
  have hS_cent : ∀ x : S, StarProjection.IsCentralStarProjection x.1 :=
    fun x ↦ (hSP.1 x.1 x.2).choose
  have hS_proj : ∀ x : S, IsStarProjection x.1 := fun x ↦ (hS_cent x).isStarProjection
  have hsup_cent : StarProjection.IsCentralStarProjection supS :=
    central_proj_isCentral_of_projSupFamily (fun x : S ↦ x.1) hS_cent
  have hsup_eq_one : supS = 1 := by
    by_contra hne
    let rem : M := 1 - supS
    have hrem_cent : StarProjection.IsCentralStarProjection rem :=
      ⟨hsup_cent.isStarProjection.one_sub, fun a ↦ by
        rw [sub_mul, mul_sub, one_mul, mul_one, hsup_cent.mul_comm a]⟩
    have hrem_ne : rem ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    obtain ⟨w, hw_cent, hw_ne, hw_le, hw_cp⟩ := hstep rem hrem_ne hrem_cent
    have hw_orth : ∀ s ∈ S, w * s = 0 ∧ s * w = 0 := fun s hs ↦ by
      have hs_le : StarProjection.ProjLe s supS :=
        projLe_projSupFamily (fun x : S ↦ x.1) hS_proj ⟨s, hs⟩
      have hws : w * s = 0 := calc
        w * s = (w * rem) * s := by rw [hw_le.mul_eq]
        _ = w * ((1 - supS) * s) := mul_assoc w rem s
        _ = w * ((1 - supS) * (supS * s)) := by
            rw [hs_le.mul_eq_right (hS_proj ⟨s, hs⟩) hsup_cent.isStarProjection]
        _ = 0 := by
            rw [← mul_assoc (1 - supS), sub_mul, one_mul,
              hsup_cent.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
      exact ⟨hws, (hw_cent.mul_comm s).trans hws⟩
    have hw_not_mem : w ∉ S := fun hwS ↦ hw_ne <| by
      have h1 := (hw_orth w hwS).1
      rwa [hw_cent.isStarProjection.isIdempotentElem.eq] at h1
    have hS'_mem : insert w S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hw_cent, hw_ne, hw_cp⟩
        · exact hSP.1 z hz
      · intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (hw_orth b hb).1
        · exact (hw_orth a ha).2
        · exact hSP.2 ha hb hab
    have hsub : insert w S ⊆ S := hSmax hS'_mem (Set.subset_insert w S)
    exact hw_not_mem (hsub (Set.mem_insert w S))
  have hS_cnt : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun z hz ↦ ⟨(hSP.1 z hz).choose.isStarProjection, (hSP.1 z hz).choose_spec.1⟩) hSP.2
  have _ : Countable S := hS_cnt.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let z : ℕ → M := fun n ↦ if h : ∃ x : S, f x = n then h.choose.1 else 0
  have hz_cent : ∀ n, StarProjection.IsCentralStarProjection (z n) := fun n ↦ by
    dsimp only [z]; split_ifs with h
    · exact hS_cent h.choose
    · exact ⟨IsStarProjection.zero M, fun a ↦ by simp⟩
  have hz_proj : ∀ n, IsStarProjection (z n) := fun n ↦ (hz_cent n).isStarProjection
  have hz_orth : Pairwise fun i j ↦ z i * z j = 0 := fun i j hij ↦ by
    dsimp only [z]
    split_ifs with hi hj
    · have hne : hi.choose ≠ hj.choose := fun heq ↦ hij <| by
        rw [← hi.choose_spec, ← hj.choose_spec, heq]
      exact hSP.2 hi.choose.2 hj.choose.2 (Subtype.coe_ne_coe.mpr hne)
    · simp
    · simp
    · simp
  have hz_cp : ∀ n,
      (cornerVonNeumannAlgebra M (z n).2 (isStarProjection_coe (hz_proj n))).HasStrongCPAP :=
    fun n ↦ by
      by_cases h : ∃ x : S, f x = n
      · have hzn : h.choose.1 = z n := by dsimp only [z]; simp [h]
        exact hasStrongCPAP_corner_of_eq (hS_proj h.choose) (hz_proj n) hzn
          (hSP.1 h.choose.1 h.choose.2).choose_spec.2
      · have hzn : (0 : M) = z n := by dsimp only [z]; simp [h]
        have hsub0 : Subsingleton (cornerSubspace (0 : M).1) :=
          ⟨fun a b ↦ Subtype.ext <| by
            have ha0 : (0 : H →L[ℂ] H) a.1 = a.1 := mem_cornerSubspace_iff.mp a.2
            have hb0 : (0 : H →L[ℂ] H) b.1 = b.1 := mem_cornerSubspace_iff.mp b.2
            rw [zero_apply] at ha0 hb0
            exact ha0.symm.trans hb0⟩
        exact hasStrongCPAP_corner_of_eq (.zero M) (hz_proj n) hzn
          (HasStrongCPAP.of_subsingleton _)
  have hz_sup : projSupFamily z = 1 := by
    have h1 : StarProjection.ProjLe supS (projSupFamily z) := by
      refine projSupFamily_projLe hS_proj (isStarProjection_projSupFamily z) fun x ↦ ?_
      have hx_eq : z (f x) = x.1 := by
        dsimp only [z]; split_ifs with hex
        · exact congrArg Subtype.val (hf hex.choose_spec)
        · exact absurd ⟨x, rfl⟩ hex
      rw [← hx_eq]
      exact projLe_projSupFamily z hz_proj (f x)
    have h2 : StarProjection.ProjLe (projSupFamily z) 1 := StarProjection.projLe_one_right _
    rw [hsup_eq_one] at h1
    exact (h1.antisymm (.one M) (isStarProjection_projSupFamily z) h2).symm
  exact hasStrongCPAP_of_central_proj_partition z hz_proj
    (fun n ↦ mem_commutant_iff.mpr fun a ha ↦
      congrArg Subtype.val ((hz_cent n).mul_comm ⟨a, ha⟩))
    (fun {i j} hij ↦ hz_orth hij) hz_sup hz_cp

end CentralPartitionCPAP

end VonNeumannAlgebra

