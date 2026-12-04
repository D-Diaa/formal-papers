/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddSingle

/-!
# Full Spinor Tensor-Power Braiding for $U_q(\mathfrak{so}_{2r+1})$

This file constructs the full grid braiding `spinorPowBraid a b` between
`SoOddQMod.spinorPow r R s a` and `SoOddQMod.spinorPow r R s b` over any commutative ring `R`
and any unit `s : Rˣ`, and proves invertibility, base change, exact highest-weight action,
`soOddRhoLevel`-triangularity, both hexagon axioms, and naturality in both arguments.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 3. Full Spinor Tensor-Power Braiding `spinorPowBraid` -/

section GridBraiding

private lemma perm_mul_left_apply {α β γ : Type*} [Fintype α] [DecidableEq β]
    {R : Type*} [CommRing R] (e : α ≃ β)
    (P : Matrix β α R) (A : Matrix α γ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (y : β) (x : γ) :
    (P * A) y x = A (e.symm y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [hP]
  · intro z _ hz
    have hne : y ≠ e z := fun h ↦ hz (e.injective (by simp [h]))
    simp [hP, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mul_perm_right_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    {R : Type*} [CommRing R] (e : γ ≃ β)
    (A : Matrix α β R) (P : Matrix β γ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (y : α) (x : γ) :
    (A * P) y x = A y (e x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [hP]
  · intro z _ hz; simp [hP, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma kronecker_perm_left {α₁ α₂ β : Type*} [DecidableEq α₁] [DecidableEq β]
    {R : Type*} [CommRing R] (e : α₂ ≃ α₁) (P : Matrix α₁ α₂ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (p : α₁ × β) (q : α₂ × β) :
    (P ⊗ₖ (1 : Matrix β β R)) p q =
      if p = (Equiv.prodCongr e (Equiv.refl β)) q then 1 else 0 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [Matrix.kroneckerMap_apply, hP, Matrix.one_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h1 : p1 = e q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]

private lemma kronecker_perm_right {α β₁ β₂ : Type*} [DecidableEq α] [DecidableEq β₁]
    {R : Type*} [CommRing R] (e : β₂ ≃ β₁) (P : Matrix β₁ β₂ R)
    (hP : ∀ y x, P y x = if y = e x then 1 else 0) (p : α × β₁) (q : α × β₂) :
    ((1 : Matrix α α R) ⊗ₖ P) p q =
      if p = (Equiv.prodCongr (Equiv.refl α) e) q then 1 else 0 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [Matrix.kroneckerMap_apply, hP, Matrix.one_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = e q2 <;> simp [h1, h2]

/-- Split off the last spinor factor:
$S^{\otimes(b+1)} \xrightarrow{\sim} S^{\otimes b} \otimes S$. -/
def splitLast (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (b + 1))
      ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinor r R s)) :=
  (SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
    (spinorPowAddIsoInv r R s b 1)

/-- Join a trailing spinor factor:
$S^{\otimes b} \otimes S \xrightarrow{\sim} S^{\otimes(b+1)}$. -/
def joinLast (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinor r R s))
      (SoOddQMod.spinorPow r R s (b + 1)) :=
  (spinorPowAddIso r R s b 1).comp
    (SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIsoInv r R s))

private lemma splitLast_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ)
    (y : (Fin b → Fin r → Bool) × (Fin r → Bool)) (x : Fin (b + 1) → Fin r → Bool) :
    (splitLast r R s b).toMatrix y x = if y = finSnocEquiv b _ x then 1 else 0 := by
  rcases y with ⟨y1, y2⟩
  unfold splitLast
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [mul_perm_right_apply (finAppendEquiv b 1 _).symm _ _ (spinorPowAddIsoInv_toMatrix r R s b 1)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIso_toMatrix,
    finAppendEquiv_symm_apply, finSnocEquiv_apply, Prod.mk.injEq]
  have h1 : (fun j : Fin b ↦ x (Fin.castAdd 1 j)) = fun j ↦ x j.castSucc := rfl
  have h2 : x (Fin.natAdd b 0) = x (Fin.last b) := congrArg x (Fin.ext (Nat.add_zero b))
  rw [h1, h2]
  by_cases ha : y1 = fun j ↦ x j.castSucc <;> by_cases hb : y2 = x (Fin.last b) <;> simp [ha, hb]

private lemma joinLast_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ)
    (y : Fin (b + 1) → Fin r → Bool) (x : (Fin b → Fin r → Bool) × (Fin r → Bool)) :
    (joinLast r R s b).toMatrix y x = if y = (finSnocEquiv b _).symm x then 1 else 0 := by
  unfold joinLast
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_left_apply (finAppendEquiv b 1 _) _ _ (spinorPowAddIso_toMatrix r R s b 1)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIsoInv_toMatrix,
    finAppendEquiv_symm_apply, finSnocEquiv_symm_apply]
  have h1 : (fun j : Fin b ↦ y (Fin.castAdd 1 j)) = x.1 ∧
      (fun j : Fin 1 ↦ y (Fin.natAdd b j)) =
        (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm x.2 ↔
      y = Fin.snoc x.1 x.2 := by
    constructor
    · rintro ⟨ha, hb⟩
      ext j a
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have h0 := congrFun (congrFun hb 0) a
        simpa [show Fin.natAdd b 0 = Fin.last b from Fin.ext (Nat.add_zero b)] using h0
      · have hk := congrFun (congrFun ha k) a
        rw [Fin.snoc_castSucc, show k.castSucc = Fin.castAdd 1 k from Fin.ext rfl]
        exact hk
    · intro hy; subst hy
      refine ⟨by ext j a; rw [show Fin.castAdd 1 j = j.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc],
        by ext j a; simp [Subsingleton.elim j 0,
          show Fin.natAdd b 0 = Fin.last b from Fin.ext (Nat.add_zero b)]⟩
  by_cases h : y = Fin.snoc x.1 x.2
  · have hm := h1.mpr h
    rw [hm.1, hm.2, h]
    simp
  · by_cases ha : (fun j : Fin b ↦ y (Fin.castAdd 1 j)) = x.1
    · have hb : (fun j : Fin 1 ↦ y (Fin.natAdd b j)) ≠
          (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm x.2 := fun hb ↦ h (h1.mp ⟨ha, hb⟩)
      simp only [h, ha, hb, ↓reduceIte, mul_zero]
    · simp only [h, ha, ↓reduceIte, zero_mul]

private lemma joinLast_comp_splitLast (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ) :
    (joinLast r R s b).comp (splitLast r R s b) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s (b + 1)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_left_apply (finSnocEquiv b _).symm _ _ (joinLast_toMatrix r R s b),
    splitLast_toMatrix, Matrix.one_apply]
  simp only [Equiv.symm_symm, (finSnocEquiv b _).injective.eq_iff]

private lemma splitLast_comp_joinLast (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ) :
    (splitLast r R s b).comp (joinLast r R s b) =
      SoOddQHom.id ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinor r R s)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_left_apply (finSnocEquiv b _) _ _ (splitLast_toMatrix r R s b),
    joinLast_toMatrix, Matrix.one_apply]
  simp only [(finSnocEquiv b _).symm.injective.eq_iff]

/-- Swap isomorphism $S^{\otimes a} \otimes S^{\otimes 0} \xrightarrow{\sim} S^{\otimes 0} \otimes
S^{\otimes a}$. -/
def swapZeroRight (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s 0))
      ((SoOddQMod.spinorPow r R s 0).tensor (SoOddQMod.spinorPow r R s a)) :=
  SoOddQHom.ofEquiv (Equiv.prodComm _ _)
    (fun p ↦ by simp only [SoOddQMod.tensor_wt, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, add_comm])
    (fun i y x ↦ by
      have h2 : y.2 = x.2 := Subsingleton.elim y.2 x.2
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.tensor_eOp_apply,
        SoOddQMod.spinorPow_zero_eOp, Matrix.zero_apply, zero_mul, zero_add, h2]
      have hk : (SoOddQMod.spinorPow r R s 0).kOp i x.2 x.2 = 1 := by
        rw [SoOddQMod.kOp_apply, SoOddQMod.spinorPow_wt]; simp
      simp [hk])
    (fun i y x ↦ by
      have h2 : y.2 = x.2 := Subsingleton.elim y.2 x.2
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.tensor_fOp_apply,
        SoOddQMod.spinorPow_zero_fOp, Matrix.zero_apply, zero_mul, mul_zero, zero_add, add_zero, h2]
      have hk : (SoOddQMod.spinorPow r R s 0).kInvOp i x.2 x.2 = 1 := by
        rw [SoOddQMod.kInvOp_apply, SoOddQMod.spinorPow_wt]; simp
      simp [hk])

/-- Swap isomorphism $S^{\otimes 0} \otimes S^{\otimes a} \xrightarrow{\sim} S^{\otimes a} \otimes
S^{\otimes 0}$. -/
def swapZeroLeft (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s 0).tensor (SoOddQMod.spinorPow r R s a))
      ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s 0)) :=
  SoOddQHom.ofEquiv (Equiv.prodComm _ _)
    (fun p ↦ by simp only [SoOddQMod.tensor_wt, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, add_comm])
    (fun i y x ↦ by
      have h1 : y.1 = x.1 := Subsingleton.elim y.1 x.1
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.tensor_eOp_apply,
        SoOddQMod.spinorPow_zero_eOp, Matrix.zero_apply, zero_mul, zero_add, h1]
      have hk : (SoOddQMod.spinorPow r R s 0).kOp i x.1 x.1 = 1 := by
        rw [SoOddQMod.kOp_apply, SoOddQMod.spinorPow_wt]; simp
      simp [hk])
    (fun i y x ↦ by
      have h1 : y.1 = x.1 := Subsingleton.elim y.1 x.1
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, SoOddQMod.tensor_fOp_apply,
        SoOddQMod.spinorPow_zero_fOp, Matrix.zero_apply, zero_mul, mul_zero, zero_add, add_zero, h1]
      have hk : (SoOddQMod.spinorPow r R s 0).kInvOp i x.1 x.1 = 1 := by
        rw [SoOddQMod.kInvOp_apply, SoOddQMod.spinorPow_wt]; simp
      simp [hk])

/-- Full spinor tensor-power braiding
$c_{a, b} : S^{\otimes a} \otimes S^{\otimes b} \xrightarrow{\sim}
S^{\otimes b} \otimes S^{\otimes a}$, defined recursively on $b$. -/
def spinorPowBraid (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    (b : ℕ) →
      SoOddQHom ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b))
        ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinorPow r R s a))
  | 0 => swapZeroRight r R s a
  | b + 1 =>
    let A := SoOddQMod.spinorPow r R s a
    let B := SoOddQMod.spinorPow r R s b
    let S := SoOddQMod.spinor r R s
    (SoOddQHom.tensorHom (joinLast r R s b) (SoOddQHom.id A)).comp
      ((SoOddQHom.tensorAssocInv B S A).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id B) (betaMSSpinorPow r R s a)).comp
          ((SoOddQHom.tensorAssoc B A S).comp
            ((SoOddQHom.tensorHom (spinorPowBraid r R s a b) (SoOddQHom.id S)).comp
              ((SoOddQHom.tensorAssocInv A B S).comp
                (SoOddQHom.tensorHom (SoOddQHom.id A) (splitLast r R s b)))))))

/-- Inverse spinor tensor-power braiding
$c_{a, b}^{-1} : S^{\otimes b} \otimes S^{\otimes a} \xrightarrow{\sim}
S^{\otimes a} \otimes S^{\otimes b}$. -/
def spinorPowBraidInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    (b : ℕ) →
      SoOddQHom ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinorPow r R s a))
        ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b))
  | 0 => swapZeroLeft r R s a
  | b + 1 =>
    let A := SoOddQMod.spinorPow r R s a
    let B := SoOddQMod.spinorPow r R s b
    let S := SoOddQMod.spinor r R s
    (SoOddQHom.tensorHom (SoOddQHom.id A) (joinLast r R s b)).comp
      ((SoOddQHom.tensorAssoc A B S).comp
        ((SoOddQHom.tensorHom (spinorPowBraidInv r R s a b) (SoOddQHom.id S)).comp
          ((SoOddQHom.tensorAssocInv B A S).comp
            ((SoOddQHom.tensorHom (SoOddQHom.id B) (betaMSInvSpinorPow r R s a)).comp
              ((SoOddQHom.tensorAssoc B S A).comp
                (SoOddQHom.tensorHom (splitLast r R s b) (SoOddQHom.id A)))))))

lemma spinorPowBraid_zero_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ)
    (y : (Fin 0 → Fin r → Bool) × (Fin a → Fin r → Bool))
    (x : (Fin a → Fin r → Bool) × (Fin 0 → Fin r → Bool)) :
    (spinorPowBraid r R s a 0).toMatrix y x = if y.2 = x.1 then 1 else 0 := by
  change (if y = x.swap then (1 : R) else 0) = _
  rcases y with ⟨y1, y2⟩; rcases x with ⟨x1, x2⟩
  simp [Prod.mk.injEq, Subsingleton.elim y1 x2]

lemma spinorPowBraid_succ_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ)
    (u : Fin (b + 1) → Fin r → Bool) (y x : Fin a → Fin r → Bool)
    (z : Fin (b + 1) → Fin r → Bool) :
    (spinorPowBraid r R s a (b + 1)).toMatrix (u, y) (x, z) =
      ∑ w : Fin a → Fin r → Bool,
        betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y) (w, z (Fin.last b)) *
          (spinorPowBraid r R s a b).toMatrix
            (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc) := by
  dsimp only [spinorPowBraid]
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    betaMSSpinorPow_toMatrix]
  have hJL := kronecker_perm_left (β := Fin a → Fin r → Bool) (finSnocEquiv b _).symm _
    (joinLast_toMatrix r R s b)
  have hSR := kronecker_perm_right (α := Fin a → Fin r → Bool) (finSnocEquiv b _) _
    (splitLast_toMatrix r R s b)
  rw [perm_mul_left_apply _ _ _ hJL,
    perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _)]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map_apply, finSnocEquiv_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_perm_right_apply _ _ _ hSR,
    mul_perm_right_apply (Equiv.prodAssoc _ _ _).symm _ _
      (SoOddQHom.tensorAssocInv_toMatrix _ _ _)]
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply,
    finSnocEquiv_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun j : Fin b ↦ u j.castSucc)]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single (z (Fin.last b))]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply]
    · intro c _ hc
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply, hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro ub _ hub
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hub]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] lemma spinorPowBraid_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    ∀ b : ℕ, (spinorPowBraid r R s a b).comp (spinorPowBraidInv r R s a b) =
      SoOddQHom.id ((SoOddQMod.spinorPow r R s b).tensor (SoOddQMod.spinorPow r R s a))
  | 0 => by
    ext ⟨y1, y2⟩ ⟨x1, x2⟩
    simp only [spinorPowBraid, spinorPowBraidInv, swapZeroRight, swapZeroLeft,
      SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix, Matrix.mul_apply,
      SoOddQHom.ofEquiv_toMatrix, Matrix.one_apply]
    rw [Finset.sum_eq_single (x2, x1)]
    · simp [Prod.mk.injEq, Subsingleton.elim y1 x1]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | b + 1 => by
    have ih := spinorPowBraid_comp_inv r R s a b
    let A := SoOddQMod.spinorPow r R s a
    let B := SoOddQMod.spinorPow r R s b
    let S := SoOddQMod.spinor r R s
    suffices h :
        ((spinorPowBraid r R s a (b + 1)).comp (spinorPowBraidInv r R s a (b + 1))).toMatrix =
        (SoOddQHom.id ((SoOddQMod.spinorPow r R s (b + 1)).tensor A)).toMatrix by
      ext y x; exact congrArg (fun M : Matrix _ _ R ↦ M y x) h
    dsimp only [spinorPowBraid, spinorPowBraidInv]
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix _ _ R) ⊗ₖ (splitLast r R s b).toMatrix)
        ((1 : Matrix _ _ R) ⊗ₖ (joinLast r R s b).toMatrix),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      splitLast_comp_joinLast, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssocInv A B S).toMatrix
        (SoOddQHom.tensorAssoc A B S).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssocInv_comp, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_assoc ((spinorPowBraid r R s a b).toMatrix ⊗ₖ (1 : Matrix _ _ R))
        ((spinorPowBraidInv r R s a b).toMatrix ⊗ₖ (1 : Matrix _ _ R)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix, ih,
      SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssoc B A S).toMatrix
        (SoOddQHom.tensorAssocInv B A S).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssoc_comp_inv, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : Matrix _ _ R) ⊗ₖ (betaMSSpinorPow r R s a).toMatrix)
        ((1 : Matrix _ _ R) ⊗ₖ (betaMSInvSpinorPow r R s a).toMatrix),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      betaMSSpinorPow_comp_inv, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssocInv B S A).toMatrix
        (SoOddQHom.tensorAssoc B S A).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssocInv_comp, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      joinLast_comp_splitLast, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one]

@[simp] lemma spinorPowBraidInv_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a : ℕ) :
    ∀ b : ℕ, (spinorPowBraidInv r R s a b).comp (spinorPowBraid r R s a b) =
      SoOddQHom.id ((SoOddQMod.spinorPow r R s a).tensor (SoOddQMod.spinorPow r R s b))
  | 0 => by
    ext ⟨y1, y2⟩ ⟨x1, x2⟩
    simp only [spinorPowBraid, spinorPowBraidInv, swapZeroRight, swapZeroLeft,
      SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix, Matrix.mul_apply,
      SoOddQHom.ofEquiv_toMatrix, Matrix.one_apply]
    rw [Finset.sum_eq_single (x2, x1)]
    · simp [Prod.mk.injEq, Subsingleton.elim y2 x2]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | b + 1 => by
    have ih := spinorPowBraidInv_comp r R s a b
    let A := SoOddQMod.spinorPow r R s a
    let B := SoOddQMod.spinorPow r R s b
    let S := SoOddQMod.spinor r R s
    suffices h :
        ((spinorPowBraidInv r R s a (b + 1)).comp (spinorPowBraid r R s a (b + 1))).toMatrix =
        (SoOddQHom.id (A.tensor (SoOddQMod.spinorPow r R s (b + 1)))).toMatrix by
      ext y x; exact congrArg (fun M : Matrix _ _ R ↦ M y x) h
    dsimp only [spinorPowBraid, spinorPowBraidInv]
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((splitLast r R s b).toMatrix ⊗ₖ (1 : Matrix _ _ R))
        ((joinLast r R s b).toMatrix ⊗ₖ (1 : Matrix _ _ R)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      splitLast_comp_joinLast, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssoc B S A).toMatrix
        (SoOddQHom.tensorAssocInv B S A).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssoc_comp_inv, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : Matrix _ _ R) ⊗ₖ (betaMSInvSpinorPow r R s a).toMatrix)
        ((1 : Matrix _ _ R) ⊗ₖ (betaMSSpinorPow r R s a).toMatrix),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      betaMSInvSpinorPow_comp, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssocInv B A S).toMatrix
        (SoOddQHom.tensorAssoc B A S).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssocInv_comp, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_assoc ((spinorPowBraidInv r R s a b).toMatrix ⊗ₖ (1 : Matrix _ _ R))
        ((spinorPowBraid r R s a b).toMatrix ⊗ₖ (1 : Matrix _ _ R)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix, ih,
      SoOddQHom.id_toMatrix, Matrix.one_kronecker_one, Matrix.one_mul,
      ← Matrix.mul_assoc (SoOddQHom.tensorAssoc A B S).toMatrix
        (SoOddQHom.tensorAssocInv A B S).toMatrix,
      ← SoOddQHom.comp_toMatrix, SoOddQHom.tensorAssoc_comp_inv, SoOddQHom.id_toMatrix,
      Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← SoOddQHom.comp_toMatrix,
      joinLast_comp_splitLast, SoOddQHom.id_toMatrix, Matrix.one_kronecker_one]

section
variable {R : Type*} [CommRing R] {s : Rˣ}

/-- Base-change compatibility of `spinorPowBraid` along any ring homomorphism `φ : R →+* R'`. -/
lemma spinorPowBraid_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (r a : ℕ) :
    ∀ b : ℕ, (spinorPowBraid r R s a b).toMatrix.map φ =
      (spinorPowBraid r R' (Units.map φ.toMonoidHom s) a b).toMatrix
  | 0 => by
    ext ⟨u, y⟩ ⟨x, z⟩
    rw [Matrix.map_apply, spinorPowBraid_zero_toMatrix, spinorPowBraid_zero_toMatrix]
    split_ifs <;> simp
  | b + 1 => by
    ext ⟨u, y⟩ ⟨x, z⟩
    rw [Matrix.map_apply, spinorPowBraid_succ_toMatrix, spinorPowBraid_succ_toMatrix, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul]
    have h1 := congrArg (fun A : Matrix _ _ R' ↦ A (u (Fin.last b), y) (w, z (Fin.last b)))
      (betaMSMat_baseChange φ (SoOddQMod.spinorPow r R s a))
    rw [spinorPow_baseChange_eq r φ s a] at h1
    have h2 := congrArg (fun A : Matrix _ _ R' ↦
        A (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc))
      (spinorPowBraid_baseChange φ r a b)
    simpa [Matrix.map_apply] using congrArg₂ (· * ·) h1 h2

/-- Highest-weight action of `spinorPowBraid`: on any highest-weight vector `v` of doubled weight
`w` in $S^{\otimes a}$, $c_{a, b}(v \otimes e_z) = s^{\langle w, \mathrm{wt}(z) \rangle}
(e_z \otimes v)$. -/
theorem spinorPowBraid_apply_hw {r a : ℕ} {w : Fin r → ℤ}
    {v : (Fin a → Fin r → Bool) → R} (hv : IsSoOddHW (SoOddQMod.spinorPow r R s a) w v) :
    ∀ (b : ℕ) (u : Fin b → Fin r → Bool) (y : Fin a → Fin r → Bool)
      (z : Fin b → Fin r → Bool),
      ∑ x : Fin a → Fin r → Bool, (spinorPowBraid r R s a b).toMatrix (u, y) (x, z) * v x =
        if u = z then
          ((s ^ soOddWeightDot r w ((SoOddQMod.spinorPow r R s b).wt z) : Rˣ) : R) * v y
        else 0
  | 0, u, y, z => by
    have huz : u = z := Subsingleton.elim u z
    simp only [spinorPowBraid_zero_toMatrix, huz, ↓reduceIte, SoOddQMod.spinorPow_wt,
      Finset.univ_eq_empty, Finset.sum_empty, soOddWeightDot_zero_right, zpow_zero, Units.val_one,
      one_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | b + 1, u, y, z => by
    have ih := spinorPowBraid_apply_hw hv b (fun j ↦ u j.castSucc)
    simp_rw [spinorPowBraid_succ_toMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ w' : Fin a → Fin r → Bool,
          ∑ x : Fin a → Fin r → Bool,
            betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y) (w', z (Fin.last b)) *
              (spinorPowBraid r R s a b).toMatrix
                (fun j ↦ u j.castSucc, w') (x, fun j ↦ z j.castSucc) * v x
        = ∑ w' : Fin a → Fin r → Bool,
            betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y) (w', z (Fin.last b)) *
              ∑ x : Fin a → Fin r → Bool,
                (spinorPowBraid r R s a b).toMatrix
                  (fun j ↦ u j.castSucc, w') (x, fun j ↦ z j.castSucc) * v x := by
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
      _ = ∑ w' : Fin a → Fin r → Bool,
            betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y) (w', z (Fin.last b)) *
              (if (fun j : Fin b ↦ u j.castSucc) = (fun j : Fin b ↦ z j.castSucc) then
                ((s ^ soOddWeightDot r w
                  ((SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc)) : Rˣ) : R) * v w'
              else 0) := by
          refine Finset.sum_congr rfl fun w' _ ↦ by rw [ih w' (fun j ↦ z j.castSucc)]
      _ = _ := by
          have huz_iff : u = z ↔
              (fun j : Fin b ↦ u j.castSucc) = (fun j : Fin b ↦ z j.castSucc) ∧
                u (Fin.last b) = z (Fin.last b) := by
            constructor
            · intro h; subst h; exact ⟨rfl, rfl⟩
            · rintro ⟨h1, h2⟩
              ext j a
              refine Fin.lastCases ?_ (fun k ↦ ?_) j
              · exact congrFun h2 a
              · exact congrFun (congrFun h1 k) a
          by_cases h1 : (fun j : Fin b ↦ u j.castSucc) = (fun j : Fin b ↦ z j.castSucc)
          · simp only [h1, ↓reduceIte]
            calc ∑ w' : Fin a → Fin r → Bool,
                  betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y) (w', z (Fin.last b)) *
                    (((s ^ soOddWeightDot r w
                      ((SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc)) : Rˣ) : R) *
                      v w')
                = ((s ^ soOddWeightDot r w
                    ((SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc)) : Rˣ) : R) *
                    ∑ w' : Fin a → Fin r → Bool,
                      betaMSMat (SoOddQMod.spinorPow r R s a)
                        (u (Fin.last b), y) (w', z (Fin.last b)) * v w' := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun w' _ ↦ by ring
              _ = ((s ^ soOddWeightDot r w
                    ((SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc)) : Rˣ) : R) *
                    (if u (Fin.last b) = z (Fin.last b) then
                      ((s ^ soOddWeightDot r w (spinorWt r (z (Fin.last b))) : Rˣ) : R) * v y
                    else 0) := by
                  rw [betaMSMat_apply_hw hv]
              _ = if u = z then
                    ((s ^ soOddWeightDot r w
                      ((SoOddQMod.spinorPow r R s (b + 1)).wt z) : Rˣ) : R) * v y
                  else 0 := by
                  by_cases h2 : u (Fin.last b) = z (Fin.last b)
                  · have huz : u = z := huz_iff.mpr ⟨h1, h2⟩
                    have hwt : (SoOddQMod.spinorPow r R s (b + 1)).wt z =
                        (SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc) +
                          spinorWt r (z (Fin.last b)) := by
                      rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc]
                    simp only [huz, ↓reduceIte, hwt, soOddWeightDot_add_right, zpow_add,
                      Units.val_mul]
                    ring
                  · have huz : u ≠ z := fun h ↦ h2 (huz_iff.mp h).2
                    simp [h2, huz]
          · have huz : u ≠ z := fun h ↦ h1 (huz_iff.mp h).1
            simp [h1, huz]

/-- Upper-triangularity of `spinorPowBraid` in `soOddRhoLevel` of the first tensor factor. -/
lemma spinorPowBraid_rhoLevel_le (r a : ℕ) :
    ∀ (b : ℕ) (u : Fin b → Fin r → Bool) (y x : Fin a → Fin r → Bool)
      (z : Fin b → Fin r → Bool),
      (spinorPowBraid r R s a b).toMatrix (u, y) (x, z) ≠ 0 →
      soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt x) ≤
        soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt y)
  | 0, u, y, x, z, h => by
    rw [spinorPowBraid_zero_toMatrix] at h
    split_ifs at h with hyx
    · dsimp only at hyx; rw [hyx]
    · exact (h rfl).elim
  | b + 1, u, y, x, z, h => by
    rw [spinorPowBraid_succ_toMatrix] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := betaMSMat_rhoLevel_le (SoOddQMod.spinorPow r R s a)
      (u (Fin.last b)) y w (z (Fin.last b)) (left_ne_zero_of_mul hw)
    have h2 := spinorPowBraid_rhoLevel_le r a b
      (fun j ↦ u j.castSucc) w x (fun j ↦ z j.castSucc) (right_ne_zero_of_mul hw)
    omega

/-- Exact `soOddRhoLevel`-diagonal entries of `spinorPowBraid`. -/
lemma spinorPowBraid_rhoLevel_eq (r a : ℕ) :
    ∀ (b : ℕ) (u : Fin b → Fin r → Bool) (y x : Fin a → Fin r → Bool)
      (z : Fin b → Fin r → Bool),
      soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt y) =
        soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt x) →
      (spinorPowBraid r R s a b).toMatrix (u, y) (x, z) =
        if u = z ∧ y = x then
          ((s ^ soOddWeightDot r ((SoOddQMod.spinorPow r R s a).wt x)
            ((SoOddQMod.spinorPow r R s b).wt z) : Rˣ) : R)
        else 0
  | 0, u, y, x, z, _ => by
    rw [spinorPowBraid_zero_toMatrix]
    have huz : u = z := Subsingleton.elim u z
    simp [huz, SoOddQMod.spinorPow_wt]
  | b + 1, u, y, x, z, hlev => by
    rw [spinorPowBraid_succ_toMatrix]
    rw [Finset.sum_eq_single x]
    · rw [betaMSMat_rhoLevel_eq (SoOddQMod.spinorPow r R s a) (u (Fin.last b)) y x (z (Fin.last b))
          hlev,
        spinorPowBraid_rhoLevel_eq r a b (fun j ↦ u j.castSucc) x x (fun j ↦ z j.castSucc) rfl]
      have huz_iff : u = z ↔
          (fun j : Fin b ↦ u j.castSucc) = (fun j : Fin b ↦ z j.castSucc) ∧
            u (Fin.last b) = z (Fin.last b) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          ext j c
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · exact congrFun h2 c
          · exact congrFun (congrFun h1 k) c
      by_cases h1 : (fun j : Fin b ↦ u j.castSucc) = (fun j : Fin b ↦ z j.castSucc) <;>
        by_cases h2 : u (Fin.last b) = z (Fin.last b) <;>
        by_cases hyx : y = x
      · have huz : u = z := huz_iff.mpr ⟨h1, h2⟩
        have hwt : (SoOddQMod.spinorPow r R s (b + 1)).wt z =
            (SoOddQMod.spinorPow r R s b).wt (fun j ↦ z j.castSucc) +
              spinorWt r (z (Fin.last b)) := by
          rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc]
        simp only [hyx, huz, and_self, ↓reduceIte, hwt, soOddWeightDot_add_right,
          zpow_add, Units.val_mul, mul_comm]
      · simp [h1, h2, hyx]
      · have huz : u ≠ z := fun h ↦ h2 (huz_iff.mp h).2; simp [h1, h2, hyx, huz]
      · have huz : u ≠ z := fun h ↦ h2 (huz_iff.mp h).2; simp [h1, h2, hyx, huz]
      · have huz : u ≠ z := fun h ↦ h1 (huz_iff.mp h).1; simp [h1, h2, hyx, huz]
      · have huz : u ≠ z := fun h ↦ h1 (huz_iff.mp h).1; simp [h1, h2, hyx, huz]
      · have huz : u ≠ z := fun h ↦ h1 (huz_iff.mp h).1; simp [h1, h2, hyx, huz]
      · have huz : u ≠ z := fun h ↦ h1 (huz_iff.mp h).1; simp [h1, h2, hyx, huz]
    · intro w _ hwx
      by_cases h1 : betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), y)
          (w, z (Fin.last b)) = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (spinorPowBraid r R s a b).toMatrix
            (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc) = 0
        · rw [h2, mul_zero]
        · have hle1 := betaMSMat_rhoLevel_le (SoOddQMod.spinorPow r R s a)
            (u (Fin.last b)) y w (z (Fin.last b)) h1
          have hle2 := spinorPowBraid_rhoLevel_le r a b
            (fun j ↦ u j.castSucc) w x (fun j ↦ z j.castSucc) h2
          have heq : soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt w) =
              soOddRhoLevel r ((SoOddQMod.spinorPow r R s a).wt x) := by omega
          rw [spinorPowBraid_rhoLevel_eq r a b (fun j ↦ u j.castSucc) w x (fun j ↦ z j.castSucc)
              heq]
          simp [hwx]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Naturality of `spinorPowBraid` in the left factor $a$. -/
theorem spinorPowBraid_natural_left {r a a' : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s a')) :
    ∀ b : ℕ,
      (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s b)) f).comp
          (spinorPowBraid r R s a b) =
        (spinorPowBraid r R s a' b).comp
          (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s b)))
  | 0 => by
    ext ⟨u, y⟩ ⟨x, z⟩
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type, spinorPowBraid_zero_toMatrix]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, mul_one]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hz'; exact (hz' (Subsingleton.elim z' z)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro w' _ hw'
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hw']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w' _ hw'; simp [hw']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hu']
    · intro h; exact (h (Finset.mem_univ _)).elim
  | b + 1 => by
    have ih := spinorPowBraid_natural_left f b
    ext ⟨u, y⟩ ⟨x, z⟩
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        ∑ u' : Fin (b + 1) → Fin r → Bool, ∑ w' : Fin a → Fin r → Bool,
            ((1 : Matrix _ _ R) ⊗ₖ f.toMatrix) (u, y) (u', w') *
              (spinorPowBraid r R s a (b + 1)).toMatrix (u', w') (x, z) =
          ∑ w : Fin a → Fin r → Bool,
            (∑ w' : Fin a → Fin r → Bool,
              f.toMatrix y w' *
                betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), w') (w, z (Fin.last b))) *
              (spinorPowBraid r R s a b).toMatrix
                (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc) := by
      rw [Finset.sum_eq_single u]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
          spinorPowBraid_succ_toMatrix, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w' _ ↦ (mul_assoc _ _ _).symm
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [Matrix.kroneckerMap_apply, Ne.symm hu']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR :
        ∑ w' : Fin a' → Fin r → Bool, ∑ z' : Fin (b + 1) → Fin r → Bool,
            (spinorPowBraid r R s a' (b + 1)).toMatrix (u, y) (w', z') *
              (f.toMatrix ⊗ₖ (1 : Matrix _ _ R)) (w', z') (x, z) =
          ∑ w' : Fin a' → Fin r → Bool,
            betaMSMat (SoOddQMod.spinorPow r R s a') (u (Fin.last b), y) (w', z (Fin.last b)) *
              (∑ v : Fin a' → Fin r → Bool,
                (spinorPowBraid r R s a' b).toMatrix
                  (fun j ↦ u j.castSucc, w') (v, fun j ↦ z j.castSucc) * f.toMatrix v x) := by
      have hinner : ∀ v : Fin a' → Fin r → Bool,
          ∑ z' : Fin (b + 1) → Fin r → Bool,
              (spinorPowBraid r R s a' (b + 1)).toMatrix (u, y) (v, z') *
                (f.toMatrix ⊗ₖ (1 : Matrix _ _ R)) (v, z') (x, z) =
            (spinorPowBraid r R s a' (b + 1)).toMatrix (u, y) (v, z) * f.toMatrix v x := by
        intro v
        rw [Finset.sum_eq_single z]
        · simp [Matrix.kroneckerMap_apply]
        · intro z' _ hz'; simp [Matrix.kroneckerMap_apply, hz']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, spinorPowBraid_succ_toMatrix, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ mul_assoc _ _ _
    rw [hL, hR]
    have hnatB : ∀ w : Fin a → Fin r → Bool,
        ∑ w' : Fin a → Fin r → Bool,
            f.toMatrix y w' *
              betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last b), w') (w, z (Fin.last b)) =
          ∑ v : Fin a' → Fin r → Bool,
            betaMSMat (SoOddQMod.spinorPow r R s a') (u (Fin.last b), y) (v, z (Fin.last b)) *
              f.toMatrix v w := by
      intro w
      have h := congrArg (fun A : Matrix _ _ R ↦ A (u (Fin.last b), y) (w, z (Fin.last b)))
        (betaMSMat_natural f)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single (u (Fin.last b))] at h
      · rw [Finset.sum_comm] at h
        rw [Finset.sum_eq_single (z (Fin.last b))] at h
        · simpa [Matrix.kroneckerMap_apply] using h
        · intro c _ hc
          exact Finset.sum_eq_zero fun _ _ ↦ by
            simp [Matrix.kroneckerMap_apply, hc]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro c _ hc
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [Matrix.kroneckerMap_apply, Ne.symm hc]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hnatB, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have hih := congrArg (fun A : Matrix _ _ R ↦
        A (fun j ↦ u j.castSucc, w') (x, fun j ↦ z j.castSucc))
      (congrArg SoOddQHom.toMatrix ih)
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type] at hih
    rw [Finset.sum_eq_single (fun j : Fin b ↦ u j.castSucc)] at hih
    · rw [Finset.sum_comm] at hih
      rw [Finset.sum_eq_single (fun j : Fin b ↦ z j.castSucc)] at hih
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
          mul_one] at hih
        calc ∑ w : Fin a → Fin r → Bool,
              betaMSMat (SoOddQMod.spinorPow r R s a') (u (Fin.last b), y) (w', z (Fin.last b)) *
                f.toMatrix w' w *
                (spinorPowBraid r R s a b).toMatrix
                  (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc)
            = betaMSMat (SoOddQMod.spinorPow r R s a') (u (Fin.last b), y) (w', z (Fin.last b)) *
                ∑ w : Fin a → Fin r → Bool,
                  f.toMatrix w' w *
                    (spinorPowBraid r R s a b).toMatrix
                      (fun j ↦ u j.castSucc, w) (x, fun j ↦ z j.castSucc) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ mul_assoc _ _ _
          _ = betaMSMat (SoOddQMod.spinorPow r R s a') (u (Fin.last b), y) (w', z (Fin.last b)) *
                ∑ v : Fin a' → Fin r → Bool,
                  (spinorPowBraid r R s a' b).toMatrix
                    (fun j ↦ u j.castSucc, w') (v, fun j ↦ z j.castSucc) * f.toMatrix v x := by
              rw [hih]
      · intro z' _ hz'
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [Matrix.kroneckerMap_apply, hz']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [Matrix.kroneckerMap_apply, Ne.symm hu']
    · intro hm; exact (hm (Finset.mem_univ _)).elim

end

/-- On $a = 1$, `spinorPowBraid 1 b` coincides with `betaSMSpinorPow b` under `spinorPowOneIso`. -/
lemma spinorPowBraid_one_left (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (b : ℕ) :
    ((SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s b))
        (spinorPowOneIso r R s)).comp (spinorPowBraid r R s 1 b)).comp
      (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s)
        (SoOddQHom.id (SoOddQMod.spinorPow r R s b))) =
      betaSMSpinorPow r R s b := by
  apply SoOddQHom.ext_spinor_tensor_top
  intro ⟨y1, y2⟩ x
  have hhw : IsSoOddHW (SoOddQMod.spinorPow r R s 1) (spinorWt r (spinorTop r))
      (fun z ↦ if z = (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (spinorTop r)
        then 1 else 0) := by
    constructor
    · intro z hz
      dsimp only at hz
      split_ifs at hz with h
      · rw [h, SoOddQMod.spinorPow_wt]; simp
      · exact (hz rfl).elim
    · intro k
      ext z
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_single ((Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (spinorTop r))]
      · simp only [↓reduceIte, mul_one]
        rw [SoOddQMod.spinorPow_succ_eOp, SoOddQMod.spinorPow_zero_eOp]
        simp only [Matrix.zero_apply, zero_mul, zero_add]
        have h0 : spinorE r R k (z (Fin.last 0)) (spinorTop r) = 0 := by
          by_cases hk : k.1 + 1 < r
          · rw [spinorE_apply_lt r R k hk]; simp
          · rw [spinorE_apply_last r R k hk]; simp
        change (if _ then (1 : R) else 0) * spinorE r R k (z (Fin.last 0)) (spinorTop r) = 0
        rw [h0, mul_zero]
      · intro w _ hw; simp only [hw, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have h1 := kronecker_perm_right (α := Fin b → Fin r → Bool)
    (Equiv.funUnique (Fin 1) (Fin r → Bool)) _ (spinorPowOneIso_toMatrix r R s)
  have h2 := kronecker_perm_left (β := Fin b → Fin r → Bool)
    (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm _ (spinorPowOneIsoInv_toMatrix r R s)
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [Matrix.mul_assoc, perm_mul_left_apply _ _ _ h1, mul_perm_right_apply _ _ _ h2]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map_apply]
  have hbw := spinorPowBraid_apply_hw hhw b y1 ((Equiv.funUnique (Fin 1) _).symm y2) x
  rw [Finset.sum_eq_single ((Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (spinorTop r))] at hbw
  · simp only [↓reduceIte, mul_one] at hbw
    rw [hbw, betaSMSpinorPow_apply_top]
    by_cases h1' : y1 = x <;> by_cases h2' : y2 = spinorTop r
    · simp [h1', h2']
    · subst h1'
      have hne : (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm y2 ≠
          (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (spinorTop r) := fun h ↦
        h2' ((Equiv.funUnique (Fin 1) _).symm.injective h)
      simp only [hne, ↓reduceIte, mul_zero, Prod.mk.injEq, h2', and_false]
    · have hyx : (y1, y2) ≠ (x, spinorTop r) := fun h ↦ h1' (Prod.mk.inj h).1
      simp only [h1', hyx, ↓reduceIte]
    · have hyx : (y1, y2) ≠ (x, spinorTop r) := fun h ↦ h1' (Prod.mk.inj h).1
      simp only [h1', hyx, ↓reduceIte]
  · intro w _ hw; simp only [hw, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma finAppend_zero_eq {b : ℕ} {α : Type} (u : Fin b → α) (v : Fin 0 → α) :
    finAppendEquiv b 0 α (u, v) = u := by
  ext j
  simp only [finAppendEquiv_apply]
  have hj : j = Fin.castAdd 0 j := by ext; rfl
  conv_lhs => rw [hj]
  exact Fin.append_left u v j

private lemma finAppend_snoc_castSucc_eq {b c : ℕ} {α : Type} (u : Fin b → α)
    (v : Fin (c + 1) → α) :
    (fun j : Fin (b + c) ↦ finAppendEquiv b (c + 1) α (u, v) j.castSucc) =
      finAppendEquiv b c α (u, fun j ↦ v j.castSucc) := by
  ext j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [finAppendEquiv_apply]
    have h1 : (Fin.castAdd c k).castSucc = Fin.castAdd (c + 1) k := rfl
    rw [h1, Fin.append_left, Fin.append_left]
  · simp only [finAppendEquiv_apply]
    have h1 : (Fin.natAdd b k).castSucc = Fin.natAdd b k.castSucc := by ext; simp
    rw [h1, Fin.append_right, Fin.append_right]

private lemma finAppend_snoc_last_eq {b c : ℕ} {α : Type} (u : Fin b → α)
    (v : Fin (c + 1) → α) :
    finAppendEquiv b (c + 1) α (u, v) (Fin.last (b + c)) = v (Fin.last c) := by
  simp only [finAppendEquiv_apply]
  have h1 : Fin.last (b + c) = Fin.natAdd b (Fin.last c) := by ext; simp
  rw [h1, Fin.append_right]

section
variable {R : Type*} [CommRing R] {s : Rˣ}

/-- Right hexagon matrix-entry identity for `spinorPowBraid a (b + c)`. -/
lemma spinorPowBraid_append_right_entry (r a b : ℕ) :
    ∀ (c : ℕ) (u1 : Fin b → Fin r → Bool) (u2 : Fin c → Fin r → Bool)
      (y x : Fin a → Fin r → Bool) (z1 : Fin b → Fin r → Bool)
      (z2 : Fin c → Fin r → Bool),
      (spinorPowBraid r R s a (b + c)).toMatrix
          (finAppendEquiv b c _ (u1, u2), y) (x, finAppendEquiv b c _ (z1, z2)) =
        ∑ w : Fin a → Fin r → Bool,
          (spinorPowBraid r R s a c).toMatrix (u2, y) (w, z2) *
            (spinorPowBraid r R s a b).toMatrix (u1, w) (x, z1)
  | 0, u1, u2, y, x, z1, z2 => by
    simp only [Nat.add_zero, finAppend_zero_eq, spinorPowBraid_zero_toMatrix]
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | c + 1, u1, u2, y, x, z1, z2 => by
    change (spinorPowBraid r R s a ((b + c) + 1)).toMatrix
      (finAppendEquiv b (c + 1) _ (u1, u2), y) (x, finAppendEquiv b (c + 1) _ (z1, z2)) = _
    rw [spinorPowBraid_succ_toMatrix]
    simp_rw [finAppend_snoc_castSucc_eq, finAppend_snoc_last_eq,
      spinorPowBraid_append_right_entry r a b c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [spinorPowBraid_succ_toMatrix, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ (mul_assoc _ _ _).symm

/-- Left hexagon matrix-entry identity for `spinorPowBraid (a + b) c`. -/
lemma spinorPowBraid_append_left_entry (r a b : ℕ) :
    ∀ (c : ℕ) (u : Fin c → Fin r → Bool) (y1 : Fin a → Fin r → Bool)
      (y2 : Fin b → Fin r → Bool) (x1 : Fin a → Fin r → Bool)
      (x2 : Fin b → Fin r → Bool)
      (z : Fin c → Fin r → Bool),
      (spinorPowBraid r R s (a + b) c).toMatrix
          (u, finAppendEquiv a b _ (y1, y2)) (finAppendEquiv a b _ (x1, x2), z) =
        ∑ v : Fin c → Fin r → Bool,
          (spinorPowBraid r R s a c).toMatrix (u, y1) (x1, v) *
            (spinorPowBraid r R s b c).toMatrix (v, y2) (x2, z)
  | 0, u, y1, y2, x1, x2, z => by
    rw [spinorPowBraid_zero_toMatrix, Finset.sum_eq_single u]
    · rw [spinorPowBraid_zero_toMatrix, spinorPowBraid_zero_toMatrix]
      simp only [(finAppendEquiv a b _).injective.eq_iff, Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = x2 <;> simp [h1, h2]
    · intro v _ hv; exact (hv (Subsingleton.elim v u)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | c + 1, u, y1, y2, x1, x2, z => by
    rw [spinorPowBraid_succ_toMatrix]
    rw [← Fintype.sum_equiv (finAppendEquiv a b (Fin r → Bool))
        (fun p ↦ betaMSMat (SoOddQMod.spinorPow r R s (a + b))
            (u (Fin.last c), finAppendEquiv a b _ (y1, y2))
            (finAppendEquiv a b _ p, z (Fin.last c)) *
          (spinorPowBraid r R s (a + b) c).toMatrix
            (fun j ↦ u j.castSucc, finAppendEquiv a b _ p)
            (finAppendEquiv a b _ (x1, x2), fun j ↦ z j.castSucc)) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ w1 w2,
        betaMSMat (SoOddQMod.spinorPow r R s (a + b))
            (u (Fin.last c), finAppendEquiv a b _ (y1, y2))
            (finAppendEquiv a b _ (w1, w2), z (Fin.last c)) *
          (spinorPowBraid r R s (a + b) c).toMatrix
            (fun j ↦ u j.castSucc, finAppendEquiv a b _ (w1, w2))
            (finAppendEquiv a b _ (x1, x2), fun j ↦ z j.castSucc) =
          ∑ d : Fin r → Bool, ∑ v0 : Fin c → Fin r → Bool,
            (betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last c), y1) (w1, d) *
              (spinorPowBraid r R s a c).toMatrix (fun j ↦ u j.castSucc, w1) (x1, v0)) *
            (betaMSMat (SoOddQMod.spinorPow r R s b) (d, y2) (w2, z (Fin.last c)) *
              (spinorPowBraid r R s b c).toMatrix (v0, w2) (x2, fun j ↦ z j.castSucc)) := by
      intro w1 w2
      rw [betaMSMat_append_entry, spinorPowBraid_append_left_entry r a b c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v0 _ ↦ by ring
    simp_rw [hstep]
    calc ∑ w1, ∑ w2, ∑ d, ∑ v0,
          (betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last c), y1) (w1, d) *
            (spinorPowBraid r R s a c).toMatrix (fun j ↦ u j.castSucc, w1) (x1, v0)) *
          (betaMSMat (SoOddQMod.spinorPow r R s b) (d, y2) (w2, z (Fin.last c)) *
            (spinorPowBraid r R s b c).toMatrix (v0, w2) (x2, fun j ↦ z j.castSucc))
        = ∑ d, ∑ v0, ∑ w1, ∑ w2,
            (betaMSMat (SoOddQMod.spinorPow r R s a) (u (Fin.last c), y1) (w1, d) *
              (spinorPowBraid r R s a c).toMatrix (fun j ↦ u j.castSucc, w1) (x1, v0)) *
            (betaMSMat (SoOddQMod.spinorPow r R s b) (d, y2) (w2, z (Fin.last c)) *
              (spinorPowBraid r R s b c).toMatrix (v0, w2) (x2, fun j ↦ z j.castSucc)) := by
          conv_lhs =>
            arg 2; ext w1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          conv_lhs =>
            arg 2; ext w1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ v0, ∑ d,
            (spinorPowBraid r R s a (c + 1)).toMatrix (u, y1) (x1, Fin.snoc v0 d) *
            (spinorPowBraid r R s b (c + 1)).toMatrix (Fin.snoc v0 d, y2) (x2, z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v0 _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [spinorPowBraid_succ_toMatrix, spinorPowBraid_succ_toMatrix, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w2 _ ↦ ?_
          simp [Fin.snoc_last, Fin.snoc_castSucc]
      _ = ∑ v : Fin (c + 1) → Fin r → Bool,
            (spinorPowBraid r R s a (c + 1)).toMatrix (u, y1) (x1, v) *
              (spinorPowBraid r R s b (c + 1)).toMatrix (v, y2) (x2, z) := by
          rw [← Fintype.sum_prod_type
            (f := fun p : (Fin c → Fin r → Bool) × (Fin r → Bool) ↦
            (spinorPowBraid r R s a (c + 1)).toMatrix (u, y1) (x1, Fin.snoc p.1 p.2) *
              (spinorPowBraid r R s b (c + 1)).toMatrix (Fin.snoc p.1 p.2, y2) (x2, z))]
          exact Fintype.sum_equiv (finSnocEquiv c (Fin r → Bool)).symm _ _ (fun _ ↦ rfl)

end

/-- Right hexagon for `spinorPowBraid`: braiding $S^{\otimes a}$ past $S^{\otimes(b+c)} \cong
S^{\otimes b} \otimes S^{\otimes c}$. -/
theorem spinorPowBraid_hexagon_right (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b c : ℕ) :
    (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c)
        (SoOddQHom.id (SoOddQMod.spinorPow r R s a))).comp
      ((spinorPowBraid r R s a (b + c)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a))
          (spinorPowAddIso r R s b c))) =
    (SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s c)
      (SoOddQMod.spinorPow r R s a)).comp
      ((SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s b))
        (spinorPowBraid r R s a c)).comp
        ((SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s a)
          (SoOddQMod.spinorPow r R s c)).comp
          ((SoOddQHom.tensorHom (spinorPowBraid r R s a b)
            (SoOddQHom.id (SoOddQMod.spinorPow r R s c))).comp
            (SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s a)
              (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s c))))) := by
  ext ⟨⟨u1, u2⟩, y⟩ ⟨x, ⟨z1, z2⟩⟩
  have h1 := kronecker_perm_left (β := Fin a → Fin r → Bool)
    (finAppendEquiv b c _).symm _ (spinorPowAddIsoInv_toMatrix r R s b c)
  have h2 := kronecker_perm_right (α := Fin a → Fin r → Bool)
    (finAppendEquiv b c _) _ (spinorPowAddIso_toMatrix r R s b c)
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_left_apply _ _ _ h1, mul_perm_right_apply _ _ _ h2,
    perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
      (SoOddQHom.tensorAssocInv_toMatrix _ _ _)]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Prod.map_apply, Equiv.prodAssoc_apply]
  rw [spinorPowBraid_append_right_entry r a b c u1 u2 y x z1 z2]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u1]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single z2]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _),
        mul_perm_right_apply (Equiv.prodAssoc _ _ _).symm _ _
          (SoOddQHom.tensorAssocInv_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply]
    · intro v2 _ hv2
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _),
        mul_perm_right_apply (Equiv.prodAssoc _ _ _).symm _ _
          (SoOddQHom.tensorAssocInv_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply, hv2]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro v1 _ hv1
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hv1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left hexagon for `spinorPowBraid`: braiding $S^{\otimes(a+b)} \cong S^{\otimes a} \otimes
S^{\otimes b}$ past $S^{\otimes c}$. -/
theorem spinorPowBraid_hexagon_left (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b c : ℕ) :
    (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s c))
        (spinorPowAddIsoInv r R s a b)).comp
      ((spinorPowBraid r R s (a + b) c).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s a b)
          (SoOddQHom.id (SoOddQMod.spinorPow r R s c)))) =
    (SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s c) (SoOddQMod.spinorPow r R s a)
      (SoOddQMod.spinorPow r R s b)).comp
      ((SoOddQHom.tensorHom (spinorPowBraid r R s a c)
        (SoOddQHom.id (SoOddQMod.spinorPow r R s b))).comp
        ((SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s c)
          (SoOddQMod.spinorPow r R s b)).comp
          ((SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a))
            (spinorPowBraid r R s b c)).comp
            (SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)
              (SoOddQMod.spinorPow r R s c))))) := by
  ext ⟨u, ⟨y1, y2⟩⟩ ⟨⟨x1, x2⟩, z⟩
  have h1 := kronecker_perm_right (α := Fin c → Fin r → Bool)
    (finAppendEquiv a b _).symm _ (spinorPowAddIsoInv_toMatrix r R s a b)
  have h2 := kronecker_perm_left (β := Fin c → Fin r → Bool)
    (finAppendEquiv a b _) _ (spinorPowAddIso_toMatrix r R s a b)
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_left_apply _ _ _ h1, mul_perm_right_apply _ _ _ h2,
    perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Prod.map_apply, Equiv.prodAssoc_symm_apply]
  rw [spinorPowBraid_append_left_entry r a b c u y1 y2 x1 x2 z]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single y2]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x1]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
          (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
        mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply]
    · intro w1 _ hw1
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
          (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
        mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply, hw1]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro w2 _ hw2
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hw2]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

section
variable {R : Type*} [CommRing R] {s : Rˣ}

private lemma braid_natural_right_entry {r a b b' : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b'))
    (hnat : (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s a))).comp
        (spinorPowBraid r R s a b) =
      (spinorPowBraid r R s a b').comp
        (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a)) f))
    (u0 : Fin b' → Fin r → Bool) (y0 x0 : Fin a → Fin r → Bool)
    (v0 : Fin b → Fin r → Bool) :
    ∑ w : Fin b → Fin r → Bool,
        f.toMatrix u0 w * (spinorPowBraid r R s a b).toMatrix (w, y0) (x0, v0) =
      ∑ w : Fin b' → Fin r → Bool,
        (spinorPowBraid r R s a b').toMatrix (u0, y0) (x0, w) * f.toMatrix w v0 := by
  have h := congrArg (fun φ : SoOddQHom _ _ ↦ φ.toMatrix (u0, y0) (x0, v0)) hnat
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    Matrix.mul_apply, Fintype.sum_prod_type] at h
  have hL : ∑ w : Fin b → Fin r → Bool, ∑ y' : Fin a → Fin r → Bool,
        (f.toMatrix ⊗ₖ (1 : Matrix _ _ R)) (u0, y0) (w, y') *
          (spinorPowBraid r R s a b).toMatrix (w, y') (x0, v0) =
      ∑ w : Fin b → Fin r → Bool,
        f.toMatrix u0 w * (spinorPowBraid r R s a b).toMatrix (w, y0) (x0, v0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single y0]
    · simp [Matrix.kroneckerMap_apply]
    · intro y' _ hy'; simp [Matrix.kroneckerMap_apply, Ne.symm hy']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : ∑ x' : Fin a → Fin r → Bool, ∑ w : Fin b' → Fin r → Bool,
        (spinorPowBraid r R s a b').toMatrix (u0, y0) (x', w) *
          ((1 : Matrix _ _ R) ⊗ₖ f.toMatrix) (x', w) (x0, v0) =
      ∑ w : Fin b' → Fin r → Bool,
        (spinorPowBraid r R s a b').toMatrix (u0, y0) (x0, w) * f.toMatrix w v0 := by
    rw [Finset.sum_eq_single x0]
    · refine Finset.sum_congr rfl fun w _ ↦ by simp [Matrix.kroneckerMap_apply]
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, hx']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [← hL, ← hR]; exact h

/-- Naturality of `spinorPowBraid` in the right factor $b$. -/
theorem spinorPowBraid_natural_right {r b b' : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b')) :
    ∀ a : ℕ,
      (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s a))).comp
          (spinorPowBraid r R s a b) =
        (spinorPowBraid r R s a b').comp
          (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a)) f)
  | 0 => by
    ext ⟨u, y⟩ ⟨x, z⟩
    have hyx : y = x := Subsingleton.elim y x
    have h0 : ∀ (n : ℕ) (p : (Fin n → Fin r → Bool) × (Fin 0 → Fin r → Bool))
        (q : (Fin 0 → Fin r → Bool) × (Fin n → Fin r → Bool)),
        (spinorPowBraid r R s 0 n).toMatrix p q = if p.1 = q.2 then 1 else 0 := by
      intro n ⟨p1, p2⟩ ⟨q1, q2⟩
      have hlev : soOddRhoLevel r ((SoOddQMod.spinorPow r R s 0).wt p2) =
          soOddRhoLevel r ((SoOddQMod.spinorPow r R s 0).wt q1) := by
        rw [Subsingleton.elim p2 q1]
      rw [spinorPowBraid_rhoLevel_eq r 0 n p1 p2 q1 q2 hlev]
      simp [Subsingleton.elim p2 q1, SoOddQMod.spinorPow_wt]
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type, h0]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single u]
          · simp [Matrix.kroneckerMap_apply, hyx]
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro w _ hw; exact (hw (Subsingleton.elim w y)).elim
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro w _ hw; exact (hw (Subsingleton.elim w x)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hv]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  | a + 1 => by
    have ih := spinorPowBraid_natural_right f a
    have h1 :
        (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s 1))).comp
            (spinorPowBraid r R s 1 b) =
          (spinorPowBraid r R s 1 b').comp
            (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s 1)) f) := by
      have hnb := betaSMSpinorPow_natural f
      have hb := spinorPowBraid_one_left r R s b
      have hb' := spinorPowBraid_one_left r R s b'
      ext ⟨u, y⟩ ⟨x, z⟩
      have hnat := congrArg (fun φ : SoOddQHom _ _ ↦ φ.toMatrix (u, y 0) (x 0, z)) hnb
      rw [← hb, ← hb'] at hnat
      have hLHS : ∀ (n : ℕ)
          (g : SoOddQHom ((SoOddQMod.spinorPow r R s 1).tensor (SoOddQMod.spinorPow r R s b))
            ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinorPow r R s 1)))
          (p1 : Fin n → Fin r → Bool) (p2 : Fin 1 → Fin r → Bool)
          (q1 : Fin 1 → Fin r → Bool) (q2 : Fin b → Fin r → Bool),
          (((SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s n))
              (spinorPowOneIso r R s)).comp g).comp
            (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s)
              (SoOddQHom.id (SoOddQMod.spinorPow r R s b)))).toMatrix
            (p1, p2 0) (q1 0, q2) = g.toMatrix (p1, p2) (q1, q2) := by
        intro n g p1 p2 q1 q2
        have hp1 := kronecker_perm_right (α := Fin n → Fin r → Bool)
          (Equiv.funUnique (Fin 1) (Fin r → Bool)) _ (spinorPowOneIso_toMatrix r R s)
        have hp2 := kronecker_perm_left (β := Fin b → Fin r → Bool)
          (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm _ (spinorPowOneIsoInv_toMatrix r R s)
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
        rw [Matrix.mul_assoc, perm_mul_left_apply _ _ _ hp1, mul_perm_right_apply _ _ _ hp2]
        have heq1 : (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (p2 0) = p2 := by
          ext j; simp [Subsingleton.elim j 0]
        have heq2 : (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm (q1 0) = q1 := by
          ext j; simp [Subsingleton.elim j 0]
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Prod.map_apply, heq1, heq2]
      have hL1 : ((SoOddQHom.tensorHom f (SoOddQHom.id _)).comp
          (((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
            (spinorPowBraid r R s 1 b)).comp
            (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s) (SoOddQHom.id _)))) =
          ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
            ((SoOddQHom.tensorHom f (SoOddQHom.id _)).comp (spinorPowBraid r R s 1 b))).comp
            (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s) (SoOddQHom.id _)) := by
        ext c d
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
          ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have hR1 : ((((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
            (spinorPowBraid r R s 1 b')).comp
            (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s) (SoOddQHom.id _))).comp
            (SoOddQHom.tensorHom (SoOddQHom.id _) f)) =
          ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
            ((spinorPowBraid r R s 1 b').comp (SoOddQHom.tensorHom (SoOddQHom.id _) f))).comp
            (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s) (SoOddQHom.id _)) := by
        ext c d
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
          Matrix.mul_assoc]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hL1, hR1] at hnat
      rwa [hLHS b' _ u y x z, hLHS b' _ u y x z] at hnat
    ext ⟨u, y⟩ ⟨x, z⟩
    have hLentry :
        ((SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s (a + 1)))).comp
          (spinorPowBraid r R s (a + 1) b)).toMatrix (u, y) (x, z) =
        ∑ w : Fin b → Fin r → Bool,
          f.toMatrix u w * (spinorPowBraid r R s (a + 1) b).toMatrix (w, y) (x, z) := by
      simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
        Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [Matrix.kroneckerMap_apply]
      · intro v _ hv; simp [Matrix.kroneckerMap_apply, Ne.symm hv]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRentry :
        ((spinorPowBraid r R s (a + 1) b').comp
          (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s (a + 1))) f)).toMatrix
          (u, y) (x, z) =
        ∑ w : Fin b' → Fin r → Bool,
          (spinorPowBraid r R s (a + 1) b').toMatrix (u, y) (x, w) * f.toMatrix w z := by
      simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
        Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [Matrix.kroneckerMap_apply]
      · intro v _ hv
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, hv]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLentry, hRentry]
    let y1 := (finAppendEquiv a 1 (Fin r → Bool)).symm y
    let x1 := (finAppendEquiv a 1 (Fin r → Bool)).symm x
    have hy : y = finAppendEquiv a 1 _ (y1.1, y1.2) :=
      ((finAppendEquiv a 1 _).apply_symm_apply y).symm
    have hx : x = finAppendEquiv a 1 _ (x1.1, x1.2) :=
      ((finAppendEquiv a 1 _).apply_symm_apply x).symm
    rw [hy, hx]
    simp_rw [spinorPowBraid_append_left_entry r a 1]
    calc ∑ w : Fin b → Fin r → Bool,
          f.toMatrix u w *
            ∑ v : Fin b → Fin r → Bool,
              (spinorPowBraid r R s a b).toMatrix (w, y1.1) (x1.1, v) *
                (spinorPowBraid r R s 1 b).toMatrix (v, y1.2) (x1.2, z)
        = ∑ v : Fin b → Fin r → Bool,
            (∑ w : Fin b → Fin r → Bool,
              f.toMatrix u w * (spinorPowBraid r R s a b).toMatrix (w, y1.1) (x1.1, v)) *
            (spinorPowBraid r R s 1 b).toMatrix (v, y1.2) (x1.2, z) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ v : Fin b → Fin r → Bool,
            (∑ w' : Fin b' → Fin r → Bool,
              (spinorPowBraid r R s a b').toMatrix (u, y1.1) (x1.1, w') * f.toMatrix w' v) *
            (spinorPowBraid r R s 1 b).toMatrix (v, y1.2) (x1.2, z) := by
          refine Finset.sum_congr rfl fun v _ ↦ by
            rw [braid_natural_right_entry f ih u y1.1 x1.1 v]
      _ = ∑ w' : Fin b' → Fin r → Bool,
            (spinorPowBraid r R s a b').toMatrix (u, y1.1) (x1.1, w') *
            (∑ v : Fin b → Fin r → Bool,
              f.toMatrix w' v * (spinorPowBraid r R s 1 b).toMatrix (v, y1.2) (x1.2, z)) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ mul_assoc _ _ _
      _ = ∑ w' : Fin b' → Fin r → Bool,
            (spinorPowBraid r R s a b').toMatrix (u, y1.1) (x1.1, w') *
            (∑ v' : Fin b' → Fin r → Bool,
              (spinorPowBraid r R s 1 b').toMatrix (w', y1.2) (x1.2, v') * f.toMatrix v' z) := by
          refine Finset.sum_congr rfl fun w' _ ↦ by
            rw [braid_natural_right_entry f h1 w' y1.2 x1.2 z]
      _ = ∑ v' : Fin b' → Fin r → Bool,
            (∑ w' : Fin b' → Fin r → Bool,
              (spinorPowBraid r R s a b').toMatrix (u, y1.1) (x1.1, w') *
                (spinorPowBraid r R s 1 b').toMatrix (w', y1.2) (x1.2, v')) *
            f.toMatrix v' z := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v' _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w' _ ↦ (mul_assoc _ _ _).symm

end

end GridBraiding
end CategoryTheory
