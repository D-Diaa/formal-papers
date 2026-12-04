/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddHighest

/-!
# Single-Spinor Braiding via Laurent Base Change for $U_q(\mathfrak{so}_{2r+1})$

This file proves naturality of `betaMSMat`, lifts `betaMSOfReg` from the Laurent polynomial
domain `AddMonoidAlgebra ℤ ℤ` to obtain natural invertible single-spinor braidings
`betaMSSpinorPow` ($S^{\otimes n} \otimes S \cong S \otimes S^{\otimes n}$) and
`betaSMSpinorPow` ($S \otimes S^{\otimes n} \cong S^{\otimes n} \otimes S$) over any
commutative ring `R` and any unit `s : Rˣ`, and establishes the left single-spinor hexagon law.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 2. Naturality, Laurent Base Change, `betaMSSpinorPow`, and `betaSMSpinorPow` -/

section SingleSpinorBraiding

section Naturality

variable {R : Type*} [CommRing R] {s : Rˣ}

private lemma betaMSMat_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    betaMSMat M = soOddSwapDiag M (SoOddQMod.spinor r R s) * thetaMS M := rfl

private lemma qComm_intertwine {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : R) (F : Matrix κ ι R)
    {A₁ B₁ : Matrix ι ι R} {A₂ B₂ : Matrix κ κ R}
    (hA : F * A₁ = A₂ * F) (hB : F * B₁ = B₂ * F) :
    F * qComm u A₁ B₁ = qComm u A₂ B₂ * F := by
  simp only [qComm_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc F B₁, hB, Matrix.mul_assoc B₂ F A₁, hA, ← Matrix.mul_assoc]

private lemma soOddE_intertwine {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) (k : ℕ) :
    f.toMatrix * soOddE M k = soOddE N k * f.toMatrix := by
  by_cases hk : k < r
  · rw [soOddE_of_lt M hk, soOddE_of_lt N hk]; exact f.comm_e ⟨k, hk⟩
  · have hM : soOddE M k = 0 := by
      change (if h : k < r then M.eOp ⟨k, h⟩ else 0) = 0; simp [hk]
    have hN : soOddE N k = 0 := by
      change (if h : k < r then N.eOp ⟨k, h⟩ else 0) = 0; simp [hk]
    rw [hM, hN, Matrix.mul_zero, Matrix.zero_mul]

private lemma soOddEm_intertwine {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) {i j : ℕ} (hij : i < j) (hj : j < r) :
    f.toMatrix * soOddEm M i j = soOddEm N i j * f.toMatrix := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  induction d generalizing i with
  | zero =>
    rw [add_zero, soOddEm_succ M hj, soOddEm_succ N hj]
    exact soOddE_intertwine f i
  | succ d ih =>
    rw [soOddEm_step M (by omega) hj, soOddEm_step N (by omega) hj]
    have h1 : i + (d + 1) + 1 = (i + 1) + d + 1 := by omega
    rw [h1]
    exact qComm_intertwine _ f.toMatrix (soOddE_intertwine f i)
      (ih (i := i + 1) (by omega) (by omega))

private lemma soOddEs_intertwine {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) {i : ℕ} (hi : i < r) :
    f.toMatrix * soOddEs M i = soOddEs N i * f.toMatrix := by
  obtain ⟨d, hdr, hd⟩ : ∃ d, d ≤ r - 1 ∧ i = r - 1 - d := ⟨r - 1 - i, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEs_last M (by omega), soOddEs_last N (by omega)]
    exact soOddE_intertwine f (r - 1)
  | succ d ih =>
    rw [soOddEs_step M (by omega), soOddEs_step N (by omega),
      show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
    exact qComm_intertwine _ f.toMatrix (soOddE_intertwine f _) (ih (by omega) (by omega))

private lemma soOddEp_intertwine {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) {i j : ℕ} (hij : i < j) (hj : j < r) :
    f.toMatrix * soOddEp M i j = soOddEp N i j * f.toMatrix := by
  obtain ⟨d, hdr, hd⟩ : ∃ d, d ≤ r - 1 ∧ j = r - 1 - d := ⟨r - 1 - j, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega), soOddEp_last N (by omega)]
    exact qComm_intertwine _ f.toMatrix (soOddEs_intertwine f (by omega))
      (soOddE_intertwine f (r - 1))
  | succ d ih =>
    rw [soOddEp_step M (by omega) (by omega), soOddEp_step N (by omega) (by omega),
      show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
    exact qComm_intertwine _ f.toMatrix (ih (by omega) (by omega) (by omega))
      (soOddE_intertwine f _)

private lemma thetaBlockDiff_natural {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) {i : ℕ} (hi : i < r) :
    (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) * thetaBlockDiff M i =
      thetaBlockDiff N i * (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
  have hK : ∀ (A₁ : Matrix ι ι R) (A₂ : Matrix κ κ R)
      (B : Matrix (Fin r → Bool) (Fin r → Bool) R),
      f.toMatrix * A₁ = A₂ * f.toMatrix →
      (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) * (A₁ ⊗ₖ B) =
        (A₂ ⊗ₖ B) * (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
    intro A₁ A₂ B h
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.mul_one]
  rw [thetaBlockDiff_def, thetaBlockDiff_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ioo] at hj
      rw [hK _ _ _ (soOddEm_intertwine f hj.1 hj.2)]
    · rw [hK _ _ _ (soOddEs_intertwine f hi)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    rw [hK _ _ _ (soOddEp_intertwine f hj.1 hj.2)]

/-- Naturality of `betaMSMat` with respect to every intertwiner `f : SoOddQHom M N`, holding over
any commutative ring `R` and any unit `s : Rˣ`. -/
theorem betaMSMat_natural {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) :
    ((1 : Matrix (Fin r → Bool) (Fin r → Bool) R) ⊗ₖ f.toMatrix) * betaMSMat M =
      betaMSMat N * (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
  have htheta :
      (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) * thetaMS M =
        thetaMS N * (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
    have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) →
        (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) * (l.map (thetaBlock M)).prod =
          (l.map (thetaBlock N)).prod *
            (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a List.mem_cons_self
        have ht : ∀ i ∈ t, i < r := fun i hi ↦ hl i (List.mem_cons_of_mem a hi)
        simp only [List.map_cons, List.prod_cons]
        have hb : (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) * thetaBlock M a =
            thetaBlock N a * (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
          rw [thetaBlock_def, thetaBlock_def, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul, thetaBlockDiff_natural f ha]
        rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, ih ht, ← Matrix.mul_assoc]
    rw [thetaMS_def, thetaMS_def]
    exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi)
  have hsd :
      ((1 : Matrix (Fin r → Bool) (Fin r → Bool) R) ⊗ₖ f.toMatrix) *
          soOddSwapDiag M (SoOddQMod.spinor r R s) =
        soOddSwapDiag N (SoOddQMod.spinor r R s) *
          (f.toMatrix ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) := by
    ext ⟨c, y⟩ ⟨x, b⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (b, x), Finset.sum_eq_single (y, c)]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, soOddSwapDiag_apply,
        Prod.swap_prod_mk, ↓reduceIte]
      by_cases hcb : c = b
      · subst hcb
        simp only [↓reduceIte, one_mul, mul_one]
        by_cases hfx : f.toMatrix y x = 0
        · simp [hfx]
        · rw [f.wt_eq y x hfx, mul_comm]
      · simp [hcb]
    · intro z _ hzy
      have hne : (c, y) ≠ z.swap := fun h ↦ hzy (by rw [← Prod.swap_swap z, ← h]; rfl)
      simp [soOddSwapDiag_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hzx; simp [soOddSwapDiag_apply, hzx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [betaMSMat_eq, betaMSMat_eq, ← Matrix.mul_assoc, hsd, Matrix.mul_assoc, htheta,
    ← Matrix.mul_assoc]

end Naturality

section BaseChangeAndLaurent

private lemma soOddQMod_eq {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {M N : SoOddQMod r R s ι}
    (hwt : M.wt = N.wt) (he : M.eOp = N.eOp) (hf : M.fOp = N.fOp) : M = N := by
  cases M; cases N; simp only [SoOddQMod.mk.injEq]; exact ⟨hwt, he, hf⟩

private lemma spinor_baseChange_eq (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (s : Rˣ) :
    (SoOddQMod.spinor r R s).baseChange φ = SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s) :=
  soOddQMod_eq rfl (funext fun i ↦ spinorE_map r φ i) (funext fun i ↦ spinorF_map r φ i)

private lemma tensor_baseChange_eq {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (M.tensor N).baseChange φ = (M.baseChange φ).tensor (N.baseChange φ) := by
  have hsq : ∀ n : ℤ, φ ((((s ^ 2 : Rˣ) ^ n : Rˣ) : R)) =
      ((((Units.map φ.toMonoidHom s) ^ 2 : R'ˣ) ^ n : R'ˣ) : R') := fun n ↦ by
    rw [← map_pow (Units.map φ.toMonoidHom) s 2]
    exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) (s ^ 2) n)
  refine soOddQMod_eq rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · ext ⟨y1, y2⟩ ⟨x1, x2⟩
    change φ ((M.tensor N).eOp i (y1, y2) (x1, x2)) = _
    simp only [SoOddQMod.tensor_eOp_apply, map_add, map_mul, SoOddQMod.kOp_apply]
    congr 1
    · congr 1
      split_ifs
      · exact hsq _
      · exact map_zero φ
    · congr 1; split_ifs <;> simp
  · ext ⟨y1, y2⟩ ⟨x1, x2⟩
    change φ ((M.tensor N).fOp i (y1, y2) (x1, x2)) = _
    simp only [SoOddQMod.tensor_fOp_apply, map_add, map_mul, SoOddQMod.kInvOp_apply]
    congr 1
    · congr 1; split_ifs <;> simp
    · congr 1
      split_ifs
      · exact hsq _
      · exact map_zero φ

private lemma neg_baseChange_eq {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : SoOddQMod r R s ι) :
    M.neg.baseChange φ = (M.baseChange φ).neg :=
  soOddQMod_eq rfl rfl rfl

lemma spinorPow_baseChange_eq (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) (n : ℕ) :
    (SoOddQMod.spinorPow r R s n).baseChange φ =
      SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n :=
  soOddQMod_eq
    (funext fun f ↦ by
      change (SoOddQMod.spinorPow r R s n).wt f =
        (SoOddQMod.spinorPow r R' (Units.map φ.toMonoidHom s) n).wt f
      simp only [SoOddQMod.spinorPow_wt])
    (funext fun i ↦ spinorPow_eOp_map r φ s n i)
    (funext fun i ↦ spinorPow_fOp_map r φ s n i)

private lemma betaMSMat_intertwine_of_baseChange {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} (hreg : SoOddQReg s) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : Fin r) :
    betaMSMat (M.baseChange φ) *
        ((M.baseChange φ).tensor (SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s))).eOp k =
      ((SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s)).tensor (M.baseChange φ)).eOp k *
        betaMSMat (M.baseChange φ) ∧
    betaMSMat (M.baseChange φ) *
        ((M.baseChange φ).tensor (SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s))).fOp k =
      ((SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s)).tensor (M.baseChange φ)).fOp k *
        betaMSMat (M.baseChange φ) := by
  have he := congrArg (Matrix.map · φ) (betaMSMat_intertwine_eOp M hreg k)
  have hf := congrArg (Matrix.map · φ) (betaMSMat_intertwine_fOp M hreg k)
  rw [Matrix.map_mul, Matrix.map_mul, betaMSMat_baseChange φ M] at he hf
  have h1 := tensor_baseChange_eq φ M (SoOddQMod.spinor r R s)
  have h2 := tensor_baseChange_eq φ (SoOddQMod.spinor r R s) M
  rw [spinor_baseChange_eq r φ s] at h1 h2
  constructor
  · have he1 : ((M.tensor (SoOddQMod.spinor r R s)).eOp k).map φ =
        ((M.baseChange φ).tensor (SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s))).eOp k :=
      congrArg (fun X : SoOddQMod _ _ _ _ ↦ X.eOp k) h1
    have he2 : (((SoOddQMod.spinor r R s).tensor M).eOp k).map φ =
        ((SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s)).tensor (M.baseChange φ)).eOp k :=
      congrArg (fun X : SoOddQMod _ _ _ _ ↦ X.eOp k) h2
    rwa [he1, he2] at he
  · have hf1 : ((M.tensor (SoOddQMod.spinor r R s)).fOp k).map φ =
        ((M.baseChange φ).tensor (SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s))).fOp k :=
      congrArg (fun X : SoOddQMod _ _ _ _ ↦ X.fOp k) h1
    have hf2 : (((SoOddQMod.spinor r R s).tensor M).fOp k).map φ =
        ((SoOddQMod.spinor r R' (Units.map φ.toMonoidHom s)).tensor (M.baseChange φ)).fOp k :=
      congrArg (fun X : SoOddQMod _ _ _ _ ↦ X.fOp k) h2
    rwa [hf1, hf2] at hf

/-- The indeterminate unit $s = T \in (\mathbb{Z}[T, T^{-1}])^\times$. -/
noncomputable def soOddLaurentS : (AddMonoidAlgebra ℤ ℤ)ˣ where
  val := AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)
  inv := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]

/-- Evaluation ring homomorphism $\mathbb{Z}[T, T^{-1}] \to R$ sending $T \mapsto s$. -/
noncomputable def soOddLaurentEval (R : Type*) [CommRing R] (s : Rˣ) :
    AddMonoidAlgebra ℤ ℤ →+* R :=
  (AddMonoidAlgebra.lift _ _ _
    { toFun := fun x : Multiplicative ℤ ↦ ((s ^ Multiplicative.toAdd x : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp [toAdd_mul, zpow_add, Units.val_mul] }).toRingHom

lemma unitsMap_soOddLaurentEval (R : Type*) [CommRing R] (s : Rˣ) :
    Units.map (soOddLaurentEval R s).toMonoidHom soOddLaurentS = s := by
  ext
  change (soOddLaurentEval R s) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = (s : R)
  unfold soOddLaurentEval
  change (AddMonoidAlgebra.lift ℤ R ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ))) = (s : R)
  rw [AddMonoidAlgebra.lift_single]
  simp

/-- The Laurent polynomial unit `soOddLaurentS` satisfies `SoOddQReg`. -/
lemma soOddQReg_laurent : SoOddQReg soOddLaurentS where
  reg2 a ha := by
    have hne : ((soOddLaurentS ^ 4 : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) +
        ((soOddLaurentS⁻¹ ^ 4 : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) ≠ 0 := by
      intro hz
      have h1 := congrArg (soOddLaurentEval ℤ 1) hz
      have hs : (soOddLaurentEval ℤ 1) (soOddLaurentS : AddMonoidAlgebra ℤ ℤ) = 1 :=
        congrArg Units.val (unitsMap_soOddLaurentEval ℤ 1)
      have hsi : (soOddLaurentEval ℤ 1) ((soOddLaurentS⁻¹ : (AddMonoidAlgebra ℤ ℤ)ˣ) :
          AddMonoidAlgebra ℤ ℤ) = 1 := by
        have := congrArg Units.val
          (show Units.map (soOddLaurentEval ℤ 1).toMonoidHom soOddLaurentS⁻¹ = 1 by
            rw [map_inv, unitsMap_soOddLaurentEval]; simp)
        exact this
      simp only [map_add, map_zero, Units.val_pow_eq_pow_val, map_pow, hs, hsi] at h1
      omega
    exact (mul_eq_zero.mp ha).resolve_left hne
  reg3 a ha := by
    have hne : ((soOddLaurentS ^ 4 : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) + 1 +
        ((soOddLaurentS⁻¹ ^ 4 : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) ≠ 0 := by
      intro hz
      have h1 := congrArg (soOddLaurentEval ℤ 1) hz
      have hs : (soOddLaurentEval ℤ 1) (soOddLaurentS : AddMonoidAlgebra ℤ ℤ) = 1 :=
        congrArg Units.val (unitsMap_soOddLaurentEval ℤ 1)
      have hsi : (soOddLaurentEval ℤ 1) ((soOddLaurentS⁻¹ : (AddMonoidAlgebra ℤ ℤ)ˣ) :
          AddMonoidAlgebra ℤ ℤ) = 1 := by
        have := congrArg Units.val
          (show Units.map (soOddLaurentEval ℤ 1).toMonoidHom soOddLaurentS⁻¹ = 1 by
            rw [map_inv, unitsMap_soOddLaurentEval]; simp)
        exact this
      simp only [map_add, map_one, map_zero, Units.val_pow_eq_pow_val, map_pow, hs, hsi] at h1
      omega
    exact (mul_eq_zero.mp ha).resolve_left hne

/-- `betaMSMat` intertwines the $U_q(\mathfrak{so}_{2r+1})$ action on `spinorPow n ⊗ S` over any
commutative ring `R` and unit `s : Rˣ`. -/
lemma betaMSMat_spinorPow_intertwine (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (n : ℕ) (k : Fin r) :
    betaMSMat (SoOddQMod.spinorPow r R s n) *
        ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)).eOp k =
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)).eOp k *
        betaMSMat (SoOddQMod.spinorPow r R s n) ∧
    betaMSMat (SoOddQMod.spinorPow r R s n) *
        ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)).fOp k =
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)).fOp k *
        betaMSMat (SoOddQMod.spinorPow r R s n) := by
  let φ := soOddLaurentEval R s
  have h := betaMSMat_intertwine_of_baseChange φ soOddQReg_laurent
    (SoOddQMod.spinorPow r (AddMonoidAlgebra ℤ ℤ) soOddLaurentS n) k
  rw [spinorPow_baseChange_eq r φ soOddLaurentS n] at h
  have hs : Units.map φ.toMonoidHom soOddLaurentS = s := unitsMap_soOddLaurentEval R s
  rw [hs] at h
  exact h

/-- `betaMSMat` intertwines the $U_q(\mathfrak{so}_{2r+1})$ action on `(spinorPow n).neg ⊗ S` over
any commutative ring `R` and unit `s : Rˣ`. -/
lemma betaMSMat_spinorPowNeg_intertwine (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (n : ℕ) (k : Fin r) :
    betaMSMat (SoOddQMod.spinorPow r R s n).neg *
        ((SoOddQMod.spinorPow r R s n).neg.tensor (SoOddQMod.spinor r R s)).eOp k =
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n).neg).eOp k *
        betaMSMat (SoOddQMod.spinorPow r R s n).neg ∧
    betaMSMat (SoOddQMod.spinorPow r R s n).neg *
        ((SoOddQMod.spinorPow r R s n).neg.tensor (SoOddQMod.spinor r R s)).fOp k =
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n).neg).fOp k *
        betaMSMat (SoOddQMod.spinorPow r R s n).neg := by
  let φ := soOddLaurentEval R s
  have h := betaMSMat_intertwine_of_baseChange φ soOddQReg_laurent
    (SoOddQMod.spinorPow r (AddMonoidAlgebra ℤ ℤ) soOddLaurentS n).neg k
  rw [neg_baseChange_eq φ, spinorPow_baseChange_eq r φ soOddLaurentS n] at h
  have hs : Units.map φ.toMonoidHom soOddLaurentS = s := unitsMap_soOddLaurentEval R s
  rw [hs] at h
  exact h

/-- Package `betaMSInvMat M` as a `SoOddQHom` once `betaMSMat M` intertwines `eOp` and `fOp`. -/
def betaMSInvOfHom {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : SoOddQMod r R s ι)
    (he : ∀ k, betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).eOp k =
      ((SoOddQMod.spinor r R s).tensor M).eOp k * betaMSMat M)
    (hf : ∀ k, betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).fOp k =
      ((SoOddQMod.spinor r R s).tensor M).fOp k * betaMSMat M) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor M) (M.tensor (SoOddQMod.spinor r R s)) where
  toMatrix := betaMSInvMat M
  wt_eq := betaMSInvMat_wt M
  comm_e k := by
    calc betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).eOp k
        = betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).eOp k *
            (betaMSMat M * betaMSInvMat M) := by rw [betaMSMat_mul_inv, Matrix.mul_one]
      _ = betaMSInvMat M * (betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).eOp k) *
            betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M * _), Matrix.mul_assoc (betaMSInvMat M),
            ← he k, Matrix.mul_assoc]
      _ = (M.tensor (SoOddQMod.spinor r R s)).eOp k * betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M), betaMSInvMat_mul, Matrix.one_mul]
  comm_f k := by
    calc betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).fOp k
        = betaMSInvMat M * ((SoOddQMod.spinor r R s).tensor M).fOp k *
            (betaMSMat M * betaMSInvMat M) := by rw [betaMSMat_mul_inv, Matrix.mul_one]
      _ = betaMSInvMat M * (betaMSMat M * (M.tensor (SoOddQMod.spinor r R s)).fOp k) *
            betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M * _), Matrix.mul_assoc (betaMSInvMat M),
            ← hf k, Matrix.mul_assoc]
      _ = (M.tensor (SoOddQMod.spinor r R s)).fOp k * betaMSInvMat M := by
          rw [← Matrix.mul_assoc (betaMSInvMat M), betaMSInvMat_mul, Matrix.one_mul]

/-- Universal spinor braiding $c_{S^{\otimes n}, S} : S^{\otimes n} \otimes S \xrightarrow{\sim}
S \otimes S^{\otimes n}$ over any commutative ring `R` and unit `s : Rˣ`. -/
def betaMSSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s))
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)) where
  toMatrix := betaMSMat (SoOddQMod.spinorPow r R s n)
  wt_eq := betaMSMat_wt _
  comm_e k := (betaMSMat_spinorPow_intertwine r R s n k).1
  comm_f k := (betaMSMat_spinorPow_intertwine r R s n k).2

/-- Universal inverse spinor braiding
$c_{S^{\otimes n}, S}^{-1} : S \otimes S^{\otimes n} \xrightarrow{\sim}
S^{\otimes n} \otimes S$. -/
def betaMSInvSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n))
      ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)) :=
  betaMSInvOfHom (SoOddQMod.spinorPow r R s n)
    (fun k ↦ (betaMSMat_spinorPow_intertwine r R s n k).1)
    (fun k ↦ (betaMSMat_spinorPow_intertwine r R s n k).2)

@[simp] lemma betaMSSpinorPow_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (betaMSSpinorPow r R s n).toMatrix = betaMSMat (SoOddQMod.spinorPow r R s n) := rfl

@[simp] lemma betaMSInvSpinorPow_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (betaMSInvSpinorPow r R s n).toMatrix = betaMSInvMat (SoOddQMod.spinorPow r R s n) := rfl

@[simp] lemma betaMSSpinorPow_comp_inv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (betaMSSpinorPow r R s n).comp (betaMSInvSpinorPow r R s n) =
      SoOddQHom.id ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)) := by
  ext y x
  change (betaMSMat (SoOddQMod.spinorPow r R s n) *
    betaMSInvMat (SoOddQMod.spinorPow r R s n)) y x = _
  rw [betaMSMat_mul_inv]; rfl

@[simp] lemma betaMSInvSpinorPow_comp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (betaMSInvSpinorPow r R s n).comp (betaMSSpinorPow r R s n) =
      SoOddQHom.id ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)) := by
  ext y x
  change (betaMSInvMat (SoOddQMod.spinorPow r R s n) *
    betaMSMat (SoOddQMod.spinorPow r R s n)) y x = _
  rw [betaMSInvMat_mul]; rfl

lemma betaMSSpinorPow_natural {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinor r R s)) f).comp
        (betaMSSpinorPow r R s m) =
      (betaMSSpinorPow r R s n).comp
        (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinor r R s))) := by
  ext y x
  exact congrArg (fun A : Matrix _ _ R ↦ A y x) (betaMSMat_natural f)

/-- Universal braiding on the Chevalley-negated spinor power `(spinorPow n).neg ⊗ S`. -/
def betaMSNegSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s n).neg.tensor (SoOddQMod.spinor r R s))
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n).neg) where
  toMatrix := betaMSMat (SoOddQMod.spinorPow r R s n).neg
  wt_eq := betaMSMat_wt _
  comm_e k := (betaMSMat_spinorPowNeg_intertwine r R s n k).1
  comm_f k := (betaMSMat_spinorPowNeg_intertwine r R s n k).2

/-- Inverse universal braiding on the Chevalley-negated spinor power `S ⊗ (spinorPow n).neg`. -/
def betaMSInvNegSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n).neg)
      ((SoOddQMod.spinorPow r R s n).neg.tensor (SoOddQMod.spinor r R s)) :=
  betaMSInvOfHom (SoOddQMod.spinorPow r R s n).neg
    (fun k ↦ (betaMSMat_spinorPowNeg_intertwine r R s n k).1)
    (fun k ↦ (betaMSMat_spinorPowNeg_intertwine r R s n k).2)

/-- Dual single-spinor braiding $c_{S, S^{\otimes n}} : S \otimes S^{\otimes n}
\xrightarrow{\sim} S^{\otimes n} \otimes S$, constructed from `betaMS` on
$(S^{\otimes n})^{\mathrm{neg}}$ via Chevalley negation duality. -/
def betaSMSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n))
      ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)) :=
  let M := SoOddQMod.spinorPow r R s n
  let S := SoOddQMod.spinor r R s
  (tensorNegFlipIso S M).comp
    ((SoOddQHom.tensorHom (spinorNegIsoInv r R s) (SoOddQHom.id M.neg)).negMod.comp
      ((betaMSNegSpinorPow r R s n).negMod.comp
        ((SoOddQHom.tensorHom (SoOddQHom.id M.neg) (spinorNegIso r R s)).negMod.comp
          (tensorNegFlipIsoInv M S))))

/-- Inverse dual single-spinor braiding $c_{S, S^{\otimes n}}^{-1} : S^{\otimes n} \otimes S
\xrightarrow{\sim} S \otimes S^{\otimes n}$. -/
def betaSMInvSpinorPow (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s))
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)) :=
  let M := SoOddQMod.spinorPow r R s n
  let S := SoOddQMod.spinor r R s
  (tensorNegFlipIso M S).comp
    ((SoOddQHom.tensorHom (SoOddQHom.id M.neg) (spinorNegIsoInv r R s)).negMod.comp
      ((betaMSInvNegSpinorPow r R s n).negMod.comp
        ((SoOddQHom.tensorHom (spinorNegIso r R s) (SoOddQHom.id M.neg)).negMod.comp
          (tensorNegFlipIsoInv S M))))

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

lemma betaSMSpinorPow_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (y : (Fin n → Fin r → Bool) × (Fin r → Bool))
    (x : (Fin r → Bool) × (Fin n → Fin r → Bool)) :
    (betaSMSpinorPow r R s n).toMatrix y x =
      betaMSMat (SoOddQMod.spinorPow r R s n).neg
        (spinorNotEquiv r y.2, y.1) (x.2, spinorNotEquiv r x.1) := by
  unfold betaSMSpinorPow
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.negMod_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  have h1 : ∀ a b, ((spinorNegIsoInv r R s).toMatrix ⊗ₖ
        (1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R)) a b =
      if a = (Equiv.prodCongr (spinorNotEquiv r) (Equiv.refl _)) b then 1 else 0 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.kroneckerMap_apply, spinorNegIsoInv_toMatrix, Matrix.one_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases h1 : a1 = spinorNotEquiv r b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
  have h2 : ∀ a b, ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
        (spinorNegIso r R s).toMatrix) a b =
      if a = (Equiv.prodCongr (Equiv.refl _) (spinorNotEquiv r)) b then 1 else 0 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.kroneckerMap_apply, spinorNegIso_toMatrix, Matrix.one_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = spinorNotEquiv r b2 <;> simp [h1, h2]
  rw [perm_mul_left_apply (Equiv.prodComm _ _) _ _ (tensorNegFlipIso_toMatrix _ _),
    perm_mul_left_apply (Equiv.prodCongr (spinorNotEquiv r) (Equiv.refl _)) _ _ h1,
    ← Matrix.mul_assoc,
    mul_perm_right_apply (Equiv.prodComm _ _) _ _ (tensorNegFlipIsoInv_toMatrix _ _),
    mul_perm_right_apply (Equiv.prodCongr (Equiv.refl _) (spinorNotEquiv r)) _ _ h2]
  rfl

lemma betaSMSpinorPow_apply_top (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (y : (Fin n → Fin r → Bool) × (Fin r → Bool)) (x : Fin n → Fin r → Bool) :
    (betaSMSpinorPow r R s n).toMatrix y (spinorTop r, x) =
      if y = (x, spinorTop r) then
        ((s ^ soOddWeightDot r (spinorWt r (spinorTop r))
          ((SoOddQMod.spinorPow r R s n).wt x) : Rˣ) : R)
      else 0 := by
  rw [betaSMSpinorPow_toMatrix, spinorNotEquiv_top, betaMSMat_apply_bot]
  have hiff : (spinorNotEquiv r y.2, y.1) = (spinorBot r, x) ↔ y = (x, spinorTop r) := by
    rcases y with ⟨y1, y2⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h2, rfl⟩
      refine ⟨rfl, ?_⟩
      have hinv : spinorNotEquiv r (spinorNotEquiv r y2) = y2 := (spinorNotEquiv r).left_inv y2
      simpa [hinv] using congrArg (spinorNotEquiv r) h2
    · rintro ⟨rfl, rfl⟩; simp
  simp only [hiff, SoOddQMod.neg_wt]
  split_ifs
  · have hwt : spinorWt r (spinorBot r) = -spinorWt r (spinorTop r) := by
      rw [← spinorNotEquiv_top, spinorWt_not]
    rw [hwt, soOddWeightDot_neg_left, soOddWeightDot_neg_right, neg_neg, soOddWeightDot_symm]
  · rfl

lemma betaSMSpinorPow_natural {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    (SoOddQHom.tensorHom f (SoOddQHom.id (SoOddQMod.spinor r R s))).comp
        (betaSMSpinorPow r R s m) =
      (betaSMSpinorPow r R s n).comp
        (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinor r R s)) f) := by
  ext ⟨y1, y2⟩ ⟨x1, x2⟩
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  have hnat := congrArg
    (fun A : Matrix _ _ R ↦ A (spinorNotEquiv r y2, y1) (x2, spinorNotEquiv r x1))
    (betaMSMat_natural f.negMod)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    SoOddQHom.negMod_toMatrix] at hnat ⊢
  rw [Finset.sum_eq_single (spinorNotEquiv r y2)] at hnat
  · rw [Finset.sum_comm] at hnat
    rw [Finset.sum_eq_single (spinorNotEquiv r x1)] at hnat
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single y2]
      · rw [Finset.sum_eq_single x1]
        · simpa [betaSMSpinorPow_toMatrix] using hnat
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro c _ hc
    simp only [Ne.symm hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Left hexagon for `betaMSSpinorPow`: braiding $S^{\otimes(a+b)} \cong S^{\otimes a} \otimes
S^{\otimes b}$ past $S$ equals braiding $S^{\otimes b}$ past $S$ then $S^{\otimes a}$ past $S$. -/
lemma betaMSSpinorPow_hexagon_left (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinor r R s))
        (spinorPowAddIsoInv r R s a b)).comp
      ((betaMSSpinorPow r R s (a + b)).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s a b)
          (SoOddQHom.id (SoOddQMod.spinor r R s)))) =
    (SoOddQHom.tensorAssoc (SoOddQMod.spinor r R s) (SoOddQMod.spinorPow r R s a)
      (SoOddQMod.spinorPow r R s b)).comp
      ((SoOddQHom.tensorHom (betaMSSpinorPow r R s a)
        (SoOddQHom.id (SoOddQMod.spinorPow r R s b))).comp
        ((SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinor r R s)
          (SoOddQMod.spinorPow r R s b)).comp
          ((SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a))
            (betaMSSpinorPow r R s b)).comp
            (SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)
              (SoOddQMod.spinor r R s))))) := by
  apply SoOddQHom.ext_tensor_spinor_bot
  rintro ⟨c, ⟨y1, y2⟩⟩ ⟨x1, x2⟩
  have h1 : ∀ u v, ((1 : Matrix (Fin r → Bool) (Fin r → Bool) R) ⊗ₖ
        (spinorPowAddIsoInv r R s a b).toMatrix) u v =
      if u = (Equiv.prodCongr (Equiv.refl _) (finAppendEquiv a b _).symm) v then 1 else 0 := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowAddIsoInv_toMatrix,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases ha : u1 = v1
    · simp [ha]; rfl
    · simp [ha]
  have h2 : ∀ u v, ((spinorPowAddIso r R s a b).toMatrix ⊗ₖ
        (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) u v =
      if u = (Equiv.prodCongr (finAppendEquiv a b _) (Equiv.refl _)) v then 1 else 0 := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowAddIso_toMatrix,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases ha : u2 = v2
    · simp [ha]; rfl
    · simp [ha]
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    betaMSSpinorPow_toMatrix]
  rw [perm_mul_left_apply _ _ _ h1, mul_perm_right_apply _ _ _ h2]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Prod.map_apply, betaMSMat_apply_bot]
  rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
  simp only [Equiv.prodAssoc_symm_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x1, spinorBot r), x2)]
  · rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
        (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
    simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      betaMSMat_apply_bot, ↓reduceIte, one_mul]
    have hiff : (c, finAppendEquiv a b _ (y1, y2)) =
        (spinorBot r, finAppendEquiv a b _ (x1, x2)) ↔
        (c, y1) = (spinorBot r, x1) ∧ y2 = x2 := by
      rw [Prod.mk.injEq, (finAppendEquiv a b _).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq,
        and_assoc]
    simp only [hiff]
    by_cases hcy : (c, y1) = (spinorBot r, x1) <;> by_cases hy2 : y2 = x2
    · simp only [hcy, hy2, and_self, ↓reduceIte, spinorPow_append_wt, soOddWeightDot_add_left,
        zpow_add, Units.val_mul, mul_one]
    · simp [hcy, hy2]
    · simp [hcy, hy2]
    · simp [hcy, hy2]
  · intro z _ hz
    rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
        (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
    simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      betaMSMat_apply_bot]
    by_cases h1' : z.1.1 = x1
    · have h2' : (z.1.2, z.2) ≠ (spinorBot r, x2) := fun h ↦ by
        rcases z with ⟨⟨z1, z2⟩, z3⟩
        simp only [Prod.mk.injEq] at h
        exact hz (Prod.ext (Prod.ext h1' h.1) h.2)
      simp [h2']
    · simp [h1']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Entrywise left hexagon identity for `betaMSMat` on `spinorPow (a + b)`. -/
lemma betaMSMat_append_entry (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ)
    (c : Fin r → Bool) (y1 : Fin a → Fin r → Bool) (y2 : Fin b → Fin r → Bool)
    (x1 : Fin a → Fin r → Bool) (x2 : Fin b → Fin r → Bool) (d : Fin r → Bool) :
    betaMSMat (SoOddQMod.spinorPow r R s (a + b)) (c, finAppendEquiv a b _ (y1, y2))
        (finAppendEquiv a b _ (x1, x2), d) =
      ∑ e : Fin r → Bool,
        betaMSMat (SoOddQMod.spinorPow r R s a) (c, y1) (x1, e) *
          betaMSMat (SoOddQMod.spinorPow r R s b) (e, y2) (x2, d) := by
  have h := congrArg (fun φ : SoOddQHom _ _ ↦ φ.toMatrix (c, (y1, y2)) ((x1, x2), d))
    (betaMSSpinorPow_hexagon_left r R s a b)
  have h1 : ∀ u v, ((1 : Matrix (Fin r → Bool) (Fin r → Bool) R) ⊗ₖ
        (spinorPowAddIsoInv r R s a b).toMatrix) u v =
      if u = (Equiv.prodCongr (Equiv.refl _) (finAppendEquiv a b _).symm) v then 1 else 0 := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowAddIsoInv_toMatrix,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases ha : u1 = v1
    · simp [ha]; rfl
    · simp [ha]
  have h2 : ∀ u v, ((spinorPowAddIso r R s a b).toMatrix ⊗ₖ
        (1 : Matrix (Fin r → Bool) (Fin r → Bool) R)) u v =
      if u = (Equiv.prodCongr (finAppendEquiv a b _) (Equiv.refl _)) v then 1 else 0 := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowAddIso_toMatrix,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
    by_cases ha : u2 = v2
    · simp [ha]; rfl
    · simp [ha]
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    betaMSSpinorPow_toMatrix] at h
  rw [perm_mul_left_apply _ _ _ h1, mul_perm_right_apply _ _ _ h2,
    perm_mul_left_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)] at h
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Prod.map_apply, Equiv.prodAssoc_symm_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.sum_eq_single x1]
  · rw [Finset.sum_comm, Finset.sum_eq_single y2]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
          (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
        mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
      simp [Matrix.kroneckerMap_apply]
    · intro z2 _ hz2
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hz2]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro z1 _ hz1
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    refine Finset.sum_eq_zero fun z2 _ ↦ ?_
    rw [perm_mul_left_apply (Equiv.prodAssoc _ _ _).symm _ _
        (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      mul_perm_right_apply (Equiv.prodAssoc _ _ _) _ _ (SoOddQHom.tensorAssoc_toMatrix _ _ _)]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hz1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end BaseChangeAndLaurent

end SingleSpinorBraiding
end CategoryTheory
