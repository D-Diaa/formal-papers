/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.WhittakerShalika.MirabolicRadical
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Rat.Init

/-!
# Semidirect Decompositions of the Mirabolic Group and Parabolic Radicals on $\mathrm{GL}_n$

Building on `PaperLib.NumberTheory.Automorphic.WhittakerShalika.MirabolicRadical`, this module
establishes the conjugation law, explicit Levi projection, normality of the abelian unipotent
radical, semidirect product factorizations of $P_{n+1}(R)$ and $U_{n+1}(R)$, the standard
$(p, q)$-parabolic block unipotent radical $N_{p,q}(R) \simeq M_{p \times q}(R)$, and classical
rational/integral witnesses and non-normality counterexamples over any commutative ring $R$,
following Shalika (1974), Piatetski-Shapiro (1979), and Jacquet--Shalika (1981):

* **Conjugation law, Levi projection, and normality**:
  `Automorphic.MirabolicGroup.leviBlockGL_conj_mirabolicRadicalGL`,
  `Automorphic.MirabolicGroup.leviBlockGL_inv_conj_mirabolicRadicalGL`,
  `Automorphic.MirabolicGroup.mirabolicLeviProj`,
  `Automorphic.MirabolicGroup.ker_mirabolicLeviProj`, and
  `Automorphic.MirabolicGroup.instNormalMirabolicRadicalSubgroup`;
* **Unique semidirect factorizations**:
  `Automorphic.MirabolicGroup.mirabolicEquivLeviProdRadical`,
  `Automorphic.MirabolicGroup.mirabolicEquivRadicalProdLevi`,
  `Automorphic.MirabolicGroup.existsUnique_levi_mul_radical`,
  `Automorphic.MirabolicGroup.existsUnique_radical_mul_levi`,
  `Automorphic.MirabolicGroup.upperUnipotentSuccEquiv`,
  `Automorphic.MirabolicGroup.existsUnique_upperUnipotent_succ_factor`, and commutativity
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup_two_mul_comm` of $U_2(R)$;
* **Standard $(p, q)$-parabolic block unipotent radical**:
  `Automorphic.MirabolicGroup.blockUnipotentRadical`, additive/multiplicative equivalences
  `Automorphic.MirabolicGroup.blockUnipotentRadicalMulEquiv` and
  `Automorphic.MirabolicGroup.blockUnipotentRadicalAddEquiv`, abelianness, embedding into
  `upperUnipotentSubgroup (p + q) R`, and $q = 1$ bridge
  `Automorphic.MirabolicGroup.mirabolicRadicalGL_eq_blockUnipotentGL_one`;
* **Concrete witnesses and non-normality sharpness counterexample**:
  rational/integral witnesses in ranks $2, 3, 4$, strict inclusion
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup_lt_mirabolicSubgroup_int`, and non-normality
  `Automorphic.MirabolicGroup.not_normal_mirabolicSubgroup_int` of $P_{n+1}(\mathbb{Z})$ in
  $\mathrm{GL}_{n+1}(\mathbb{Z})$ for every $n \ge 1$.

## Main declarations

- `Automorphic.MirabolicGroup.leviBlockGL_conj_mirabolicRadicalGL`,
  `Automorphic.MirabolicGroup.mirabolicLeviProj`,
  `Automorphic.MirabolicGroup.ker_mirabolicLeviProj`,
  `Automorphic.MirabolicGroup.instNormalMirabolicRadicalSubgroup`
- `Automorphic.MirabolicGroup.mirabolicEquivLeviProdRadical`,
  `Automorphic.MirabolicGroup.mirabolicEquivRadicalProdLevi`,
  `Automorphic.MirabolicGroup.upperUnipotentSuccEquiv`
- `Automorphic.MirabolicGroup.blockUnipotentRadical`,
  `Automorphic.MirabolicGroup.blockUnipotentRadicalMulEquiv`,
  `Automorphic.MirabolicGroup.blockUnipotentRadicalAddEquiv`
- `Automorphic.MirabolicGroup.ratMirabolicWitnessTwo`,
  `Automorphic.MirabolicGroup.not_normal_mirabolicSubgroup_int`
-/

public section

open Finset Matrix

namespace PaperLib.Automorphic.MirabolicGroup

/-! ### 1. Exact Conjugation Law, Levi Projection, and Semidirect Factorizations -/

section TopLeftBlock

variable {n : ℕ} {R : Type*}

/-- Top-left $n \times n$ block of a matrix $M \in M_{n+1}(R)$. -/
@[expose] def topLeftBlock (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- Definitional unfolding of `topLeftBlock`. -/
theorem topLeftBlock_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    topLeftBlock M = M.submatrix Fin.castSucc Fin.castSucc :=
  rfl

/-- Entry evaluation of `topLeftBlock M`. -/
@[simp, grind =]
theorem topLeftBlock_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    topLeftBlock M i j = M i.castSucc j.castSucc :=
  rfl

end TopLeftBlock

section ConjugationAndSemidirect

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Matrix commutation relation $\mathrm{diag}(A, 1)\,(I_{n+1} + e(v)) =
(I_{n+1} + e(A v))\,\mathrm{diag}(A, 1)$ for any $A \in M_n(R)$ and $v \in R^n$. -/
theorem leviBlockMat_mul_mirabolicRadicalMat (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    leviBlockMat A * mirabolicRadicalMat v = mirabolicRadicalMat (A.mulVec v) * leviBlockMat A := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · refine Fin.lastCases (by simp [Matrix.mulVec, dotProduct, Matrix.one_apply])
      (fun _ ↦ by simp [Matrix.one_apply]) j

variable (n R) in
/-- Semidirect commutation identity in $\mathrm{GL}_{n+1}(R)$:
$\mathrm{diag}(\gamma, 1)\,r(v) = r(\gamma v)\,\mathrm{diag}(\gamma, 1)$. -/
theorem leviBlockGL_mul_mirabolicRadicalGL
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    leviBlockGL n R γ * mirabolicRadicalGL n R v =
      mirabolicRadicalGL n R (γ.val.mulVec v) * leviBlockGL n R γ :=
  Units.ext (leviBlockMat_mul_mirabolicRadicalMat γ.val v)

variable (n R) in
/-- Fundamental mirabolic conjugation identity:
$\mathrm{diag}(\gamma, 1)\,r(v)\,\mathrm{diag}(\gamma, 1)^{-1} = r(\gamma v)$ for
$\gamma \in \mathrm{GL}_n(R)$ and $v \in R^n$. -/
theorem leviBlockGL_conj_mirabolicRadicalGL
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    leviBlockGL n R γ * mirabolicRadicalGL n R v * (leviBlockGL n R γ)⁻¹ =
      mirabolicRadicalGL n R (γ.val.mulVec v) := by
  rw [leviBlockGL_mul_mirabolicRadicalGL, mul_inv_cancel_right]

variable (n R) in
/-- Right-conjugation form of the mirabolic conjugation identity:
$\mathrm{diag}(\gamma, 1)^{-1}\,r(v)\,\mathrm{diag}(\gamma, 1) = r(\gamma^{-1} v)$. -/
theorem leviBlockGL_inv_conj_mirabolicRadicalGL
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    (leviBlockGL n R γ)⁻¹ * mirabolicRadicalGL n R v * leviBlockGL n R γ =
      mirabolicRadicalGL n R ((γ⁻¹).val.mulVec v) := by
  simpa [map_inv] using leviBlockGL_conj_mirabolicRadicalGL n R γ⁻¹ v

variable (n R) in
/-- Semidirect commutation identity inside `mirabolicSubgroup n R`. -/
theorem levi_mul_radical_eq_radical_mul_levi
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    leviToMirabolic n R γ * mirabolicRadicalToMirabolic n R v =
      mirabolicRadicalToMirabolic n R (γ.val.mulVec v) * leviToMirabolic n R γ :=
  Subtype.ext (leviBlockGL_mul_mirabolicRadicalGL n R γ v)

/-- `topLeftBlock` maps $I_{n+1}$ to $I_n$. -/
@[simp]
theorem topLeftBlock_one :
    topLeftBlock (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.castSucc_inj]

/-- `topLeftBlock` is multiplicative whenever the right factor is mirabolic. -/
theorem topLeftBlock_mul_of_isMirabolicMat_right (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hN : IsMirabolicMat N) :
    topLeftBlock (M * N) = topLeftBlock M * topLeftBlock N := by
  ext i j
  rw [topLeftBlock_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hN.apply_last_castSucc j,
    mul_zero, add_zero, Matrix.mul_apply]
  rfl

/-- `topLeftBlock (leviBlockMat A) = A`. -/
@[simp, grind =]
theorem topLeftBlock_leviBlockMat (A : Matrix (Fin n) (Fin n) R) :
    topLeftBlock (leviBlockMat A) = A := by
  ext i j
  simp

/-- `topLeftBlock (mirabolicRadicalMat v) = 1`. -/
@[simp, grind =]
theorem topLeftBlock_mirabolicRadicalMat (v : Fin n → R) :
    topLeftBlock (mirabolicRadicalMat v) = 1 := by
  ext i j
  simp

variable (n R) in
/-- Explicit Levi projection homomorphism $P_{n+1}(R) \to \mathrm{GL}_n(R)$ extracting the
top-left $n \times n$ block. -/
@[expose] def mirabolicLeviProj : mirabolicSubgroup n R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun p :=
    { val := topLeftBlock p.1.val
      inv := topLeftBlock (p⁻¹).1.val
      val_inv := by
        rw [← topLeftBlock_mul_of_isMirabolicMat_right p.1.val (p⁻¹).2,
          Subgroup.coe_inv, Units.mul_inv, topLeftBlock_one]
      inv_val := by
        rw [← topLeftBlock_mul_of_isMirabolicMat_right (p⁻¹).1.val p.2,
          Subgroup.coe_inv, Units.inv_mul, topLeftBlock_one] }
  map_one' := Units.ext topLeftBlock_one
  map_mul' p q := Units.ext (topLeftBlock_mul_of_isMirabolicMat_right p.1.val q.2)

variable (n R) in
/-- Definitional unfolding of `mirabolicLeviProj` on underlying matrices. -/
theorem mirabolicLeviProj_def (p : mirabolicSubgroup n R) :
    (mirabolicLeviProj n R p).val = topLeftBlock p.1.val :=
  rfl

/-- Underlying matrix of `mirabolicLeviProj n R p`. -/
@[simp, grind =]
theorem val_mirabolicLeviProj (p : mirabolicSubgroup n R) :
    (mirabolicLeviProj n R p).val = topLeftBlock p.1.val :=
  rfl

/-- `mirabolicLeviProj n R` splits `leviToMirabolic n R`. -/
@[simp, grind =]
theorem mirabolicLeviProj_leviToMirabolic (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    mirabolicLeviProj n R (leviToMirabolic n R γ) = γ :=
  Units.ext (topLeftBlock_leviBlockMat γ.val)

/-- `mirabolicLeviProj n R` annihilates `mirabolicRadicalToMirabolic n R v`. -/
@[simp, grind =]
theorem mirabolicLeviProj_mirabolicRadicalToMirabolic (v : Fin n → R) :
    mirabolicLeviProj n R (mirabolicRadicalToMirabolic n R v) = 1 :=
  Units.ext (topLeftBlock_mirabolicRadicalMat v)

/-- Canonical reconstruction identity $p = r(w)\,\mathrm{diag}(\pi_n(p), 1)$ with
$w_i = p_{i,n}$. -/
theorem radical_mul_leviProj_eq_self (p : mirabolicSubgroup n R) :
    mirabolicRadicalToMirabolic n R (fun i ↦ p.1.val i.castSucc (Fin.last n)) *
        leviToMirabolic n R (mirabolicLeviProj n R p) =
      p := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp only [Subgroup.coe_mul, Units.val_mul, coe_mirabolicRadicalToMirabolic,
    val_mirabolicRadicalGL, coe_leviToMirabolic, val_leviBlockGL, val_mirabolicLeviProj]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp [p.2.apply_last_last])
      (fun j₀ ↦ by simp [p.2.apply_last_castSucc j₀]) j
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp [Matrix.one_apply]) j

/-- Canonical right-radical factorization $p = \mathrm{diag}(\gamma, 1)\,r(\gamma^{-1} w)$. -/
theorem leviProj_mul_radical_eq_self (p : mirabolicSubgroup n R) :
    leviToMirabolic n R (mirabolicLeviProj n R p) *
        mirabolicRadicalToMirabolic n R
          (((mirabolicLeviProj n R p)⁻¹).val.mulVec fun i ↦ p.1.val i.castSucc (Fin.last n)) =
      p := by
  rw [levi_mul_radical_eq_radical_mul_levi]
  have hmv :
      (mirabolicLeviProj n R p).val.mulVec
          (((mirabolicLeviProj n R p)⁻¹).val.mulVec fun i ↦ p.1.val i.castSucc (Fin.last n)) =
        fun i ↦ p.1.val i.castSucc (Fin.last n) := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rw [hmv]
  exact radical_mul_leviProj_eq_self p

variable (n R) in
/-- The kernel of `mirabolicLeviProj n R` is `mirabolicRadicalSubgroup n R`. -/
theorem ker_mirabolicLeviProj :
    (mirabolicLeviProj n R).ker = mirabolicRadicalSubgroup n R := by
  ext p
  rw [MonoidHom.mem_ker, mem_mirabolicRadicalSubgroup_iff]
  refine ⟨fun hp ↦ ⟨fun i ↦ p.1.val i.castSucc (Fin.last n), ?_⟩, ?_⟩
  · have h := radical_mul_leviProj_eq_self p
    rw [hp, map_one, mul_one] at h
    exact h
  · rintro ⟨v, rfl⟩
    exact mirabolicLeviProj_mirabolicRadicalToMirabolic v

variable (n R) in
/-- Normality of `mirabolicRadicalSubgroup n R` in `mirabolicSubgroup n R`. -/
instance instNormalMirabolicRadicalSubgroup :
    (mirabolicRadicalSubgroup n R).Normal := by
  rw [← ker_mirabolicLeviProj n R]
  exact MonoidHom.normal_ker (mirabolicLeviProj n R)

/-- Determinant of any $p \in P_{n+1}(R)$ equals the determinant of its Levi projection. -/
theorem det_coe_mirabolicSubgroup_eq_det_leviProj (p : mirabolicSubgroup n R) :
    Matrix.GeneralLinearGroup.det p.1 =
      Matrix.GeneralLinearGroup.det (mirabolicLeviProj n R p) := by
  conv_lhs => rw [← radical_mul_leviProj_eq_self p]
  rw [Subgroup.coe_mul, map_mul, coe_mirabolicRadicalToMirabolic, coe_leviToMirabolic,
    det_eq_one_of_mem_upperUnipotentSubgroup (mirabolicRadicalGL_mem_upperUnipotentSubgroup _),
    one_mul, det_leviBlockGL]

variable (n R) in
/-- Semidirect product equivalence $P_{n+1}(R) \simeq \mathrm{GL}_n(R) \times R^n$ factoring
$p = \mathrm{diag}(\gamma, 1)\,r(v)$. -/
@[expose] def mirabolicEquivLeviProdRadical :
    mirabolicSubgroup n R ≃ Matrix.GeneralLinearGroup (Fin n) R × (Fin n → R) where
  toFun p :=
    (mirabolicLeviProj n R p,
      ((mirabolicLeviProj n R p)⁻¹).val.mulVec fun i ↦ p.1.val i.castSucc (Fin.last n))
  invFun q := leviToMirabolic n R q.1 * mirabolicRadicalToMirabolic n R q.2
  left_inv p := leviProj_mul_radical_eq_self p
  right_inv := by
    rintro ⟨γ, v⟩
    dsimp only
    have hproj :
        mirabolicLeviProj n R (leviToMirabolic n R γ * mirabolicRadicalToMirabolic n R v) = γ := by
      rw [map_mul, mirabolicLeviProj_leviToMirabolic, mirabolicLeviProj_mirabolicRadicalToMirabolic,
        mul_one]
    have hcol :
        (fun i ↦ (leviToMirabolic n R γ * mirabolicRadicalToMirabolic n R v).1.val
          i.castSucc (Fin.last n)) = γ.val.mulVec v := by
      ext i
      rw [levi_mul_radical_eq_radical_mul_levi]
      simp only [Subgroup.coe_mul, Units.val_mul, coe_mirabolicRadicalToMirabolic,
        val_mirabolicRadicalGL, coe_leviToMirabolic, val_leviBlockGL]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp
    refine Prod.ext hproj ?_
    rw [hproj, hcol, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

variable (n R) in
/-- Definitional unfolding of `mirabolicEquivLeviProdRadical`. -/
theorem mirabolicEquivLeviProdRadical_def (p : mirabolicSubgroup n R) :
    mirabolicEquivLeviProdRadical n R p =
      (mirabolicLeviProj n R p,
        ((mirabolicLeviProj n R p)⁻¹).val.mulVec fun i ↦ p.1.val i.castSucc (Fin.last n)) :=
  rfl

/-- Inverse evaluation of `mirabolicEquivLeviProdRadical` multiplies Levi and radical factors. -/
@[simp, grind =]
theorem mirabolicEquivLeviProdRadical_symm_apply
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    (mirabolicEquivLeviProdRadical n R).symm (γ, v) =
      leviToMirabolic n R γ * mirabolicRadicalToMirabolic n R v :=
  rfl

/-- First component of `mirabolicEquivLeviProdRadical n R p` is `mirabolicLeviProj n R p`. -/
@[simp, grind =]
theorem fst_mirabolicEquivLeviProdRadical (p : mirabolicSubgroup n R) :
    (mirabolicEquivLeviProdRadical n R p).1 = mirabolicLeviProj n R p :=
  rfl

variable (n R) in
/-- Opposite semidirect product equivalence $P_{n+1}(R) \simeq R^n \times \mathrm{GL}_n(R)$
factoring $p = r(w)\,\mathrm{diag}(\gamma, 1)$. -/
@[expose] def mirabolicEquivRadicalProdLevi :
    mirabolicSubgroup n R ≃ (Fin n → R) × Matrix.GeneralLinearGroup (Fin n) R where
  toFun p := ((fun i ↦ p.1.val i.castSucc (Fin.last n)), mirabolicLeviProj n R p)
  invFun q := mirabolicRadicalToMirabolic n R q.1 * leviToMirabolic n R q.2
  left_inv p := radical_mul_leviProj_eq_self p
  right_inv := by
    rintro ⟨w, γ⟩
    dsimp only
    have hproj :
        mirabolicLeviProj n R (mirabolicRadicalToMirabolic n R w * leviToMirabolic n R γ) = γ := by
      rw [map_mul, mirabolicLeviProj_mirabolicRadicalToMirabolic, mirabolicLeviProj_leviToMirabolic,
        one_mul]
    have hcol :
        (fun i ↦ (mirabolicRadicalToMirabolic n R w * leviToMirabolic n R γ).1.val
          i.castSucc (Fin.last n)) = w := by
      ext i
      simp only [Subgroup.coe_mul, Units.val_mul, coe_mirabolicRadicalToMirabolic,
        val_mirabolicRadicalGL, coe_leviToMirabolic, val_leviBlockGL]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp
    exact Prod.ext hcol hproj

variable (n R) in
/-- Definitional unfolding of `mirabolicEquivRadicalProdLevi`. -/
theorem mirabolicEquivRadicalProdLevi_def (p : mirabolicSubgroup n R) :
    mirabolicEquivRadicalProdLevi n R p =
      ((fun i ↦ p.1.val i.castSucc (Fin.last n)), mirabolicLeviProj n R p) :=
  rfl

/-- Inverse evaluation of `mirabolicEquivRadicalProdLevi`. -/
@[simp, grind =]
theorem mirabolicEquivRadicalProdLevi_symm_apply
    (w : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (mirabolicEquivRadicalProdLevi n R).symm (w, γ) =
      mirabolicRadicalToMirabolic n R w * leviToMirabolic n R γ :=
  rfl

/-- Unique right-radical factorization $p = \mathrm{diag}(\gamma, 1)\,r(v)$ in $P_{n+1}(R)$. -/
theorem existsUnique_levi_mul_radical (p : mirabolicSubgroup n R) :
    ∃! q : Matrix.GeneralLinearGroup (Fin n) R × (Fin n → R),
      leviToMirabolic n R q.1 * mirabolicRadicalToMirabolic n R q.2 = p :=
  (mirabolicEquivLeviProdRadical n R).symm.bijective.existsUnique p

/-- Unique left-radical factorization $p = r(w)\,\mathrm{diag}(\gamma, 1)$ in $P_{n+1}(R)$. -/
theorem existsUnique_radical_mul_levi (p : mirabolicSubgroup n R) :
    ∃! q : (Fin n → R) × Matrix.GeneralLinearGroup (Fin n) R,
      mirabolicRadicalToMirabolic n R q.1 * leviToMirabolic n R q.2 = p :=
  (mirabolicEquivRadicalProdLevi n R).symm.bijective.existsUnique p

/-- For $u \in U_{n+1}(R)$, its mirabolic Levi projection lies in $U_n(R)$. -/
theorem mirabolicLeviProj_mem_upperUnipotentSubgroup (u : upperUnipotentSubgroup (n + 1) R) :
    mirabolicLeviProj n R ⟨u.1, upperUnipotentSubgroup_le_mirabolicSubgroup n R u.2⟩ ∈
      upperUnipotentSubgroup n R :=
  ⟨fun i ↦ u.2.1 i.castSucc,
    fun i j hij ↦ u.2.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

variable (n R) in
/-- Inductive semidirect decomposition $U_{n+1}(R) \simeq U_n(R) \times R^n$ sending
$(u', v)$ under `.symm` to $\mathrm{diag}(u', 1)\,r(v)$. -/
@[expose] def upperUnipotentSuccEquiv :
    upperUnipotentSubgroup (n + 1) R ≃ upperUnipotentSubgroup n R × (Fin n → R) where
  toFun u :=
    let p : mirabolicSubgroup n R := ⟨u.1, upperUnipotentSubgroup_le_mirabolicSubgroup n R u.2⟩
    (⟨mirabolicLeviProj n R p, mirabolicLeviProj_mem_upperUnipotentSubgroup u⟩,
      (mirabolicEquivLeviProdRadical n R p).2)
  invFun q :=
    ⟨leviBlockGL n R q.1.1 * mirabolicRadicalGL n R q.2,
      (upperUnipotentSubgroup (n + 1) R).mul_mem
        (leviBlockGL_mem_upperUnipotentSubgroup_iff.mpr q.1.2)
        (mirabolicRadicalGL_mem_upperUnipotentSubgroup q.2)⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    let p : mirabolicSubgroup n R := ⟨u.1, upperUnipotentSubgroup_le_mirabolicSubgroup n R u.2⟩
    exact congrArg Subtype.val (leviProj_mul_radical_eq_self p)
  right_inv := by
    rintro ⟨u', v⟩
    dsimp only
    have hp :
        (⟨leviBlockGL n R u'.1 * mirabolicRadicalGL n R v,
          upperUnipotentSubgroup_le_mirabolicSubgroup n R
            ((upperUnipotentSubgroup (n + 1) R).mul_mem
              (leviBlockGL_mem_upperUnipotentSubgroup_iff.mpr u'.2)
              (mirabolicRadicalGL_mem_upperUnipotentSubgroup v))⟩ : mirabolicSubgroup n R) =
          (mirabolicEquivLeviProdRadical n R).symm (u'.1, v) :=
      Subtype.ext rfl
    have hmir := (mirabolicEquivLeviProdRadical n R).apply_symm_apply (u'.1, v)
    rw [Prod.ext_iff]
    refine ⟨Subtype.ext ?_, ?_⟩
    · dsimp only
      rw [hp]
      exact congrArg Prod.fst hmir
    · dsimp only
      rw [hp]
      exact congrArg Prod.snd hmir

variable (n R) in
/-- Definitional unfolding of `(upperUnipotentSuccEquiv n R).symm`. -/
theorem upperUnipotentSuccEquiv_def
    (u' : upperUnipotentSubgroup n R) (v : Fin n → R) :
    ((upperUnipotentSuccEquiv n R).symm (u', v)).1 =
      leviBlockGL n R u'.1 * mirabolicRadicalGL n R v :=
  rfl

/-- Inverse evaluation of `upperUnipotentSuccEquiv` in $\mathrm{GL}_{n+1}(R)$. -/
@[simp, grind =]
theorem coe_upperUnipotentSuccEquiv_symm_apply
    (u' : upperUnipotentSubgroup n R) (v : Fin n → R) :
    ((upperUnipotentSuccEquiv n R).symm (u', v) : Matrix.GeneralLinearGroup (Fin (n + 1)) R) =
      leviBlockGL n R u'.1 * mirabolicRadicalGL n R v :=
  rfl

/-- Unique inductive factorization of every $u \in U_{n+1}(R)$ as
`leviBlockGL n R u' * mirabolicRadicalGL n R v` with $u' \in U_n(R)$ and $v \in R^n$. -/
theorem existsUnique_upperUnipotent_succ_factor (u : upperUnipotentSubgroup (n + 1) R) :
    ∃! q : upperUnipotentSubgroup n R × (Fin n → R),
      leviBlockGL n R q.1.1 * mirabolicRadicalGL n R q.2 = u.1 := by
  refine ⟨upperUnipotentSuccEquiv n R u,
    congrArg Subtype.val ((upperUnipotentSuccEquiv n R).symm_apply_apply u), fun q hq ↦ ?_⟩
  have hsub : (upperUnipotentSuccEquiv n R).symm q = u := Subtype.ext hq
  rw [← hsub, (upperUnipotentSuccEquiv n R).apply_symm_apply]

/-- Every $u \in U_1(R)$ equals $1$, so $U_2(R)$ is abelian over any commutative ring $R$. -/
theorem upperUnipotentSubgroup_two_mul_comm (a b : upperUnipotentSubgroup 2 R) :
    a * b = b * a := by
  have hu1 : ∀ x : upperUnipotentSubgroup 1 R, x = 1 := by
    intro x
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    exact x.2.1 0
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (upperUnipotentSuccEquiv 1 R).symm.surjective a
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (upperUnipotentSuccEquiv 1 R).symm.surjective b
  rw [hu1 u₁, hu1 u₂]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_upperUnipotentSuccEquiv_symm_apply, Subgroup.coe_one,
    map_one, one_mul]
  exact mirabolicRadicalGL_mul_comm v₁ v₂

end ConjugationAndSemidirect

/-! ### 2. Standard $(p, q)$-Parabolic Block Unipotent Radical -/

section BlockUnipotentRadical

variable {p q : ℕ} {R : Type*} [CommRing R]

/-- Standard $(p, q)$-block upper unipotent matrix in $M_{p+q}(R)$ with top-right block
$B \in M_{p \times q}(R)$. -/
@[expose]
def blockUnipotentMat (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin (p + q)) (Fin (p + q)) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) B 0 (1 : Matrix (Fin q) (Fin q) R)).reindex
    finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `blockUnipotentMat`. -/
theorem blockUnipotentMat_def (B : Matrix (Fin p) (Fin q) R) :
    blockUnipotentMat B =
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) B 0 (1 : Matrix (Fin q) (Fin q) R)).reindex
        finSumFinEquiv finSumFinEquiv :=
  rfl

/-- Top-left $p \times p$ block entry of `blockUnipotentMat B`. -/
@[simp, grind =]
theorem blockUnipotentMat_apply_castAdd_castAdd (B : Matrix (Fin p) (Fin q) R) (i i' : Fin p) :
    blockUnipotentMat B (Fin.castAdd q i) (Fin.castAdd q i') =
      (1 : Matrix (Fin p) (Fin p) R) i i' := by
  simp [blockUnipotentMat]

/-- Top-right $p \times q$ block entry of `blockUnipotentMat B` equals $B_{i,j}$. -/
@[simp, grind =]
theorem blockUnipotentMat_apply_castAdd_natAdd (B : Matrix (Fin p) (Fin q) R)
    (i : Fin p) (j : Fin q) :
    blockUnipotentMat B (Fin.castAdd q i) (Fin.natAdd p j) = B i j := by
  simp [blockUnipotentMat]

/-- Bottom-left $q \times p$ block entry of `blockUnipotentMat B` vanishes. -/
@[simp, grind =]
theorem blockUnipotentMat_apply_natAdd_castAdd (B : Matrix (Fin p) (Fin q) R)
    (j : Fin q) (i : Fin p) :
    blockUnipotentMat B (Fin.natAdd p j) (Fin.castAdd q i) = 0 := by
  simp [blockUnipotentMat]

/-- Bottom-right $q \times q$ block entry of `blockUnipotentMat B`. -/
@[simp, grind =]
theorem blockUnipotentMat_apply_natAdd_natAdd (B : Matrix (Fin p) (Fin q) R) (j j' : Fin q) :
    blockUnipotentMat B (Fin.natAdd p j) (Fin.natAdd p j') =
      (1 : Matrix (Fin q) (Fin q) R) j j' := by
  simp [blockUnipotentMat]

/-- `blockUnipotentMat 0 = 1`. -/
@[simp]
theorem blockUnipotentMat_zero :
    blockUnipotentMat (0 : Matrix (Fin p) (Fin q) R) = 1 := by
  rw [blockUnipotentMat_def, Matrix.fromBlocks_one]
  ext r s
  simp [Matrix.one_apply]

/-- Additive-to-multiplicative law for `blockUnipotentMat`. -/
theorem blockUnipotentMat_add (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    blockUnipotentMat (B₁ + B₂) = blockUnipotentMat B₁ * blockUnipotentMat B₂ := by
  rw [blockUnipotentMat_def, blockUnipotentMat_def, blockUnipotentMat_def, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp [add_comm]

/-- Every `blockUnipotentMat B` is upper unipotent in $M_{p+q}(R)$. -/
@[simp]
theorem isUpperUnipotentMat_blockUnipotentMat (B : Matrix (Fin p) (Fin q) R) :
    IsUpperUnipotentMat (blockUnipotentMat B) := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
    rcases x with i | j
    · simp
    · simp
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective s
    rcases x with i | j
    · rcases y with i' | j'
      · have hne : i ≠ i' := fun h ↦ lt_irrefl _ (h ▸ hrs)
        simp [hne]
      · exfalso
        have hlt : (Fin.natAdd p j').1 < (Fin.castAdd q i).1 := hrs
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
        omega
    · rcases y with i' | j'
      · simp
      · have hne : j ≠ j' := fun h ↦ lt_irrefl _ (h ▸ hrs)
        simp [hne]

variable (p q R) in
/-- Element of $\mathrm{GL}_{p+q}(R)$ associated to $B \in M_{p \times q}(R)$ with explicit inverse
`blockUnipotentMat (-B)`. -/
@[expose] def blockUnipotentGL (B : Matrix (Fin p) (Fin q) R) :
    Matrix.GeneralLinearGroup (Fin (p + q)) R where
  val := blockUnipotentMat B
  inv := blockUnipotentMat (-B)
  val_inv := by rw [← blockUnipotentMat_add, add_neg_cancel, blockUnipotentMat_zero]
  inv_val := by rw [← blockUnipotentMat_add, neg_add_cancel, blockUnipotentMat_zero]

variable (p q R) in
/-- Definitional unfolding of `blockUnipotentGL`. -/
theorem blockUnipotentGL_def (B : Matrix (Fin p) (Fin q) R) :
    (blockUnipotentGL p q R B).val = blockUnipotentMat B :=
  rfl

/-- Underlying matrix of `blockUnipotentGL p q R B`. -/
@[simp, grind =]
theorem val_blockUnipotentGL (B : Matrix (Fin p) (Fin q) R) :
    (blockUnipotentGL p q R B).val = blockUnipotentMat B :=
  rfl

/-- `blockUnipotentGL p q R 0 = 1`. -/
@[simp, grind =]
theorem blockUnipotentGL_zero :
    blockUnipotentGL p q R 0 = 1 :=
  Units.ext blockUnipotentMat_zero

/-- Homomorphism law for `blockUnipotentGL p q R`. -/
theorem blockUnipotentGL_add (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    blockUnipotentGL p q R (B₁ + B₂) = blockUnipotentGL p q R B₁ * blockUnipotentGL p q R B₂ :=
  Units.ext (blockUnipotentMat_add B₁ B₂)

/-- Inverse of `blockUnipotentGL p q R B` equals `blockUnipotentGL p q R (-B)`. -/
@[simp, grind =]
theorem inv_blockUnipotentGL (B : Matrix (Fin p) (Fin q) R) :
    (blockUnipotentGL p q R B)⁻¹ = blockUnipotentGL p q R (-B) :=
  Units.ext rfl

variable (p q R) in
/-- `blockUnipotentGL p q R` is injective. -/
theorem blockUnipotentGL_injective :
    Function.Injective (blockUnipotentGL p q R) := by
  intro B₁ B₂ h
  ext i j
  have hij := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (p + q)) R ↦
    g.val (Fin.castAdd q i) (Fin.natAdd p j)) h
  simpa using hij

/-- Every `blockUnipotentGL p q R B` belongs to $U_{p+q}(R)$. -/
theorem blockUnipotentGL_mem_upperUnipotentSubgroup (B : Matrix (Fin p) (Fin q) R) :
    blockUnipotentGL p q R B ∈ upperUnipotentSubgroup (p + q) R :=
  isUpperUnipotentMat_blockUnipotentMat B

variable (p q) in
/-- Matrix predicate characterizing $(p, q)$-parabolic block unipotent matrices: $I_p$ on the
top-left, $0$ on the bottom-left, and $I_q$ on the bottom-right. -/
@[expose] def IsBlockUnipotentMat (A : Matrix (Fin (p + q)) (Fin (p + q)) R) : Prop :=
  (∀ i i' : Fin p, A (Fin.castAdd q i) (Fin.castAdd q i') = (1 : Matrix (Fin p) (Fin p) R) i i') ∧
    (∀ (j : Fin q) (i : Fin p), A (Fin.natAdd p j) (Fin.castAdd q i) = 0) ∧
    ∀ j j' : Fin q, A (Fin.natAdd p j) (Fin.natAdd p j') = (1 : Matrix (Fin q) (Fin q) R) j j'

variable (p q) in
/-- Definitional unfolding of `IsBlockUnipotentMat`. -/
theorem isBlockUnipotentMat_def (A : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    IsBlockUnipotentMat p q A =
      ((∀ i i' : Fin p,
          A (Fin.castAdd q i) (Fin.castAdd q i') = (1 : Matrix (Fin p) (Fin p) R) i i') ∧
        (∀ (j : Fin q) (i : Fin p), A (Fin.natAdd p j) (Fin.castAdd q i) = 0) ∧
        ∀ j j' : Fin q,
          A (Fin.natAdd p j) (Fin.natAdd p j') = (1 : Matrix (Fin q) (Fin q) R) j j') :=
  rfl

/-- Characterization of `IsBlockUnipotentMat p q A`. -/
@[grind =]
theorem isBlockUnipotentMat_iff {A : Matrix (Fin (p + q)) (Fin (p + q)) R} :
    IsBlockUnipotentMat p q A ↔
      (∀ i i' : Fin p,
          A (Fin.castAdd q i) (Fin.castAdd q i') = (1 : Matrix (Fin p) (Fin p) R) i i') ∧
        (∀ (j : Fin q) (i : Fin p), A (Fin.natAdd p j) (Fin.castAdd q i) = 0) ∧
        ∀ j j' : Fin q,
          A (Fin.natAdd p j) (Fin.natAdd p j') = (1 : Matrix (Fin q) (Fin q) R) j j' :=
  Iff.rfl

/-- The identity matrix $I_{p+q}$ satisfies `IsBlockUnipotentMat p q`. -/
@[simp]
theorem isBlockUnipotentMat_one :
    IsBlockUnipotentMat p q (1 : Matrix (Fin (p + q)) (Fin (p + q)) R) := by
  rw [← blockUnipotentMat_zero]
  exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Every `blockUnipotentMat B` satisfies `IsBlockUnipotentMat p q`. -/
@[simp]
theorem isBlockUnipotentMat_blockUnipotentMat (B : Matrix (Fin p) (Fin q) R) :
    IsBlockUnipotentMat p q (blockUnipotentMat B) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Equivalence between `IsBlockUnipotentMat p q A` and being of the form `blockUnipotentMat B`. -/
theorem isBlockUnipotentMat_iff_exists_blockUnipotentMat
    {A : Matrix (Fin (p + q)) (Fin (p + q)) R} :
    IsBlockUnipotentMat p q A ↔ ∃ B : Matrix (Fin p) (Fin q) R, blockUnipotentMat B = A := by
  refine ⟨fun ⟨h11, h21, h22⟩ ↦
    ⟨Matrix.of fun i j ↦ A (Fin.castAdd q i) (Fin.natAdd p j), ?_⟩, ?_⟩
  · ext r s
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective s
    rcases x with i | j
    · rcases y with i' | j'
      · simpa using (h11 i i').symm
      · simp
    · rcases y with i' | j'
      · simpa using (h21 j i').symm
      · simpa using (h22 j j').symm
  · rintro ⟨B, rfl⟩
    exact isBlockUnipotentMat_blockUnipotentMat B

variable (p q R) in
/-- Standard $(p, q)$-parabolic unipotent radical $N_{p,q}(R) \le \mathrm{GL}_{p+q}(R)$. -/
@[expose] def blockUnipotentRadical : Subgroup (Matrix.GeneralLinearGroup (Fin (p + q)) R) where
  carrier := {g | IsBlockUnipotentMat p q g.val}
  one_mem' := isBlockUnipotentMat_one
  mul_mem' {a b} ha hb := by
    obtain ⟨B₁, hB₁⟩ := isBlockUnipotentMat_iff_exists_blockUnipotentMat.mp ha
    obtain ⟨B₂, hB₂⟩ := isBlockUnipotentMat_iff_exists_blockUnipotentMat.mp hb
    exact isBlockUnipotentMat_iff_exists_blockUnipotentMat.mpr
      ⟨B₁ + B₂, by rw [blockUnipotentMat_add, hB₁, hB₂, Units.val_mul]⟩
  inv_mem' {g} hg := by
    obtain ⟨B, hB⟩ := isBlockUnipotentMat_iff_exists_blockUnipotentMat.mp hg
    have hg_eq : g = blockUnipotentGL p q R B := Units.ext hB.symm
    change IsBlockUnipotentMat p q (g⁻¹).val
    rw [hg_eq, inv_blockUnipotentGL]
    exact isBlockUnipotentMat_blockUnipotentMat (-B)

variable (p q R) in
/-- Definitional unfolding of `blockUnipotentRadical`. -/
theorem blockUnipotentRadical_def :
    (blockUnipotentRadical p q R : Set (Matrix.GeneralLinearGroup (Fin (p + q)) R)) =
      {g | IsBlockUnipotentMat p q g.val} :=
  rfl

/-- Membership in `blockUnipotentRadical p q R` via `IsBlockUnipotentMat`. -/
@[simp, grind =]
theorem mem_blockUnipotentRadical_iff {g : Matrix.GeneralLinearGroup (Fin (p + q)) R} :
    g ∈ blockUnipotentRadical p q R ↔ IsBlockUnipotentMat p q g.val :=
  Iff.rfl

/-- Membership in `blockUnipotentRadical p q R` via explicit top-right block $B$. -/
theorem mem_blockUnipotentRadical_iff_exists {g : Matrix.GeneralLinearGroup (Fin (p + q)) R} :
    g ∈ blockUnipotentRadical p q R ↔
      ∃ B : Matrix (Fin p) (Fin q) R, blockUnipotentGL p q R B = g := by
  rw [mem_blockUnipotentRadical_iff, isBlockUnipotentMat_iff_exists_blockUnipotentMat]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨B, Units.ext hB⟩, fun ⟨B, hB⟩ ↦ ⟨B, congrArg Units.val hB⟩⟩

/-- Every `blockUnipotentGL p q R B` belongs to `blockUnipotentRadical p q R`. -/
theorem blockUnipotentGL_mem_blockUnipotentRadical (B : Matrix (Fin p) (Fin q) R) :
    blockUnipotentGL p q R B ∈ blockUnipotentRadical p q R :=
  isBlockUnipotentMat_blockUnipotentMat B

variable (p q R) in
/-- Multiplicative group isomorphism between `Multiplicative (Matrix (Fin p) (Fin q) R)` and
`blockUnipotentRadical p q R`. -/
@[expose] def blockUnipotentRadicalMulEquiv :
    Multiplicative (Matrix (Fin p) (Fin q) R) ≃* blockUnipotentRadical p q R where
  toFun B :=
    ⟨blockUnipotentGL p q R (Multiplicative.toAdd B),
      blockUnipotentGL_mem_blockUnipotentRadical (Multiplicative.toAdd B)⟩
  invFun g :=
    Multiplicative.ofAdd (Matrix.of fun i j ↦ g.1.val (Fin.castAdd q i) (Fin.natAdd p j))
  left_inv B := by
    ext i j
    simp
  right_inv g := by
    obtain ⟨B, hB⟩ := mem_blockUnipotentRadical_iff_exists.mp g.2
    apply Subtype.ext
    rw [← hB]
    apply congrArg (blockUnipotentGL p q R)
    ext i j
    simp [← hB]
  map_mul' B₁ B₂ :=
    Subtype.ext (blockUnipotentGL_add (Multiplicative.toAdd B₁) (Multiplicative.toAdd B₂))

variable (p q R) in
/-- Definitional unfolding of `blockUnipotentRadicalMulEquiv` on underlying elements. -/
theorem blockUnipotentRadicalMulEquiv_def
    (B : Multiplicative (Matrix (Fin p) (Fin q) R)) :
    (blockUnipotentRadicalMulEquiv p q R B).1 =
      blockUnipotentGL p q R (Multiplicative.toAdd B) :=
  rfl

variable (p q R) in
/-- Additive group isomorphism between `Matrix (Fin p) (Fin q) R` and
`Additive (blockUnipotentRadical p q R)`. -/
@[expose] def blockUnipotentRadicalAddEquiv :
    Matrix (Fin p) (Fin q) R ≃+ Additive (blockUnipotentRadical p q R) where
  toFun B :=
    Additive.ofMul ⟨blockUnipotentGL p q R B, blockUnipotentGL_mem_blockUnipotentRadical B⟩
  invFun g :=
    Matrix.of fun i j ↦ (Additive.toMul g).1.val (Fin.castAdd q i) (Fin.natAdd p j)
  left_inv B := by
    ext i j
    simp
  right_inv g := by
    obtain ⟨B, hB⟩ := mem_blockUnipotentRadical_iff_exists.mp (Additive.toMul g).2
    apply Additive.toMul.injective
    apply Subtype.ext
    change blockUnipotentGL p q R
      (Matrix.of fun i j ↦ (Additive.toMul g).1.val (Fin.castAdd q i) (Fin.natAdd p j)) =
      (Additive.toMul g).1
    rw [← hB]
    apply congrArg (blockUnipotentGL p q R)
    ext i j
    simp
  map_add' B₁ B₂ := by
    apply Additive.toMul.injective
    exact Subtype.ext (blockUnipotentGL_add B₁ B₂)

variable (p q R) in
/-- Definitional unfolding of `blockUnipotentRadicalAddEquiv` on elements. -/
theorem blockUnipotentRadicalAddEquiv_def
    (B : Matrix (Fin p) (Fin q) R) :
    (Additive.toMul (blockUnipotentRadicalAddEquiv p q R B)).1 = blockUnipotentGL p q R B :=
  rfl

/-- Commutativity of multiplication on `blockUnipotentRadical p q R`. -/
theorem blockUnipotentRadical_mul_comm (a b : blockUnipotentRadical p q R) :
    a * b = b * a := by
  obtain ⟨B₁, hB₁⟩ := mem_blockUnipotentRadical_iff_exists.mp a.2
  obtain ⟨B₂, hB₂⟩ := mem_blockUnipotentRadical_iff_exists.mp b.2
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  rw [← hB₁, ← hB₂, ← blockUnipotentGL_add B₁ B₂, add_comm B₁ B₂, blockUnipotentGL_add B₂ B₁]

variable (p q R) in
/-- Commutative group structure on `blockUnipotentRadical p q R`. -/
instance instCommGroupBlockUnipotentRadical :
    CommGroup (blockUnipotentRadical p q R) :=
  { (blockUnipotentRadical p q R).toGroup with
    mul_comm := blockUnipotentRadical_mul_comm }

variable (p q R) in
/-- Subgroup inclusion $N_{p,q}(R) \le U_{p+q}(R)$ into the maximal upper unipotent subgroup. -/
theorem blockUnipotentRadical_le_upperUnipotentSubgroup :
    blockUnipotentRadical p q R ≤ upperUnipotentSubgroup (p + q) R := by
  intro g hg
  obtain ⟨B, rfl⟩ := mem_blockUnipotentRadical_iff_exists.mp hg
  exact blockUnipotentGL_mem_upperUnipotentSubgroup B

variable (p q R) in
/-- Canonical injective subgroup embedding $N_{p,q}(R) \to U_{p+q}(R)$. -/
@[expose] def blockUnipotentToUpperUnipotent :
    blockUnipotentRadical p q R →* upperUnipotentSubgroup (p + q) R :=
  Subgroup.inclusion (blockUnipotentRadical_le_upperUnipotentSubgroup p q R)

variable (p q R) in
/-- Definitional unfolding of `blockUnipotentToUpperUnipotent`. -/
theorem blockUnipotentToUpperUnipotent_def :
    blockUnipotentToUpperUnipotent p q R =
      Subgroup.inclusion (blockUnipotentRadical_le_upperUnipotentSubgroup p q R) :=
  rfl

/-- Coercion of `blockUnipotentToUpperUnipotent p q R g` to $\mathrm{GL}_{p+q}(R)$. -/
@[simp, grind =]
theorem coe_blockUnipotentToUpperUnipotent (g : blockUnipotentRadical p q R) :
    (blockUnipotentToUpperUnipotent p q R g).1 = g.1 :=
  rfl

end BlockUnipotentRadical

/-- At $q = 1$, `mirabolicRadicalGL n R v` coincides with `blockUnipotentGL n 1 R` of the
single-column matrix $i \mapsto v_i$. -/
theorem mirabolicRadicalGL_eq_blockUnipotentGL_one (n : ℕ) (R : Type*) [CommRing R]
    (v : Fin n → R) :
    mirabolicRadicalGL n R v = blockUnipotentGL n 1 R (Matrix.of fun i _ ↦ v i) := by
  apply Units.ext
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · change mirabolicRadicalMat v (Fin.last n) (Fin.last n) =
        blockUnipotentMat (Matrix.of fun k _ ↦ v k) (Fin.natAdd n 0) (Fin.natAdd n 0)
      simp
    · change mirabolicRadicalMat v (Fin.last n) j₀.castSucc =
        blockUnipotentMat (Matrix.of fun k _ ↦ v k) (Fin.natAdd n 0) (Fin.castAdd 1 j₀)
      simp
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · change mirabolicRadicalMat v i₀.castSucc (Fin.last n) =
        blockUnipotentMat (Matrix.of fun k _ ↦ v k) (Fin.castAdd 1 i₀) (Fin.natAdd n 0)
      simp
    · change mirabolicRadicalMat v i₀.castSucc j₀.castSucc =
        blockUnipotentMat (Matrix.of fun k _ ↦ v k) (Fin.castAdd 1 i₀) (Fin.castAdd 1 j₀)
      simp

/-! ### 3. Classical Rational/Integral Witnesses and Non-Normality of $P_{n+1}(\mathbb{Z})$ -/

section WitnessesAndNonNormality

/-- Diagonal rational unit $\mathrm{diag}(2, 1/3) \in \mathrm{GL}_2(\mathbb{Q})$. -/
@[expose] def ratDiagLeviTwo : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.diagonal ![2, (1 / 3 : ℚ)]
  inv := Matrix.diagonal ![(1 / 2 : ℚ), 3]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.diagonal_mul_diagonal]
      · simp
    · fin_cases j
      · simp
      · norm_num [Matrix.diagonal_mul_diagonal]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.diagonal_mul_diagonal]
      · simp
    · fin_cases j
      · simp
      · norm_num [Matrix.diagonal_mul_diagonal]

/-- Definitional unfolding of `ratDiagLeviTwo`. -/
theorem ratDiagLeviTwo_def : ratDiagLeviTwo.val = Matrix.diagonal ![2, (1 / 3 : ℚ)] :=
  rfl

/-- Underlying matrix of `ratDiagLeviTwo`. -/
@[simp, grind =]
theorem val_ratDiagLeviTwo : ratDiagLeviTwo.val = Matrix.diagonal ![2, (1 / 3 : ℚ)] :=
  rfl

/-- Explicit rational mirabolic witness in $P_3(\mathbb{Q})$ combining the diagonal Levi matrix
$\mathrm{diag}(2, 1/3)$ with the root-radical vector $(1/2, -3/4)^T$. -/
@[expose] def ratMirabolicWitnessTwo : mirabolicSubgroup 2 ℚ :=
  leviToMirabolic 2 ℚ ratDiagLeviTwo *
    mirabolicRadicalToMirabolic 2 ℚ ![(1 / 2 : ℚ), (-3 / 4 : ℚ)]

/-- Entry evaluation of `ratMirabolicWitnessTwo`. -/
theorem ratMirabolicWitnessTwo_def :
    (ratMirabolicWitnessTwo.1.val (0 : Fin 2).castSucc (0 : Fin 2).castSucc = (2 : ℚ)) ∧
      ratMirabolicWitnessTwo.1.val (0 : Fin 2).castSucc (Fin.last 2) = 1 := by
  refine ⟨?_, ?_⟩
  · have hproj : mirabolicLeviProj 2 ℚ ratMirabolicWitnessTwo = ratDiagLeviTwo := by
      simp [ratMirabolicWitnessTwo]
    have h00 := congrArg (fun γ : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ γ.val 0 0) hproj
    simpa [ratDiagLeviTwo] using h00
  · have hrew : ratMirabolicWitnessTwo =
        mirabolicRadicalToMirabolic 2 ℚ
            (ratDiagLeviTwo.val.mulVec ![(1 / 2 : ℚ), (-3 / 4 : ℚ)]) *
          leviToMirabolic 2 ℚ ratDiagLeviTwo :=
      levi_mul_radical_eq_radical_mul_levi 2 ℚ ratDiagLeviTwo ![(1 / 2 : ℚ), (-3 / 4 : ℚ)]
    rw [hrew]
    simp only [Subgroup.coe_mul, Units.val_mul, coe_mirabolicRadicalToMirabolic,
      val_mirabolicRadicalGL, coe_leviToMirabolic, val_leviBlockGL]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [leviBlockMat_apply_castSucc_last, mul_zero, sum_const_zero, zero_add,
      leviBlockMat_apply_last_last, mul_one, mirabolicRadicalMat_apply_castSucc_last]
    simp [ratDiagLeviTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `ratMirabolicWitnessTwo` has determinant $2/3 \ne 1$, hence lies in
$P_3(\mathbb{Q}) \setminus U_3(\mathbb{Q})$. -/
theorem det_ratMirabolicWitnessTwo_ne_one :
    ratMirabolicWitnessTwo.1.val.det ≠ 1 := by
  have hdet := congrArg Units.val (det_coe_mirabolicSubgroup_eq_det_leviProj ratMirabolicWitnessTwo)
  have hval : (mirabolicLeviProj 2 ℚ ratMirabolicWitnessTwo).val.det = (2 / 3 : ℚ) := by
    simp [ratMirabolicWitnessTwo, ratDiagLeviTwo, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    hval] at hdet
  rw [hdet]
  norm_num

/-- Concrete $(2, 2)$-block unipotent witness over $\mathbb{Z}$ in $N_{2,2}(\mathbb{Z})$. -/
@[expose] def intBlockUnipotentTwoTwo : blockUnipotentRadical 2 2 ℤ :=
  ⟨blockUnipotentGL 2 2 ℤ (Matrix.single 0 1 1),
    blockUnipotentGL_mem_blockUnipotentRadical (Matrix.single 0 1 1)⟩

/-- Definitional unfolding of `intBlockUnipotentTwoTwo`. -/
theorem intBlockUnipotentTwoTwo_def :
    intBlockUnipotentTwoTwo.1 = blockUnipotentGL 2 2 ℤ (Matrix.single 0 1 1) :=
  rfl

/-- `intBlockUnipotentTwoTwo` is nontrivial in $N_{2,2}(\mathbb{Z})$. -/
theorem intBlockUnipotentTwoTwo_ne_one :
    intBlockUnipotentTwoTwo ≠ 1 := by
  intro h
  have h1 : intBlockUnipotentTwoTwo.1.val
      (Fin.castAdd 2 (0 : Fin 2)) (Fin.natAdd 2 (1 : Fin 2)) = 1 := by
    rw [intBlockUnipotentTwoTwo_def, val_blockUnipotentGL,
      blockUnipotentMat_apply_castAdd_natAdd]
    simp
  rw [h] at h1
  have h0 : (1 : blockUnipotentRadical 2 2 ℤ).1.val
      (Fin.castAdd 2 (0 : Fin 2)) (Fin.natAdd 2 (1 : Fin 2)) = 0 :=
    Matrix.one_apply_ne (by simp [Fin.ext_iff])
  rw [h0] at h1
  exact zero_ne_one h1

/-- Concrete $(1, 2)$-block unipotent witness over $\mathbb{Q}$ in $N_{1,2}(\mathbb{Q})$. -/
@[expose] def ratBlockUnipotentOneTwo : blockUnipotentRadical 1 2 ℚ :=
  ⟨blockUnipotentGL 1 2 ℚ (Matrix.single 0 0 (1 / 2 : ℚ)),
    blockUnipotentGL_mem_blockUnipotentRadical (Matrix.single 0 0 (1 / 2 : ℚ))⟩

/-- Definitional unfolding of `ratBlockUnipotentOneTwo`. -/
theorem ratBlockUnipotentOneTwo_def :
    ratBlockUnipotentOneTwo.1 = blockUnipotentGL 1 2 ℚ (Matrix.single 0 0 (1 / 2 : ℚ)) :=
  rfl

/-- `ratBlockUnipotentOneTwo` is nontrivial in $N_{1,2}(\mathbb{Q})$. -/
theorem ratBlockUnipotentOneTwo_ne_one :
    ratBlockUnipotentOneTwo ≠ 1 := by
  intro h
  have h1 : ratBlockUnipotentOneTwo.1.val
      (Fin.castAdd 2 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 2)) = (1 / 2 : ℚ) := by
    rw [ratBlockUnipotentOneTwo_def, val_blockUnipotentGL,
      blockUnipotentMat_apply_castAdd_natAdd]
    simp
  rw [h] at h1
  have h0 : (1 : blockUnipotentRadical 1 2 ℚ).1.val
      (Fin.castAdd 2 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 2)) = 0 :=
    Matrix.one_apply_ne (by simp)
  rw [h0] at h1
  norm_num at h1

/-- For every $n \ge 1$, the inclusion $U_{n+1}(\mathbb{Z}) < P_{n+1}(\mathbb{Z})$ is strict. -/
theorem upperUnipotentSubgroup_lt_mirabolicSubgroup_int (n : ℕ) (hn : 1 ≤ n) :
    upperUnipotentSubgroup (n + 1) ℤ < mirabolicSubgroup n ℤ := by
  refine lt_of_le_of_ne (upperUnipotentSubgroup_le_mirabolicSubgroup n ℤ) fun heq ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let d : Fin n → ℤ := fun i ↦ if i = i₀ then -1 else 1
  have hd_sq : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · simp [d, hi]
      · simp [d, hi]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  let γ : Matrix.GeneralLinearGroup (Fin n) ℤ :=
    ⟨Matrix.diagonal d, Matrix.diagonal d, hd_sq, hd_sq⟩
  have hmem : leviBlockGL n ℤ γ ∈ mirabolicSubgroup n ℤ := leviBlockGL_mem_mirabolicSubgroup γ
  rw [← heq] at hmem
  have hdiag := diag_eq_one_of_mem_upperUnipotentSubgroup hmem i₀.castSucc
  have hneg : (leviBlockGL n ℤ γ).val i₀.castSucc i₀.castSucc = -1 := by
    rw [val_leviBlockGL, leviBlockMat_apply_castSucc_castSucc]
    simp [γ, d]
  omega

private def swapPermMat (n : ℕ) (i₀ : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ if Equiv.swap i₀.castSucc (Fin.last n) i = j then 1 else 0

private lemma swapPermMat_mul {n : ℕ} (i₀ : Fin n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin (n + 1)) :
    (swapPermMat n i₀ * M) i j = M (Equiv.swap i₀.castSucc (Fin.last n) i) j := by
  simp [swapPermMat, Matrix.mul_apply]

private lemma mul_swapPermMat {n : ℕ} (i₀ : Fin n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin (n + 1)) :
    (M * swapPermMat n i₀) i j = M i (Equiv.swap i₀.castSucc (Fin.last n) j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i₀.castSucc (Fin.last n) j)]
  · simp [swapPermMat, Equiv.swap_apply_self]
  · intro k _ hk
    have hne : Equiv.swap i₀.castSucc (Fin.last n) k ≠ j := by
      intro hsk
      apply hk
      rw [← hsk, Equiv.swap_apply_self]
    simp [swapPermMat, hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ _))

/-- **Sharpness Counterexample 1**: For every $n \ge 1$, the mirabolic subgroup
$P_{n+1}(\mathbb{Z})$ is **not** normal in $\mathrm{GL}_{n+1}(\mathbb{Z})$: conjugating a
nontrivial root-radical matrix by the permutation matrix exchanging $0$ and $n$ moves a nonzero
entry into the bottom row. -/
theorem not_normal_mirabolicSubgroup_int (n : ℕ) (hn : 1 ≤ n) :
    ¬ (mirabolicSubgroup n ℤ).Normal := by
  intro hNorm
  let i₀ : Fin n := ⟨0, hn⟩
  have hWW : swapPermMat n i₀ * swapPermMat n i₀ = 1 := by
    ext i j
    rw [swapPermMat_mul]
    simp [swapPermMat, Equiv.swap_apply_self, Matrix.one_apply]
  let W : Matrix.GeneralLinearGroup (Fin (n + 1)) ℤ :=
    ⟨swapPermMat n i₀, swapPermMat n i₀, hWW, hWW⟩
  have hWinv : W⁻¹ = W := inv_eq_of_mul_eq_one_right (Units.ext hWW)
  let u := mirabolicRadicalGL n ℤ (Pi.single i₀ 1)
  have hconj : W * u * W⁻¹ ∈ mirabolicSubgroup n ℤ :=
    hNorm.conj_mem u (mirabolicRadicalGL_mem_mirabolicSubgroup _) W
  have hzero : (W * u * W⁻¹).val (Fin.last n) i₀.castSucc = 0 :=
    IsMirabolicMat.apply_last_castSucc hconj i₀
  have hone : (W * u * W⁻¹).val (Fin.last n) i₀.castSucc = 1 := by
    rw [hWinv]
    change (swapPermMat n i₀ * u.val * swapPermMat n i₀) (Fin.last n) i₀.castSucc = 1
    rw [mul_swapPermMat, swapPermMat_mul, Equiv.swap_apply_right, Equiv.swap_apply_left]
    simp [u]
  omega

end WitnessesAndNonNormality

end PaperLib.Automorphic.MirabolicGroup
