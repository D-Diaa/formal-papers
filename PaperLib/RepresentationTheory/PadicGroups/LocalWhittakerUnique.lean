module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# Local Whittaker Multiplicity One for General Linear Groups
Develops the Gelfand–Kazhdan anti-involution, superdiagonal generic characters, Shalika–Bruhat
Bessel invariance, and local Whittaker multiplicity one for general linear groups:
* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) 100 (1974),
  171–193, Theorems 1.1 and 3.1.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group $\mathrm{GL}(n, K)$ where $K$ is a
  local field*, Halsted Press, New York, 1975, pp. 95–118, Theorem 2.
-/

@[expose] public section
open Matrix Complex BigOperators

namespace RepresentationTheory.PadicGroups.LocalWhittakerUnique

/-! ### 1. Order-reversal permutation and longest Weyl element -/
/-- Order-reversal permutation `i ↦ Fin.rev i` on `Fin n`. -/
def revFin (n : ℕ) : Equiv.Perm (Fin n) :=
  { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
/-- Evaluation of `revFin n` at `i : Fin n` agrees with `Fin.rev i`. -/
@[scoped simp] theorem revFin_apply (n : ℕ) (i : Fin n) : revFin n i = Fin.rev i := rfl
/-- `revFin n` is symmetric as an equivalence (`(revFin n).symm = revFin n`). -/
@[scoped simp] theorem revFin_symm (n : ℕ) : (revFin n).symm = revFin n := rfl
/-- `revFin n` is an involution on `Fin n`. -/
@[scoped simp] theorem revFin_invol (n : ℕ) (i : Fin n) : revFin n (revFin n i) = i := Fin.rev_rev i
private theorem val_add_rev_succ (n : ℕ) (i : Fin n) : i.1 + (Fin.rev i).1 + 1 = n := by
  have hi : i.1 < n := i.isLt
  have hrev : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  omega
section GKInvolution
variable (K : Type*) [CommRing K] (n : ℕ)
/-- Concrete anti-diagonal longest Weyl permutation matrix `w_n` over `K`. -/
def longWeylMat : Matrix (Fin n) (Fin n) K :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) (revFin n) id
/-- Left multiplication by `longWeylMat K n` reverses row indices via `Fin.rev`. -/
@[scoped simp] theorem longWeylMat_mul_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (longWeylMat K n * A) i j = A (Fin.rev i) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.rev i)]
  · rw [longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq, Matrix.one_apply_eq, one_mul]
  · intro k hk
    rw [longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq,
      Matrix.one_apply_ne hk.symm, zero_mul]
/-- Right multiplication by `longWeylMat K n` reverses column indices via `Fin.rev`. -/
@[scoped simp] theorem mul_longWeylMat_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (A * longWeylMat K n) i j = A i (Fin.rev j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.rev j)]
  · rw [longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq, Fin.rev_rev,
      Matrix.one_apply_eq, mul_one]
  · intro k hk
    rw [longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq,
      Matrix.one_apply_ne (fun heq ↦ hk (by rw [← heq, Fin.rev_rev])), mul_zero]
/-- `longWeylMat K n` is an involutive matrix (`w_n * w_n = 1`). -/
@[scoped simp] theorem longWeylMat_mul_self : longWeylMat K n * longWeylMat K n = 1 :=
  Matrix.ext fun i j ↦ by
    rw [longWeylMat_mul_apply, longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq,
      Fin.rev_rev]
/-- `longWeylMat K n` is symmetric (`(w_n)ᵀ = w_n`). -/
@[scoped simp] theorem transpose_longWeylMat : (longWeylMat K n)ᵀ = longWeylMat K n :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, longWeylMat, Matrix.submatrix_apply, revFin_apply, id_eq,
      Matrix.one_apply]
    by_cases h : Fin.rev j = i
    · simp only [h, show Fin.rev i = j by rw [← h, Fin.rev_rev]]
    · simp only [h, show Fin.rev i ≠ j from fun heq ↦ h (by rw [← heq, Fin.rev_rev])]
/-- The determinant of `longWeylMat K n` is invertible in `K`. -/
theorem isUnit_det_longWeylMat : IsUnit (longWeylMat K n).det :=
  isUnit_iff_exists_inv.mpr ⟨(longWeylMat K n).det,
    by rw [← Matrix.det_mul, longWeylMat_mul_self, Matrix.det_one]⟩
/-- Longest Weyl element `w_n` as an element of `GL (Fin n) K`. -/
def longWeylGL : GL (Fin n) K :=
  { val := longWeylMat K n, inv := longWeylMat K n,
    val_inv := longWeylMat_mul_self K n, inv_val := longWeylMat_mul_self K n }
/-- `longWeylGL K n` squares to `1` in `GL (Fin n) K`. -/
@[scoped simp] theorem longWeylGL_mul_self : longWeylGL K n * longWeylGL K n = 1 :=
  Units.ext (longWeylMat_mul_self K n)

/-! ### 2. Gelfand–Kazhdan anti-involution on matrices and general linear groups -/
/-- Gelfand–Kazhdan anti-involution `A^\iota = w_n Aᵀ w_n` on `Matrix (Fin n) (Fin n) K`. -/
def gkTranspose (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  longWeylMat K n * Aᵀ * longWeylMat K n
/-- Entrywise formula `(gkTranspose K n A)_{i, j} = A_{Fin.rev j, Fin.rev i}`. -/
@[scoped simp] theorem gkTranspose_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    gkTranspose K n A i j = A (Fin.rev j) (Fin.rev i) := by
  rw [gkTranspose, mul_longWeylMat_apply, longWeylMat_mul_apply, Matrix.transpose_apply]
/-- Involutivity `(A^\iota)^\iota = A` of `gkTranspose`. -/
@[scoped simp] theorem gkTranspose_invol (A : Matrix (Fin n) (Fin n) K) :
    gkTranspose K n (gkTranspose K n A) = A :=
  Matrix.ext fun i j ↦ by simp only [gkTranspose_apply, Fin.rev_rev]
/-- Anti-multiplicativity `(A * B)^\iota = B^\iota * A^\iota` of `gkTranspose`. -/
theorem gkTranspose_mul (A B : Matrix (Fin n) (Fin n) K) :
    gkTranspose K n (A * B) = gkTranspose K n B * gkTranspose K n A := Matrix.ext fun i j ↦ by
  simp only [gkTranspose_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (revFin n) (fun k ↦ B (Fin.rev k) (Fin.rev i) * A (Fin.rev j) (Fin.rev k))]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [revFin_apply, Fin.rev_rev, mul_comm]
/-- `gkTranspose` preserves the identity matrix. -/
@[scoped simp] theorem gkTranspose_one : gkTranspose K n 1 = 1 := by
  rw [gkTranspose, Matrix.transpose_one, Matrix.mul_one, longWeylMat_mul_self]
/-- Additivity of `gkTranspose`. -/
theorem gkTranspose_add (A B : Matrix (Fin n) (Fin n) K) :
    gkTranspose K n (A + B) = gkTranspose K n A + gkTranspose K n B :=
  Matrix.ext fun i j ↦ by simp only [gkTranspose_apply, Matrix.add_apply]
/-- Scalar-multiplication linearity of `gkTranspose`. -/
theorem gkTranspose_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    gkTranspose K n (c • A) = c • gkTranspose K n A :=
  Matrix.ext fun i j ↦ by simp only [gkTranspose_apply, Matrix.smul_apply]
/-- `gkTranspose` preserves the matrix determinant. -/
@[scoped simp] theorem det_gkTranspose (A : Matrix (Fin n) (Fin n) K) :
    (gkTranspose K n A).det = A.det := by
  rw [gkTranspose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (longWeylMat K n).det * A.det * (longWeylMat K n).det =
      A.det * ((longWeylMat K n).det * (longWeylMat K n).det) by ring,
    ← Matrix.det_mul, longWeylMat_mul_self, Matrix.det_one, mul_one]
/-- `gkTranspose` preserves the matrix trace. -/
@[scoped simp] theorem trace_gkTranspose (A : Matrix (Fin n) (Fin n) K) :
    (gkTranspose K n A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, gkTranspose_apply]
  exact Equiv.sum_comp (revFin n) (fun i ↦ A i i)
/-- Gelfand–Kazhdan anti-involution `g ↦ w_n gᵀ w_n` lifted to `GL (Fin n) K`. -/
def gkInvolutionGL (g : GL (Fin n) K) : GL (Fin n) K :=
  { val := gkTranspose K n g.val, inv := gkTranspose K n g.inv,
    val_inv := by rw [← gkTranspose_mul, g.inv_val, gkTranspose_one],
    inv_val := by rw [← gkTranspose_mul, g.val_inv, gkTranspose_one] }
/-- Anti-multiplicativity `(g * h)^\iota = h^\iota * g^\iota` on `GL (Fin n) K`. -/
theorem gkInvolutionGL_mul (g h : GL (Fin n) K) :
    gkInvolutionGL K n (g * h) = gkInvolutionGL K n h * gkInvolutionGL K n g :=
  Units.ext (gkTranspose_mul K n g.val h.val)
/-- Involutivity `(g^\iota)^\iota = g` on `GL (Fin n) K`. -/
@[scoped simp] theorem gkInvolutionGL_invol (g : GL (Fin n) K) :
    gkInvolutionGL K n (gkInvolutionGL K n g) = g := Units.ext (gkTranspose_invol K n g.val)
/-- `gkInvolutionGL` fixes `1 : GL (Fin n) K`. -/
@[scoped simp] theorem gkInvolutionGL_one : gkInvolutionGL K n 1 = 1 :=
  Units.ext (gkTranspose_one K n)
/-- `gkInvolutionGL` preserves `Matrix.GeneralLinearGroup.det`. -/
@[scoped simp] theorem det_gkInvolutionGL (g : GL (Fin n) K) :
    Matrix.GeneralLinearGroup.det (gkInvolutionGL K n g) = Matrix.GeneralLinearGroup.det g :=
  Units.ext (det_gkTranspose K n g.val)
end GKInvolution

/-! ### 3. Upper-triangular unipotent matrices, superdiagonal trace, and generic characters -/
section UpperUnip
variable {K : Type*} [CommRing K] {n : ℕ}
/-- Upper-triangular unipotent predicate on `Matrix (Fin n) (Fin n) K`. -/
def IsUpperUnip (u : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i : Fin n, u i i = 1) ∧ (∀ i j : Fin n, j < i → u i j = 0)
/-- Upper-triangular unipotent matrices are closed under multiplication. -/
theorem isUpperUnip_mul {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperUnip u)
    (hv : IsUpperUnip v) : IsUpperUnip (u * v) :=
  ⟨fun i ↦ by
      rw [Matrix.mul_apply, Fintype.sum_eq_single i]
      · rw [hu.1 i, hv.1 i, mul_one]
      · intro k hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hu.2 i k hlt, zero_mul]
        · rw [hv.2 k i hgt, mul_zero],
    fun i j hji ↦ by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hlt | hge
      · rw [hu.2 i k hlt, zero_mul]
      · rw [hv.2 k j (lt_of_lt_of_le hji hge), mul_zero]⟩
/-- Every upper-triangular unipotent matrix has determinant `1`. -/
theorem det_eq_one_of_isUpperUnip {u : Matrix (Fin n) (Fin n) K} (hu : IsUpperUnip u) : u.det = 1 :=
  (Matrix.det_of_isUpperTriangular (fun i j hji ↦ hu.2 i j hji)).trans
    (Finset.prod_eq_one fun i _ ↦ hu.1 i)
/-- Gelfand–Kazhdan stability: `gkTranspose` preserves `IsUpperUnip`. -/
theorem isUpperUnip_gkTranspose {u : Matrix (Fin n) (Fin n) K} (hu : IsUpperUnip u) :
    IsUpperUnip (gkTranspose K n u) :=
  ⟨fun i ↦ (gkTranspose_apply K n u i i).trans (hu.1 (Fin.rev i)),
    fun i j hji ↦ (gkTranspose_apply K n u i j).trans (hu.2 _ _ (Fin.rev_lt_rev.mpr hji))⟩
/-- Inverse matrix `u.inv` of `u : GL (Fin n) K` with `IsUpperUnip u.val` is upper-unipotent. -/
theorem isUpperUnip_inv_val {u : GL (Fin n) K} (hu : IsUpperUnip u.val) : IsUpperUnip u.inv := by
  have hinv_eq : u.inv = (u.val)⁻¹ := Matrix.coe_units_inv u
  have htri' : ∀ i j : Fin n, j < i → u.inv i j = 0 := fun i j hji ↦ by
    rw [hinv_eq]
    exact Matrix.blockTriangular_inv_of_blockTriangular (M := u.val)
      (fun a b hba ↦ hu.2 a b hba) hji
  refine ⟨fun i ↦ ?_, htri'⟩
  have hdiag : (u.val * u.inv) i i = 1 := by rw [u.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fintype.sum_eq_single i] at hdiag
  · rwa [hu.1 i, one_mul] at hdiag
  · intro x hxi
    rcases lt_or_gt_of_ne hxi with hlt | hgt
    · rw [hu.2 i x hlt, zero_mul]
    · rw [htri' x i hgt, mul_zero]
end UpperUnip
/-- The identity matrix is upper-triangular unipotent. -/
theorem isUpperUnip_one (K : Type*) [CommRing K] (n : ℕ) :
    IsUpperUnip (1 : Matrix (Fin n) (Fin n) K) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hji ↦ Matrix.one_apply_ne (ne_of_gt hji)⟩
/-- Upper-triangular unipotent subgroup `N_n(K) ≤ GL (Fin n) K`. -/
def upperUnipSubgroup (K : Type*) [CommRing K] (n : ℕ) : Subgroup (GL (Fin n) K) :=
  { carrier := {u : GL (Fin n) K | IsUpperUnip u.val}, one_mem' := isUpperUnip_one K n,
    mul_mem' := isUpperUnip_mul, inv_mem' := fun hu ↦ isUpperUnip_inv_val hu }
/-- Superdiagonal sum `∑_{k.1 + 1 < n} u_{k, k+1}` on `Matrix (Fin n) (Fin n) K`. -/
def superdiagSum (K : Type*) [CommRing K] (n : ℕ) (u : Matrix (Fin n) (Fin n) K) : K :=
  ∑ k : {i : Fin n // i.1 + 1 < n}, u k.1 ⟨k.1.1 + 1, k.2⟩
/-- Superdiagonal sum of `1` vanishes. -/
@[scoped simp] theorem superdiagSum_one (K : Type*) [CommRing K] (n : ℕ) :
    superdiagSum K n 1 = 0 := Finset.sum_eq_zero fun k _ ↦ Matrix.one_apply_ne fun h ↦ by
  have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val h
  omega
/-- Superdiagonal additivity on upper-triangular unipotent matrices. -/
theorem superdiagSum_mul {K : Type*} [CommRing K] {n : ℕ} {u v : Matrix (Fin n) (Fin n) K}
    (hu : IsUpperUnip u) (hv : IsUpperUnip v) :
    superdiagSum K n (u * v) = superdiagSum K n u + superdiagSum K n v := by
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let a : Fin n := k.1
  let b : Fin n := ⟨k.1.1 + 1, k.2⟩
  have hab : b ≠ a := fun h ↦ by
    have hv_eq : a.1 + 1 = a.1 := congrArg Fin.val h
    omega
  change (u * v) a b = u a b + v a b
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ ?_, add_zero, hu.1 a, hv.1 b, one_mul, mul_one, add_comm]
  have hxb : x.1 ≠ a.1 + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
  have hxa : x.1 ≠ a.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
  by_cases hlt : x.1 < a.1
  · rw [hu.2 a x (Fin.lt_def.mpr hlt), zero_mul]
  · rw [hv.2 x b (Fin.lt_def.mpr (show a.1 + 1 < x.1 by omega)), mul_zero]
private def revSuperdiagFun (n : ℕ) (k : {i : Fin n // i.1 + 1 < n}) :
    {i : Fin n // i.1 + 1 < n} :=
  ⟨Fin.rev ⟨k.1.1 + 1, k.2⟩, by
    have hk := k.2
    rw [Fin.val_rev]
    dsimp only
    omega⟩
private def revSuperdiag (n : ℕ) : Equiv.Perm {i : Fin n // i.1 + 1 < n} :=
  have hinv : Function.Involutive (revSuperdiagFun n) := fun k ↦ Subtype.ext <| Fin.ext <| by
    have hk := k.2
    simp only [revSuperdiagFun, Fin.val_rev]
    omega
  { toFun := revSuperdiagFun n, invFun := revSuperdiagFun n, left_inv := hinv, right_inv := hinv }
/-- Exact invariance of `superdiagSum` under `gkTranspose`. -/
@[scoped simp] theorem superdiagSum_gkTranspose (K : Type*) [CommRing K] (n : ℕ)
    (u : Matrix (Fin n) (Fin n) K) : superdiagSum K n (gkTranspose K n u) = superdiagSum K n u := by
  unfold superdiagSum
  rw [← Equiv.sum_comp (revSuperdiag n) (fun k ↦ u k.1 ⟨k.1.1 + 1, k.2⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ (gkTranspose_apply K n u _ _).trans
    (congrArg₂ u rfl <| Fin.ext ?_)
  have hk := k.2
  simp only [revSuperdiag, revSuperdiagFun, Equiv.coe_fn_mk, Fin.val_rev]
  omega
/-- Generic complex character `u ↦ ψ (superdiagSum K n u)` on `Matrix (Fin n) (Fin n) K`. -/
def genericUnipChar {K : Type*} [CommRing K] (n : ℕ) (ψ : AddChar K ℂ)
    (u : Matrix (Fin n) (Fin n) K) : ℂ := ψ (superdiagSum K n u)
/-- Multiplicativity of `genericUnipChar` on upper-triangular unipotent matrices. -/
theorem genericUnipChar_mul {K : Type*} [CommRing K] {n : ℕ} (ψ : AddChar K ℂ)
    {u v : Matrix (Fin n) (Fin n) K} (hu : IsUpperUnip u) (hv : IsUpperUnip v) :
    genericUnipChar n ψ (u * v) = genericUnipChar n ψ u * genericUnipChar n ψ v := by
  simp only [genericUnipChar, superdiagSum_mul hu hv, AddChar.map_add_eq_mul]
/-- Exact `gkTranspose`-invariance `ψ(u^\iota) = ψ(u)` of `genericUnipChar`. -/
@[scoped simp] theorem genericUnipChar_gkTranspose {K : Type*} [CommRing K] (n : ℕ)
    (ψ : AddChar K ℂ) (u : Matrix (Fin n) (Fin n) K) :
    genericUnipChar n ψ (gkTranspose K n u) = genericUnipChar n ψ u := by
  simp only [genericUnipChar, superdiagSum_gkTranspose]
section ElemSuperdiag
variable (K : Type*) [CommRing K] {n : ℕ}
/-- Elementary upper-unipotent matrix `I + t E_{k, k+1}` at superdiagonal slot `k`. -/
def elemSuperdiagMat (k : {i : Fin n // i.1 + 1 < n}) (t : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + if i = k.1 ∧ j = ⟨k.1.1 + 1, k.2⟩ then t else 0
/-- Every elementary superdiagonal matrix `elemSuperdiagMat K k t` is upper-unipotent. -/
theorem isUpperUnip_elemSuperdiagMat (k : {i : Fin n // i.1 + 1 < n}) (t : K) :
    IsUpperUnip (elemSuperdiagMat K k t) :=
  ⟨fun i ↦ by
      have hne : ¬ (i = k.1 ∧ i = ⟨k.1.1 + 1, k.2⟩) := fun ⟨h1, h2⟩ ↦ by
        have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val (h1.symm.trans h2)
        omega
      simp only [elemSuperdiagMat, Matrix.of_apply, ↓reduceIte, hne, add_zero],
    fun i j hji ↦ by
      have hne : ¬ (i = k.1 ∧ j = ⟨k.1.1 + 1, k.2⟩) := fun ⟨h1, h2⟩ ↦ by
        have hv : j.1 < i.1 := hji
        have hi_v : i.1 = k.1.1 := congrArg Fin.val h1
        have hj_v : j.1 = k.1.1 + 1 := congrArg Fin.val h2
        omega
      simp only [elemSuperdiagMat, Matrix.of_apply, ne_of_gt hji, hne, ↓reduceIte, add_zero]⟩
/-- Elementary superdiagonal root element `I + t E_{k, k+1}` in `GL (Fin n) K`. -/
noncomputable def elemSuperdiagGL (k : {i : Fin n // i.1 + 1 < n}) (t : K) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (elemSuperdiagMat K k t)
    ((det_eq_one_of_isUpperUnip (isUpperUnip_elemSuperdiagMat K k t)).symm ▸ isUnit_one)
/-- Every elementary superdiagonal root element belongs to `upperUnipSubgroup K n`. -/
theorem elemSuperdiagGL_mem_upperUnip (k : {i : Fin n // i.1 + 1 < n}) (t : K) :
    elemSuperdiagGL K k t ∈ upperUnipSubgroup K n := isUpperUnip_elemSuperdiagMat K k t
end ElemSuperdiag
/-- Evaluating `genericUnipChar` on `elemSuperdiagMat K k t` recovers `ψ t`. -/
@[scoped simp] theorem genericUnipChar_elemSuperdiagMat {K : Type*} [CommRing K] {n : ℕ}
    (ψ : AddChar K ℂ) (k : {i : Fin n // i.1 + 1 < n}) (t : K) :
    genericUnipChar n ψ (elemSuperdiagMat K k t) = ψ t := by
  rw [genericUnipChar, show superdiagSum K n (elemSuperdiagMat K k t) = t from ?_]
  unfold superdiagSum
  rw [Fintype.sum_eq_single k]
  · have hne : k.1 ≠ ⟨k.1.1 + 1, k.2⟩ := fun h ↦ by
      have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val h
      omega
    simp [elemSuperdiagMat, hne]
  · intro m hm
    have hne1 : m.1 ≠ ⟨m.1.1 + 1, m.2⟩ := fun h ↦ by
      have hv : m.1.1 = m.1.1 + 1 := congrArg Fin.val h
      omega
    simp [elemSuperdiagMat, hne1, show m.1 ≠ k.1 from fun h ↦ hm (Subtype.ext h)]

/-! ### 4. Bruhat double-coset stabilization, non-relevant vanishing, and Bessel invariance -/
/-- Action of `gkTranspose` on diagonal matrices reverses entries along `Fin.rev`. -/
@[scoped simp] theorem gkTranspose_diagonal (K : Type*) [CommRing K] (n : ℕ) (d : Fin n → K) :
    gkTranspose K n (Matrix.diagonal d) = Matrix.diagonal (d ∘ Fin.rev) := Matrix.ext fun i j ↦ by
  rw [gkTranspose_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (fun h ↦ hij (Fin.rev_injective h).symm)]
section PermWeyl
variable (K : Type*) [CommRing K] {n : ℕ}
/-- Covariant Weyl permutation matrix `(permMat K σ)_{i, j} = δ_{i, σ j}`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) σ.symm id
/-- Left multiplication by `permMat K σ` reindexes rows by `σ.symm`. -/
@[scoped simp] theorem permMat_mul_apply (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : (permMat K σ * A) i j = A (σ.symm i) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ.symm i)]
  · rw [permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, one_mul]
  · intro x hx
    rw [permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hx.symm, zero_mul]
/-- Right multiplication by `permMat K σ` reindexes columns by `σ`. -/
@[scoped simp] theorem mul_permMat_apply (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : (A * permMat K σ) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ j)]
  · rw [permMat, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.one_apply_eq, mul_one]
  · intro x hx
    rw [permMat, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply_ne (fun h ↦ hx (by rw [← h, Equiv.apply_symm_apply])), mul_zero]
/-- `permMat` is multiplicative (`permMat K (σ * τ) = permMat K σ * permMat K τ`). -/
theorem permMat_mul (σ τ : Equiv.Perm (Fin n)) :
    permMat K (σ * τ) = permMat K σ * permMat K τ :=
  Matrix.ext fun i j ↦ (permMat_mul_apply K σ (permMat K τ) i j).symm
/-- Weyl permutation `σ` lifted to `GL (Fin n) K`. -/
def permGL (σ : Equiv.Perm (Fin n)) : GL (Fin n) K :=
  { val := permMat K σ, inv := permMat K σ.symm,
    val_inv := by exact (permMat_mul K σ σ⁻¹).symm.trans (congrArg (permMat K) (mul_inv_cancel σ)),
    inv_val := by exact (permMat_mul K σ⁻¹ σ).symm.trans (congrArg (permMat K) (inv_mul_cancel σ)) }
/-- `permGL` respects permutation multiplication. -/
theorem permGL_mul (σ τ : Equiv.Perm (Fin n)) :
    permGL K (σ * τ) = permGL K σ * permGL K τ := Units.ext (permMat_mul K σ τ)
/-- Action of `gkTranspose` on `permMat K σ` conjugates `σ.symm` by `revFin n`. -/
@[scoped simp] theorem gkTranspose_permMat (σ : Equiv.Perm (Fin n)) :
    gkTranspose K n (permMat K σ) = permMat K (revFin n * σ.symm * revFin n) :=
  Matrix.ext fun i j ↦ by
    simp only [gkTranspose_apply, permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Equiv.Perm.mul_def, Equiv.symm_trans_apply, revFin_symm, revFin_apply, Equiv.symm_symm]
    have hiff : (σ.symm (Fin.rev j) = Fin.rev i) ↔ (Fin.rev (σ (Fin.rev i)) = j) :=
      ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply, Fin.rev_rev],
        fun h ↦ by rw [← h, Fin.rev_rev, Equiv.symm_apply_apply]⟩
    by_cases h : σ.symm (Fin.rev j) = Fin.rev i
    · simp only [h, hiff.mp h]
    · simp only [h, show Fin.rev (σ (Fin.rev i)) ≠ j from fun hc ↦ h (hiff.mpr hc)]
/-- Self-duality of `permMat K σ * Matrix.diagonal d` under `gkTranspose`. -/
theorem gkTranspose_perm_diagonal_self (σ : Equiv.Perm (Fin n)) (d : Fin n → K)
    (hσ : Fin.rev ∘ σ.symm ∘ Fin.rev = ⇑σ) (hd : ∀ j : Fin n, d (Fin.rev (σ j)) = d j) :
    gkTranspose K n (permMat K σ * Matrix.diagonal d) = permMat K σ * Matrix.diagonal d := by
  rw [gkTranspose_mul, gkTranspose_diagonal, gkTranspose_permMat,
    show revFin n * σ.symm * revFin n = σ from Equiv.ext (congrFun hσ)]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Function.comp_apply]
  by_cases h : σ.symm i = j
  · rw [show i = σ j by rw [← h, Equiv.apply_symm_apply], hd j, mul_comm]
  · simp [h]
/-- Stabilization of self-dual Bruhat double cosets under `gkTranspose`. -/
theorem gkTranspose_bruhat_coset {u₁ u₂ : Matrix (Fin n) (Fin n) K} (hu₁ : IsUpperUnip u₁)
    (hu₂ : IsUpperUnip u₂) (σ : Equiv.Perm (Fin n)) (d : Fin n → K)
    (hσ : Fin.rev ∘ σ.symm ∘ Fin.rev = ⇑σ) (hd : ∀ j : Fin n, d (Fin.rev (σ j)) = d j) :
    ∃ u₁' u₂' : Matrix (Fin n) (Fin n) K, IsUpperUnip u₁' ∧ IsUpperUnip u₂' ∧
      gkTranspose K n (u₁ * (permMat K σ * Matrix.diagonal d) * u₂) =
        u₁' * (permMat K σ * Matrix.diagonal d) * u₂' :=
  ⟨gkTranspose K n u₂, gkTranspose K n u₁, isUpperUnip_gkTranspose hu₂, isUpperUnip_gkTranspose hu₁,
    by rw [gkTranspose_mul, gkTranspose_mul, gkTranspose_perm_diagonal_self K σ d hσ hd,
        ← Matrix.mul_assoc]⟩
end PermWeyl
/-- Diagonal torus element `Matrix.diagonal d` in `GL (Fin n) K` for `d : Fin n → Kˣ`. -/
def diagMatGL {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → Kˣ) : GL (Fin n) K :=
  { val := Matrix.diagonal fun i ↦ (d i : K), inv := Matrix.diagonal fun i ↦ ((d i).inv : K),
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin n) (α := K) with i
      exact (d i).val_inv,
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin n) (α := K) with i
      exact (d i).inv_val }
/-- Nontriviality predicate `∃ x : K, ψ x ≠ 1` for an additive character `ψ : AddChar K ℂ`. -/
def IsNontrivialChar {K : Type*} [AddMonoid K] (ψ : AddChar K ℂ) : Prop := ∃ x : K, ψ x ≠ 1
/-- Standard additive character `ZMod.stdAddChar` on `ZMod 2` is nontrivial. -/
theorem isNontrivialChar_stdTwo : IsNontrivialChar (ZMod.stdAddChar (N := 2)) := ⟨1, by
  rw [← (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne (by decide)⟩
/-- Standard additive character `ZMod.stdAddChar` on `ZMod 5` is nontrivial. -/
theorem isNontrivialChar_stdFive : IsNontrivialChar (ZMod.stdAddChar (N := 5)) := ⟨1, by
  rw [← (ZMod.stdAddChar (N := 5)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne (by decide)⟩
section BesselBruhat
variable {K : Type*} [CommRing K] {n : ℕ}
/-- `(ψ, ψ)`-bi-equivariance of a Bessel function `B : GL (Fin n) K → ℂ` on `N_n(K)`. -/
def IsBesselEquiv (ψ : AddChar K ℂ) (B : GL (Fin n) K → ℂ) : Prop :=
  ∀ (u₁ u₂ g : GL (Fin n) K), IsUpperUnip u₁.val → IsUpperUnip u₂.val →
    B (u₁ * g * u₂) = genericUnipChar n ψ u₁.val * genericUnipChar n ψ u₂.val * B g
/-- The zero function is `(ψ, ψ)`-bi-equivariant for every `ψ`. -/
theorem isBesselEquiv_zero (ψ : AddChar K ℂ) :
    IsBesselEquiv ψ (fun _ : GL (Fin n) K ↦ (0 : ℂ)) := fun _ _ _ _ _ ↦ by simp
/-- Shalika–Gelfand–Kazhdan relevance condition on `w : GL (Fin n) K`. -/
def IsRelevantCell (ψ : AddChar K ℂ) (w : GL (Fin n) K) : Prop :=
  ∀ u : GL (Fin n) K, IsUpperUnip u.val → IsUpperUnip (w.val * u.val * w.inv) →
    genericUnipChar n ψ (w.val * u.val * w.inv) = genericUnipChar n ψ u.val
/-- Obstructed Bruhat cell predicate: `u ∈ N_n` conjugates into `N_n` with `ψ(w u w⁻¹) ≠ ψ(u)`. -/
def IsObstructedCell (ψ : AddChar K ℂ) (w : GL (Fin n) K) : Prop :=
  ∃ u : GL (Fin n) K, IsUpperUnip u.val ∧ IsUpperUnip (w.val * u.val * w.inv) ∧
    genericUnipChar n ψ (w.val * u.val * w.inv) ≠ genericUnipChar n ψ u.val
/-- Every `(ψ, ψ)`-bi-equivariant function vanishes on `N_n w N_n` when `w` is obstructed. -/
theorem bessel_coset_eq_zero_of_obstructed {ψ : AddChar K ℂ} {B : GL (Fin n) K → ℂ}
    {u₁ w u₂ : GL (Fin n) K} (hB : IsBesselEquiv ψ B) (hw : IsObstructedCell ψ w)
    (hu₁ : IsUpperUnip u₁.val) (hu₂ : IsUpperUnip u₂.val) : B (u₁ * w * u₂) = 0 := by
  obtain ⟨u, hu, hwu, hne⟩ := hw
  have h1 := hB (w * u * w⁻¹) 1 w hwu (isUpperUnip_one K n)
  rw [show w * u * w⁻¹ * w * 1 = 1 * w * u by simp [mul_assoc], hB 1 u w (isUpperUnip_one K n) hu,
    show genericUnipChar n ψ (1 : GL (Fin n) K).val = 1 by simp [genericUnipChar, superdiagSum_one],
    mul_one, one_mul] at h1
  have hdiff :
      (genericUnipChar n ψ (w.val * u.val * w.inv) - genericUnipChar n ψ u.val) * B w = 0 :=
    (sub_mul _ _ _).trans (sub_eq_zero.mpr h1.symm)
  rw [hB u₁ u₂ w hu₁ hu₂, (mul_eq_zero.mp hdiff).resolve_left (fun hc ↦ hne (sub_eq_zero.mp hc)),
    mul_zero]
/-- `1 : GL (Fin n) K` defines a relevant Bruhat cell. -/
theorem isRelevantCell_one (ψ : AddChar K ℂ) : IsRelevantCell ψ (1 : GL (Fin n) K) := fun u _ _ ↦ by
  change genericUnipChar n ψ (1 * u.val * 1) = genericUnipChar n ψ u.val
  rw [Matrix.one_mul, Matrix.mul_one]
/-- Open Bruhat cell representatives `longWeylGL K n * diagMatGL d` are relevant. -/
theorem isRelevantCell_longWeyl_diag (ψ : AddChar K ℂ) (d : Fin n → Kˣ) :
    IsRelevantCell ψ (longWeylGL K n * diagMatGL d) := by
  intro u hu hconj
  have hu_one : u.val = 1 := Matrix.ext fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hzero := hconj.2 (Fin.rev i) (Fin.rev j) (Fin.rev_lt_rev.mpr hij)
      have hassoc : (longWeylGL K n * diagMatGL d).val * u.val *
          (longWeylGL K n * diagMatGL d).inv = longWeylMat K n *
            (Matrix.diagonal (fun x ↦ (d x : K)) * u.val *
              Matrix.diagonal (fun x ↦ ((d x).inv : K))) * longWeylMat K n := by
        change longWeylMat K n * Matrix.diagonal _ * u.val *
          (Matrix.diagonal _ * longWeylMat K n) = _
        simp only [Matrix.mul_assoc]
      rw [hassoc, mul_longWeylMat_apply, longWeylMat_mul_apply, Fin.rev_rev, Fin.rev_rev,
        Matrix.mul_diagonal, Matrix.diagonal_mul] at hzero
      have hu0 : u.val i j = 0 := by
        calc u.val i j
          _ = ((d i).inv : K) * (d i : K) * u.val i j * (((d j).inv : K) * (d j : K)) := by
              rw [(d i).inv_val, (d j).inv_val, one_mul, mul_one]
          _ = ((d i).inv : K) * ((d i : K) * u.val i j * ((d j).inv : K)) * (d j : K) := by ring
          _ = 0 := by rw [hzero, mul_zero, zero_mul]
      exact hu0.trans (Matrix.one_apply_ne (ne_of_lt hij)).symm
    · rw [hu.1 i, Matrix.one_apply_eq]
    · rw [hu.2 i j hji, Matrix.one_apply_ne (ne_of_gt hji)]
  rw [hu_one, Matrix.mul_one, (longWeylGL K n * diagMatGL d).val_inv]
private theorem conj_perm_diag_elemSuperdiag (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (k : {i : Fin n // i.1 + 1 < n}) (t : K) (i j : Fin n) :
    ((permGL K σ * diagMatGL d).val * (elemSuperdiagGL K k t).val *
      (permGL K σ * diagMatGL d).inv) i j = (if i = j then 1 else 0) +
        if i = σ k.1 ∧ j = σ ⟨k.1.1 + 1, k.2⟩ then
          (d k.1 : K) * ((d ⟨k.1.1 + 1, k.2⟩).inv : K) * t else 0 := by
  have hassoc : (permGL K σ * diagMatGL d).val * (elemSuperdiagGL K k t).val *
      (permGL K σ * diagMatGL d).inv = permMat K σ * (Matrix.diagonal (fun x ↦ (d x : K)) *
        elemSuperdiagMat K k t * Matrix.diagonal (fun x ↦ ((d x).inv : K))) * permMat K σ.symm := by
    change permMat K σ * Matrix.diagonal _ * elemSuperdiagMat K k t *
      (Matrix.diagonal _ * permMat K σ.symm) = _
    simp only [Matrix.mul_assoc]
  rw [hassoc, mul_permMat_apply, permMat_mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [elemSuperdiagMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hne1 : ¬ (σ.symm i = k.1 ∧ σ.symm i = ⟨k.1.1 + 1, k.2⟩) := fun ⟨h1, h2⟩ ↦ by
      have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val (h1.symm.trans h2)
      omega
    have hne2 : ¬ (i = σ k.1 ∧ i = σ ⟨k.1.1 + 1, k.2⟩) := fun ⟨h1, h2⟩ ↦ by
      have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val (σ.injective (h1.symm.trans h2))
      omega
    simp only [↓reduceIte, hne1, hne2, add_zero, mul_one, (d (σ.symm i)).val_inv]
  · simp only [hij, show σ.symm i ≠ σ.symm j from fun h ↦ hij (σ.symm.injective h),
      ↓reduceIte, zero_add]
    by_cases hk : σ.symm i = k.1 ∧ σ.symm j = ⟨k.1.1 + 1, k.2⟩
    · have hi : i = σ k.1 := by rw [← hk.1, Equiv.apply_symm_apply]
      have hj : j = σ ⟨k.1.1 + 1, k.2⟩ := by rw [← hk.2, Equiv.apply_symm_apply]
      subst hi
      subst hj
      simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
      ring
    · have hk' : ¬ (i = σ k.1 ∧ j = σ ⟨k.1.1 + 1, k.2⟩) := fun ⟨h1, h2⟩ ↦
        hk ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩
      simp only [hk, hk', ↓reduceIte, mul_zero, zero_mul]
private theorem bessel_gk_coset_eq {ψ : AddChar K ℂ} {B : GL (Fin n) K → ℂ} (hB : IsBesselEquiv ψ B)
    {u₁ w u₂ : GL (Fin n) K} (hu₁ : IsUpperUnip u₁.val) (hu₂ : IsUpperUnip u₂.val)
    (hw : gkInvolutionGL K n w = w) :
    B (gkInvolutionGL K n (u₁ * w * u₂)) = B (u₁ * w * u₂) := by
  rw [show gkInvolutionGL K n (u₁ * w * u₂) =
      gkInvolutionGL K n u₂ * w * gkInvolutionGL K n u₁ by
        rw [gkInvolutionGL_mul, gkInvolutionGL_mul, hw, ← mul_assoc],
    hB (gkInvolutionGL K n u₂) (gkInvolutionGL K n u₁) w
      (isUpperUnip_gkTranspose hu₂) (isUpperUnip_gkTranspose hu₁),
    show (gkInvolutionGL K n u₂).val = gkTranspose K n u₂.val from rfl,
    show (gkInvolutionGL K n u₁).val = gkTranspose K n u₁.val from rfl,
    genericUnipChar_gkTranspose, genericUnipChar_gkTranspose, hB u₁ u₂ w hu₁ hu₂]
  ring
/-- Membership in the `(N_n, N_n)` double coset of a GK-self-dual relevant representative. -/
def InRelevantCoset (ψ : AddChar K ℂ) (g : GL (Fin n) K) : Prop :=
  ∃ (u₁ u₂ : upperUnipSubgroup K n) (w : GL (Fin n) K),
    IsRelevantCell ψ w ∧ gkInvolutionGL K n w = w ∧ g = u₁.1 * w * u₂.1
/-- Open Bruhat representatives `longWeylGL K n * diagMatGL d` lie in `InRelevantCoset ψ`. -/
theorem inRelevantCoset_longWeyl_diag (ψ : AddChar K ℂ) (d : Fin n → Kˣ) :
    InRelevantCoset ψ (longWeylGL K n * diagMatGL d) := by
  refine ⟨1, 1, longWeylGL K n * diagMatGL d, isRelevantCell_longWeyl_diag ψ d,
    Units.ext <| Matrix.ext fun i j ↦ ?_, by simp⟩
  change gkTranspose K n (longWeylMat K n * Matrix.diagonal (fun x ↦ (d x : K))) i j =
    (longWeylMat K n * Matrix.diagonal (fun x ↦ (d x : K))) i j
  rw [gkTranspose_apply, longWeylMat_mul_apply, longWeylMat_mul_apply, Fin.rev_rev]
  by_cases h : j = Fin.rev i
  · rw [h]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
/-- `(ψ, ψ)`-bi-equivariant `B` supported on `InRelevantCoset ψ` is `gkInvolutionGL`-invariant. -/
theorem bessel_gkInvolutionGL_of_supported {ψ : AddChar K ℂ} {B : GL (Fin n) K → ℂ}
    (hB : IsBesselEquiv ψ B) (hsupp : ∀ g : GL (Fin n) K, ¬ InRelevantCoset ψ g → B g = 0)
    (g : GL (Fin n) K) : B (gkInvolutionGL K n g) = B g := by
  by_cases hg : InRelevantCoset ψ g
  · rcases hg with ⟨u₁, u₂, w, _, hw_fix, rfl⟩
    exact bessel_gk_coset_eq hB u₁.2 u₂.2 hw_fix
  · have hg' : ¬ InRelevantCoset ψ (gkInvolutionGL K n g) :=
      fun ⟨u₁, u₂, w, hrel, hw_fix, heq⟩ ↦ hg <| by
        refine ⟨⟨gkInvolutionGL K n u₂.1, isUpperUnip_gkTranspose u₂.2⟩,
          ⟨gkInvolutionGL K n u₁.1, isUpperUnip_gkTranspose u₁.2⟩, w, hrel, hw_fix, ?_⟩
        have h2 := congrArg (gkInvolutionGL K n) heq
        rw [gkInvolutionGL_invol, gkInvolutionGL_mul, gkInvolutionGL_mul, hw_fix, ← mul_assoc] at h2
        exact h2
    rw [hsupp _ hg', hsupp g hg]
end BesselBruhat
section BesselField
variable {K : Type*} [Field K] {n : ℕ}
private theorem obstructed_of_asc_step {ψ : AddChar K ℂ} (hψ : IsNontrivialChar ψ)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (k : {i : Fin n // i.1 + 1 < n})
    (hlt : σ k.1 < σ ⟨k.1.1 + 1, k.2⟩)
    (hnot : ¬ ((σ ⟨k.1.1 + 1, k.2⟩).1 = (σ k.1).1 + 1 ∧ d k.1 = d ⟨k.1.1 + 1, k.2⟩)) :
    IsObstructedCell ψ (permGL K σ * diagMatGL d) := by
  obtain ⟨x₀, hx₀⟩ := hψ
  let w : GL (Fin n) K := permGL K σ * diagMatGL d
  let kNext : Fin n := ⟨k.1.1 + 1, k.2⟩
  let c : K := (d k.1 : K) * ((d kNext).inv : K)
  have hunip : ∀ t : K, IsUpperUnip (w.val * (elemSuperdiagGL K k t).val * w.inv) := fun t ↦
    ⟨fun i ↦ by
        rw [conj_perm_diag_elemSuperdiag]
        simp only [↓reduceIte, show ¬ (i = σ k.1 ∧ i = σ ⟨k.1.1 + 1, k.2⟩) from
          fun ⟨h1, h2⟩ ↦ (ne_of_lt hlt) (h1.symm.trans h2), add_zero],
      fun i j hji ↦ by
        rw [conj_perm_diag_elemSuperdiag]
        simp only [ne_of_gt hji, show ¬ (i = σ k.1 ∧ j = σ ⟨k.1.1 + 1, k.2⟩) from
          fun ⟨h1, h2⟩ ↦ not_lt_of_gt (h1 ▸ h2 ▸ hji) hlt, ↓reduceIte, zero_add]⟩
  by_cases hstep : (σ kNext).1 = (σ k.1).1 + 1
  · have hc_ne : c - 1 ≠ 0 := sub_ne_zero.mpr fun hc1 ↦ hnot ⟨hstep, Units.ext <| by
      rw [← mul_one (d k.1 : K), ← (d kNext).inv_val, ← mul_assoc,
        show (d k.1 : K) * ((d kNext).inv : K) = c from rfl, hc1, one_mul]⟩
    let t : K := (c - 1)⁻¹ * x₀
    refine ⟨elemSuperdiagGL K k t, isUpperUnip_elemSuperdiagMat K k t, hunip t, ?_⟩
    let m_idx : {i : Fin n // i.1 + 1 < n} := ⟨σ k.1, by
      have h2 := (σ kNext).isLt
      omega⟩
    have hmat_eq : w.val * (elemSuperdiagGL K k t).val * w.inv =
        elemSuperdiagMat K m_idx (c * t) := Matrix.ext fun i j ↦ by
      rw [conj_perm_diag_elemSuperdiag]
      simp only [elemSuperdiagMat, Matrix.of_apply, m_idx,
        show (⟨(σ k.1).1 + 1, m_idx.2⟩ : Fin n) = σ kNext from Fin.ext hstep.symm]
      rfl
    change genericUnipChar n ψ (w.val * (elemSuperdiagGL K k t).val * w.inv) ≠
      genericUnipChar n ψ (elemSuperdiagMat K k t)
    rw [hmat_eq, genericUnipChar_elemSuperdiagMat, genericUnipChar_elemSuperdiagMat,
      show c * t = x₀ + t by
        dsimp [t]
        rw [show c * ((c - 1)⁻¹ * x₀) = ((c - 1) * (c - 1)⁻¹) * x₀ + (c - 1)⁻¹ * x₀ by ring,
          mul_inv_cancel₀ hc_ne, one_mul],
      AddChar.map_add_eq_mul]
    intro heq
    have hpt_ne : ψ t ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ψ t * ψ (-t) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      rwa [h0, zero_mul] at h1
    exact hx₀ (mul_right_cancel₀ hpt_ne (heq.trans (one_mul (ψ t)).symm))
  · refine ⟨elemSuperdiagGL K k x₀, isUpperUnip_elemSuperdiagMat K k x₀, hunip x₀, ?_⟩
    have hsum0 : superdiagSum K n (w.val * (elemSuperdiagGL K k x₀).val * w.inv) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [conj_perm_diag_elemSuperdiag]
      have hne1 : m.1 ≠ ⟨m.1.1 + 1, m.2⟩ := fun h ↦ by
        have hv : m.1.1 = m.1.1 + 1 := congrArg Fin.val h
        omega
      simp only [hne1, show ¬ (m.1 = σ k.1 ∧ (⟨m.1.1 + 1, m.2⟩ : Fin n) = σ ⟨k.1.1 + 1, k.2⟩) from
        fun ⟨hm1, hm2⟩ ↦
          hstep ((congrArg Fin.val hm2).symm.trans (congrArg (· + 1) (congrArg Fin.val hm1))),
        ↓reduceIte, zero_add]
    change genericUnipChar n ψ (w.val * (elemSuperdiagGL K k x₀).val * w.inv) ≠
      genericUnipChar n ψ (elemSuperdiagMat K k x₀)
    rw [genericUnipChar_elemSuperdiagMat, genericUnipChar, hsum0, AddChar.map_zero_eq_one]
    exact hx₀.symm
/-- Diagonal torus element `diagMatGL d` with `d k ≠ d (k + 1)` is obstructed over a field. -/
theorem isObstructedCell_diag_ne {ψ : AddChar K ℂ} (hψ : IsNontrivialChar ψ) {d : Fin n → Kˣ}
    (k : {i : Fin n // i.1 + 1 < n}) (hd : d k.1 ≠ d ⟨k.1.1 + 1, k.2⟩) :
    IsObstructedCell ψ (diagMatGL d) := by
  simpa [show permGL K (1 : Equiv.Perm (Fin n)) = 1 from Units.ext rfl] using
    obstructed_of_asc_step hψ (1 : Equiv.Perm (Fin n)) d k
      (Fin.lt_def.mpr (show k.1.1 < k.1.1 + 1 by omega)) (fun ⟨_, hdeq⟩ ↦ hd hdeq)
private theorem exists_bruhat_gl (g : GL (Fin n) K) :
    ∃ (u₁ u₂ : GL (Fin n) K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
      IsUpperUnip u₁.val ∧ IsUpperUnip u₂.val ∧ g = u₁ * (permGL K σ * diagMatGL d) * u₂ := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_mem_doubleCoset_permutationGL g
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hσ
  have htri : ∀ b : GL (Fin n) K, b ∈ TauCeti.upperTriangularGroup (Fin n) K →
      b.val.IsUpperTriangular ∧ ∀ i : Fin n, b.val i i ≠ 0 := fun b hb ↦ by
    have ht := TauCeti.UpperTriangularGroup.mem_iff.mp hb
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero b
    rw [Matrix.det_of_isUpperTriangular ht] at hdet
    exact ⟨ht, fun i ↦ (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)⟩
  obtain ⟨hb₁_t, hb₁_d⟩ := htri b₁ hb₁
  obtain ⟨hb₂_t, hb₂_d⟩ := htri b₂ hb₂
  let d₁ : Fin n → Kˣ := fun i ↦ Units.mk0 (b₁.val i i) (hb₁_d i)
  let d₂ : Fin n → Kˣ := fun i ↦ Units.mk0 (b₂.val i i) (hb₂_d i)
  let u₁ : GL (Fin n) K := b₁ * (diagMatGL d₁)⁻¹
  let u₂ : GL (Fin n) K := (diagMatGL d₂)⁻¹ * b₂
  have hu₁ : IsUpperUnip u₁.val :=
    ⟨fun i ↦ (Matrix.mul_diagonal _ b₁.val i i).trans (mul_inv_cancel₀ (hb₁_d i)),
      fun i j hji ↦ (Matrix.mul_diagonal _ b₁.val i j).trans (by rw [hb₁_t hji, zero_mul])⟩
  have hu₂ : IsUpperUnip u₂.val :=
    ⟨fun i ↦ (Matrix.diagonal_mul _ b₂.val i i).trans (inv_mul_cancel₀ (hb₂_d i)),
      fun i j hji ↦ (Matrix.diagonal_mul _ b₂.val i j).trans (by rw [hb₂_t hji, mul_zero])⟩
  have hperm_eq : TauCeti.permutationGL (k := K) σ = permGL K σ :=
    Units.ext <| Matrix.ext fun i j ↦ by
      have h1 := TauCeti.coe_mul_permutationGL_apply (1 : GL (Fin n) K) σ i j
      rw [one_mul] at h1
      rw [h1]
      change (1 : Matrix (Fin n) (Fin n) K) i (σ j) = (1 : Matrix (Fin n) (Fin n) K) (σ.symm i) j
      simp only [Matrix.one_apply, Equiv.symm_apply_eq]
  let d : Fin n → Kˣ := fun j ↦ d₁ (σ j) * d₂ j
  have hcomm : diagMatGL d₁ * permGL K σ * diagMatGL d₂ = permGL K σ * diagMatGL d :=
    Units.ext <| Matrix.ext fun i j ↦ by
      change (Matrix.diagonal (fun x ↦ (d₁ x : K)) * permMat K σ *
        Matrix.diagonal (fun x ↦ (d₂ x : K))) i j =
        (permMat K σ * Matrix.diagonal (fun x ↦ (d x : K))) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply, d, Units.val_mul]
      by_cases h : σ.symm i = j
      · subst h
        simp [mul_comm]
      · simp only [h, ↓reduceIte, mul_zero, zero_mul]
  refine ⟨u₁, u₂, σ, d, hu₁, hu₂, ?_⟩
  rw [hperm_eq, ← hcomm]
  simp [u₁, u₂, mul_assoc]
end BesselField
/-- Concrete obstructed Bruhat cell `diag(-1, 1)` in `GL (Fin 2) (ZMod 5)`. -/
def obstrDiag2 : GL (Fin 2) (ZMod 5) := diagMatGL ![-1, 1]
/-- `obstrDiag2` is an obstructed Bruhat cell for `ZMod.stdAddChar`. -/
theorem isObstructed_obstrDiag2 : IsObstructedCell (ZMod.stdAddChar (N := 5)) obstrDiag2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine isObstructedCell_diag_ne isNontrivialChar_stdFive ⟨0, by decide⟩ fun h ↦ ?_
  exact absurd (congrArg Units.val h : (-1 : ZMod 5) = 1) (by decide)
private theorem perm_diag_self_dual_of_no_asc :
    ∀ (n : ℕ) {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
      (∀ k : {i : Fin n // i.1 + 1 < n}, σ ⟨k.1.1 + 1, k.2⟩ < σ k.1 ∨
        ((σ ⟨k.1.1 + 1, k.2⟩).1 = (σ k.1).1 + 1 ∧ d k.1 = d ⟨k.1.1 + 1, k.2⟩)) →
      ∀ j : Fin n, Fin.rev (σ (Fin.rev (σ j))) = j ∧ d (Fin.rev (σ j)) = d j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro K _ σ d hdesc j
      rcases n with _ | m
      · exact False.elim (Nat.not_lt_zero j.1 j.2)
      let p : Fin (m + 1) := σ.symm (Fin.last m)
      have hσp : (σ p).1 = m := by simp [p]
      have hrun : ∀ s : ℕ, ∀ i : Fin (m + 1), i.1 + s = p.1 →
          (σ i).1 + p.1 = m + i.1 ∧ d i = d p := by
        intro s
        induction s using Nat.strongRecOn with
        | ind s ihs =>
            intro i his
            rcases Nat.eq_zero_or_pos s with rfl | hs_pos
            · obtain rfl : i = p := Fin.ext (by omega)
              exact ⟨by omega, rfl⟩
            · have hp_lt : p.1 < m + 1 := p.isLt
              have hi_lt : i.1 + 1 < m + 1 := by omega
              obtain ⟨hσi', hdi'⟩ := ihs (s - 1) (by omega) ⟨i.1 + 1, hi_lt⟩ (by
                dsimp only
                omega)
              dsimp only at hσi'
              rcases hdesc ⟨i, hi_lt⟩ with hlt | ⟨hstep, hd_eq⟩
              · have hσi_lt : (σ i).1 < m + 1 := (σ i).isLt
                have hlt_val : (σ ⟨i.1 + 1, hi_lt⟩).1 < (σ i).1 := hlt
                let r : Fin (m + 1) := ⟨(σ i).1 + p.1 - m, by omega⟩
                have hr_v : r.1 = (σ i).1 + p.1 - m := rfl
                obtain ⟨hσr, _⟩ := ihs (p.1 - r.1) (by omega) r (by omega)
                have hri : r.1 = i.1 :=
                  congrArg Fin.val (σ.injective (Fin.ext (show (σ r).1 = (σ i).1 by omega)))
                omega
              · have hstep' : (σ ⟨i.1 + 1, hi_lt⟩).1 = (σ i).1 + 1 := hstep
                exact ⟨by omega, hd_eq.trans hdi'⟩
      have hprefix : ∀ i : Fin (m + 1), i.1 ≤ p.1 → (σ i).1 + p.1 = m + i.1 ∧ d i = d p :=
        fun i hip ↦ hrun (p.1 - i.1) i (by omega)
      have hp_le_m : p.1 ≤ m := Nat.lt_succ_iff.mp p.isLt
      let n' : ℕ := m - p.1
      let emb : Fin n' → Fin (m + 1) := fun x ↦ ⟨p.1 + 1 + x.1, by
        have hx := x.isLt
        omega⟩
      have hemb_bound : ∀ x : Fin n', (σ (emb x)).1 < n' := fun x ↦ by
        by_contra hge
        have hσ_lt := (σ (emb x)).isLt
        let i : Fin (m + 1) := ⟨(σ (emb x)).1 + p.1 - m, by omega⟩
        have hi_v : i.1 = (σ (emb x)).1 + p.1 - m := rfl
        obtain ⟨hσi, _⟩ := hprefix i (by omega)
        have hi_eq : i.1 = p.1 + 1 + x.1 :=
          congrArg Fin.val (σ.injective (Fin.ext (show (σ i).1 = (σ (emb x)).1 by omega)))
        omega
      let τ : Fin n' → Fin n' := fun x ↦ ⟨(σ (emb x)).1, hemb_bound x⟩
      have hτ_inj : Function.Injective τ := fun x y hxy ↦ by
        have hv : (τ x).1 = (τ y).1 := congrArg Fin.val hxy
        have heq : p.1 + 1 + x.1 = p.1 + 1 + y.1 := congrArg Fin.val (σ.injective (Fin.ext hv))
        exact Fin.ext (by omega)
      let σ' : Equiv.Perm (Fin n') := Equiv.ofBijective τ hτ_inj.bijective_of_finite
      have hσ'_v : ∀ y : Fin n', (σ' y).1 = (σ (emb y)).1 := fun y ↦ by
        simp only [σ', τ, Equiv.ofBijective_apply]
      let d' : Fin n' → Kˣ := fun x ↦ d (emb x)
      have hdesc' : ∀ k : {i : Fin n' // i.1 + 1 < n'}, σ' ⟨k.1.1 + 1, k.2⟩ < σ' k.1 ∨
          ((σ' ⟨k.1.1 + 1, k.2⟩).1 = (σ' k.1).1 + 1 ∧ d' k.1 = d' ⟨k.1.1 + 1, k.2⟩) := fun k ↦ by
        have hk2 := k.2
        have hk_emb : (emb k.1).1 + 1 < m + 1 := by
          dsimp only [emb, n'] at hk2 ⊢
          omega
        have hnext : (⟨(emb k.1).1 + 1, hk_emb⟩ : Fin (m + 1)) = emb ⟨k.1.1 + 1, k.2⟩ :=
          Fin.ext (show p.1 + 1 + k.1.1 + 1 = p.1 + 1 + (k.1.1 + 1) by omega)
        rcases hdesc ⟨emb k.1, hk_emb⟩ with hlt | ⟨hstep, hdeq⟩
        · exact Or.inl (by rwa [Fin.lt_def, hσ'_v, hσ'_v, ← hnext])
        · refine Or.inr ⟨by rwa [hσ'_v, hσ'_v, ← hnext], ?_⟩
          dsimp only [d']
          rwa [← hnext]
      have hrev_emb : ∀ x : Fin n', Fin.rev (σ (emb x)) = emb (Fin.rev (σ' x)) := fun x ↦
        Fin.ext <| by
          have h1 := val_add_rev_succ (m + 1) (σ (emb x))
          have h2 := val_add_rev_succ n' (σ' x)
          have h3 := hσ'_v x
          have h4 : (σ (emb x)).1 < n' := hemb_bound x
          have h5 : n' = m - p.1 := rfl
          change (Fin.rev (σ (emb x))).1 = p.1 + 1 + (Fin.rev (σ' x)).1
          omega
      by_cases hjp : j.1 ≤ p.1
      · obtain ⟨hσj, hdj⟩ := hprefix j hjp
        have hr_eq := val_add_rev_succ (m + 1) (σ j)
        obtain ⟨hσr, hdr⟩ := hprefix (Fin.rev (σ j)) (by omega)
        have hrr := val_add_rev_succ (m + 1) (σ (Fin.rev (σ j)))
        exact ⟨Fin.ext (by omega), hdr.trans hdj.symm⟩
      · let x : Fin n' := ⟨j.1 - (p.1 + 1), by
          have := j.isLt
          dsimp only [n']
          omega⟩
        have hj_eq : j = emb x := Fin.ext (show j.1 = p.1 + 1 + (j.1 - (p.1 + 1)) by omega)
        obtain ⟨ih_r, ih_d⟩ := ih n' (by omega) σ' d' hdesc' x
        rw [hj_eq, hrev_emb x, hrev_emb (Fin.rev (σ' x)), ih_r]
        exact ⟨rfl, ih_d⟩
private theorem bessel_zero_or_gk_eq {K : Type*} [Field K] {n : ℕ} {ψ : AddChar K ℂ}
    (hψ : IsNontrivialChar ψ) {B : GL (Fin n) K → ℂ} (hB : IsBesselEquiv ψ B) (g : GL (Fin n) K) :
    B g = 0 ∨ B (gkInvolutionGL K n g) = B g := by
  obtain ⟨u₁, u₂, σ, d, hu₁, hu₂, rfl⟩ := exists_bruhat_gl g
  by_cases hdesc : ∀ k : {i : Fin n // i.1 + 1 < n}, σ ⟨k.1.1 + 1, k.2⟩ < σ k.1 ∨
      ((σ ⟨k.1.1 + 1, k.2⟩).1 = (σ k.1).1 + 1 ∧ d k.1 = d ⟨k.1.1 + 1, k.2⟩)
  · right
    have hboth := perm_diag_self_dual_of_no_asc n σ d hdesc
    have hσ_fun : Fin.rev ∘ σ.symm ∘ Fin.rev = ⇑σ := funext fun j ↦ by
      have h1 := (hboth (σ.symm (Fin.rev j))).1
      rw [Equiv.apply_symm_apply, Fin.rev_rev] at h1
      have h2 := congrArg Fin.rev h1.symm
      rwa [Fin.rev_rev] at h2
    exact bessel_gk_coset_eq hB hu₁ hu₂ (Units.ext (gkTranspose_perm_diagonal_self K σ
      (fun x ↦ (d x : K)) hσ_fun fun j ↦ congrArg Units.val (hboth j).2))
  · left
    push Not at hdesc
    obtain ⟨k, hle, hnot⟩ := hdesc
    have hlt : σ k.1 < σ ⟨k.1.1 + 1, k.2⟩ := lt_of_le_of_ne hle fun heq ↦ by
      have hv : k.1.1 = k.1.1 + 1 := congrArg Fin.val (σ.injective heq)
      omega
    exact bessel_coset_eq_zero_of_obstructed hB
      (obstructed_of_asc_step hψ σ d k hlt fun ⟨hs, hd⟩ ↦ hnot hs hd) hu₁ hu₂
/-- Pointwise Bessel involution invariance over any field `K` (the function-level analogue of
Shalika Theorem 3.1 / Gelfand–Kazhdan): any `(ψ, ψ)`-bi-equivariant function `B : GL (Fin n) K → ℂ`
for a nontrivial additive character `ψ` is invariant under `gkInvolutionGL`. -/
theorem bessel_gkInvolutionGL_eq {K : Type*} [Field K] {n : ℕ} {ψ : AddChar K ℂ}
    (hψ : IsNontrivialChar ψ) {B : GL (Fin n) K → ℂ} (hB : IsBesselEquiv ψ B)
    (g : GL (Fin n) K) : B (gkInvolutionGL K n g) = B g := by
  rcases bessel_zero_or_gk_eq hψ hB g with hg0 | hgeq
  · rcases bessel_zero_or_gk_eq hψ hB (gkInvolutionGL K n g) with hgi0 | hgieq
    · rw [hgi0, hg0]
    · exact (gkInvolutionGL_invol K n g ▸ hgieq).symm
  · exact hgeq

/-! ### 5. Whittaker representations with GK duality, Bessel kernels, and multiplicity one -/
/-- Algebraic `GL (Fin n) K`-representation on a complex vector space `V` equipped with a bilinear
pairing `pair`, a dual-to-vector lift `riesz : Module.Dual ℂ V →ₗ[ℂ] V`, and an additive character
`char : AddChar K ℂ`. -/
structure LocalWhittakerRep (K : Type*) [CommRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  /-- Complex linear action of `GL (Fin n) K` on `V`. -/
  act : GL (Fin n) K → (V →ₗ[ℂ] V)
  /-- Complex bilinear contragredient pairing on `V`. -/
  pair : V →ₗ[ℂ] (V →ₗ[ℂ] ℂ)
  /-- Riesz duality lift from linear functionals `Module.Dual ℂ V` to `V`. -/
  riesz : Module.Dual ℂ V →ₗ[ℂ] V
  /-- Additive character `ψ : AddChar K ℂ` on `K`. -/
  char : AddChar K ℂ
/-- Paired Whittaker functionals `(rep, leftForm, rightForm)` generating a Bessel kernel. -/
structure BesselKernelPair (K : Type*) [CommRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  /-- Underlying representation and pairing. -/
  rep : LocalWhittakerRep K n V
  /-- Left Whittaker linear functional. -/
  leftForm : Module.Dual ℂ V
  /-- Right Whittaker linear functional. -/
  rightForm : Module.Dual ℂ V
section RepDefs
variable {K : Type*} [CommRing K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Group action law (`act 1 = id` and `act (g * h) = act g ∘ act h`) on `LocalWhittakerRep`. -/
def IsActionRep (π : LocalWhittakerRep K n V) : Prop :=
  (∀ v : V, π.act 1 v = v) ∧ (∀ (g h : GL (Fin n) K) (v : V), π.act (g * h) v = π.act g (π.act h v))
/-- Assumed Gelfand–Kazhdan self-duality pairing law on `LocalWhittakerRep`: requires `π.pair` to
intertwine `π.act` with `gkInvolutionGL` and `π.riesz` to identify the full algebraic dual
`Module.Dual ℂ V` with `V` via `π.pair` (which restricts `V` to finite-dimensional spaces,
excluding infinite-dimensional smooth p-adic representations). -/
def IsDualPairing (π : LocalWhittakerRep K n V) : Prop :=
  (∀ v w : V, π.pair v w = π.pair w v) ∧
    (∀ (g : GL (Fin n) K) (v w : V),
      π.pair (π.act g v) w = π.pair v (π.act (gkInvolutionGL K n g) w)) ∧
    (∀ w : V, (∀ v : V, π.pair v w = 0) → w = 0) ∧
    (∀ (ℓ : Module.Dual ℂ V) (v : V), π.pair v (π.riesz ℓ) = ℓ v)
/-- Irreducibility of the `GL (Fin n) K`-representation `π` on a nontrivial `ℂ`-vector space `V`. -/
def IsIrreducibleRep (π : LocalWhittakerRep K n V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V,
    (∀ (g : GL (Fin n) K) (v : V), v ∈ U → π.act g v ∈ U) → U = ⊥ ∨ U = ⊤
/-- Schur scalar-endomorphism property `End_G(V) = ℂ` for `π`. -/
def HasSchurEndo (π : LocalWhittakerRep K n V) : Prop :=
  ∀ T : V →ₗ[ℂ] V, (∀ (g : GL (Fin n) K) (v : V), T (π.act g v) = π.act g (T v)) →
    ∃ c : ℂ, ∀ v : V, T v = c • v
/-- Combined compatibility predicate for an irreducible Schur GK-self-dual representation `π`. -/
def IsCompatibleRep (π : LocalWhittakerRep K n V) : Prop :=
  IsActionRep π ∧ IsDualPairing π ∧ IsIrreducibleRep π ∧ HasSchurEndo π
/-- Over `ℂ`, every finite-dimensional irreducible representation satisfies `HasSchurEndo`. -/
theorem hasSchurEndo_of_finiteDim [FiniteDimensional ℂ V] {π : LocalWhittakerRep K n V}
    (hirr : IsIrreducibleRep π) : HasSchurEndo π := by
  have : Nontrivial V := hirr.1
  intro T hT
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  rcases hirr.2 (Module.End.eigenspace T c) (fun g v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hT g v, hv, LinearMap.map_smul]) with hbot | htop
  · exact False.elim (hc hbot)
  · exact ⟨c, fun v ↦ Module.End.mem_eigenspace_iff.mp (htop.symm ▸ Submodule.mem_top)⟩
/-- Whittaker equivariance predicate on `ℓ : Module.Dual ℂ V` under `upperUnipSubgroup K n`. -/
def IsWhittakerForm (π : LocalWhittakerRep K n V) (ℓ : Module.Dual ℂ V) : Prop :=
  ∀ (u : GL (Fin n) K) (v : V), IsUpperUnip u.val →
    ℓ (π.act u v) = genericUnipChar n π.char u.val * ℓ v
/-- Zero linear functional is a Whittaker functional for any `π`. -/
theorem isWhittakerForm_zero (π : LocalWhittakerRep K n V) : IsWhittakerForm π 0 :=
  fun _ _ _ ↦ by simp
/-- Complex submodule `Hom_{N_n}(π, ℂ_ψ)` of Whittaker linear functionals in `Module.Dual ℂ V`. -/
def whittakerSubmodule (π : LocalWhittakerRep K n V) : Submodule ℂ (Module.Dual ℂ V) :=
  { carrier := {ℓ : Module.Dual ℂ V | IsWhittakerForm π ℓ}, zero_mem' := isWhittakerForm_zero π,
    add_mem' := fun h₁ h₂ u v hu ↦ by
      simp only [LinearMap.add_apply, h₁ u v hu, h₂ u v hu, mul_add],
    smul_mem' := fun _ _ h u v hu ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, h u v hu]
      ring }
/-- Kirillov–Whittaker realization map `v ↦ (g ↦ ℓ (π.act g v))` associated to `ℓ`. -/
def whittakerMap (π : LocalWhittakerRep K n V) (ℓ : Module.Dual ℂ V) : V →ₗ[ℂ] (GL (Fin n) K → ℂ) :=
  { toFun := fun v g ↦ ℓ (π.act g v), map_add' := fun _ _ ↦ funext fun _ ↦ (by simp),
    map_smul' := fun _ _ ↦ funext fun _ ↦ (by simp) }
/-- For an irreducible representation `π`, `whittakerMap π ℓ` is injective whenever `ℓ ≠ 0`. -/
theorem whittakerMap_injective {π : LocalWhittakerRep K n V} (hact : IsActionRep π)
    (hirr : IsIrreducibleRep π) {ℓ : Module.Dual ℂ V} (hℓ : ℓ ≠ 0) :
    Function.Injective (whittakerMap π ℓ) := by
  rw [← LinearMap.ker_eq_bot]
  rcases hirr.2 (LinearMap.ker (whittakerMap π ℓ)) (fun g v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    refine funext fun x ↦ ?_
    change ℓ (π.act x (π.act g v)) = 0
    rw [← hact.2 x g v]
    exact congrFun hv (x * g)) with hbot | htop
  · exact hbot
  · refine False.elim (hℓ <| LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ LinearMap.ker (whittakerMap π ℓ) := htop.symm ▸ Submodule.mem_top
    simpa [whittakerMap, hact.1 v] using congrFun (LinearMap.mem_ker.mp hv) 1
/-- Bessel kernel `g ↦ π.pair (π.act g (π.riesz ℓ₂)) (π.riesz ℓ₁)` attached to `(ℓ₁, ℓ₂)`. -/
def besselKernel (π : LocalWhittakerRep K n V) (ℓ₁ ℓ₂ : Module.Dual ℂ V) (g : GL (Fin n) K) : ℂ :=
  π.pair (π.act g (π.riesz ℓ₂)) (π.riesz ℓ₁)
/-- Bessel function on `GL (Fin n) K` associated to a `BesselKernelPair`. -/
def pairBesselFn (P : BesselKernelPair K n V) (g : GL (Fin n) K) : ℂ :=
  besselKernel P.rep P.leftForm P.rightForm g
/-- Function coercion evaluating a `BesselKernelPair` on `GL (Fin n) K` via `pairBesselFn`. -/
scoped instance instCoeBessel : CoeFun (BesselKernelPair K n V) (fun _ ↦ GL (Fin n) K → ℂ) where
  coe := pairBesselFn
/-- Compatibility predicate for a `BesselKernelPair`. -/
def IsCompatiblePair (P : BesselKernelPair K n V) : Prop :=
  IsCompatibleRep P.rep ∧ IsWhittakerForm P.rep P.leftForm ∧ IsWhittakerForm P.rep P.rightForm
/-- For Whittaker functionals `ℓ₁, ℓ₂`, `besselKernel π ℓ₁ ℓ₂` is `(ψ, ψ)`-bi-equivariant. -/
theorem isBesselEquiv_besselKernel {π : LocalWhittakerRep K n V} (hact : IsActionRep π)
    (hgk : IsDualPairing π) {ℓ₁ ℓ₂ : Module.Dual ℂ V} (h₁ : IsWhittakerForm π ℓ₁)
    (h₂ : IsWhittakerForm π ℓ₂) : IsBesselEquiv π.char (besselKernel π ℓ₁ ℓ₂) := by
  intro u₁ u₂ g hu₁ hu₂
  have hriesz : π.act u₂ (π.riesz ℓ₂) = genericUnipChar n π.char u₂.val • π.riesz ℓ₂ :=
    sub_eq_zero.mp <| hgk.2.2.1 _ fun v ↦ by
      rw [map_sub, map_smul, smul_eq_mul, hgk.2.2.2 ℓ₂ v]
      have h := (hgk.2.1 (gkInvolutionGL K n u₂) v (π.riesz ℓ₂)).symm
      rw [gkInvolutionGL_invol, hgk.2.2.2 ℓ₂ _,
        h₂ (gkInvolutionGL K n u₂) v (isUpperUnip_gkTranspose hu₂)] at h
      simp only [gkInvolutionGL, genericUnipChar_gkTranspose] at h
      rw [h, sub_self]
  unfold besselKernel
  rw [hgk.2.2.2 ℓ₁ _, hgk.2.2.2 ℓ₁ _, hact.2 (u₁ * g) u₂, hact.2 u₁ g,
    hriesz, LinearMap.map_smul, h₁ u₁ _ hu₁, LinearMap.map_smul, smul_eq_mul]
  ring
/-- Scoped `FiniteDimensional` instance on `whittakerSubmodule π` when `V` is finite-dimensional. -/
scoped instance instFiniteWhittaker [FiniteDimensional ℂ V] (π : LocalWhittakerRep K n V) :
    FiniteDimensional ℂ (whittakerSubmodule π) := inferInstance
end RepDefs
section MultiplicityOne
variable {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Gelfand–Kazhdan Bessel pairing symmetry `besselKernel π ℓ₁ ℓ₂ g = besselKernel π ℓ₂ ℓ₁ g`. -/
theorem besselKernel_symm {π : LocalWhittakerRep K n V} (hact : IsActionRep π)
    (hgk : IsDualPairing π) (hψ : IsNontrivialChar π.char) {ℓ₁ ℓ₂ : Module.Dual ℂ V}
    (h₁ : IsWhittakerForm π ℓ₁) (h₂ : IsWhittakerForm π ℓ₂) (g : GL (Fin n) K) :
    besselKernel π ℓ₁ ℓ₂ g = besselKernel π ℓ₂ ℓ₁ g := by
  refine (bessel_gkInvolutionGL_eq hψ (isBesselEquiv_besselKernel hact hgk h₁ h₂) g).symm.trans ?_
  unfold besselKernel
  rw [hgk.1 _ (π.riesz ℓ₁), ← hgk.2.1 g (π.riesz ℓ₁) (π.riesz ℓ₂)]
/-- Symmetry of `pairBesselFn` upon swapping `leftForm` and `rightForm`. -/
theorem pairBesselFn_symm {P : BesselKernelPair K n V} (hP : IsCompatiblePair P)
    (hψ : IsNontrivialChar P.rep.char) (g : GL (Fin n) K) :
    pairBesselFn P g = pairBesselFn ⟨P.rep, P.rightForm, P.leftForm⟩ g :=
  besselKernel_symm hP.1.1 hP.1.2.1 hψ hP.2.1 hP.2.2 g
/-- Pairwise proportionality of Whittaker functionals when `ℓ₁ ≠ 0`. -/
theorem whittaker_proportional {π : LocalWhittakerRep K n V} (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) {ℓ₁ ℓ₂ : Module.Dual ℂ V} (h₁ : ℓ₁ ∈ whittakerSubmodule π)
    (h₂ : ℓ₂ ∈ whittakerSubmodule π) (hne₁ : ℓ₁ ≠ 0) : ∃ c : ℂ, ℓ₂ = c • ℓ₁ := by
  obtain ⟨hact, hgk, hirr, hschur⟩ := hπ
  have hinj₁ : Function.Injective (whittakerMap π ℓ₁) := whittakerMap_injective hact hirr hne₁
  let U : Submodule ℂ V := (LinearMap.range (whittakerMap π ℓ₁)).comap (whittakerMap π ℓ₂)
  have hU_inv : ∀ (g : GL (Fin n) K) (v : V), v ∈ U → π.act g v ∈ U := fun g v ⟨w, hw⟩ ↦
    ⟨π.act g w, funext fun x ↦ by
      change ℓ₁ (π.act x (π.act g w)) = ℓ₂ (π.act x (π.act g v))
      rw [← hact.2 x g w, ← hact.2 x g v]
      exact congrFun hw (x * g)⟩
  have hriesz_ne : π.riesz ℓ₁ ≠ 0 := fun h0 ↦ hne₁ <| LinearMap.ext fun v ↦ by
    rw [← hgk.2.2.2 ℓ₁ v, h0, map_zero, LinearMap.zero_apply]
  have hriesz_mem : π.riesz ℓ₁ ∈ U := ⟨π.riesz ℓ₂, funext fun g ↦ by
    change ℓ₁ (π.act g (π.riesz ℓ₂)) = ℓ₂ (π.act g (π.riesz ℓ₁))
    rw [← hgk.2.2.2 ℓ₁ _, ← hgk.2.2.2 ℓ₂ _]
    exact besselKernel_symm hact hgk hψ h₁ h₂ g⟩
  have hU_top : U = ⊤ := (hirr.2 U hU_inv).resolve_left fun hbot ↦ hriesz_ne <| by
    rwa [hbot, Submodule.mem_bot] at hriesz_mem
  have hex : ∀ v : V, ∃ w : V, whittakerMap π ℓ₁ w = whittakerMap π ℓ₂ v := fun v ↦ by
    have hv : v ∈ U := hU_top.symm ▸ Submodule.mem_top
    exact hv
  let T : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ Classical.choose (hex v),
      map_add' := fun v₁ v₂ ↦ hinj₁ <| by
        rw [(whittakerMap π ℓ₁).map_add, Classical.choose_spec (hex (v₁ + v₂)),
          (whittakerMap π ℓ₂).map_add, Classical.choose_spec (hex v₁),
          Classical.choose_spec (hex v₂)],
      map_smul' := fun c v ↦ hinj₁ <| by
        rw [(whittakerMap π ℓ₁).map_smul, Classical.choose_spec (hex (c • v)),
          (whittakerMap π ℓ₂).map_smul, Classical.choose_spec (hex v)]
        rfl }
  obtain ⟨c, hc⟩ := hschur T fun g v ↦ hinj₁ <| funext fun x ↦ by
    have hspec₁ := congrFun (Classical.choose_spec (hex (π.act g v))) x
    have hspec₂ := congrFun (Classical.choose_spec (hex v)) (x * g)
    change ℓ₁ (π.act x (T (π.act g v))) = ℓ₁ (π.act x (π.act g (T v)))
    rw [← hact.2 x g (T v)]
    exact hspec₁.trans ((by simp [whittakerMap, hact.2 x g v] :
      whittakerMap π ℓ₂ (π.act g v) x = whittakerMap π ℓ₂ v (x * g)).trans hspec₂.symm)
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  have hval := congrFun (Classical.choose_spec (hex v)) 1
  change ℓ₁ (π.act 1 (T v)) = ℓ₂ (π.act 1 v) at hval
  rw [hc v, map_smul, map_smul, hact.1 v, smul_eq_mul] at hval
  simpa [LinearMap.smul_apply, smul_eq_mul] using hval.symm
/-- Uniqueness up to nonzero scalar for nonzero Whittaker functionals. -/
theorem whittaker_unique_scalar {π : LocalWhittakerRep K n V} (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) {ℓ₁ ℓ₂ : Module.Dual ℂ V} (h₁ : ℓ₁ ∈ whittakerSubmodule π)
    (h₂ : ℓ₂ ∈ whittakerSubmodule π) (hne₁ : ℓ₁ ≠ 0) (hne₂ : ℓ₂ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ℓ₂ = c • ℓ₁ := by
  obtain ⟨c, hc⟩ := whittaker_proportional hπ hψ h₁ h₂ hne₁
  exact ⟨c, fun h0 ↦ hne₂ (hc.trans (by rw [h0, zero_smul])), hc⟩
/-- Finite-dimensionality of `whittakerSubmodule π` for any compatible representation `π`. -/
theorem finiteDimensional_whittaker {π : LocalWhittakerRep K n V} (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) : FiniteDimensional ℂ (whittakerSubmodule π) := by
  by_cases hex : ∃ ℓ : whittakerSubmodule π, ℓ ≠ 0
  · obtain ⟨ℓ₀, hℓ₀⟩ := hex
    let spanMap : ℂ →ₗ[ℂ] whittakerSubmodule π :=
      { toFun := fun c ↦ c • ℓ₀, map_add' := fun a b ↦ add_smul a b ℓ₀,
        map_smul' := fun a b ↦ by rw [smul_eq_mul, RingHom.id_apply, mul_smul] }
    refine Module.Finite.of_surjective spanMap fun x ↦ ?_
    obtain ⟨c, hc⟩ := whittaker_proportional hπ hψ ℓ₀.2 x.2 fun h ↦ hℓ₀ (Subtype.ext h)
    exact ⟨c, Subtype.ext hc.symm⟩
  · push Not at hex
    exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] whittakerSubmodule π) fun x ↦ ⟨0, (hex x).symm⟩
/-- Multiplicity one (`Module.finrank ℂ (whittakerSubmodule π) ≤ 1`) for an irreducible Schur
representation `π` over a field `K` with a nontrivial additive character and an assumed
Gelfand–Kazhdan duality pairing `IsDualPairing` (the finite-dimensional algebraic-dual analogue of
Shalika Theorem 1.1 / Gelfand–Kazhdan Theorem 2). -/
theorem finrank_whittakerSubmodule_le_one {π : LocalWhittakerRep K n V} (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) : FiniteDimensional ℂ (whittakerSubmodule π) ∧
      Module.finrank ℂ (whittakerSubmodule π) ≤ 1 := by
  refine ⟨finiteDimensional_whittaker hπ hψ, ?_⟩
  by_cases hex : ∃ ℓ : whittakerSubmodule π, ℓ ≠ 0
  · obtain ⟨ℓ₀, hℓ₀⟩ := hex
    refine finrank_le_one ℓ₀ fun w ↦ ?_
    obtain ⟨c, hc⟩ := whittaker_proportional hπ hψ ℓ₀.2 w.2 fun h ↦ hℓ₀ (Subtype.ext h)
    exact ⟨c, Subtype.ext hc.symm⟩
  · push Not at hex
    exact finrank_le_one 0 fun w ↦ ⟨0, by rw [hex w, smul_zero]⟩
/-- Exact generic Whittaker dimension `Module.finrank ℂ (whittakerSubmodule π) = 1`. -/
theorem finrank_whittakerSubmodule_eq_one {π : LocalWhittakerRep K n V}
    [FiniteDimensional ℂ (whittakerSubmodule π)] (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) (hgen : ∃ ℓ ∈ whittakerSubmodule π, ℓ ≠ 0) :
    Module.finrank ℂ (whittakerSubmodule π) = 1 := by
  have hle := (finrank_whittakerSubmodule_le_one hπ hψ).2
  obtain ⟨ℓ, hℓ_mem, hℓ_ne⟩ := hgen
  have : Nontrivial (whittakerSubmodule π) :=
    ⟨⟨⟨ℓ, hℓ_mem⟩, 0, fun h ↦ hℓ_ne (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank ℂ (whittakerSubmodule π) := Module.finrank_pos
  omega
/-- Conjunction of `1 < q` (from `hq : 2 ≤ q`) with `Module.finrank ℂ (whittakerSubmodule π) = 1`
for a generic compatible representation `π` over a field `K` (where `q : ℕ` is an independent
parameter not tied to `K`). -/
theorem finrank_whittaker_of_residue_card {q : ℕ} (hq : 2 ≤ q) {π : LocalWhittakerRep K n V}
    [FiniteDimensional ℂ (whittakerSubmodule π)] (hπ : IsCompatibleRep π)
    (hψ : IsNontrivialChar π.char) (hgen : ∃ ℓ ∈ whittakerSubmodule π, ℓ ≠ 0) :
    1 < q ∧ Module.finrank ℂ (whittakerSubmodule π) = 1 :=
  ⟨by omega, finrank_whittakerSubmodule_eq_one hπ hψ hgen⟩
end MultiplicityOne

/-! ### 6. Concrete closed ground producers and sharpness constructions -/
private theorem vec2_eq {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := funext fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
/-- Integral Steinberg matrix representation of `2 × 2` matrices over `ZMod 2`. -/
def stMat (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    let b : Fin 2 → ZMod 2 := A *ᵥ if i = 0 then ![0, 1] else ![1, 1]
    if b 1 = 0 then (if b 0 = 0 then 0 else -1)
    else if j = 0 then (if b 0 = 0 then 1 else 0) else (if b 0 = 0 then 0 else 1)
/-- Anti-multiplicativity of `stMat` on determinant-one `2 × 2` matrices over `ZMod 2`. -/
theorem stMat_mul_det_one {A B : Matrix (Fin 2) (Fin 2) (ZMod 2)}
    (hA : A.det = 1) (hB : B.det = 1) : stMat (B * A) = stMat A * stMat B :=
  (by decide : ∀ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2),
    X.det = 1 → Y.det = 1 → stMat (Y * X) = stMat X * stMat Y) A B hA hB
/-- Closed `0`-binder ground producer 1: `2`-dimensional Steinberg representation on `Fin 2 → ℂ`. -/
noncomputable def steinberg2 : LocalWhittakerRep (ZMod 2) 2 (Fin 2 → ℂ) where
  act g := Matrix.mulVecLin ((stMat g.inv).map (Int.cast : ℤ → ℂ))
  pair :=
    let p₀ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
    let p₁ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 1
    ((2 : ℂ) • p₀ + p₁).smulRight p₀ + (p₀ + (2 : ℂ) • p₁).smulRight p₁
  riesz := LinearMap.pi
    ![(2 / 3 : ℂ) • Module.Dual.eval ℂ (Fin 2 → ℂ) ![1, 0] -
        (1 / 3 : ℂ) • Module.Dual.eval ℂ (Fin 2 → ℂ) ![0, 1],
      -(1 / 3 : ℂ) • Module.Dual.eval ℂ (Fin 2 → ℂ) ![1, 0] +
        (2 / 3 : ℂ) • Module.Dual.eval ℂ (Fin 2 → ℂ) ![0, 1]]
  char := ZMod.stdAddChar (N := 2)
/-- Nonzero generic Whittaker functional `v ↦ v 0 - v 1` on `steinberg2`. -/
def whittaker2 : Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 -
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
/-- Standalone compatibility theorem for `steinberg2`. -/
theorem isCompatible_steinberg2 : IsCompatibleRep steinberg2 := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hdet1 : ∀ g : GL (Fin 2) (ZMod 2), g.val.det = 1 ∧ g.inv.det = 1 := fun g ↦
    ⟨(hz2 g.val.det).resolve_left (Matrix.GeneralLinearGroup.det_ne_zero g),
      (hz2 g.inv.det).resolve_left (Matrix.GeneralLinearGroup.det_ne_zero g⁻¹)⟩
  have hst_one : stMat 1 = 1 := by decide
  let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hst_gk : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A.det = 1 → (stMat A)ᵀ * G = G * stMat (gkTranspose (ZMod 2) 2 A) := by decide
  have hcast_mul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast := fun M N ↦
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hpair : ∀ u v : Fin 2 → ℂ,
      steinberg2.pair u v = (2 * u 0 + u 1) * v 0 + (u 0 + 2 * u 1) * v 1 := fun u v ↦ by
    simp [steinberg2]
  have hact : IsActionRep steinberg2 :=
    ⟨fun v ↦ by
        change ((stMat 1).map (Int.cast : ℤ → ℂ)) *ᵥ v = v
        rw [hst_one, show (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ) = 1 from
          Matrix.ext fun i j ↦ by simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℂ)],
          Matrix.one_mulVec],
      fun g h v ↦ by
        change ((stMat (g * h).inv).map (Int.cast : ℤ → ℂ)) *ᵥ v =
          ((stMat g.inv).map Int.cast) *ᵥ (((stMat h.inv).map Int.cast) *ᵥ v)
        rw [show (g * h).inv = h.inv * g.inv from rfl,
          stMat_mul_det_one (hdet1 g).2 (hdet1 h).2, hcast_mul, Matrix.mulVec_mulVec]⟩
  have hgk : IsDualPairing steinberg2 := by
    refine ⟨fun v w ↦ ?_, fun g v w ↦ ?_, fun w hw ↦ ?_, fun ℓ v ↦ ?_⟩
    · rw [hpair, hpair]
      ring
    · have hrel := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) (hst_gk g.inv (hdet1 g).2)
      rw [hcast_mul, hcast_mul] at hrel
      have h00 := congrFun (congrFun hrel 0) 0
      have h01 := congrFun (congrFun hrel 0) 1
      have h10 := congrFun (congrFun hrel 1) 0
      have h11 := congrFun (congrFun hrel 1) 1
      simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
        Matrix.transpose_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Int.cast_ofNat, Int.cast_one] at h00 h01 h10 h11
      let M : Matrix (Fin 2) (Fin 2) ℂ := (stMat g.inv).map Int.cast
      let M' : Matrix (Fin 2) (Fin 2) ℂ := (stMat (gkTranspose (ZMod 2) 2 g.inv)).map Int.cast
      rw [hpair, hpair]
      change (2 * (M *ᵥ v) 0 + (M *ᵥ v) 1) * w 0 + ((M *ᵥ v) 0 + 2 * (M *ᵥ v) 1) * w 1 =
        (2 * v 0 + v 1) * (M' *ᵥ w) 0 + (v 0 + 2 * v 1) * (M' *ᵥ w) 1
      simp only [M, M', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
      linear_combination (v 0 * w 0) * h00 + (v 0 * w 1) * h01 +
        (v 1 * w 0) * h10 + (v 1 * w 1) * h11
    · have h0 := (hpair ![1, 0] w).symm.trans (hw ![1, 0])
      have h1 := (hpair ![0, 1] w).symm.trans (hw ![0, 1])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      refine vec2_eq ?_ ?_
      · rw [Pi.zero_apply]
        linear_combination (2 * h0 - h1) / 3
      · rw [Pi.zero_apply]
        linear_combination (2 * h1 - h0) / 3
    · have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := vec2_eq (by simp) (by simp)
      rw [hpair]
      simp only [steinberg2, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.Dual.eval_apply,
        smul_eq_mul]
      conv_rhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  have hirr : IsIrreducibleRep steinberg2 := ⟨inferInstance, fun U hU ↦
    or_iff_not_imp_left.mpr fun hbot ↦ by
      obtain ⟨v, hvU, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let gU : GL (Fin 2) (ZMod 2) :=
        { val := Matrix.of ![![1, 1], ![0, 1]], inv := Matrix.of ![![1, 1], ![0, 1]],
          val_inv := by decide, inv_val := by decide }
      let gW : GL (Fin 2) (ZMod 2) := longWeylGL (ZMod 2) 2
      have hactU (x : Fin 2 → ℂ) : steinberg2.act gU x = ![x 1, x 0] := by
        change ((stMat gU.inv).map (Int.cast : ℤ → ℂ)) *ᵥ x = ![x 1, x 0]
        rw [show stMat gU.inv = Matrix.of ![![0, 1], ![1, 0]] by decide]
        exact vec2_eq (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
          (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      have hactW (x : Fin 2 → ℂ) : steinberg2.act gW x = ![-x 0 - x 1, x 1] := by
        change ((stMat gW.inv).map (Int.cast : ℤ → ℂ)) *ᵥ x = ![-x 0 - x 1, x 1]
        rw [show stMat gW.inv = Matrix.of ![![-1, -1], ![0, 1]] by decide]
        exact vec2_eq (by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one]
          ring) (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      have htop_of_diff (u : Fin 2 → ℂ) (huU : u ∈ U) (hne : u 0 - u 1 ≠ 0) : U = ⊤ := by
        have hm : (![1, -1] : Fin 2 → ℂ) ∈ U := by
          convert U.smul_mem (u 0 - u 1)⁻¹ (U.sub_mem huU (hU gU u huU)) using 1
          rw [hactU]
          exact vec2_eq (by
            simp only [Matrix.cons_val_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            exact (inv_mul_cancel₀ hne).symm) (by
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, Pi.sub_apply,
              smul_eq_mul]
            linear_combination inv_mul_cancel₀ hne)
        have hw1 : steinberg2.act gW ![1, -1] ∈ U := hU gW _ hm
        rw [hactW] at hw1
        refine eq_top_iff.mpr fun y _ ↦ ?_
        convert U.add_mem (U.smul_mem (y 0) hm) (U.smul_mem (-y 0 - y 1) hw1) using 1
        exact vec2_eq (by simp [smul_eq_mul]) (by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring)
      by_cases hdiff : v 0 - v 1 ≠ 0
      · exact htop_of_diff v hvU hdiff
      · have hv01 : v 0 = v 1 := sub_eq_zero.mp (not_not.mp hdiff)
        refine htop_of_diff (steinberg2.act gW v) (hU gW v hvU) ?_
        rw [hactW, hv01]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          show -v 1 - v 1 - v 1 = -3 * v 1 by ring]
        exact mul_ne_zero (by norm_num) fun h0 ↦ hv_ne (vec2_eq (hv01.trans h0) h0)⟩
  exact ⟨hact, hgk, hirr, hasSchurEndo_of_finiteDim hirr⟩
/-- `steinberg2` satisfies `IsActionRep`, `IsDualPairing`, and `IsIrreducibleRep`. -/
theorem isAction_steinberg2 :
    IsActionRep steinberg2 ∧ IsDualPairing steinberg2 ∧ IsIrreducibleRep steinberg2 :=
  ⟨isCompatible_steinberg2.1, isCompatible_steinberg2.2.1, isCompatible_steinberg2.2.2.1⟩
/-- `whittaker2` is a nonzero Whittaker functional on `steinberg2`. -/
theorem isWhittaker_whittaker2 : IsWhittakerForm steinberg2 whittaker2 ∧ whittaker2 ≠ 0 := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hu_mat : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A 0 0 = 1 → A 1 1 = 1 → A 1 0 = 0 →
      A = elemSuperdiagMat (ZMod 2) ⟨(0 : Fin 2), by decide⟩ (A 0 1) ∧ A * A = 1 := by decide
  have hst0 : stMat (elemSuperdiagMat (ZMod 2) ⟨(0 : Fin 2), by decide⟩ 0) = 1 := by decide
  have hst1 : stMat (elemSuperdiagMat (ZMod 2) ⟨(0 : Fin 2), by decide⟩ 1) =
      Matrix.of ![![0, 1], ![1, 0]] := by decide
  have h20 : (1 + 1 : ZMod 2) = 0 ∧ (1 : ZMod 2) ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨fun u f hu ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨hu_eq, hu_sq⟩ := hu_mat u.val (hu.1 0) (hu.1 1) (hu.2 1 0 (by decide))
    have hu_inv : u.inv = u.val := by
      rw [← Matrix.one_mul u.val, ← u.inv_val, Matrix.mul_assoc, hu_sq, Matrix.mul_one]
    simp only [whittaker2, steinberg2, LinearMap.sub_apply, LinearMap.proj_apply,
      Matrix.mulVecLin_apply]
    rw [hu_inv, hu_eq, genericUnipChar_elemSuperdiagMat]
    rcases hz2 (u.val 0 1) with ht0 | ht1
    · rw [ht0, hst0, show (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ) = 1 from
        Matrix.ext fun i j ↦ by simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℂ)],
        Matrix.one_mulVec, AddChar.map_zero_eq_one, one_mul]
    · have hsq : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) * ZMod.stdAddChar (1 : ZMod 2) = 1 := by
        rw [← AddChar.map_add_eq_mul, h20.1, AddChar.map_zero_eq_one]
      have hne1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) ≠ 1 := by
        rw [← (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
        exact ZMod.injective_stdAddChar.ne h20.2
      rw [ht1, hst1, (mul_self_eq_one_iff.mp hsq).resolve_left hne1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one]
      ring
  · have hval : whittaker2 ![1, 0] = 0 := by rw [h0, LinearMap.zero_apply]
    simp [whittaker2] at hval
/-- Exact generic Whittaker dimension `= 1` for `steinberg2`. -/
theorem finrank_whittaker_steinberg2 :
    FiniteDimensional ℂ (whittakerSubmodule steinberg2) ∧
      Module.finrank ℂ (whittakerSubmodule steinberg2) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨inferInstance, finrank_whittakerSubmodule_eq_one isCompatible_steinberg2
    isNontrivialChar_stdTwo ⟨whittaker2, isWhittaker_whittaker2.1, isWhittaker_whittaker2.2⟩⟩
private theorem quadSign5_mul (a b : (ZMod 5)ˣ) :
    (if (a * b).val ^ 2 = 1 then (1 : ℂ) else -1) =
      (if a.val ^ 2 = 1 then 1 else -1) * (if b.val ^ 2 = 1 then 1 else -1) := by
  have hint : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 →
      (if (x * y) ^ 2 = 1 then (1 : ℤ) else -1) =
        (if x ^ 2 = 1 then 1 else -1) * (if y ^ 2 = 1 then 1 else -1) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa [Units.val_mul, apply_ite (Int.cast : ℤ → ℂ)] using
    congrArg (Int.cast : ℤ → ℂ) (hint a.val b.val a.ne_zero b.ne_zero)
/-- Closed `0`-binder ground producer 2 at rank `n = 3` over `ZMod 5`: quadratic determinant. -/
noncomputable def quadDet5 : LocalWhittakerRep (ZMod 5) 3 ℂ :=
  { act := fun g ↦ LinearMap.mulLeft ℂ
      (if (Matrix.GeneralLinearGroup.det g).val ^ 2 = 1 then (1 : ℂ) else -1),
    pair := LinearMap.mul ℂ ℂ, riesz := Module.Dual.eval ℂ ℂ 1, char := ZMod.stdAddChar (N := 5) }
/-- Standalone compatibility theorem for `quadDet5` (`n = 3` over `ZMod 5`). -/
theorem isCompatible_quadDet5 : IsCompatibleRep quadDet5 := by
  have hact : IsActionRep quadDet5 := ⟨fun v ↦ by simp [quadDet5], fun g h v ↦ by
    simp only [quadDet5, LinearMap.mulLeft_apply, map_mul, quadSign5_mul, mul_assoc]⟩
  have hgk : IsDualPairing quadDet5 :=
    ⟨fun v w ↦ mul_comm v w, fun g v w ↦ by
        simp only [quadDet5, LinearMap.mul_apply', LinearMap.mulLeft_apply, det_gkInvolutionGL]
        ring,
      fun w hw ↦ by simpa [quadDet5] using hw 1,
      fun ℓ v ↦ by simpa [quadDet5, smul_eq_mul] using (ℓ.map_smul v 1).symm⟩
  have hirr : IsIrreducibleRep quadDet5 := ⟨inferInstance, fun U _ ↦
    or_iff_not_imp_left.mpr fun hbot ↦ eq_top_iff.mpr fun w _ ↦ by
      obtain ⟨z, hzU, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have h1U : (1 : ℂ) ∈ U := by simpa [inv_mul_cancel₀ hz0] using U.smul_mem z⁻¹ hzU
      simpa using U.smul_mem w h1U⟩
  exact ⟨hact, hgk, hirr, hasSchurEndo_of_finiteDim hirr⟩
/-- `quadDet5` is an irreducible representation of `GL (Fin 3) (ZMod 5)`. -/
theorem isIrreducible_quadDet5 : IsIrreducibleRep quadDet5 := isCompatible_quadDet5.2.2.1
/-- Non-generic rank-`3` representation: `whittakerSubmodule quadDet5` has dimension `0`. -/
theorem finrank_whittaker_quadDet5 :
    FiniteDimensional ℂ (whittakerSubmodule quadDet5) ∧
      Module.finrank ℂ (whittakerSubmodule quadDet5) = 0 := by
  refine ⟨inferInstance, ?_⟩
  have : Subsingleton (whittakerSubmodule quadDet5) := ⟨fun ℓ₁ ℓ₂ ↦ Subtype.ext <|
    LinearMap.ext fun z ↦ by
      have hzero : ∀ ℓ : whittakerSubmodule quadDet5, ℓ.1 z = 0 := fun ℓ ↦ by
        let u := elemSuperdiagGL (ZMod 5) ⟨(0 : Fin 3), by decide⟩ 1
        have hu : IsUpperUnip u.val := isUpperUnip_elemSuperdiagMat (ZMod 5) ⟨0, by decide⟩ 1
        have hwh := ℓ.2 u z hu
        rw [show quadDet5.act u z = z by simp [quadDet5, det_eq_one_of_isUpperUnip hu],
          show quadDet5.char = ZMod.stdAddChar (N := 5) from rfl,
          show u.val = elemSuperdiagMat (ZMod 5) ⟨(0 : Fin 3), by decide⟩ 1 from rfl,
          genericUnipChar_elemSuperdiagMat] at hwh
        have hne : (ZMod.stdAddChar (1 : ZMod 5) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr <| by
          rw [← (ZMod.stdAddChar (N := 5)).map_zero_eq_one]
          exact ZMod.injective_stdAddChar.ne (by decide)
        exact (mul_eq_zero.mp (by linear_combination -hwh :
          ((ZMod.stdAddChar (1 : ZMod 5) : ℂ) - 1) * ℓ.1 z = 0)).resolve_left hne
      rw [hzero ℓ₁, hzero ℓ₂]⟩
  exact Module.finrank_zero_of_subsingleton
/-- Closed `0`-binder concrete ground producer 1 for `BesselKernelPair` (`n = 2`, `ZMod 2`). -/
noncomputable def besselPair2 : BesselKernelPair (ZMod 2) 2 (Fin 2 → ℂ) :=
  { rep := steinberg2, leftForm := whittaker2, rightForm := (2 : ℂ) • whittaker2 }
/-- Standalone compatibility theorem for `besselPair2`. -/
theorem isCompatible_besselPair2 : IsCompatiblePair besselPair2 :=
  ⟨isCompatible_steinberg2, isWhittaker_whittaker2.1,
    (whittakerSubmodule steinberg2).smul_mem 2 isWhittaker_whittaker2.1⟩
/-- Closed `0`-binder concrete ground producer 2 for `BesselKernelPair` (`n = 3`, `ZMod 5`). -/
noncomputable def detPair5 : BesselKernelPair (ZMod 5) 3 ℂ :=
  { rep := quadDet5, leftForm := 0, rightForm := 0 }
/-- Standalone compatibility theorem for `detPair5`. -/
theorem isCompatible_detPair5 : IsCompatiblePair detPair5 :=
  ⟨isCompatible_quadDet5, isWhittakerForm_zero quadDet5, isWhittakerForm_zero quadDet5⟩
/-- Sharpness construction 1 (degenerate character `ψ = 1` on `N_2` over `ZMod 5`). -/
def degRep5 : LocalWhittakerRep (ZMod 5) 2 (Fin 2 → ℂ) :=
  let p₀ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
  let p₁ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 1
  { act := fun g ↦ Matrix.mulVecLin (Matrix.diagonal
      ![(if (Matrix.GeneralLinearGroup.det g).val ^ 2 = 1 then (1 : ℂ) else -1), 1]),
    pair := p₀.smulRight p₀ + p₁.smulRight p₁,
    riesz := LinearMap.pi
      ![Module.Dual.eval ℂ (Fin 2 → ℂ) ![1, 0], Module.Dual.eval ℂ (Fin 2 → ℂ) ![0, 1]],
    char := 1 }
/-- Degenerate-character sharpness: when `ψ = 1`, `degRep5` has Whittaker dimension `2`. -/
theorem finrank_whittaker_degRep5 :
    FiniteDimensional ℂ (whittakerSubmodule degRep5) ∧ IsActionRep degRep5 ∧
      Module.finrank ℂ (whittakerSubmodule degRep5) = 2 := by
  refine ⟨inferInstance, ⟨fun v ↦ vec2_eq (by simp [degRep5, Matrix.mulVec_diagonal])
    (by simp [degRep5, Matrix.mulVec_diagonal]), fun g h v ↦ ?_⟩, ?_⟩
  · change Matrix.diagonal _ *ᵥ v = Matrix.diagonal _ *ᵥ (Matrix.diagonal _ *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
    congr 2
    exact vec2_eq (by simp only [Matrix.cons_val_zero, map_mul, quadSign5_mul]) (by simp)
  · have htop : whittakerSubmodule degRep5 = ⊤ := eq_top_iff.mpr fun ℓ _ u v hu ↦ by
      have hdet : u.val.det = 1 := det_eq_one_of_isUpperUnip hu
      have hact_u : degRep5.act u v = v := vec2_eq
        (by simp [degRep5, Matrix.mulVec_diagonal, hdet])
        (by simp [degRep5, Matrix.mulVec_diagonal])
      rw [hact_u, show genericUnipChar 2 degRep5.char u.val = 1 from rfl, one_mul]
    rw [htop, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
/-- Direct sum `V₁ × V₂` of two `LocalWhittakerRep` instances sharing `π₁.char`. -/
def sumWhittakerRep {K : Type*} [CommRing K] {n : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : LocalWhittakerRep K n V₁) (π₂ : LocalWhittakerRep K n V₂) :
    LocalWhittakerRep K n (V₁ × V₂) where
  act g := (π₁.act g).prodMap (π₂.act g)
  char := π₁.char
  pair :=
    { toFun := fun v ↦ (π₁.pair v.1).coprod (π₂.pair v.2),
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [add_add_add_comm]),
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [mul_add]) }
  riesz :=
    { toFun := fun ℓ ↦
        (π₁.riesz (ℓ.comp (LinearMap.inl ℂ V₁ V₂)), π₂.riesz (ℓ.comp (LinearMap.inr ℂ V₁ V₂))),
      map_add' := fun _ _ ↦ Prod.ext (by simp [LinearMap.add_comp]) (by simp [LinearMap.add_comp]),
      map_smul' := fun _ _ ↦ Prod.ext (by simp [LinearMap.smul_comp])
        (by simp [LinearMap.smul_comp]) }
/-- Direct sum `sumWhittakerRep π₁ π₂` preserves `IsActionRep`. -/
theorem isAction_sumWhittakerRep {K : Type*} [CommRing K] {n : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {π₁ : LocalWhittakerRep K n V₁} {π₂ : LocalWhittakerRep K n V₂}
    (h₁ : IsActionRep π₁) (h₂ : IsActionRep π₂) : IsActionRep (sumWhittakerRep π₁ π₂) :=
  ⟨fun v ↦ Prod.ext (h₁.1 v.1) (h₂.1 v.2), fun g h v ↦ Prod.ext (h₁.2 g h v.1) (h₂.2 g h v.2)⟩
/-- Sharpness construction 2 (reducible direct sum `steinberg2 ⊕ steinberg2`). -/
noncomputable def reducible2 : LocalWhittakerRep (ZMod 2) 2 ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  sumWhittakerRep steinberg2 steinberg2
/-- Reducible direct-sum sharpness: `reducible2` has GK pairing and Whittaker dimension `2`. -/
theorem finrank_whittaker_reducible2 :
    FiniteDimensional ℂ (whittakerSubmodule reducible2) ∧ IsActionRep reducible2 ∧
      IsDualPairing reducible2 ∧ Module.finrank ℂ (whittakerSubmodule reducible2) = 2 := by
  have hcomp := isCompatible_steinberg2
  have hgk : IsDualPairing reducible2 :=
    ⟨fun v w ↦ congrArg₂ (· + ·) (hcomp.2.1.1 v.1 w.1) (hcomp.2.1.1 v.2 w.2),
      fun g v w ↦ congrArg₂ (· + ·) (hcomp.2.1.2.1 g v.1 w.1) (hcomp.2.1.2.1 g v.2 w.2),
      fun w hw ↦ Prod.ext
        (hcomp.2.1.2.2.1 w.1 fun x ↦ by simpa [reducible2, sumWhittakerRep] using hw (x, 0))
        (hcomp.2.1.2.2.1 w.2 fun y ↦ by simpa [reducible2, sumWhittakerRep] using hw (0, y)),
      fun ℓ v ↦ by
        dsimp [reducible2, sumWhittakerRep]
        rw [hcomp.2.1.2.2.2 _ v.1, hcomp.2.1.2.2.2 _ v.2]
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
          Prod.mk_add_mk, add_zero, zero_add]⟩
  let e : whittakerSubmodule reducible2 ≃ₗ[ℂ]
      (whittakerSubmodule steinberg2 × whittakerSubmodule steinberg2) :=
    { toFun := fun ℓ ↦
        (⟨ℓ.1.comp (LinearMap.inl ℂ _ _),
            fun u x hu ↦ by simpa [reducible2, sumWhittakerRep] using ℓ.2 u (x, 0) hu⟩,
         ⟨ℓ.1.comp (LinearMap.inr ℂ _ _),
            fun u y hu ↦ by simpa [reducible2, sumWhittakerRep] using ℓ.2 u (0, y) hu⟩),
      invFun := fun p ↦ ⟨p.1.1.coprod p.2.1, fun u v hu ↦ by
        dsimp [reducible2, sumWhittakerRep]
        rw [p.1.2 u v.1 hu, p.2.2 u v.2 hu, mul_add]⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun ℓ ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inl_apply,
          LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add],
      right_inv := fun p ↦ Prod.ext (Subtype.ext <| LinearMap.ext fun x ↦ by simp)
        (Subtype.ext <| LinearMap.ext fun y ↦ by simp) }
  refine ⟨inferInstance, isAction_sumWhittakerRep hcomp.1 hcomp.1, hgk, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, finrank_whittaker_steinberg2.2]
end RepresentationTheory.PadicGroups.LocalWhittakerUnique
