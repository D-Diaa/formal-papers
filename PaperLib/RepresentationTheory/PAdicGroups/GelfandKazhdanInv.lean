module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Gelfand-Kazhdan Transpose-Conjugation Invariance and Whittaker Multiplicity One
Formalizes Gelfand-Kazhdan (1975, Thm. 2) and Bernstein-Zelevinsky (1976, Thm. 4.9) transpose
conjugation invariance, Whittaker uniqueness, Euler products, and sharpness counterexamples. -/
@[expose] public section
open Finset
open Equiv (Perm)
open Matrix (SpecialLinearGroup)
namespace RepresentationTheory.PAdicGroups.GelfandKazhdanInv
/-- The long Weyl antidiagonal permutation matrix $w_n$ of size $n \times n$ over $R$. -/
def longWeylMat (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
  if i.rev = j then 1 else 0
/-- Matrix entry evaluation of the long Weyl antidiagonal matrix $w_n$. -/
@[scoped simp] theorem longWeylMat_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
  longWeylMat R n i j = if i.rev = j then 1 else 0 := rfl
/-- Identification of $w_n$ with the permutation matrix of `Fin.revPerm`. -/
theorem longWeylMat_eq_permMatrix (R : Type*) [CommRing R] (n : ℕ) : longWeylMat R n = (Fin.revPerm
  : Perm (Fin n)).permMatrix R := Matrix.ext fun i j => if h : i.rev = j then
  (by simp [← h, Perm.permMatrix]) else (by simp [h, Perm.permMatrix])
/-- The long Weyl antidiagonal matrix $w_n$ is symmetric: $w_n^{\top} = w_n$. -/
@[scoped simp] theorem longWeylMat_transpose (R : Type*) [CommRing R] (n : ℕ) : (longWeylMat R
  n).transpose = longWeylMat R n := Matrix.ext fun i j => if h : j.rev = i then (by simp [← h]) else
  (by simp [h, show i.rev ≠ j from fun hi => h (by rw [← hi, Fin.rev_rev])])
/-- The long Weyl antidiagonal matrix $w_n$ is involutive: $w_n^2 = I_n$. -/
@[scoped simp] theorem longWeylMat_mul_self (R : Type*) [CommRing R] (n : ℕ) : longWeylMat R n *
  longWeylMat R n = 1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.one_apply, sum_eq_single_of_mem i.rev (mem_univ _)
      fun _ _ hb => by simp [Ne.symm hb]]
    simp [Fin.rev_rev]
/-- The determinant of $w_n$ squares to $1$ in $R$. -/
theorem det_longWeylMat_sq (R : Type*) [CommRing R] (n : ℕ) : (longWeylMat R n).det ^ 2 = 1 := by
  rw [sq, ← Matrix.det_mul, longWeylMat_mul_self, Matrix.det_one]
/-- The long Weyl antidiagonal element $w_n \in \mathrm{GL}_n(R)$. -/
def longWeylGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R := ⟨longWeylMat R n, longWeylMat R n,
  longWeylMat_mul_self R n, longWeylMat_mul_self R n⟩
/-- Squaring `longWeylGL` yields $1 \in \mathrm{GL}_n(R)$. -/
@[scoped simp] theorem longWeylGL_mul_self (R : Type*) [CommRing R] (n : ℕ) : longWeylGL R n *
  longWeylGL R n = 1 := Units.ext (longWeylMat_mul_self R n)
section ImplicitRingRank
variable {R : Type*} [CommRing R] {n : ℕ}
/-- The Gelfand-Kazhdan matrix anti-involution $\tau_n(A) = w_n A^{\top} w_n$. -/
def gkMatInvolution (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := longWeylMat R n *
  A.transpose * longWeylMat R n
/-- Antidiagonal entry formula $(\tau_n(A))_{i, j} = A_{j^{\mathrm{rev}}, i^{\mathrm{rev}}}$. -/
@[scoped simp] theorem gkMatInvolution_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
  gkMatInvolution A i j = A j.rev i.rev := by
  rw [gkMatInvolution, Matrix.mul_apply, sum_eq_single_of_mem j.rev (mem_univ _) fun l _ hl => by
      simp [longWeylMat_apply, show l.rev ≠ j from fun hlj => hl (by rw [← hlj, Fin.rev_rev])],
    longWeylMat_apply, Matrix.mul_apply, sum_eq_single_of_mem i.rev (mem_univ _)
      fun _ _ hk => by simp [Ne.symm hk]]
  simp [Fin.rev_rev]
/-- The Gelfand-Kazhdan matrix anti-involution is involutive: $\tau_n(\tau_n(A)) = A$. -/
@[scoped simp] theorem gkMatInvolution_involutive (A : Matrix (Fin n) (Fin n) R) : gkMatInvolution
  (gkMatInvolution A) = A := Matrix.ext fun _ _ => (by simp [Fin.rev_rev])
private theorem gkMatInv_one (R' : Type*) [CommRing R'] (m : ℕ) : gkMatInvolution (1 : Matrix (Fin
  m) (Fin m) R') = 1 := Matrix.ext fun i j => if h : i = j then (by simp [h, Matrix.one_apply]) else
  (by simp [h, Ne.symm h, Fin.rev_inj])
/-- $\tau_n$ reverses matrix multiplication: $\tau_n(A B) = \tau_n(B) \tau_n(A)$. -/
theorem gkMatInvolution_mul (A B : Matrix (Fin n) (Fin n) R) : gkMatInvolution (A * B) =
  gkMatInvolution B * gkMatInvolution A := by
  have h1 : gkMatInvolution B * gkMatInvolution A = longWeylMat R n * B.transpose * (longWeylMat R n
    * longWeylMat R n) * A.transpose * longWeylMat R n := by
    simp only [gkMatInvolution, Matrix.mul_assoc]
  rw [h1, longWeylMat_mul_self, Matrix.mul_one]
  simp only [gkMatInvolution, Matrix.transpose_mul, Matrix.mul_assoc]
/-- $\tau_n$ preserves the matrix determinant: $\det(\tau_n(A)) = \det A$. -/
theorem det_gkMatInvolution (A : Matrix (Fin n) (Fin n) R) : (gkMatInvolution A).det = A.det := by
  rw [gkMatInvolution, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination A.det * det_longWeylMat_sq R n
/-- The Gelfand-Kazhdan group anti-involution $\tau_n(g) = w_n g^{\top} w_n^{-1}$. -/
def gkGLAntiInv (g : GL (Fin n) R) : GL (Fin n) R := ⟨gkMatInvolution g.val, gkMatInvolution
  g⁻¹.val, (by rw [← gkMatInvolution_mul, Units.inv_mul, gkMatInv_one]),
  (by rw [← gkMatInvolution_mul, Units.mul_inv, gkMatInv_one])⟩
/-- `gkGLAntiInv` is an involution on $\mathrm{GL}_n(R)$. -/
@[scoped simp] theorem gkGLAntiInv_involutive (g : GL (Fin n) R) : gkGLAntiInv (gkGLAntiInv g) = g
  := Units.ext (gkMatInvolution_involutive g.val)
/-- `gkGLAntiInv` reverses group multiplication: $\tau_n(g h) = \tau_n(h) \tau_n(g)$. -/
theorem gkGLAntiInv_mul (g h : GL (Fin n) R) : gkGLAntiInv (g * h) = gkGLAntiInv h * gkGLAntiInv g
  := Units.ext (gkMatInvolution_mul g.val h.val)
/-- `gkGLAntiInv` preserves the unit-valued determinant on $\mathrm{GL}_n(R)$. -/
theorem det_gkGLAntiInv (g : GL (Fin n) R) : Matrix.GeneralLinearGroup.det (gkGLAntiInv g) =
  Matrix.GeneralLinearGroup.det g := Units.ext (det_gkMatInvolution g.val)
end ImplicitRingRank
/-- The involutive Gelfand-Kazhdan group automorphism $\theta_n(g) = \tau_n(g^{-1})$. -/
def gkGLAut (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R ≃* GL (Fin n) R :=
  have hinv : Function.LeftInverse (fun g : GL (Fin n) R => gkGLAntiInv g⁻¹) (fun g => gkGLAntiInv
    g⁻¹) := fun g => Units.ext ((gkMatInvolution_involutive (g⁻¹)⁻¹.val).trans (congr_arg Units.val
    (inv_inv g)))
  { toFun := fun g => gkGLAntiInv g⁻¹, invFun := fun g => gkGLAntiInv g⁻¹,
    left_inv := hinv, right_inv := hinv,
    map_mul' := fun g h => by rw [mul_inv_rev, gkGLAntiInv_mul] }
/-- Applying `gkGLAut` twice gives the identity element. -/
@[scoped simp] theorem gkGLAut_involutive (R : Type*) [CommRing R] (n : ℕ) (g : GL (Fin n) R) :
  gkGLAut R n (gkGLAut R n g) = g := (gkGLAut R n).left_inv g
section UnipMat
variable {R : Type*} [CommRing R] {n : ℕ}
/-- Upper unitriangularity predicate $A_{i, i} = 1$ and $A_{i, j} = 0$ for $j < i$. -/
def IsUpperUnitriangular (A : Matrix (Fin n) (Fin n) R) : Prop := (∀ i : Fin n, A i i = 1) ∧ ∀ i j :
  Fin n, j < i → A i j = 0
/-- Upper unitriangular matrices are closed under multiplication. -/
theorem isUpperUnitriangular_mul {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnitriangular A) (hB
  : IsUpperUnitriangular B) : IsUpperUnitriangular (A * B) := ⟨fun i => by
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _) fun k _ hki => (lt_or_gt_of_ne
      hki).elim (fun hlt => (by rw [hA.2 i k hlt, zero_mul])) (fun hgt =>
      (by rw [hB.2 k i hgt, mul_zero])), hA.1 i, hB.1 i, mul_one],
   fun i j hij => (Matrix.mul_apply).trans (sum_eq_zero fun k _ => (lt_or_ge k i).elim (fun hki =>
     (by rw [hA.2 i k hki, zero_mul])) (fun hik =>
     (by rw [hB.2 k j (lt_of_lt_of_le hij hik), mul_zero])))⟩
/-- The Gelfand-Kazhdan anti-involution $\tau_n$ preserves upper unitriangular matrices. -/
theorem isUpperUnitriangular_gkMatInv {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnitriangular A) :
  IsUpperUnitriangular (gkMatInvolution A) := ⟨fun i => (gkMatInvolution_apply A i i).trans (hA.1
  i.rev), fun i j hij => (gkMatInvolution_apply A i j).trans (hA.2 j.rev i.rev (Fin.rev_lt_rev.mpr
  hij))⟩
/-- Inverses of upper unitriangular elements in $\mathrm{GL}_n(R)$ remain upper unitriangular. -/
theorem isUpperUnitriangular_inv_gl {u : GL (Fin n) R} (hu : IsUpperUnitriangular u.val) :
  IsUpperUnitriangular u⁻¹.val := by
  have hbt : (u.val⁻¹).BlockTriangular id := @Matrix.blockTriangular_inv_of_blockTriangular (Fin n)
    (Fin n) R _ _ _ _ _ _ u.invertible (fun i j hij => hu.2 i j hij)
  refine ⟨fun i => ?_, fun i j hij => (Matrix.coe_units_inv u) ▸ hbt hij⟩
  have hmul : (u.val * u⁻¹.val) i i = 1 := (congr_fun (congr_fun (Units.mul_inv u) i) i).trans
    (Matrix.one_apply_eq i)
  rwa [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _) fun k _ hki =>
    (lt_or_gt_of_ne hki).elim (fun hlt => by rw [hu.2 i k hlt, zero_mul])
      (fun hgt => by rw [Matrix.coe_units_inv u, hbt hgt, mul_zero]), hu.1 i, one_mul] at hmul
end UnipMat
/-- The maximal upper unitriangular subgroup $N_n(R) \le \mathrm{GL}_n(R)$. -/
def upperUnipotentSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) := ⟨⟨⟨{u : GL
  (Fin n) R | IsUpperUnitriangular u.val}, fun ha hb => isUpperUnitriangular_mul ha hb⟩, ⟨fun i =>
  Matrix.one_apply_eq i, fun _ _ hij => Matrix.one_apply_ne' (ne_of_lt hij)⟩⟩, fun hu =>
  isUpperUnitriangular_inv_gl hu⟩
/-- Sum of the superdiagonal entries $\sum_{i + 1 < n} A_{i, i + 1}$ of an $n \times n$ matrix. -/
def superdiagSum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : R := ∑ i : Fin n,
  if h : i.1 + 1 < n then A i ⟨i.1 + 1, h⟩ else 0
/-- The superdiagonal sum of the identity matrix vanishes. -/
@[scoped simp] theorem superdiagSum_one (R : Type*) [CommRing R] (n : ℕ) : superdiagSum (1 : Matrix
  (Fin n) (Fin n) R) = 0 := sum_eq_zero fun i _ => by
    split_ifs with h
    · exact Matrix.one_apply_ne fun e => (fun hv : i.1 = i.1 + 1 => by omega) (congr_arg Fin.val e)
    · rfl
section SuperdiagAndChar
variable {R C : Type*} [CommRing R] [CommRing C] {n : ℕ}
/-- On upper unitriangular matrices, `superdiagSum` is additive under multiplication. -/
theorem superdiagSum_mul_unitriangular {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperUnitriangular
  A) (hB : IsUpperUnitriangular B) : superdiagSum (A * B) = superdiagSum A + superdiagSum B := by
  rw [superdiagSum, superdiagSum, superdiagSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · let i1 : Fin n := ⟨i.1 + 1, h⟩
    have hne : i ≠ i1 := fun heq => (fun hv : i.1 = i.1 + 1 => by omega) (congr_arg Fin.val heq)
    rw [Matrix.mul_apply, ← sum_subset (subset_univ ({i, i1} : Finset (Fin n))) fun k _ hk => by
      simp only [mem_insert, mem_singleton, not_or] at hk
      exact if hki : k < i then by rw [hA.2 i k hki, zero_mul] else by
        have ⟨h1, h2, h3⟩ : i.1 ≤ k.1 ∧ k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1 := ⟨not_lt.mp hki, fun hv => hk.1
          (Fin.ext hv), fun hv => hk.2 (Fin.ext hv)⟩
        rw [hB.2 k i1 (by omega : i.1 + 1 < k.1), mul_zero],
      sum_pair hne, hA.1 i, one_mul, hB.1 i1, mul_one, add_comm]
  · simp
/-- Exact Gelfand-Kazhdan superdiagonal invariance $\Sigma^{+}(\tau_n(A)) = \Sigma^{+}(A)$. -/
theorem superdiagSum_gkMatInvolution (A : Matrix (Fin n) (Fin n) R) : superdiagSum (gkMatInvolution
  A) = superdiagSum A := by
  unfold superdiagSum
  let f : Fin n → Fin n := fun i => if h : i.1 + 1 < n then (⟨i.1 + 1, h⟩ : Fin n).rev else i
  have hinv : Function.Involutive f := fun i => by
    dsimp only [f]
    split_ifs with h hrev
    · apply Fin.ext
      simp only [Fin.val_rev]
      omega
    · refine False.elim (hrev ?_)
      simp only [Fin.val_rev]
      omega
    · rfl
  refine Fintype.sum_equiv hinv.toPerm _ _ fun i => ?_
  change (if h : i.1 + 1 < n then gkMatInvolution A i ⟨i.1 + 1, h⟩ else 0) = if h2 : (f i).1 + 1 < n
    then A (f i) ⟨(f i).1 + 1, h2⟩ else 0
  by_cases h : i.1 + 1 < n
  · have hrev : ((⟨i.1 + 1, h⟩ : Fin n).rev).1 + 1 < n := by
      simp only [Fin.val_rev]
      omega
    simp only [h, ↓reduceDIte, show f i = (⟨i.1 + 1, h⟩ : Fin n).rev by simp [f, h],
      hrev, gkMatInvolution_apply]
    refine congr_arg _ (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega
  · simp [f, h]
/-- Pointwise inverse character $\psi^{-1} : R \to C^{\times}$ of an additive character $\psi$. -/
def invAddChar (ψ : AddChar R Cˣ) : AddChar R Cˣ := ⟨fun x => (ψ x)⁻¹,
  (by rw [AddChar.map_zero_eq_one, inv_one]), fun x y => (by rw [AddChar.map_add_eq_mul, mul_inv])⟩
/-- Evaluation formula for `invAddChar`. -/
@[scoped simp] theorem invAddChar_apply (ψ : AddChar R Cˣ) (x : R) : invAddChar ψ x = (ψ x)⁻¹ := rfl
end SuperdiagAndChar
/-- Generic multiplicative character $\psi_N : N_n(R) \to C^{\times}$ induced by $\psi$. -/
def upperUnipotentChar {R C : Type*} [CommRing R] [CommRing C] (n : ℕ) (ψ : AddChar R Cˣ) :
  upperUnipotentSubgroup R n →* Cˣ := ⟨⟨fun u => ψ (superdiagSum u.1.val), (congr_arg ψ
  (superdiagSum_one R n)).trans (AddChar.map_zero_eq_one ψ)⟩, fun u v => (congr_arg ψ
  (superdiagSum_mul_unitriangular u.2 v.2)).trans (AddChar.map_add_eq_mul ψ _ _)⟩
/-- Evaluation formula for `upperUnipotentChar`. -/
@[scoped simp] theorem upperUnipotentChar_apply {R C : Type*} [CommRing R] [CommRing C] (n : ℕ) (ψ :
  AddChar R Cˣ) (u : upperUnipotentSubgroup R n) : upperUnipotentChar n ψ u = ψ (superdiagSum
  u.1.val) := rfl
section CharInvariance
variable {R C : Type*} [CommRing R] [CommRing C] {n : ℕ}
/-- The Gelfand-Kazhdan anti-involution $\tau_n$ maps $N_n(R)$ into $N_n(R)$. -/
theorem gkGLAntiInv_mem_upperUnipotent {u : GL (Fin n) R} (hu : u ∈ upperUnipotentSubgroup R n) :
  gkGLAntiInv u ∈ upperUnipotentSubgroup R n := isUpperUnitriangular_gkMatInv hu
/-- Exact preservation of the generic character $\psi_N$ under $\tau_n$ on $N_n(R)$. -/
theorem upperUnipotentChar_gkGLAntiInv (ψ : AddChar R Cˣ) (u : upperUnipotentSubgroup R n) :
  upperUnipotentChar n ψ ⟨gkGLAntiInv u.1, gkGLAntiInv_mem_upperUnipotent u.2⟩ = upperUnipotentChar
  n ψ u := congr_arg ψ (superdiagSum_gkMatInvolution u.1.val)
/-- The Gelfand-Kazhdan group automorphism $\theta_n(g) = \tau_n(g^{-1})$ preserves $N_n(R)$. -/
theorem gkGLAut_mem_upperUnipotent {u : GL (Fin n) R} (hu : u ∈ upperUnipotentSubgroup R n) :
  gkGLAut R n u ∈ upperUnipotentSubgroup R n := gkGLAntiInv_mem_upperUnipotent
  ((upperUnipotentSubgroup R n).inv_mem hu)
/-- Under $\theta_n(u) = \tau_n(u^{-1})$, the generic character $\psi_N$ inverts. -/
theorem upperUnipotentChar_gkGLAut (ψ : AddChar R Cˣ) (u : upperUnipotentSubgroup R n) :
  upperUnipotentChar n ψ ⟨gkGLAut R n u.1, gkGLAut_mem_upperUnipotent u.2⟩ = upperUnipotentChar n
  (invAddChar ψ) u := (upperUnipotentChar_gkGLAntiInv ψ u⁻¹).trans (map_inv (upperUnipotentChar n ψ)
  u)
end CharInvariance
/-- Covariant permutation matrix embedding $\sigma \mapsto P_\sigma \in \mathrm{GL}_n(R)$. -/
def permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Perm (Fin n)) : GL (Fin n) R :=
  have hmul : ∀ τ : Perm (Fin n), (Matrix.of fun i j => if i = τ j then (1 : R) else 0) * (Matrix.of
    fun i j => if i = τ.symm j then 1 else 0) = 1 := fun τ => Matrix.ext fun i j => by
      rw [Matrix.mul_apply, Matrix.one_apply, sum_eq_single_of_mem (τ.symm i) (mem_univ _)
        fun k _ hk => by simp [show i ≠ τ k from fun h => hk (by rw [h, τ.symm_apply_apply])]]
      simp
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, Matrix.of fun i j => if i = σ.symm j then 1 else
    0, hmul σ, hmul σ.symm⟩
section MonomialRing
variable {R : Type*} [CommRing R] {n : ℕ}
/-- Diagonal torus embedding $d \mapsto \mathrm{diag}(d_0, \dots, d_{n-1}) \in \mathrm{GL}_n(R)$. -/
def diagGL (d : Fin n → Rˣ) : GL (Fin n) R :=
  have hmul : ∀ e : Fin n → Rˣ, Matrix.diagonal (fun i => (e i : R)) * Matrix.diagonal (fun i =>
    (((e i)⁻¹ : Rˣ) : R)) = 1 := fun e => Matrix.ext fun i j => by
      rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      exact if h : i = j then (by simp [← h]) else (by simp [h])
  ⟨Matrix.diagonal fun i => (d i : R), Matrix.diagonal fun i => (((d i)⁻¹ : Rˣ) : R), hmul d,
    (by simpa only [inv_inv] using hmul (fun i => (d i)⁻¹))⟩
/-- Monomial matrix $m(d, \sigma) = \mathrm{diag}(d) \cdot P_\sigma \in \mathrm{GL}_n(R)$. -/
def monomialGL (d : Fin n → Rˣ) (σ : Perm (Fin n)) : GL (Fin n) R := diagGL d * permGL R σ
/-- Entry formula $(m(d, \sigma))_{i, j} = d_i \cdot \delta_{i, \sigma(j)}$. -/
@[scoped simp] theorem coe_monomialGL_apply (d : Fin n → Rˣ) (σ : Perm (Fin n)) (i j : Fin n) :
  (monomialGL d σ : Matrix (Fin n) (Fin n) R) i j = if i = σ j then (d i : R) else 0 := by
  change (Matrix.diagonal (fun k => (d k : R)) * Matrix.of (fun r s => if r = σ s then (1 : R) else
    0)) i j = _
  simp [Matrix.diagonal_mul]
/-- Specialization of `monomialGL` to trivial factors recovers `permGL` and `diagGL`. -/
theorem monomialGL_specializations (d : Fin n → Rˣ) (σ : Perm (Fin n)) : monomialGL (fun _ : Fin n
  => (1 : Rˣ)) σ = permGL R σ ∧ monomialGL d (1 : Perm (Fin n)) = diagGL d := ⟨Units.ext (Matrix.ext
  fun _ _ => (by simp [coe_monomialGL_apply, permGL])), Units.ext (Matrix.ext fun i j => by
      simp only [coe_monomialGL_apply, Perm.coe_one, id_eq]
      exact (Matrix.diagonal_apply (fun k => (d k : R)) i j).symm)⟩
private def unipOfSep (Z : Matrix (Fin n) (Fin n) R) (S : Fin n → Prop) (hsep : ∀ a b, Z a b ≠ 0 → a
  < b ∧ S a ∧ ¬ S b) : upperUnipotentSubgroup R n :=
  have hZ : Z * Z = 0 := Matrix.ext fun a b => (Matrix.mul_apply).trans (sum_eq_zero fun k _ => by
      by_cases h0 : Z a k = 0
      · rw [h0, zero_mul]
      · rw [by_contra fun h2 => (hsep a k h0).2.2 (hsep k b h2).2.1, mul_zero])
  ⟨⟨1 + Z, 1 - Z, (by rw [add_mul, one_mul, mul_sub, mul_one, hZ, sub_zero, sub_add_cancel]),
    (by rw [sub_mul, one_mul, mul_add, mul_one, hZ, add_zero, add_sub_cancel_right])⟩, ⟨fun i =>
    (by simp [Matrix.add_apply, by_contra fun h => lt_irrefl i (hsep i i h).1]),
     fun i j hij => (by simp [Matrix.add_apply, Matrix.one_apply_ne' (ne_of_lt hij),
       by_contra fun h => lt_asymm hij (hsep i j h).1])⟩⟩
private theorem single_sq_zero {i j : Fin n} (hij : i < j) (t s : R) : (Matrix.single i j t : Matrix
  (Fin n) (Fin n) R) * Matrix.single i j s = 0 := Matrix.ext fun r c => (Matrix.mul_apply).trans
  (sum_eq_zero fun k _ => if hjk : j = k then (by simp [← hjk, Matrix.single_apply, ne_of_lt hij])
  else (by simp [Matrix.single_apply, hjk]))
/-- Elementary upper unitriangular root matrix $E_{i, j}(t) = I_n + t e_{i, j}$ for $i < j$. -/
def rootUnipGL (i j : Fin n) (hij : i < j) (t : R) : GL (Fin n) R := ⟨1 + Matrix.single i j t, 1 +
  Matrix.single i j (-t),
    by rw [add_mul, one_mul, mul_add, mul_one, single_sq_zero hij t (-t),
        add_zero, add_assoc, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero],
    by rw [add_mul, one_mul, mul_add, mul_one, single_sq_zero hij (-t) t,
        add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]⟩
/-- Every elementary root matrix $E_{i, j}(t)$ with $i < j$ belongs to $N_n(R)$. -/
theorem rootUnipGL_mem_upperUnipotent (i j : Fin n) (hij : i < j) (t : R) : rootUnipGL i j hij t ∈
  upperUnipotentSubgroup R n := ⟨fun k => by
    simp [rootUnipGL, show ¬ (i = k ∧ j = k) from fun ⟨a, b⟩ => lt_irrefl k ((a.symm.trans_lt
      hij).trans_eq b)],
   fun r s hrs => by
    simp [rootUnipGL, Matrix.one_apply_ne' (ne_of_lt hrs), show ¬ (i = r ∧ j = s) from fun ⟨a, b⟩ =>
      lt_asymm ((a.symm.trans_lt hij).trans_eq b) hrs]⟩
private theorem sd_rootUnip (i j : Fin n) (hij : i < j) (t : R) : superdiagSum (rootUnipGL i j hij
  t).val = if j.1 = i.1 + 1 then t else 0 := by
  change (∑ k : Fin n, if h : k.1 + 1 < n then (1 + Matrix.single i j t) k ⟨k.1 + 1, h⟩ else 0) = _
  rw [sum_eq_single_of_mem i (mem_univ _) fun k _ hki => by
    split_ifs with hk1
    · rw [Matrix.add_apply, Matrix.one_apply_ne fun e =>
        (fun v : k.1 = k.1 + 1 => by omega) (congr_arg Fin.val e), zero_add]
      simp [Ne.symm hki]
    · rfl]
  split_ifs with hi1 hji
  · rw [show (⟨i.1 + 1, hi1⟩ : Fin n) = j from Fin.ext hji.symm, Matrix.add_apply,
      Matrix.one_apply_ne (ne_of_lt hij), zero_add, Matrix.single_apply_same]
  · rw [Matrix.add_apply, Matrix.one_apply_ne fun e =>
      (fun v : i.1 = i.1 + 1 => by omega) (congr_arg Fin.val e), zero_add]
    simp [show j ≠ ⟨i.1 + 1, hi1⟩ from fun e => hji (congr_arg Fin.val e)]
  · exact absurd (by omega : i.1 + 1 < n) hi1
  · rfl
end MonomialRing
private theorem mon_mul_root {F : Type*} [Field F] {n : ℕ} (d : Fin n → Fˣ) (σ : Perm (Fin n)) {i j
  : Fin n} (hij : i < j) (hσ : σ i < σ j) (t : F) : monomialGL d σ * rootUnipGL i j hij t =
  rootUnipGL (σ i) (σ j) hσ (((d (σ i) * (d (σ j))⁻¹ : Fˣ) : F) * t) * monomialGL d σ := Units.ext
  (Matrix.ext fun r s => by
    let c : F := ((d (σ i) * (d (σ j))⁻¹ : Fˣ) : F) * t
    change ((monomialGL d σ).val * ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i j t)) r s =
      (((1 : Matrix (Fin n) (Fin n) F) + Matrix.single (σ i) (σ j) c) * (monomialGL d σ).val) r s
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.add_apply, Matrix.mul_apply,
      sum_eq_single_of_mem i (mem_univ _) fun _ _ hk => by simp [Ne.symm hk],
      Matrix.mul_apply, sum_eq_single_of_mem (σ j) (mem_univ _) fun _ _ hk => by simp [Ne.symm hk]]
    congr 1
    simp only [Matrix.single_apply, coe_monomialGL_apply, Equiv.apply_eq_iff_eq]
    by_cases hrs : r = σ i ∧ j = s
    · rcases hrs with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, c, Units.val_mul]
      linear_combination -(d (σ i) : F) * t *
        (by exact_mod_cast Units.inv_mul (d (σ j)) : (((d (σ j))⁻¹ : Fˣ) : F) * (d (σ j) : F) = 1)
    · exact if hr : r = σ i then (by simp [hr, show j ≠ s from fun h => hrs ⟨hr, h⟩]) else
        (by simp [hr, Ne.symm hr]))
/-- Kernel $(N_n(F), \psi_N)$-bi-equivariance $K(u_1 g u_2) = \psi_N(u_1) K(g) \psi_N(u_2)$. -/
def IsBiEquivariantKernel {F C : Type*} [Field F] [CommRing C] {n : ℕ} (ψ : AddChar F Cˣ) (K : GL
  (Fin n) F → C) : Prop := ∀ (u₁ u₂ : upperUnipotentSubgroup F n) (g : GL (Fin n) F), K (u₁.1 * g *
  u₂.1) = (upperUnipotentChar n ψ u₁ : C) * K g * (upperUnipotentChar n ψ u₂ : C)
/-- Bernstein-Zelevinsky Bessel cell compatibility condition on a monomial pair $(d, \sigma)$. -/
def IsBesselCompatible {F : Type*} [Field F] {n : ℕ} (d : Fin n → Fˣ) (σ : Perm (Fin n)) : Prop := ∀
  (j : Fin n) (hj : j.1 + 1 < n), σ j < σ ⟨j.1 + 1, hj⟩ → (σ ⟨j.1 + 1, hj⟩).1 = (σ j).1 + 1 ∧ d (σ
  j) = d (σ ⟨j.1 + 1, hj⟩)
private theorem eq_zero_addChar {F M : Type*} [Field F] [Group M] {ψ : AddChar F M} (hψ : ψ ≠ 1) {a
  : F} (ha : ∀ t : F, ψ (a * t) = 1) : a = 0 := by_contra fun hne => hψ (AddChar.ext_iff.mpr fun x
  => by rw [← mul_inv_cancel_left₀ hne x, ha (a⁻¹ * x), one_apply])
section BesselField
variable {F C : Type*} [Field F] [Field C] {n : ℕ}
/-- Nonvanishing of a bi-equivariant kernel at $m(d, \sigma)$ forces `IsBesselCompatible d σ`. -/
theorem isBesselCompatible_of_kernel_nonzero {ψ : AddChar F Cˣ} (hψ : ψ ≠ 1) {K : GL (Fin n) F → C}
  (hK : IsBiEquivariantKernel ψ K) {d : Fin n → Fˣ} {σ : Perm (Fin n)} (hm : K (monomialGL d σ) ≠ 0)
  : IsBesselCompatible d σ := by
  intro j hj hσ
  let j1 : Fin n := ⟨j.1 + 1, hj⟩
  have hjj1 : j < j1 := (by omega : j.1 < j.1 + 1)
  let ratio : F := ((d (σ j) * (d (σ j1))⁻¹ : Fˣ) : F)
  have hchar_eq : ∀ t : F, ψ (if (σ j1).1 = (σ j).1 + 1 then ratio * t else 0) = ψ t := fun t => by
    let u₂ : upperUnipotentSubgroup F n := ⟨rootUnipGL j j1 hjj1 t, rootUnipGL_mem_upperUnipotent _
      _ _ t⟩
    let u₁ : upperUnipotentSubgroup F n := ⟨rootUnipGL (σ j) (σ j1) hσ (ratio * t),
      rootUnipGL_mem_upperUnipotent _ _ _ (ratio * t)⟩
    have hleft := hK u₁ 1 (monomialGL d σ)
    have hright := hK 1 u₂ (monomialGL d σ)
    simp only [Subgroup.coe_one, mul_one, one_mul, map_one, Units.val_one] at hleft hright
    rw [← mon_mul_root d σ hjj1 hσ t, hright] at hleft
    have hu_u : upperUnipotentChar n ψ u₁ = upperUnipotentChar n ψ u₂ := Units.ext
      (mul_right_cancel₀ hm (by linear_combination -hleft))
    simpa only [upperUnipotentChar_apply, u₁, u₂, sd_rootUnip, show j1.1 = j.1 + 1 from rfl,
      ↓reduceIte] using hu_u
  have hadj : (σ j1).1 = (σ j).1 + 1 := by_contra fun hnot =>
    one_ne_zero (eq_zero_addChar hψ fun t => by simp [one_mul, ← hchar_eq t, hnot])
  refine ⟨hadj, mul_inv_eq_one.mp (Units.ext (sub_eq_zero.mp (eq_zero_addChar hψ fun t => ?_)))⟩
  change ψ ((ratio - 1) * t) = 1
  rw [show (ratio - 1) * t = ratio * t + (-t) by ring, AddChar.map_add_eq_mul,
    show ψ (ratio * t) = ψ t by simpa [hadj] using hchar_eq t,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
end BesselField
private theorem bessel_rev_inv {F : Type*} [Field F] : ∀ (n : ℕ) (d : Fin n → Fˣ) (σ : Perm (Fin
  n)), IsBesselCompatible d σ → ∀ i j : Fin n, (j.rev = σ i.rev ↔ i = σ j) ∧ (i = σ j → d j.rev = d
  i) := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d σ hbc i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (Nat.not_lt_zero i.1 i.2)
    · let z0 : Fin n := ⟨0, hn⟩
      let r : ℕ := (σ z0).1
      let s : ℕ := n - r
      have hrs : r + s = n := Nat.add_sub_of_le (Nat.le_of_lt (σ z0).2)
      have hrun : ∀ m : ℕ, (hm : m < s) → (σ ⟨m, by omega⟩).1 = r + m ∧ d (σ ⟨m, by omega⟩) = d (σ
        z0) := fun m => by
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hms
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · exact ⟨by simp [z0, r], rfl⟩
          · let p : ℕ := m - 1
            obtain ⟨hp_val, hp_d⟩ := ihm p (by omega) (by omega)
            let S : Finset (Fin n) := univ.filter fun k => r + p + 1 ≤ (σ k).1
            have hmem : σ.symm ⟨r + p + 1, by omega⟩ ∈ S := by simp [S]
            let k₀ : Fin n := S.min' ⟨_, hmem⟩
            have hk₀_ge : r + p + 1 ≤ (σ k₀).1 := (mem_filter.mp (S.min'_mem ⟨_, hmem⟩)).2
            have hk₀_gt_p : p < k₀.1 := not_le.mp fun hle => by
              have hk_eq := (ihm k₀.1 (by omega) (by omega)).1
              rw [show (⟨k₀.1, by omega⟩ : Fin n) = k₀ from Fin.ext rfl] at hk_eq
              omega
            let k₁ : Fin n := ⟨k₀.1 - 1, by omega⟩
            have hk₁_lt : (σ k₁).1 < r + p + 1 := not_le.mp fun hle => not_le_of_gt
              (by omega : k₀.1 - 1 < k₀.1) (S.min'_le k₁ (mem_filter.mpr ⟨mem_univ _, hle⟩))
            have hk₁_s : k₁.1 + 1 < n := (by omega : (k₀.1 - 1) + 1 < n)
            have hk₀_eq : (⟨k₁.1 + 1, hk₁_s⟩ : Fin n) = k₀ := Fin.ext
              (by omega : (k₀.1 - 1) + 1 = k₀.1)
            have hstep := hbc k₁ hk₁_s (hk₀_eq.symm ▸ (by omega : (σ k₁).1 < (σ k₀).1))
            rw [hk₀_eq] at hstep
            have hkm : k₀.1 = m := by_contra fun hne_m => by
              have hk₁_gt : p < k₁.1 := (by omega : p < k₀.1 - 1)
              have h_lt_r : (σ k₁).1 < r := not_le.mp fun hge_r => by
                have ht_val := (ihm ((σ k₁).1 - r) (by omega) (by omega)).1
                have hveq : (σ k₁).1 - r = k₁.1 := congr_arg Fin.val (σ.injective (Fin.ext
                  (by omega) : σ ⟨(σ k₁).1 - r, by omega⟩ = σ k₁))
                omega
              omega
            rw [← show (⟨p, by omega⟩ : Fin n) = k₁ from Fin.ext (by omega : p = k₀.1 - 1)] at hstep
            rw [show (⟨m, by omega⟩ : Fin n) = k₀ from Fin.ext hkm.symm]
            exact ⟨by omega, by rw [← hstep.2, hp_d]⟩
      have hlow : ∀ k : Fin n, s ≤ k.1 → (σ k).1 < r := fun k hsk => not_le.mp fun hge => by
        have ht_val := (hrun ((σ k).1 - r) (by omega)).1
        have hv : (σ k).1 - r = k.1 := congr_arg Fin.val (σ.injective (Fin.ext (by omega) : σ ⟨(σ
          k).1 - r, by omega⟩ = σ k))
        omega
      have hd_high : ∀ x : Fin n, r ≤ x.1 → d x = d (σ z0) := fun x hx => by
        obtain ⟨ht_val, ht_d⟩ := hrun (x.1 - r) (by omega)
        rw [← show σ ⟨x.1 - r, by omega⟩ = x from Fin.ext (by omega), ht_d]
      have ⟨hrev_i, hrev_j⟩ : (i.rev).1 = n - (i.1 + 1) ∧ (j.rev).1 = n - (j.1 + 1) := ⟨Fin.val_rev
        i, Fin.val_rev j⟩
      have hne_p : (j.rev).1 ≠ (σ i.rev).1 → i.1 ≠ (σ j).1 → (j.rev = σ i.rev ↔ i = σ j) ∧ (i = σ j
        → d j.rev = d i) := fun h1 h2 => ⟨⟨fun h => absurd (congr_arg Fin.val h) h1, fun h => absurd
        (congr_arg Fin.val h) h2⟩, fun h => absurd (congr_arg Fin.val h) h2⟩
      by_cases hj_lt : j.1 < s
      · have hσj : (σ j).1 = r + j.1 := (hrun j.1 hj_lt).1
        by_cases hi_ge : r ≤ i.1
        · have hσir : (σ i.rev).1 = r + (i.rev).1 := (hrun (i.rev).1 (by omega)).1
          exact ⟨⟨fun h1 => (fun hv => Fin.ext (by omega)) (congr_arg Fin.val h1), fun h2 => (fun hv
            => Fin.ext (by omega)) (congr_arg Fin.val h2)⟩, fun _ => (hd_high j.rev
            (by omega)).trans (hd_high i hi_ge).symm⟩
        · exact (fun _ => hne_p (by omega) (by omega)) (hlow i.rev (by omega))
      · have hσj_lt : (σ j).1 < r := hlow j (not_lt.mp hj_lt)
        by_cases hi_ge : r ≤ i.1
        · have hσir : (σ i.rev).1 = r + (i.rev).1 := (hrun (i.rev).1 (by omega)).1
          exact hne_p (by omega) (by omega)
        · let f' : Fin r → Fin r := fun q => ⟨(σ ⟨s + q.1, by omega⟩).1, hlow ⟨s + q.1, by omega⟩
            (Nat.le_add_right s q.1)⟩
          let σ' : Perm (Fin r) := Equiv.ofBijective f' (Finite.injective_iff_bijective.mp fun (q₁
            q₂ : Fin r) (hq : f' q₁ = f' q₂) => (fun hinj : s + q₁.1 = s + q₂.1 => Fin.ext
            (by omega)) (congr_arg Fin.val (σ.injective (Fin.ext (congr_arg (@Fin.val r) hq) : σ ⟨s
            + q₁.1, _⟩ = σ ⟨s + q₂.1, _⟩))))
          have hσ'_ap : ∀ q : Fin r, (σ' q).1 = (σ ⟨s + q.1, by omega⟩).1 := fun _ => rfl
          let d' : Fin r → Fˣ := fun q => d ⟨q.1, by omega⟩
          have hbc' : IsBesselCompatible d' σ' := fun q hq hlt' => by
            let jq : Fin n := ⟨s + q.1, by omega⟩
            have hjq : jq.1 + 1 < n := (by omega : s + q.1 + 1 < n)
            have heq_idx : (⟨s + (q.1 + 1), by omega⟩ : Fin n) = ⟨jq.1 + 1, hjq⟩ := Fin.ext
              (by omega : s + (q.1 + 1) = s + q.1 + 1)
            have h1 : (σ' q).1 < (σ' ⟨q.1 + 1, hq⟩).1 := hlt'
            rw [hσ'_ap, hσ'_ap] at h1
            dsimp only at h1
            rw [heq_idx] at h1
            obtain ⟨hadj_n, hd_n⟩ := hbc jq hjq h1
            refine ⟨?_, ?_⟩
            · rw [hσ'_ap, hσ'_ap]
              dsimp only
              have hv := congr_arg Fin.val (congr_arg σ heq_idx)
              omega
            · change d ⟨(σ' q).1, _⟩ = d ⟨(σ' ⟨q.1 + 1, hq⟩).1, _⟩
              have e2 : (⟨(σ' ⟨q.1 + 1, hq⟩).1, by omega⟩ : Fin n) = σ ⟨jq.1 + 1, hjq⟩ := Fin.ext
                (by rw [hσ'_ap, heq_idx])
              rwa [show (⟨(σ' q).1, by omega⟩ : Fin n) = σ jq from Fin.ext rfl, e2]
          let i' : Fin r := ⟨i.1, not_le.mp hi_ge⟩
          let j' : Fin r := ⟨j.1 - s, by omega⟩
          have hj_eq : (⟨s + j'.1, by omega⟩ : Fin n) = j := Fin.ext
            (by omega : s + (j.1 - s) = j.1)
          have hirev_eq : (⟨s + (i'.rev).1, by omega⟩ : Fin n) = i.rev := (fun _ : (i'.rev).1 = r -
            (i.1 + 1) => Fin.ext (by omega : s + (i'.rev).1 = (i.rev).1)) (Fin.val_rev i')
          have hjrev_val : (j'.rev).1 = (j.rev).1 :=
            (fun _ : (j'.rev).1 = r - ((j.1 - s) + 1) => by omega) (Fin.val_rev j')
          obtain ⟨hiff', hd'⟩ := ih r (σ z0).2 d' σ' hbc' i' j'
          have h_lhs : (j.rev = σ i.rev) ↔ (j'.rev = σ' i'.rev) := ⟨fun h1 => Fin.ext
            (by rw [hjrev_val, hσ'_ap, hirev_eq, ← h1]),
              fun h1 => Fin.ext (by
                have hv := congr_arg Fin.val h1
                rwa [hjrev_val, hσ'_ap, hirev_eq] at hv)⟩
          have h_rhs : (i = σ j) ↔ (i' = σ' j') :=
            ⟨fun h2 => Fin.ext (by
                change i.1 = _
                rw [hσ'_ap, hj_eq, ← h2]),
              fun h2 => Fin.ext (by
                have hv := congr_arg Fin.val h2
                rwa [hσ'_ap, hj_eq] at hv)⟩
          refine ⟨h_lhs.trans (hiff'.trans h_rhs.symm), fun h2 => ?_⟩
          have hd_eq := hd' (h_rhs.mp h2)
          change d ⟨(j'.rev).1, _⟩ = d ⟨i.1, _⟩ at hd_eq
          rwa [show (⟨(j'.rev).1, by omega⟩ : Fin n) = j.rev from Fin.ext hjrev_val, show (⟨i.1,
            by omega⟩ : Fin n) = i from Fin.ext rfl] at hd_eq
/-- Every Bessel-compatible monomial $m(d, \sigma) \in \mathrm{GL}_n(F)$ is fixed by $\tau_n$. -/
theorem gkGLAntiInv_monomialGL_eq_self {F : Type*} [Field F] {n : ℕ} {d : Fin n → Fˣ} {σ : Perm (Fin
  n)} (hbc : IsBesselCompatible d σ) : gkGLAntiInv (monomialGL d σ) = monomialGL d σ := Units.ext
  (Matrix.ext fun i j => by
    change gkMatInvolution (monomialGL d σ).val i j = (monomialGL d σ).val i j
    rw [gkMatInvolution_apply, coe_monomialGL_apply, coe_monomialGL_apply]
    obtain ⟨hiff, hd⟩ := bessel_rev_inv n d σ hbc i j
    exact if h1 : j.rev = σ i.rev then by
      rw [show (if j.rev = σ i.rev then (d j.rev : F) else 0) = (d j.rev : F) by simp [h1],
        show (if i = σ j then (d i : F) else 0) = (d i : F) by simp [hiff.mp h1],
        congr_arg Units.val (hd (hiff.mp h1))]
    else by simp [h1, show i ≠ σ j from fun h => h1 (hiff.mpr h)])
/-- Every Bessel-compatible monomial $m(d, \sigma)$ satisfies $\tau_n(m) \in N_n(F)\,m\,N_n(F)$. -/
theorem gkGLAntiInv_mem_bruhatCell {F : Type*} [Field F] {n : ℕ} {d : Fin n → Fˣ} {σ : Perm (Fin n)}
  (hbc : IsBesselCompatible d σ) : ∃ u₁ u₂ : upperUnipotentSubgroup F n, gkGLAntiInv (monomialGL d
  σ) = u₁.1 * monomialGL d σ * u₂.1 := ⟨1, 1, (by simp [gkGLAntiInv_monomialGL_eq_self hbc])⟩
/-- Unconditional Bruhat decomposition $g = u_1 m(d, \sigma) u_2$ on $\mathrm{GL}_n(F)$. -/
theorem bruhat_decomposition_gl {F : Type*} [Field F] : ∀ (n : ℕ) (g : GL (Fin n) F), ∃ (d : Fin n →
  Fˣ) (σ : Perm (Fin n)) (u₁ u₂ : upperUnipotentSubgroup F n), g = u₁.1 * monomialGL d σ * u₂.1 :=
  fun n g => by
  classical
  have step_ind : ∀ r : ℕ, r ≤ n → ∃ (u₁ u₂ : upperUnipotentSubgroup F n) (cOf : Fin n → Fin n), ∀ i
    : Fin n, n - r ≤ i.1 → (u₁.1 * g * u₂.1).val i (cOf i) ≠ 0 ∧ (∀ b : Fin n, b ≠ cOf i → (u₁.1 * g
    * u₂.1).val i b = 0) ∧ (∀ a : Fin n, a ≠ i → (u₁.1 * g * u₂.1).val a (cOf i) = 0) := fun r => by
    induction r with
    | zero => exact fun _ => ⟨1, 1, id, fun _ hi => absurd hi (by omega)⟩
    | succ r ihr =>
      intro hr
      obtain ⟨u₁, u₂, cOf, hih⟩ := ihr (Nat.le_of_succ_le hr)
      let h := u₁.1 * g * u₂.1
      let i₀ : Fin n := ⟨n - (r + 1), by omega⟩
      obtain ⟨j_nz, hj_nz⟩ : ∃ j : Fin n, h.val i₀ j ≠ 0 := by_contra fun hall => zero_ne_one (by
        have hm : (h.val * h⁻¹.val) i₀ i₀ = 1 := (congr_fun (congr_fun (Units.mul_inv h) i₀)
          i₀).trans (Matrix.one_apply_eq i₀)
        rwa [Matrix.mul_apply, sum_eq_zero fun j _ => by
          rw [not_not.mp (not_exists.mp hall j), zero_mul]] at hm)
      let S := univ.filter fun j : Fin n => h.val i₀ j ≠ 0
      let j₀ := S.min' ⟨j_nz, mem_filter.mpr ⟨mem_univ _, hj_nz⟩⟩
      have hj₀_nz : h.val i₀ j₀ ≠ 0 := (mem_filter.mp (S.min'_mem _)).2
      let c := Units.mk0 (h.val i₀ j₀) hj₀_nz
      let ci : F := ((c⁻¹ : Fˣ) : F)
      have hleft : ∀ j < j₀, h.val i₀ j = 0 := fun j hj => by_contra fun hnz => not_le_of_gt hj
        (S.min'_le j (mem_filter.mpr ⟨mem_univ _, hnz⟩))
      have hj₀_ne : ∀ i : Fin n, n - r ≤ i.1 → cOf i ≠ j₀ := fun i hi heq => hj₀_nz (heq ▸ (hih i
        hi).2.2 i₀ fun he_i => (fun hv : n - (r + 1) = i.1 => by omega) (congr_arg Fin.val he_i))
      let X := Matrix.of fun a b : Fin n => if a = j₀ ∧ j₀ < b then -ci * h.val i₀ b else 0
      let v₂ := unipOfSep X (· = j₀) fun a b hnz => (fun hcnd : a = j₀ ∧ j₀ < b => ⟨hcnd.1.symm ▸
        hcnd.2, hcnd.1, ne_of_gt hcnd.2⟩) (by_contra fun hn => hnz (by simp [X, hn]))
      let h₁ := h * v₂.1
      have hh₁_ap : ∀ a b : Fin n, h₁.val a b = h.val a b + h.val a j₀ * X j₀ b := fun a b => by
        change (h.val * (1 + X)) a b = _
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
          sum_eq_single_of_mem j₀ (mem_univ _) fun _ _ hk => by simp [X, hk]]
      have hh₁_i₀ : ∀ b : Fin n, h₁.val i₀ b = if b = j₀ then (c : F) else 0 := fun b => by
        rw [hh₁_ap]
        rcases lt_trichotomy b j₀ with hlt | rfl | hgt
        · simp [X, not_lt_of_gt hlt, hleft b hlt, ne_of_lt hlt]
        · simp [X, c]
        · simp only [X, Matrix.of_apply, true_and, hgt, ↓reduceIte, ne_of_gt hgt]
          linear_combination -h.val i₀ b *
            (by exact_mod_cast Units.mul_inv c : h.val i₀ j₀ * ci = 1)
      let Y := Matrix.of fun a b : Fin n => if a < i₀ ∧ b = i₀ then -h₁.val a j₀ * ci else 0
      let v₁ := unipOfSep Y (· < i₀) fun a b hnz => (fun hcnd : a < i₀ ∧ b = i₀ => ⟨hcnd.2.symm ▸
        hcnd.1, hcnd.1, fun hi => lt_irrefl i₀ (hcnd.2 ▸ hi)⟩) (by_contra fun hn => hnz
        (by simp [Y, hn]))
      let h₂ := v₁.1 * h₁
      have hh₂_ap : ∀ a b : Fin n, h₂.val a b = h₁.val a b + Y a i₀ * h₁.val i₀ b := fun a b => by
        change ((1 + Y) * h₁.val) a b = _
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
          sum_eq_single_of_mem i₀ (mem_univ _) fun _ _ hk => by simp [Y, hk]]
      have h_old : ∀ i b : Fin n, n - r ≤ i.1 → h₂.val i b = h.val i b := fun i b hi => by
        simp [hh₂_ap, Y, show ¬ i < i₀ from fun hlt => (by omega : ¬ i.1 < n - (r + 1)) hlt, hh₁_ap,
          show h.val i j₀ = 0 from (hih i hi).2.1 j₀ (hj₀_ne i hi).symm]
      refine ⟨v₁ * u₁, u₂ * v₂, fun i => if i = i₀ then j₀ else cOf i, fun i hi => ?_⟩
      rw [show (v₁ * u₁).1 * g * (u₂ * v₂).1 = h₂ by simp [h₂, h₁, h, mul_assoc]]
      rcases eq_or_ne i i₀ with rfl | hi₀
      · simp only [↓reduceIte]
        refine ⟨by simp [hh₂_ap, Y, hh₁_i₀ j₀, c.ne_zero],
          fun b hb => by simp [hh₂_ap, Y, hh₁_i₀ b, hb], fun a ha => ?_⟩
        rcases lt_trichotomy a i₀ with hlt | h_eq | hgt
        · simp only [hh₂_ap, Y, Matrix.of_apply, and_true, hlt, ↓reduceIte, hh₁_i₀ j₀]
          linear_combination -h₁.val a j₀ * (by exact_mod_cast Units.inv_mul c : ci * (c : F) = 1)
        · exact absurd h_eq ha
        · have ha_ge : n - r ≤ a.1 := (fun hlt : n - (r + 1) < a.1 => by omega) hgt
          exact (h_old a j₀ ha_ge).trans ((hih a ha_ge).2.1 j₀ (hj₀_ne a ha_ge).symm)
      · have hi₀_v : i.1 ≠ n - (r + 1) := fun hv => hi₀ (Fin.ext hv)
        have hi' : n - r ≤ i.1 := by omega
        simp only [hi₀, ↓reduceIte]
        refine ⟨(h_old i _ hi').symm ▸ (hih i hi').1,
          fun b hb => by rw [h_old i b hi', (hih i hi').2.1 b hb], fun a ha => ?_⟩
        simp [hh₂_ap, hh₁_i₀ (cOf i), hj₀_ne i hi', hh₁_ap, X, show h.val i₀ (cOf i) = 0 from (hih i
          hi').2.2 i₀ fun he => hi₀_v (congr_arg Fin.val he.symm), show h.val a (cOf i) = 0 from
          (hih i hi').2.2 a ha]
  obtain ⟨u₁, u₂, cOf, hall⟩ := step_ind n (le_refl n)
  let h := u₁.1 * g * u₂.1
  have h0 : ∀ i : Fin n, n - n ≤ i.1 := fun _ => by omega
  have hinj : Function.Injective cOf := fun i₁ i₂ heq => by_contra fun hne => (hall i₁ (h0 i₁)).1
    (heq ▸ (hall i₂ (h0 i₂)).2.2 i₁ hne)
  let e : Perm (Fin n) := Equiv.ofBijective cOf (Finite.injective_iff_bijective.mp hinj)
  let d := fun i : Fin n => Units.mk0 (h.val i (cOf i)) (hall i (h0 i)).1
  have hh_mon : h = monomialGL d e.symm := Units.ext (Matrix.ext fun i j => by
    rw [coe_monomialGL_apply]
    split_ifs with hi
    · exact congr_arg (h.val i) ((congr_arg e hi).trans (e.apply_symm_apply j)).symm
    · exact (hall i (h0 i)).2.1 j fun hj => hi (hj ▸ (e.symm_apply_apply i).symm))
  exact ⟨d, e.symm, u₁⁻¹, u₂⁻¹, by simp [← hh_mon, h, mul_assoc]⟩
/-- Action of $\tau_n$ on $m(d, \sigma)$ yields $m(d^{\sharp}, w_n \sigma^{-1} w_n)$. -/
theorem gkGLAntiInv_monomialGL {F : Type*} [Field F] {n : ℕ} (d : Fin n → Fˣ) (σ : Perm (Fin n)) :
  gkGLAntiInv (monomialGL d σ) = monomialGL (fun i => d (σ (Fin.revPerm i))) (Fin.revPerm * σ⁻¹ *
  Fin.revPerm) := Units.ext (Matrix.ext fun i j => by
    change gkMatInvolution (monomialGL d σ).val i j = _
    rw [gkMatInvolution_apply, coe_monomialGL_apply, coe_monomialGL_apply]
    let σ' : Perm (Fin n) := Fin.revPerm * σ⁻¹ * Fin.revPerm
    change (if j.rev = σ i.rev then (d j.rev : F) else 0) = if i = σ' j then (d (σ (Fin.revPerm i))
      : F) else 0
    have hcond : (j.rev = σ i.rev) ↔ i = σ' j := by
      simp only [σ', Perm.mul_apply, Fin.revPerm_apply, Perm.inv_def]
      exact ⟨fun h => (by rw [h, σ.symm_apply_apply, Fin.rev_rev]), fun h =>
        (by rw [h, Fin.rev_rev, σ.apply_symm_apply])⟩
    exact if h : j.rev = σ i.rev then (by simp only [h, ↓reduceIte, hcond.mp h, Fin.revPerm_apply])
      else (by simp [h, show i ≠ σ' j from fun h1 => h (hcond.mpr h1)]))
/-- Gelfand-Kazhdan and Bernstein-Zelevinsky Bessel kernel invariance $K(\tau_n(g)) = K(g)$. -/
theorem biEquivariant_gkGLAntiInv_eq {F C : Type*} [Field F] [Field C] {n : ℕ} {ψ : AddChar F Cˣ}
  (hψ : ψ ≠ 1) {K : GL (Fin n) F → C} (hK : IsBiEquivariantKernel ψ K) (g : GL (Fin n) F) : K
  (gkGLAntiInv g) = K g := by
  obtain ⟨d, σ, u₁, u₂, rfl⟩ := bruhat_decomposition_gl n g
  let u₁' : upperUnipotentSubgroup F n := ⟨gkGLAntiInv u₁.1, gkGLAntiInv_mem_upperUnipotent u₁.2⟩
  let u₂' : upperUnipotentSubgroup F n := ⟨gkGLAntiInv u₂.1, gkGLAntiInv_mem_upperUnipotent u₂.2⟩
  rw [show gkGLAntiInv (u₁.1 * monomialGL d σ * u₂.1) = u₂'.1 * gkGLAntiInv (monomialGL d σ) * u₁'.1
      by rw [gkGLAntiInv_mul, gkGLAntiInv_mul, mul_assoc],
    hK u₂' u₁' (gkGLAntiInv (monomialGL d σ)), hK u₁ u₂ (monomialGL d σ),
    upperUnipotentChar_gkGLAntiInv ψ u₁, upperUnipotentChar_gkGLAntiInv ψ u₂]
  by_cases hm : K (monomialGL d σ) = 0
  · have hm_tau : K (gkGLAntiInv (monomialGL d σ)) = 0 := by_contra fun hnz => by
      rw [gkGLAntiInv_monomialGL] at hnz
      have hfix := gkGLAntiInv_monomialGL_eq_self (isBesselCompatible_of_kernel_nonzero hψ hK hnz)
      rw [← gkGLAntiInv_monomialGL, gkGLAntiInv_involutive] at hfix
      exact hnz (by rwa [hfix, gkGLAntiInv_monomialGL] at hm)
    rw [hm, hm_tau, mul_zero, zero_mul, mul_zero, zero_mul]
  · rw [gkGLAntiInv_monomialGL_eq_self (isBesselCompatible_of_kernel_nonzero hψ hK hm)]
    ring
private theorem rank_le_one_iff {C M : Type*} [Field C] [AddCommGroup M] [Module C M] (S : Submodule
  C M) : Module.rank C S ≤ 1 ↔ ∃ v₀, ∀ v ∈ S, ∃ r : C, r • v₀ = v := (@rank_submodule_le_one_iff' C
  M _ _ _ _ S (Module.Free.of_divisionRing C S)).trans (exists_congr fun _ =>
  Submodule.le_span_singleton_iff)
section WhittakerDefs
variable {F C V W : Type*} [Field F] [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W]
  [Module C W] {n : ℕ}
/-- Submodule $\mathrm{Hom}_{N_n(F)}(\pi, \psi_N)$ of Whittaker functionals on $V$. -/
def whittakerSubmodule (π : Representation C (GL (Fin n) F) V) (ψ : AddChar F Cˣ) : Submodule C
  (Module.Dual C V) := ⨅ u : upperUnipotentSubgroup F n, LinearMap.ker
    ({ toFun := fun Λ => Λ.comp (π u.1) - (upperUnipotentChar n ψ u : C) • Λ,
       map_add' := fun _ _ => LinearMap.ext fun _ => by simp [sub_add_sub_comm],
       map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [mul_sub, mul_left_comm] } :
      Module.Dual C V →ₗ[C] Module.Dual C V)
/-- Membership characterization for `whittakerSubmodule`. -/
@[scoped simp] theorem mem_whittakerSubmodule_iff {π : Representation C (GL (Fin n) F) V} {ψ :
  AddChar F Cˣ} {Λ : Module.Dual C V} : Λ ∈ whittakerSubmodule π ψ ↔ ∀ (u : upperUnipotentSubgroup F
  n) (v : V), Λ (π u.1 v) = (upperUnipotentChar n ψ u : C) * Λ v := by
  rw [whittakerSubmodule, Submodule.mem_iInf]
  exact forall_congr' fun u => (LinearMap.mem_ker.trans LinearMap.ext_iff).trans (forall_congr' fun
    v => sub_eq_zero)
/-- The Gelfand-Kazhdan twisted representation $\pi^{\theta}(g) = \pi(\tau_n(g^{-1}))$ on $V$. -/
def gkTwistedRep (π : Representation C (GL (Fin n) F) V) : Representation C (GL (Fin n) F) V :=
  π.comp (gkGLAut F n).toMonoidHom
/-- Twisting $\pi$ by $\theta_n$ identifies $\psi^{-1}$-Whittaker forms with $\psi$-forms. -/
theorem whittakerSubmodule_gkTwistedRep (π : Representation C (GL (Fin n) F) V) (ψ : AddChar F Cˣ) :
  whittakerSubmodule (gkTwistedRep π) (invAddChar ψ) = whittakerSubmodule π ψ := by
  ext Λ
  simp only [mem_whittakerSubmodule_iff]
  refine ⟨fun h u v => ?_, fun h u v => ?_⟩
  · have h1 := (upperUnipotentChar_gkGLAut (invAddChar ψ) u).trans (congr_arg (fun c =>
      upperUnipotentChar n c u) (AddChar.ext_iff.mpr fun x => inv_inv (ψ x)))
    simpa only [show gkTwistedRep π (gkGLAut F n u.1) v = π u.1 v from congr_arg (fun g => π g v)
      (gkGLAut_involutive F n u.1), h1] using h ⟨gkGLAut F n u.1, gkGLAut_mem_upperUnipotent u.2⟩ v
  · have hu' := h ⟨gkGLAut F n u.1, gkGLAut_mem_upperUnipotent u.2⟩ v
    rwa [upperUnipotentChar_gkGLAut ψ u] at hu'
/-- Contragredient transport of Whittaker forms via $\pi^{\theta} \simeq \widetilde{\pi}$. -/
theorem whittaker_dual_of_twisted_equiv {π : Representation C (GL (Fin n) F) V} {πDual :
  Representation C (GL (Fin n) F) W} {ψ : AddChar F Cˣ} (e : V ≃ₗ[C] W) (he : ∀ (g : GL (Fin n) F)
  (v : V), e (gkTwistedRep π g v) = πDual g (e v)) {Λ : Module.Dual C V} (hΛ : Λ ∈
  whittakerSubmodule π ψ) (hne : Λ ≠ 0) : Λ.comp e.symm.toLinearMap ∈ whittakerSubmodule πDual
  (invAddChar ψ) ∧ Λ.comp e.symm.toLinearMap ≠ 0 := by
  refine ⟨mem_whittakerSubmodule_iff.mpr fun u w => ?_,
    fun hz => hne (LinearMap.ext fun v => by simpa using LinearMap.congr_fun hz (e v))⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, show e.symm (πDual u.1 w) = gkTwistedRep π
    u.1 (e.symm w) from e.injective
    (by rw [e.apply_symm_apply, he u.1 (e.symm w), e.apply_symm_apply])]
  exact mem_whittakerSubmodule_iff.mp ((whittakerSubmodule_gkTwistedRep π ψ).symm ▸ hΛ) u (e.symm w)
end WhittakerDefs
/-- Concrete algebraic Bessel pairing between $(\pi, V)$ and $(\widetilde{\pi}, W)$ over $H$. -/
structure BesselPairing (F C V W H : Type*) [Field F] [Field C]
    [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] [Ring H] [Algebra C H] (n : ℕ) where
  /-- Primary representation $(\pi, V)$. -/ rep : Representation C (GL (Fin n) F) V
  /-- Contragredient $(\widetilde{\pi}, W)$. -/ dualRep : Representation C (GL (Fin n) F) W
  /-- Nondegenerate additive character $\psi$. -/ addChar : AddChar F Cˣ
  /-- Bilinear duality pairing $\langle \cdot, \cdot \rangle$. -/ pairing : V →ₗ[C] W →ₗ[C] C
  /-- Gelfand-Kazhdan involution $\theta : H \to H$. -/ heckeInv : H →ₗ[C] H
  /-- Right Hecke action on $W$. -/ rightAct : H → W →ₗ[C] W
  /-- Dual Hecke lift $\beta_{\Lambda}$. -/ heckeLift : Module.Dual C V →ₗ[C] H →ₗ[C] W
  /-- Primal lift $\alpha_{\widetilde{\Lambda}}$. -/ dualHeckeLift : Module.Dual C W →ₗ[C] H →ₗ[C] V
section BesselLaws
variable {F C V W H : Type*} [Field F] [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W]
  [Module C W] [Ring H] [Algebra C H] {n : ℕ}
/-- Gelfand-Kazhdan Bessel convolution symmetry and Hecke equivariance laws on `BesselPairing`. -/
def IsBesselSymmetricPairing (P : BesselPairing F C V W H n) : Prop := P.addChar ≠ 1 ∧ (∀ f : H,
  P.heckeInv (P.heckeInv f) = f) ∧ (∀ (Λ : Module.Dual C V) (f h : H), P.heckeLift Λ (f * h) =
  P.rightAct h (P.heckeLift Λ f)) ∧ ∀ (Λ : Module.Dual C V) (ΛDual : Module.Dual C W) (f₁ f₂ : H), Λ
  ∈ whittakerSubmodule P.rep P.addChar → ΛDual ∈ whittakerSubmodule P.dualRep (invAddChar P.addChar)
  → P.pairing (P.dualHeckeLift ΛDual f₂) (P.heckeLift Λ f₁) = P.pairing (P.dualHeckeLift ΛDual
  (P.heckeInv f₁)) (P.heckeLift Λ (P.heckeInv f₂))
/-- Nondegeneracy laws for the contragredient pairing and Hecke lift on `BesselPairing`. -/
def IsNondegenBesselPairing (P : BesselPairing F C V W H n) : Prop := Function.Injective P.heckeLift
  ∧ (∀ v : V, v ≠ 0 → ∃ w : W, P.pairing v w ≠ 0) ∧ ∀ w : W, w ≠ 0 → ∃ v : V, P.pairing v w ≠ 0
/-- Irreducibility and Schur endomorphism scalar law on `BesselPairing`. -/
def IsIrreducibleSchurPairing (P : BesselPairing F C V W H n) : Prop := (∀ Λ ∈ whittakerSubmodule
  P.rep P.addChar, Λ ≠ 0 → Function.Surjective (P.heckeLift Λ)) ∧ (∀ ΛDual ∈ whittakerSubmodule
  P.dualRep (invAddChar P.addChar), ΛDual ≠ 0 → Function.Surjective (P.dualHeckeLift ΛDual)) ∧ ∀ T :
  W →ₗ[C] W, (∀ (h : H) (w : W), T (P.rightAct h w) = P.rightAct h (T w)) → ∃ c : C, ∀ w : W, T w =
  c • w
/-- Gelfand-Kazhdan (1975, Thm. 2) and Bernstein-Zelevinsky (1976, Thm. 4.9) proportionality. -/
theorem gelfand_kazhdan_whittaker_unique {P : BesselPairing F C V W H n} (hsym :
  IsBesselSymmetricPairing P) (hnd : IsNondegenBesselPairing P) (hirr : IsIrreducibleSchurPairing P)
  {ΛDual : Module.Dual C W} (hΛDual : ΛDual ∈ whittakerSubmodule P.dualRep (invAddChar P.addChar))
  (hΛDual_ne : ΛDual ≠ 0) {Λ₁ Λ₂ : Module.Dual C V} (hΛ₁ : Λ₁ ∈ whittakerSubmodule P.rep P.addChar)
  (hΛ₁_ne : Λ₁ ≠ 0) (hΛ₂ : Λ₂ ∈ whittakerSubmodule P.rep P.addChar) : ∃! c : C, Λ₂ = c • Λ₁ := by
  have hsurj₁ : Function.Surjective (P.heckeLift Λ₁) := hirr.1 Λ₁ hΛ₁ hΛ₁_ne
  have hker_le : LinearMap.ker (P.heckeLift Λ₁) ≤ LinearMap.ker (P.heckeLift Λ₂) := fun f₁ hf₁ => by
    rw [LinearMap.mem_ker] at hf₁ ⊢
    have hv₁_zero : P.dualHeckeLift ΛDual (P.heckeInv f₁) = 0 := by_contra fun hv₁_ne => by
      obtain ⟨w, hw⟩ := hnd.2.1 _ hv₁_ne
      obtain ⟨f₂, rfl⟩ := hsurj₁ w
      exact hw (by simpa [hf₁, hsym.2.1 f₂] using
        (hsym.2.2.2 Λ₁ ΛDual f₁ (P.heckeInv f₂) hΛ₁ hΛDual).symm)
    refine by_contra fun hw₂_ne => ?_
    obtain ⟨v, hv⟩ := hnd.2.2 _ hw₂_ne
    obtain ⟨g₂, rfl⟩ := hirr.2.1 ΛDual hΛDual hΛDual_ne v
    exact hv (by simpa [hv₁_zero] using hsym.2.2.2 Λ₂ ΛDual f₁ g₂ hΛ₂ hΛDual)
  let T : W →ₗ[C] W := (Submodule.liftQ (LinearMap.ker (P.heckeLift Λ₁)) (P.heckeLift Λ₂)
    hker_le).comp (LinearMap.quotKerEquivOfSurjective (P.heckeLift Λ₁) hsurj₁).symm.toLinearMap
  have hT_eval : ∀ f : H, T (P.heckeLift Λ₁ f) = P.heckeLift Λ₂ f := fun f => by simp [T]
  obtain ⟨c, hc⟩ := hirr.2.2 T fun h w => by
    obtain ⟨f, rfl⟩ := hsurj₁ w
    rw [← hsym.2.2.1 Λ₁ f h, hT_eval (f * h), hsym.2.2.1 Λ₂ f h, hT_eval f]
  have hΛ₂_eq : Λ₂ = c • Λ₁ := hnd.1 (LinearMap.ext fun f => by
    rw [map_smul, LinearMap.smul_apply, ← hc (P.heckeLift Λ₁ f), hT_eval f])
  refine ⟨c, hΛ₂_eq, fun c' hc' => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : V, Λ₁ v ≠ 0 := by_contra fun hall => hΛ₁_ne (LinearMap.ext fun x =>
    not_not.mp (not_exists.mp hall x))
  exact mul_right_cancel₀ hv
    (by simpa [smul_eq_mul] using LinearMap.congr_fun (hc'.symm.trans hΛ₂_eq) v)
/-- Unconditional Whittaker multiplicity at most one from $\pi^{\theta} \simeq \widetilde{\pi}$. -/
theorem whittaker_rank_le_one_of_twisted {P : BesselPairing F C V W H n} (hsym :
  IsBesselSymmetricPairing P) (hnd : IsNondegenBesselPairing P) (hirr : IsIrreducibleSchurPairing P)
  (e : V ≃ₗ[C] W) (he : ∀ (g : GL (Fin n) F) (v : V), e (gkTwistedRep P.rep g v) = P.dualRep g (e
  v)) : Module.rank C (whittakerSubmodule P.rep P.addChar) ≤ 1 := by
  rw [rank_le_one_iff]
  by_cases hex : ∃ Λ₁ ∈ whittakerSubmodule P.rep P.addChar, Λ₁ ≠ 0
  · obtain ⟨Λ₁, hΛ₁, hΛ₁_ne⟩ := hex
    obtain ⟨hDual_mem, hDual_ne⟩ := whittaker_dual_of_twisted_equiv e he hΛ₁ hΛ₁_ne
    exact ⟨Λ₁, fun Λ₂ hΛ₂ =>
      let ⟨c, hc, _⟩ := gelfand_kazhdan_whittaker_unique hsym hnd hirr hDual_mem hDual_ne hΛ₁ hΛ₁_ne
        hΛ₂
      ⟨c, hc.symm⟩⟩
  · push Not at hex
    exact ⟨0, fun Λ hΛ => ⟨0, by rw [zero_smul, hex Λ hΛ]⟩⟩
end BesselLaws
/-- Valued local field determinant valuation invariance and Whittaker multiplicity one. -/
theorem whittaker_rank_le_one_valued (F Γ₀ : Type*) {C V W H : Type*} [Field F]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued F Γ₀] [Field C] [AddCommGroup V] [Module C V]
  [AddCommGroup W] [Module C W] [Ring H] [Algebra C H] {n : ℕ} (hn : 1 ≤ n) {P : BesselPairing F C V
  W H n} (hsym : IsBesselSymmetricPairing P) (hnd : IsNondegenBesselPairing P) (hirr :
  IsIrreducibleSchurPairing P) (e : V ≃ₗ[C] W) (he : ∀ (g : GL (Fin n) F) (v : V), e (gkTwistedRep
  P.rep g v) = P.dualRep g (e v)) : 1 ≤ n ∧ (∀ g : GL (Fin n) F, Valued.v (gkGLAntiInv g).val.det =
  Valued.v g.val.det) ∧ Module.rank C (whittakerSubmodule P.rep P.addChar) ≤ 1 := ⟨hn, fun g =>
  congr_arg Valued.v (det_gkMatInvolution g.val), whittaker_rank_le_one_of_twisted hsym hnd hirr e
  he⟩
/-- Gelfand-Kazhdan linear involution $f \mapsto (g \mapsto f(\tau_n(g)))$ on `MonoidAlgebra`. -/
noncomputable def gkHeckeInv (F C : Type*) [Field F] [Field C] (n : ℕ) : MonoidAlgebra C (GL (Fin n)
  F) →ₗ[C] MonoidAlgebra C (GL (Fin n) F) := (MulOpposite.opLinearEquiv C).symm.toLinearMap.comp
  (MonoidAlgebra.lift C (MonoidAlgebra C (GL (Fin n) F))ᵐᵒᵖ (GL (Fin n) F)
      { toFun := fun g => MulOpposite.op (MonoidAlgebra.single (gkGLAntiInv g) 1),
        map_one' := by
          exact congr_arg (fun g => MulOpposite.op (MonoidAlgebra.single g 1)) (Units.ext
            (gkMatInv_one F n)),
        map_mul' := fun g h => by
          rw [gkGLAntiInv_mul, ← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul]
      }).toLinearMap
/-- Action of `gkHeckeInv` on a point mass `MonoidAlgebra.single g c`. -/
@[scoped simp] theorem gkHeckeInv_single {F C : Type*} [Field F] [Field C] {n : ℕ} (g : GL (Fin n)
  F) (c : C) : gkHeckeInv F C n (MonoidAlgebra.single g c) = MonoidAlgebra.single (gkGLAntiInv g) c
  := by simp [gkHeckeInv]
/-- `gkHeckeInv` is an involution on `MonoidAlgebra C (GL (Fin n) F)`. -/
theorem gkHeckeInv_involutive {F C : Type*} [Field F] [Field C] {n : ℕ} (f : MonoidAlgebra C (GL
  (Fin n) F)) : gkHeckeInv F C n (gkHeckeInv F C n f) = f := LinearMap.congr_fun (show (gkHeckeInv F
  C n).comp (gkHeckeInv F C n) = LinearMap.id from MonoidAlgebra.lhom_ext' fun _ => LinearMap.ext
  fun _ => (by simp)) f
/-- Concrete `BesselPairing` attached to a finite-basis representation $(\pi, V)$. -/
noncomputable def besselPairingOfBasis {F C V ι : Type*} [Field F] [Field C] [AddCommGroup V]
  [Module C V] [Fintype ι] {n : ℕ} (b : Module.Basis ι C V) (π : Representation C (GL (Fin n) F) V)
  (ψ : AddChar F Cˣ) (scale : Cˣ) : BesselPairing F C V (Module.Dual C V) (MonoidAlgebra C (GL (Fin
  n) F)) n :=
  let L := MonoidAlgebra.lift C (V →ₗ[C] V) (GL (Fin n) F) π
  { rep := π, dualRep := π.dual, addChar := ψ, heckeInv := gkHeckeInv F C n
    pairing := {
      toFun := fun v => (scale : C) • LinearMap.applyₗ v, map_add' := fun _ _ =>
        LinearMap.ext fun _ => by simp
      map_smul' := fun r _ => LinearMap.ext fun _ => by simp [mul_left_comm _ r] }
    rightAct := fun h => {
      toFun := fun ξ => ξ.comp (L h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    heckeLift := {
      toFun := fun Λ => {
        toFun := fun f => Λ.comp (L f), map_add' := fun _ _ => LinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    dualHeckeLift := {
      toFun := fun ΛDual => {
        toFun := fun f => L f (∑ i : ι, ΛDual (b.coord i) • b i)
        map_add' := fun _ _ => by rw [map_add, LinearMap.add_apply]
        map_smul' := fun _ _ => by
          rw [map_smul, LinearMap.smul_apply]
          rfl }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_smul, sum_add_distrib, map_add]
      map_smul' := fun r _ => LinearMap.ext fun _ => by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        rw [← map_smul, smul_sum]
        exact congr_arg _ (sum_congr rfl fun _ _ => by rw [smul_smul, smul_eq_mul, mul_comm]) } }
/-- Unconditional Bessel convolution symmetry for `besselPairingOfBasis` when $\psi \ne 1$. -/
theorem isBesselSymmetric_of_basis {F C V ι : Type*} [Field F] [Field C] [AddCommGroup V] [Module C
  V] [Fintype ι] {n : ℕ} (b : Module.Basis ι C V) (π : Representation C (GL (Fin n) F) V) {ψ :
  AddChar F Cˣ} (hψ : ψ ≠ 1) (scale : Cˣ) : IsBesselSymmetricPairing (besselPairingOfBasis b π ψ
  scale) := by
  let L := MonoidAlgebra.lift C (V →ₗ[C] V) (GL (Fin n) F) π
  refine ⟨hψ, fun f => gkHeckeInv_involutive f, fun Λ f h => LinearMap.ext fun v => congr_arg Λ
    (LinearMap.congr_fun (map_mul L f h) v), fun Λ ΛDual f₁ f₂ hΛ hΛDual => ?_⟩
  let v₀ : V := ∑ i : ι, ΛDual (b.coord i) • b i
  have hev : ∀ ξ : Module.Dual C V, ξ v₀ = ΛDual ξ := fun ξ => by
    have hξ_sum : ξ = ∑ i : ι, ξ (b i) • b.coord i := LinearMap.ext fun x => by
      change ξ x = LinearMap.applyₗ x (∑ i : ι, ξ (b i) • b.coord i)
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum]
      exact sum_congr rfl fun i _ => by
        simp only [map_smul, LinearMap.applyₗ_apply_apply, Module.Basis.coord_apply, smul_eq_mul,
          mul_comm]
    conv_rhs => rw [hξ_sum]
    simp only [v₀, map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hun : ∀ u : upperUnipotentSubgroup F n, π u.1 v₀ = (upperUnipotentChar n ψ u : C) • v₀ := fun
    u => b.ext_elem fun i => by
    have hΛDual' : ΛDual ∈ whittakerSubmodule π.dual (invAddChar ψ) := hΛDual
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, show b.repr (π u.1 v₀) i = (π.dual u⁻¹.1 (b.coord
      i)) v₀ from rfl, hev, mem_whittakerSubmodule_iff.mp hΛDual' u⁻¹ (b.coord i), ← hev,
      Module.Basis.coord_apply, show upperUnipotentChar n (invAddChar ψ) u⁻¹ = upperUnipotentChar n
      ψ u by simp [map_inv, invAddChar]]
  have hΛ' : Λ ∈ whittakerSubmodule π ψ := hΛ
  have hK : IsBiEquivariantKernel ψ (fun g => Λ (π g v₀)) := fun u₁ u₂ g => by
    have hm : π (u₁.1 * g * u₂.1) v₀ = π u₁.1 (π g (π u₂.1 v₀)) := by simp [map_mul]
    change Λ (π (u₁.1 * g * u₂.1) v₀) = _
    rw [hm, hun u₂, map_smul, map_smul, map_smul, mem_whittakerSubmodule_iff.mp hΛ' u₁ (π g v₀),
      smul_eq_mul]
    ring
  induction f₁ using MonoidAlgebra.induction_on with
  | of g₁ => induction f₂ using MonoidAlgebra.induction_on with
    | of g₂ =>
      dsimp only [besselPairingOfBasis]
      simp only [MonoidAlgebra.of_apply, gkHeckeInv_single, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, LinearMap.comp_apply,
        MonoidAlgebra.lift_single, one_smul]
      change (scale : C) • Λ (π g₁ (π g₂ v₀)) = (scale : C) • Λ (π (gkGLAntiInv g₂) (π (gkGLAntiInv
        g₁) v₀))
      have hm₁ : π g₁ (π g₂ v₀) = π (g₁ * g₂) v₀ := by simp [map_mul]
      have hm₂ : π (gkGLAntiInv g₂) (π (gkGLAntiInv g₁) v₀) = π (gkGLAntiInv (g₁ * g₂)) v₀ := by
        simp [gkGLAntiInv_mul, map_mul]
      rw [hm₁, hm₂, biEquivariant_gkGLAntiInv_eq hψ hK (g₁ * g₂)]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
/-- Local unramified spherical Whittaker factor at a place with residue cardinality `resCard`. -/
structure SphericalWhittakerFactor (F C V : Type*) [Field F] [Field C]
    [AddCommGroup V] [Module C V] (n : ℕ) where
  /-- Residue field cardinality $q_v$. -/ resCard : ℕ
  /-- Local smooth representation $\pi_v$. -/ localRep : Representation C (GL (Fin n) F) V
  /-- Local additive character $\psi_v$. -/ localChar : AddChar F Cˣ
  /-- Spherical vector $v_v^{\circ}$. -/ sphericalVec : V
  /-- Normalized Whittaker functional $\Lambda_v^{\circ}$. -/ normFunctional : Module.Dual C V
/-- Normalization and local Whittaker uniqueness predicate on `SphericalWhittakerFactor`. -/
def IsNormalizedSphericalFactor {F C V : Type*} [Field F] [Field C] [AddCommGroup V] [Module C V] {n
  : ℕ} (S : SphericalWhittakerFactor F C V n) : Prop := 2 ≤ S.resCard ∧ S.normFunctional ∈
  whittakerSubmodule S.localRep S.localChar ∧ S.normFunctional S.sphericalVec = 1 ∧ Module.rank C
  (whittakerSubmodule S.localRep S.localChar) ≤ 1
/-- Normalized local spherical Whittaker function $W_v^{\circ}(g)$ at a place. -/
def localSphericalWhittaker {F C V : Type*} [Field F] [Field C] [AddCommGroup V] [Module C V] {n :
  ℕ} (S : SphericalWhittakerFactor F C V n) (g : GL (Fin n) F) : C := S.normFunctional (S.localRep g
  S.sphericalVec)
/-- Global Euler product factorization of Whittaker coefficients across finite supersets. -/
theorem euler_whittaker_factorization {ι C : Type*} [DecidableEq ι] [Field C] [CharZero C] {F : ι →
  Type*} [∀ v, Field (F v)] {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module C (V v)] {n : ℕ}
  (fam : ∀ v : ι, SphericalWhittakerFactor (F v) C (V v) n) (hfam : ∀ v : ι,
  IsNormalizedSphericalFactor (fam v)) (S₀ : Finset ι) (W : ((v : ι) → V v) → C) (hslice : ∀ (x : (v
  : ι) → V v) (v : ι), ∃ Λ ∈ whittakerSubmodule (fam v).localRep (fam v).localChar, ∀ w : V v, W
  (Function.update x v w) = Λ w) : (∀ v : ι, 2 ≤ (fam v).resCard) ∧ ∃! c : C, ∀ (T : Finset ι), S₀ ⊆
  T → ∀ ξ : (v : ι) → GL (Fin n) (F v), (∀ v, v ∉ T → ξ v = 1) → W (fun v => (fam v).localRep (ξ v)
  (fam v).sphericalVec) = c * ∏ v ∈ T, localSphericalWhittaker (fam v) (ξ v) := by
  refine ⟨fun v => (hfam v).1, ?_⟩
  let x₀ : (v : ι) → V v := fun v => (fam v).sphericalVec
  have hprod : ∀ (A : Finset ι) (ξ : (v : ι) → GL (Fin n) (F v)), W (fun v => if v ∈ A then (fam
    v).localRep (ξ v) (fam v).sphericalVec else x₀ v) = W x₀ * ∏ v ∈ A, localSphericalWhittaker (fam
    v) (ξ v) := fun A ξ => by
    induction A using Finset.induction_on with
    | empty => simp only [notMem_empty, ↓reduceIte, prod_empty, mul_one]
    | insert a s ha ih =>
      let vS : (v : ι) → V v := fun v => if v ∈ s then (fam v).localRep (ξ v) (fam v).sphericalVec
        else x₀ v
      obtain ⟨Λ, hΛ_mem, hΛe⟩ := hslice vS a
      obtain ⟨g₀, hg₀⟩ := (rank_le_one_iff _).mp (hfam a).2.2.2
      obtain ⟨c₀, hc₀⟩ := hg₀ (fam a).normFunctional (hfam a).2.1
      obtain ⟨c₁, hc₁⟩ := hg₀ Λ hΛ_mem
      have hc₀_ne : c₀ ≠ 0 := fun hz => zero_ne_one
        (by rw [← (hfam a).2.2.1, ← hc₀, hz, zero_smul, LinearMap.zero_apply] : (0 : C) = 1)
      have hΛp : ∀ w : V a, Λ w = (c₁ * c₀⁻¹) * (fam a).normFunctional w := fun w => by
        rw [← hc₁, show g₀ = c₀⁻¹ • (fam a).normFunctional by
          rw [← hc₀, inv_smul_smul₀ hc₀_ne], smul_smul, LinearMap.smul_apply, smul_eq_mul]
      have hu₀ : Function.update vS a (fam a).sphericalVec = vS := funext fun v => by
        rcases eq_or_ne v a with rfl | hva
        · simp [vS, ha, x₀]
        · simp [Function.update, hva]
      have hev := hΛe (fam a).sphericalVec
      rw [hu₀, hΛp, (hfam a).2.2.1, mul_one] at hev
      have hu₁ : (fun v => if v ∈ insert a s then (fam v).localRep (ξ v) (fam v).sphericalVec else
        x₀ v) = Function.update vS a ((fam a).localRep (ξ a) (fam a).sphericalVec) := funext fun v
        => by
          rcases eq_or_ne v a with rfl | hva
          · simp
          · simp [Function.update, hva, vS]
      rw [hu₁, hΛe, hΛp, ← hev, ih, prod_insert ha, localSphericalWhittaker]
      ring
  refine ⟨W x₀, fun T _ ξ hsupp => ?_, fun c' hc' => ?_⟩
  · rw [show (fun v => (fam v).localRep (ξ v) (fam v).sphericalVec) = fun v => if v ∈ T then (fam
      v).localRep (ξ v) (fam v).sphericalVec else x₀ v from
        funext fun v => if hv : v ∈ T then by simp [hv] else by simp [hv, hsupp v hv, x₀],
      hprod T ξ]
  · simpa [x₀, localSphericalWhittaker, fun v => (hfam v).2.2.1] using (hc' S₀ Subset.rfl (fun _ =>
      1) (fun _ _ => rfl)).symm
/-- Nontrivial additive character $\psi_2 : \mathbb{F}_2 \to \mathbb{Q}^{\times}$. -/
def zmod2AddChar : AddChar (ZMod 2) ℚˣ :=
  ⟨fun x => if x = 0 then 1 else Units.mk0 (-1) (by norm_num), rfl, fun x y => if hx : x = 0 then by
    simp [hx] else if hy : y = 0 then by simp [hy] else by
      rcases (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) x hx with rfl
      rcases (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) y hy with rfl
      exact Units.ext (by simp [show (1 + 1 : ZMod 2) = 0 from rfl])⟩
private theorem ψ2_one : (zmod2AddChar 1 : ℚ) = -1 := rfl
/-- Nondegeneracy of `zmod2AddChar` and unitriangularity of $E_{0, 1}(1)$ over $\mathbb{F}_2$. -/
theorem zmod2AddChar_ne_one : zmod2AddChar ≠ 1 ∧ IsUpperUnitriangular (rootUnipGL (0 : Fin 2) 1
  (by decide) (1 : ZMod 2)).val := ⟨fun h => absurd (congr_arg Units.val (AddChar.ext_iff.mp h 1))
  (by norm_num [ψ2_one]), rootUnipGL_mem_upperUnipotent 0 1 (by decide) 1⟩
/-- Concrete Steinberg representation of $\mathrm{GL}_2(\mathbb{F}_2)$ on $\mathbb{Q}^2$. -/
def steinbergGL2F2 : Representation ℚ (GL (Fin 2) (ZMod 2)) (ℚ × ℚ) where
  toFun g :=
    let b : ZMod 2 → ℤ := fun x => if x = 0 then 0 else 1
    let u := g⁻¹.val.mulVec ![1, 0]
    let w := g⁻¹.val.mulVec ![0, 1]
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![b (u 0) * (1 - 2 * b (u 1)), b (u 1) * (1 - 2
      * b (u 0))], ![b (w 0) * (1 - 2 * b (w 1)), b (w 1) * (1 - 2 * b (w 0))]]
    let f1 := (M 0 0 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (M 0 1 : ℚ) • LinearMap.snd ℚ ℚ ℚ
    let f2 := (M 1 0 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (M 1 1 : ℚ) • LinearMap.snd ℚ ℚ ℚ
    { toFun := fun p => (f1 p, f2 p),
      map_add' := fun x y => Prod.ext (f1.map_add x y) (f2.map_add x y),
      map_smul' := fun r x => Prod.ext (f1.map_smul r x) (f2.map_smul r x) }
  map_one' := LinearMap.ext fun p => by
    let stM : GL (Fin 2) (ZMod 2) → Matrix (Fin 2) (Fin 2) ℤ := fun x =>
      let b : ZMod 2 → ℤ := fun z => if z = 0 then 0 else 1
      let u := x⁻¹.val.mulVec ![1, 0]
      let w := x⁻¹.val.mulVec ![0, 1]
      Matrix.of ![![b (u 0) * (1 - 2 * b (u 1)), b (u 1) * (1 - 2 * b (u 0))],
        ![b (w 0) * (1 - 2 * b (w 1)), b (w 1) * (1 - 2 * b (w 0))]]
    have hone : stM 1 = 1 := by decide
    change ((stM 1 0 0 : ℚ) * p.1 + (stM 1 0 1 : ℚ) * p.2,
      (stM 1 1 0 : ℚ) * p.1 + (stM 1 1 1 : ℚ) * p.2) = p
    simp [hone]
  map_mul' g h := LinearMap.ext fun p => by
    let stM : GL (Fin 2) (ZMod 2) → Matrix (Fin 2) (Fin 2) ℤ := fun x =>
      let b : ZMod 2 → ℤ := fun z => if z = 0 then 0 else 1
      let u := x⁻¹.val.mulVec ![1, 0]
      let w := x⁻¹.val.mulVec ![0, 1]
      Matrix.of ![![b (u 0) * (1 - 2 * b (u 1)), b (u 1) * (1 - 2 * b (u 0))],
        ![b (w 0) * (1 - 2 * b (w 1)), b (w 1) * (1 - 2 * b (w 0))]]
    have hmul : ∀ x y : GL (Fin 2) (ZMod 2), stM (x * y) = stM x * stM y := by decide
    let q : ℚ × ℚ := ((stM h 0 0 : ℚ) * p.1 + (stM h 0 1 : ℚ) * p.2,
      (stM h 1 0 : ℚ) * p.1 + (stM h 1 1 : ℚ) * p.2)
    have hrow : ∀ i : Fin 2, (stM (g * h) i 0 : ℚ) * p.1 + (stM (g * h) i 1 : ℚ) * p.2 =
      (stM g i 0 : ℚ) * q.1 + (stM g i 1 : ℚ) * q.2 := fun i => by
      rw [hmul g h]
      simp only [q, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
      ring
    exact Prod.ext (hrow 0) (hrow 1)
/-- Normalized Whittaker functional $\Lambda_0(p) = p_1 + 2 p_2$ on `steinbergGL2F2`. -/
def steinbergWhittakerF2 : Module.Dual ℚ (ℚ × ℚ) := .fst ℚ ℚ ℚ + (2 : ℚ) • .snd ℚ ℚ ℚ
/-- Standard coordinate basis of $\mathbb{Q} \times \mathbb{Q}$ indexed by `Fin 2`. -/
noncomputable def prodBasisQ2 : Module.Basis (Fin 2) ℚ (ℚ × ℚ) := Module.Basis.ofEquivFun ⟨⟨⟨fun p i
  => if i = 0 then p.1 else p.2, fun _ _ => funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩, fun _ _ =>
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩, fun f => (f 0, f 1), fun _ => rfl, fun _ => funext
  (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
private theorem basisQ2_ev : prodBasisQ2 0 = (1, 0) ∧ prodBasisQ2 1 = (0, 1) ∧ prodBasisQ2.coord 0 =
  LinearMap.fst ℚ ℚ ℚ ∧ prodBasisQ2.coord 1 = LinearMap.snd ℚ ℚ ℚ := ⟨(by simp [prodBasisQ2]),
  (by simp [prodBasisQ2]), LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
/-- Primary closed ground `BesselPairing` for `steinbergGL2F2` over $\mathbb{Q}$. -/
noncomputable def gl2F2SteinbergPairing : BesselPairing (ZMod 2) ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ))
  (MonoidAlgebra ℚ (GL (Fin 2) (ZMod 2))) 2 := besselPairingOfBasis prodBasisQ2 steinbergGL2F2
  zmod2AddChar 1
/-- Distinct twisted-scaled closed ground `BesselPairing` over $\mathbb{Q}$. -/
noncomputable def gl2F2TwistedPairing : BesselPairing (ZMod 2) ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ))
  (MonoidAlgebra ℚ (GL (Fin 2) (ZMod 2))) 2 := besselPairingOfBasis prodBasisQ2 (gkTwistedRep
  steinbergGL2F2) zmod2AddChar (Units.mk0 2 (by norm_num))
/-- `Nontrivial` instance on ground `BesselPairing` realizations over $\mathbb{F}_2$. -/
scoped instance instNontrivialBesselPairing : Nontrivial (BesselPairing (ZMod 2) ℚ (ℚ × ℚ)
  (Module.Dual ℚ (ℚ × ℚ)) (MonoidAlgebra ℚ (GL (Fin 2) (ZMod 2))) 2) := ⟨⟨gl2F2SteinbergPairing,
  gl2F2TwistedPairing, fun h => by
    have hp := congr_arg (fun P => P.pairing (1, 0) (LinearMap.fst ℚ ℚ ℚ)) h
    norm_num [gl2F2SteinbergPairing, gl2F2TwistedPairing, besselPairingOfBasis] at hp⟩⟩
private theorem stGen_ev (p : ℚ × ℚ) : steinbergGL2F2 (rootUnipGL 0 1 (by decide) 1) p = (p.1, -(p.1
  + p.2)) ∧ steinbergGL2F2 (longWeylGL (ZMod 2) 2) p = (p.2, p.1) := by
  let stM : GL (Fin 2) (ZMod 2) → Matrix (Fin 2) (Fin 2) ℤ := fun x =>
    let b : ZMod 2 → ℤ := fun z => if z = 0 then 0 else 1
    let u := x⁻¹.val.mulVec ![1, 0]
    let w := x⁻¹.val.mulVec ![0, 1]
    Matrix.of ![![b (u 0) * (1 - 2 * b (u 1)), b (u 1) * (1 - 2 * b (u 0))],
      ![b (w 0) * (1 - 2 * b (w 1)), b (w 1) * (1 - 2 * b (w 0))]]
  let stA : Matrix (Fin 2) (Fin 2) ℤ → ℚ × ℚ → ℚ × ℚ := fun M q =>
    ((M 0 0 : ℚ) * q.1 + (M 0 1 : ℚ) * q.2, (M 1 0 : ℚ) * q.1 + (M 1 1 : ℚ) * q.2)
  change stA (stM (rootUnipGL 0 1 (by decide) 1)) p = _ ∧ stA (stM (longWeylGL (ZMod 2) 2)) p = _
  rw [show stM (rootUnipGL 0 1 (by decide) 1) = Matrix.of ![![1, 0], ![-1, -1]] by decide,
    show stM (longWeylGL (ZMod 2) 2) = Matrix.of ![![0, 1], ![1, 0]] by decide]
  exact ⟨Prod.ext (by simp [stA]) (by
    simp only [stA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_one]
    ring), Prod.ext (by simp [stA]) (by simp [stA])⟩
private theorem unipF2_cases (u : upperUnipotentSubgroup (ZMod 2) 2) : u = 1 ∨ u = ⟨rootUnipGL 0 1
  (by decide) 1, rootUnipGL_mem_upperUnipotent 0 1 (by decide) 1⟩ :=
  ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u.1.val 0 1)).imp (fun ht => Subtype.ext (Units.ext
  (Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨u.2.1 0, ht⟩, Fin.forall_fin_two.mpr
  ⟨u.2.2 1 0 (by decide), u.2.1 1⟩⟩)))) (fun ht => Subtype.ext (Units.ext (Matrix.ext
  (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨u.2.1 0, ht⟩, Fin.forall_fin_two.mpr ⟨u.2.2 1 0
  (by decide), u.2.1 1⟩⟩))))
/-- `steinbergWhittakerF2` belongs to the Whittaker submodule of `steinbergGL2F2`. -/
theorem steinbergWhittakerF2_mem :
    steinbergWhittakerF2 ∈ whittakerSubmodule steinbergGL2F2 zmod2AddChar :=
  mem_whittakerSubmodule_iff.mpr fun u p => (unipF2_cases u).elim (fun h => by simp [h]) fun h => by
      rw [h, (stGen_ev p).1]
      simp only [upperUnipotentChar_apply,
        show superdiagSum (rootUnipGL (0 : Fin 2) 1 (by decide) (1 : ZMod 2)).val = 1 by decide,
        ψ2_one, steinbergWhittakerF2, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
      ring
/-- Bessel symmetry, nondegeneracy, Schur law, and rank $\le 1$ on `gl2F2SteinbergPairing`. -/
theorem gl2F2Steinberg_bessel_laws : IsBesselSymmetricPairing gl2F2SteinbergPairing ∧
  IsNondegenBesselPairing gl2F2SteinbergPairing ∧ IsIrreducibleSchurPairing gl2F2SteinbergPairing ∧
  Module.rank ℚ (whittakerSubmodule steinbergGL2F2 zmod2AddChar) ≤ 1 := by
  let e₀ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ
  let e₁ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.snd ℚ ℚ ℚ
  let P₀ := besselPairingOfBasis prodBasisQ2 steinbergGL2F2 zmod2AddChar 1
  have hnd : IsNondegenBesselPairing gl2F2SteinbergPairing := ⟨fun _ _ h => LinearMap.ext fun p =>
        (by simpa [gl2F2SteinbergPairing, besselPairingOfBasis] using
          LinearMap.congr_fun (LinearMap.congr_fun h 1) p),
      fun p hp => if hp1 : p.1 = 0 then
        ⟨e₁, (by simpa [gl2F2SteinbergPairing, besselPairingOfBasis, e₁] using
          fun h2 => hp (Prod.ext hp1 h2))⟩
      else ⟨e₀, (by simpa [gl2F2SteinbergPairing, besselPairingOfBasis, e₀] using hp1)⟩,
      fun w hw => by_contra fun hall => hw (LinearMap.ext fun p =>
        (by simpa [gl2F2SteinbergPairing, besselPairingOfBasis] using
          not_not.mp (not_exists.mp hall p)))⟩
  let u₁ : GL (Fin 2) (ZMod 2) := rootUnipGL 0 1 (by decide) 1
  let uSub : upperUnipotentSubgroup (ZMod 2) 2 := ⟨u₁, rootUnipGL_mem_upperUnipotent _ _ _ 1⟩
  let w₂ : GL (Fin 2) (ZMod 2) := longWeylGL (ZMod 2) 2
  have hu₁_sd : superdiagSum u₁.val = 1 := by decide
  have hlin : ∀ (ξ : Module.Dual ℚ (ℚ × ℚ)) (p : ℚ × ℚ), ξ p = p.1 * ξ (1, 0) + p.2 * ξ (0, 1) :=
    fun ξ p => by
      conv_lhs => rw [show p = p.1 • (1, 0) + p.2 • (0, 1) from Prod.ext (by simp) (by simp)]
      simp only [map_add, map_smul, smul_eq_mul]
  have hξ_d : ∀ ξ : Module.Dual ℚ (ℚ × ℚ), ξ = ξ (1, 0) • e₀ + ξ (0, 1) • e₁ :=
    fun ξ => LinearMap.ext fun p => by simpa [e₀, e₁, mul_comm] using hlin ξ p
  have hwh_eq : ∀ Λ ∈ whittakerSubmodule steinbergGL2F2 zmod2AddChar, Λ = Λ (1, 0) •
    steinbergWhittakerF2 := fun Λ hΛ => LinearMap.ext fun p => by
    have hu_eq := mem_whittakerSubmodule_iff.mp hΛ uSub (1, 0)
    rw [show uSub.1 = rootUnipGL 0 1 (by decide) 1 from rfl, (stGen_ev (1, 0)).1, show ((1 : ℚ),
      -((1 : ℚ) + 0)) = (1, 0) - (0, 1) from Prod.ext (by norm_num) (by norm_num), map_sub] at hu_eq
    simp only [upperUnipotentChar_apply, uSub, hu₁_sd, ψ2_one] at hu_eq
    simp only [hlin Λ p, show Λ (0, 1) = 2 * Λ (1, 0) by linarith, LinearMap.smul_apply,
      steinbergWhittakerF2, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      smul_eq_mul]
    ring
  refine ⟨isBesselSymmetric_of_basis prodBasisQ2 steinbergGL2F2 zmod2AddChar_ne_one.1 1, hnd, ?_,
    (rank_le_one_iff _).mpr ⟨steinbergWhittakerF2, fun Λ hΛ => ⟨Λ (1, 0), (hwh_eq Λ hΛ).symm⟩⟩⟩
  change IsIrreducibleSchurPairing P₀
  have hr_s : ∀ (g : GL (Fin 2) (ZMod 2)) (ξ : Module.Dual ℚ (ℚ × ℚ)), P₀.rightAct
    (MonoidAlgebra.single g 1) ξ = ξ.comp (steinbergGL2F2 g) :=
    fun _ _ => LinearMap.ext fun _ => by simp [P₀, besselPairingOfBasis]
  refine ⟨fun Λ hΛ hne ξ => ?_, fun ΛDual hΛD hne y => ?_, fun T hT => ?_⟩
  · have hα_ne : Λ (1, 0) ≠ 0 := fun h0 => hne (by rw [hwh_eq Λ hΛ, h0, zero_smul])
    have hα : Λ (1, 0) * (Λ (1, 0))⁻¹ = 1 := mul_inv_cancel₀ hα_ne
    let β : ℚ := (Λ (1, 0))⁻¹ / 3
    refine ⟨MonoidAlgebra.single 1 ((2 * ξ (0, 1) - ξ (1, 0)) * β) + MonoidAlgebra.single w₂ ((2 * ξ
      (1, 0) - ξ (0, 1)) * β), LinearMap.ext fun p => ?_⟩
    change Λ (((MonoidAlgebra.lift ℚ _ _ steinbergGL2F2) _) p) = ξ p
    conv_lhs => rw [hwh_eq Λ hΛ]
    rw [map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    simp only [map_one, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [(stGen_ev p).2, hlin ξ p]
    simp only [steinbergWhittakerF2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, β]
    linear_combination (p.1 * ξ (1, 0) + p.2 * ξ (0, 1)) * hα
  · let v₀ : ℚ × ℚ := ∑ i : Fin 2, ΛDual (prodBasisQ2.coord i) • prodBasisQ2 i
    have hd0 := mem_whittakerSubmodule_iff.mp hΛD uSub⁻¹ e₀
    dsimp only [P₀, besselPairingOfBasis] at hd0
    rw [show uSub⁻¹.1 = u₁ by decide, show steinbergGL2F2.dual u₁ e₀ = e₀ from
      LinearMap.ext fun p => (by rw [show u₁⁻¹ = u₁ by decide, (stGen_ev p).1] :
        (steinbergGL2F2 u₁⁻¹ p).1 = p.1), show (upperUnipotentChar 2
      (invAddChar zmod2AddChar) uSub⁻¹ : ℚ) = -1 by simp [map_inv, uSub, hu₁_sd, ψ2_one]] at hd0
    have hz1 : ΛDual e₀ = 0 := by linarith
    have hv₀_0 : v₀ = (0, ΛDual e₁) := by
      simp [v₀, Fin.sum_univ_two, basisQ2_ev.1, basisQ2_ev.2.1, basisQ2_ev.2.2.1, basisQ2_ev.2.2.2,
        e₀, e₁, hz1]
    have hv₀2_ne : ΛDual e₁ ≠ 0 := fun h2 => hne (LinearMap.ext fun ξ => (congr_arg ΛDual (hξ_d
      ξ)).trans (by simp [hz1, h2]))
    have hγ : ΛDual e₁ * (ΛDual e₁)⁻¹ = 1 := mul_inv_cancel₀ hv₀2_ne
    refine ⟨MonoidAlgebra.single w₂ (y.1 * (ΛDual e₁)⁻¹) + MonoidAlgebra.single 1 (y.2 * (ΛDual
      e₁)⁻¹), ?_⟩
    change ((MonoidAlgebra.lift ℚ _ _ steinbergGL2F2) _) v₀ = y
    simp only [map_add, MonoidAlgebra.lift_single, map_one, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, w₂, hv₀_0, (stGen_ev (0, ΛDual e₁)).2]
    change (y.1 * (ΛDual e₁)⁻¹ * ΛDual e₁ + y.2 * (ΛDual e₁)⁻¹ * 0, y.1 * (ΛDual e₁)⁻¹ * 0 + y.2 *
      (ΛDual e₁)⁻¹ * ΛDual e₁) = y
    exact Prod.ext (by linear_combination y.1 * hγ) (by linear_combination y.2 * hγ)
  · let a₀ : ℚ := T e₀ (1, 0)
    have hw_e₀ : P₀.rightAct (MonoidAlgebra.single w₂ 1) e₀ = e₁ := LinearMap.ext fun p => by
      rw [hr_s w₂ e₀, LinearMap.comp_apply, (stGen_ev p).2]
      rfl
    have hu_e₀ : P₀.rightAct (MonoidAlgebra.single u₁ 1) e₀ = e₀ := LinearMap.ext fun p => by
      rw [hr_s u₁ e₀, LinearMap.comp_apply, (stGen_ev p).1]
      rfl
    have hTu := LinearMap.congr_fun (hT (MonoidAlgebra.single u₁ 1) e₀) (0, 1)
    rw [hu_e₀, hr_s u₁ (T e₀), LinearMap.comp_apply, (stGen_ev (0, 1)).1, show ((0 : ℚ), -((0 : ℚ) +
      1)) = -(0, 1) from Prod.ext (by norm_num) (by norm_num), map_neg] at hTu
    have hTe₀ : T e₀ = a₀ • e₀ := LinearMap.ext fun p => by
      simp [hlin (T e₀) p, show T e₀ (0, 1) = 0 by linarith, a₀, e₀, mul_comm]
    have hTw := hT (MonoidAlgebra.single w₂ 1) e₀
    rw [hw_e₀, hTe₀, map_smul, hw_e₀] at hTw
    refine ⟨a₀, fun ξ => LinearMap.ext fun p => ?_⟩
    conv_lhs => rw [hξ_d ξ]
    simp only [map_add, map_smul, hTe₀, hTw, LinearMap.add_apply, LinearMap.smul_apply, hlin ξ p,
      e₀, e₁, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
/-- Closed ground checks exercising all fields of `BesselPairing` and `prodBasisQ2`. -/
theorem gl2F2Steinberg_field_checks : IsBiEquivariantKernel gl2F2SteinbergPairing.addChar (fun g =>
  steinbergWhittakerF2 (gl2F2SteinbergPairing.rep g (0, 1))) ∧ IsBesselCompatible (fun _ : Fin 2 =>
  (1 : (ZMod 2)ˣ)) Fin.revPerm ∧ (gl2F2SteinbergPairing.pairing (gl2F2SteinbergPairing.dualHeckeLift
  (LinearMap.applyₗ (prodBasisQ2 1)) (gl2F2SteinbergPairing.heckeInv 1))
  (gl2F2SteinbergPairing.rightAct 1 (gl2F2SteinbergPairing.heckeLift steinbergWhittakerF2 1)) = 2) ∧
  IsBesselSymmetricPairing gl2F2TwistedPairing := by
  refine ⟨fun u₁ u₂ g => ?_, fun j hj hσ => absurd hσ
    ((by decide : ∀ k : Fin 2, ∀ hk : k.1 + 1 < 2, ¬ Fin.revPerm k < Fin.revPerm ⟨k.1 + 1, hk⟩) j
    hj), ?_, isBesselSymmetric_of_basis prodBasisQ2 (gkTwistedRep steinbergGL2F2)
    zmod2AddChar_ne_one.1 (Units.mk0 2 (by norm_num))⟩
  · change steinbergWhittakerF2 (steinbergGL2F2 (u₁.1 * g * u₂.1) (0, 1)) = _
    dsimp only [gl2F2SteinbergPairing, besselPairingOfBasis]
    have hu_vec : ∀ u : upperUnipotentSubgroup (ZMod 2) 2, steinbergGL2F2 u.1 (0, 1) =
      (upperUnipotentChar 2 zmod2AddChar u : ℚ) • (0, 1) := fun u => (unipF2_cases u).elim (fun h =>
      by simp [h]) fun h => by
        rw [h, (stGen_ev (0, 1)).1]
        simp only [upperUnipotentChar_apply,
          show superdiagSum (rootUnipGL (0 : Fin 2) 1 (by decide) (1 : ZMod 2)).val = 1 by decide,
          ψ2_one]
        exact Prod.ext (by norm_num) (by norm_num)
    have hm : steinbergGL2F2 (u₁.1 * g * u₂.1) (0, 1) = steinbergGL2F2 u₁.1 (steinbergGL2F2 g
      (steinbergGL2F2 u₂.1 (0, 1))) := by
      rw [map_mul, map_mul]
      rfl
    rw [hm, hu_vec u₂, map_smul, map_smul, map_smul, mem_whittakerSubmodule_iff.mp
      steinbergWhittakerF2_mem u₁ (steinbergGL2F2 g (0, 1)), smul_eq_mul]
    ring
  · unfold gl2F2SteinbergPairing besselPairingOfBasis
    simp [show gkHeckeInv (ZMod 2) ℚ 2 1 = 1 from (gkHeckeInv_single 1 1).trans (congr_arg (fun g =>
      MonoidAlgebra.single g (1 : ℚ)) (Units.ext (gkMatInv_one _ 2))), Fin.sum_univ_two,
      basisQ2_ev.1, basisQ2_ev.2.1, basisQ2_ev.2.2.1, basisQ2_ev.2.2.2, steinbergWhittakerF2]
/-- Primary closed ground `SphericalWhittakerFactor` at residue cardinality $q = 2$. -/
def gl2F2SphericalFactor : SphericalWhittakerFactor (ZMod 2) ℚ (ℚ × ℚ) 2 := ⟨2, steinbergGL2F2,
  zmod2AddChar, (1, 0), steinbergWhittakerF2⟩
/-- Distinct twisted closed ground `SphericalWhittakerFactor` at residue cardinality $q = 4$. -/
def gl2F2TwistedSphericalFactor : SphericalWhittakerFactor (ZMod 2) ℚ (ℚ × ℚ) 2 := ⟨4, gkTwistedRep
  steinbergGL2F2, zmod2AddChar, (1, -1), (-1 : ℚ) • steinbergWhittakerF2⟩
/-- `Nontrivial` instance on ground `SphericalWhittakerFactor` realizations. -/
scoped instance instNontrivialSphericalFactor : Nontrivial (SphericalWhittakerFactor (ZMod 2) ℚ (ℚ ×
  ℚ) 2) := ⟨⟨gl2F2SphericalFactor, gl2F2TwistedSphericalFactor, fun h => by
    have hr := congr_arg SphericalWhittakerFactor.resCard h
    norm_num [gl2F2SphericalFactor, gl2F2TwistedSphericalFactor] at hr⟩⟩
/-- Both ground `SphericalWhittakerFactor` realizations satisfy `IsNormalizedSphericalFactor`. -/
theorem gl2F2SphericalFactor_normalized : IsNormalizedSphericalFactor gl2F2SphericalFactor ∧
  IsNormalizedSphericalFactor gl2F2TwistedSphericalFactor ∧ (localSphericalWhittaker
  gl2F2SphericalFactor (longWeylGL (ZMod 2) 2) = 2) ∧ (gl2F2SphericalFactor.resCard +
  gl2F2TwistedSphericalFactor.resCard = 6) := by
  have hinv_ch : invAddChar zmod2AddChar = zmod2AddChar := AddChar.ext_iff.mpr fun x =>
    ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x).elim
      (fun h => by simp [h, zmod2AddChar]) (fun h => Units.ext (by simp [h, ψ2_one]))
  have hsub_eq : whittakerSubmodule (gkTwistedRep steinbergGL2F2) zmod2AddChar = whittakerSubmodule
    steinbergGL2F2 zmod2AddChar := (congr_arg (whittakerSubmodule (gkTwistedRep steinbergGL2F2))
    hinv_ch.symm).trans (whittakerSubmodule_gkTwistedRep steinbergGL2F2 zmod2AddChar)
  exact ⟨⟨(by decide), steinbergWhittakerF2_mem,
    (by simp [gl2F2SphericalFactor, steinbergWhittakerF2]), gl2F2Steinberg_bessel_laws.2.2.2⟩,
    ⟨(by decide), hsub_eq.symm ▸ Submodule.smul_mem _ (-1 : ℚ) steinbergWhittakerF2_mem,
    (by norm_num [gl2F2TwistedSphericalFactor, steinbergWhittakerF2]), hsub_eq.symm ▸
    gl2F2Steinberg_bessel_laws.2.2.2⟩,
    (by simp [localSphericalWhittaker, gl2F2SphericalFactor, steinbergWhittakerF2,
      (stGen_ev (1, 0)).2]), rfl⟩
/-- Subspace of odd functions $F(-v) = -F(v)$ on $\mathbb{F}_3^2$. -/
def oddSubmoduleF3 : Submodule ℚ ((Fin 2 → ZMod 3) → ℚ) :=
  LinearMap.ker ({
    toFun := fun F v => F (-v) + F v
    map_add' := fun f g => funext fun v => add_add_add_comm (f (-v)) (g (-v)) (f v) (g v)
    map_smul' := fun r f => funext fun v => (mul_add r (f (-v)) (f v)).symm } : ((Fin 2 → ZMod 3) →
      ℚ) →ₗ[ℚ] ((Fin 2 → ZMod 3) → ℚ))
/-- Concrete 4-dimensional irreducible principal series representation on `oddSubmoduleF3`. -/
def principalSeriesGL2F3 : Representation ℚ (GL (Fin 2) (ZMod 3)) oddSubmoduleF3 where
  toFun g := {
    toFun := fun F => ⟨fun v => F.1 (g⁻¹.val.mulVec v), LinearMap.mem_ker.mpr (funext fun v => by
      simpa only [oddSubmoduleF3, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.mulVec_neg]
        using congr_fun (LinearMap.mem_ker.mp F.2) (g⁻¹.val.mulVec v))⟩
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => by simp)
  map_mul' g h := LinearMap.ext fun (F : oddSubmoduleF3) => Subtype.ext (funext fun v => by
    change F.1 ((g * h)⁻¹.val.mulVec v) = F.1 (h⁻¹.val.mulVec (g⁻¹.val.mulVec v))
    rw [mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec])
/-- Sharpness 1: `principalSeriesGL2F3` is Schur-irreducible yet $\psi = 1$ has rank $> 1$. -/
theorem sharpness_trivChar_principalSeries : (∀ T : oddSubmoduleF3 →ₗ[ℚ] oddSubmoduleF3, (∀ (g : GL
  (Fin 2) (ZMod 3)) (v : oddSubmoduleF3), T (principalSeriesGL2F3 g v) = principalSeriesGL2F3 g (T
  v)) → ∃ c : ℚ, ∀ v : oddSubmoduleF3, T v = c • v) ∧ (1 < Module.rank ℚ (whittakerSubmodule
  principalSeriesGL2F3 1)) ∧ (∃ K : GL (Fin 2) (ZMod 3) → ℚ, IsBiEquivariantKernel (1 : AddChar
  (ZMod 3) ℚˣ) K ∧ K (gkGLAntiInv (diagGL ![-1, 1])) ≠ K (diagGL ![-1, 1])) := by
  have hneg : ∀ (F : oddSubmoduleF3) (v : Fin 2 → ZMod 3), F.1 (-v) = -F.1 v := fun F v =>
    eq_neg_of_add_eq_zero_left (congr_fun (LinearMap.mem_ker.mp F.2) v)
  let mkO : (Fin 2 → ZMod 3) → oddSubmoduleF3 := fun p => ⟨fun v => (if v = p then 1 else 0) - (if v
    = -p then 1 else 0), LinearMap.mem_ker.mpr (funext fun v => by
        change ((if -v = p then (1 : ℚ) else 0) - (if -v = -p then 1 else 0)) + ((if v = p then 1
          else 0) - (if v = -p then 1 else 0)) = 0
        simp only [neg_eq_iff_eq_neg, neg_neg]
        ring)⟩
  let pts : Fin 4 → (Fin 2 → ZMod 3) := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]
  have ⟨h1n1, h20, h02, h21⟩ :
      (1 : ZMod 3) ≠ -1 ∧ (2 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hF_dec : ∀ F : oddSubmoduleF3, F = ∑ k : Fin 4, F.1 (pts k) • mkO (pts k) := fun F => by
    refine sub_eq_zero.mp (Subtype.ext (funext fun v => ?_))
    let G : oddSubmoduleF3 := F - ∑ k : Fin 4, F.1 (pts k) • mkO (pts k)
    have hG : ∀ k : Fin 4, G.1 (pts k) = 0 := fun k => by
      fin_cases k
      · simp [G, Fin.sum_univ_four, pts, mkO, h1n1, h02]
      · simp [G, Fin.sum_univ_four, pts, mkO, h1n1]
      · simp [G, Fin.sum_univ_four, pts, mkO, h1n1, h21.symm]
      · simp [G, Fin.sum_univ_four, pts, mkO, h1n1, h20, h21]
    change G.1 v = 0
    rcases (by decide : ∀ w : Fin 2 → ZMod 3,
        w = ![0, 0] ∨ (∃ k : Fin 4, w = pts k) ∨ ∃ k : Fin 4, w = -pts k) v with
      rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · linarith [hneg G ![0, 0], congr_arg G.1 (by decide : (-![0, 0] : Fin 2 → ZMod 3) = ![0, 0])]
    · exact hG k
    · rw [hneg, hG k, neg_zero]
  have hact : ∀ (g : GL (Fin 2) (ZMod 3)) (p : Fin 2 → ZMod 3), principalSeriesGL2F3 g (mkO p) = mkO
    (g.val.mulVec p) := fun g p => Subtype.ext (funext fun v => by
      have hmv_eq : ∀ q : Fin 2 → ZMod 3, (g⁻¹.val.mulVec v = q) ↔ (v = g.val.mulVec q) := fun q =>
        ⟨fun h => (by rw [← h, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]), fun h =>
        (by rw [h, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])⟩
      dsimp only [principalSeriesGL2F3, mkO, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      simp only [hmv_eq p, hmv_eq (-p), Matrix.mulVec_neg])
  refine ⟨fun T hT => ?_, ?_, ⟨fun g => if g.val 1 0 = 0 ∧ g.val 0 0 = 1 then 1 else 0, fun uL uR g
    => ?_, (by decide)⟩⟩
  · let u₁ : GL (Fin 2) (ZMod 3) := rootUnipGL 0 1 (by decide) 1
    let d₀ : GL (Fin 2) (ZMod 3) := diagGL ![-1, 1]
    let w₂ : GL (Fin 2) (ZMod 3) := longWeylGL (ZMod 3) 2
    let e₀ := mkO ![1, 0]
    have hTu := hT u₁ e₀
    rw [show principalSeriesGL2F3 u₁ e₀ = e₀ by
      rw [hact, show u₁.val.mulVec ![1, 0] = ![1, 0] by decide]] at hTu
    have hTd := hT d₀ e₀
    rw [show principalSeriesGL2F3 d₀ e₀ = -e₀ by
      rw [hact, show d₀.val.mulVec ![1, 0] = -![1, 0] by decide]
      exact Subtype.ext (funext fun _ => by simp [e₀, mkO, neg_sub]), map_neg] at hTd
    have hTu01 : (T e₀).1 ![0, 1] = (T e₀).1 _ := congr_fun (congr_arg Subtype.val hTu) ![0, 1]
    have hTu11 : (T e₀).1 ![1, 1] = (T e₀).1 _ := congr_fun (congr_arg Subtype.val hTu) ![1, 1]
    have hTd01 : -(T e₀).1 ![0, 1] = (T e₀).1 _ := congr_fun (congr_arg Subtype.val hTd) ![0, 1]
    rw [show u₁⁻¹.val.mulVec ![0, 1] = -![1, 2] by decide, hneg] at hTu01
    rw [show u₁⁻¹.val.mulVec ![1, 1] = ![0, 1] by decide] at hTu11
    rw [show d₀⁻¹.val.mulVec ![0, 1] = ![0, 1] by decide] at hTd01
    let lam : ℚ := (T e₀).1 ![1, 0]
    have hTe₀ : T e₀ = lam • e₀ := by
      conv_lhs => rw [hF_dec (T e₀)]
      simp [Fin.sum_univ_four, pts, show (T e₀).1 ![0, 1] = 0 by linarith,
        show (T e₀).1 ![1, 1] = 0 by linarith, show (T e₀).1 ![1, 2] = 0 by linarith, lam, e₀]
    let gen4 : Fin 4 → GL (Fin 2) (ZMod 3) := ![1, w₂, u₁ * w₂, w₂ * u₁ * u₁ * w₂]
    have hTk : ∀ k : Fin 4, T (mkO (pts k)) = lam • mkO (pts k) := fun k => by
      have hk : principalSeriesGL2F3 (gen4 k) e₀ = mkO (pts k) := by
        rw [hact, (by decide : ∀ j : Fin 4, (gen4 j).val.mulVec ![1, 0] = pts j) k]
      rw [← hk, hT (gen4 k) e₀, hTe₀, map_smul, hk]
    refine ⟨lam, fun F => ?_⟩
    conv_lhs => rw [hF_dec F]
    conv_rhs => rw [hF_dec F]
    simpa only [map_sum, smul_sum] using
      sum_congr rfl fun k _ => by rw [map_smul, hTk k, smul_comm]
  · by_contra hng
    let ev3 : (Fin 2 → ZMod 3) → Module.Dual ℚ oddSubmoduleF3 := fun p => {
      toFun := fun F => F.1 p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let Λ₀ := ev3 ![1, 0]
    let Λ₁ := ev3 ![0, 1] + ev3 ![1, 1] + ev3 ![2, 1]
    have hm : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (x y : ZMod 3), M.mulVec ![x, y] = ![M 0 0 * x
      + M 0 1 * y, M 1 0 * x + M 1 1 * y] := fun _ _ _ => funext (Fin.forall_fin_two.mpr
        ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
         by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)
    have hun : ∀ u : upperUnipotentSubgroup (ZMod 3) 2, ∃ t : ZMod 3, u.1⁻¹.val.mulVec ![1, 0] =
      ![1, 0] ∧ ∀ a : ZMod 3, u.1⁻¹.val.mulVec ![a, 1] = ![a + t, 1] := fun u => by
      have hu' := isUpperUnitriangular_inv_gl u.2
      refine ⟨u.1⁻¹.val 0 1, ?_, fun a => ?_⟩
      · rw [hm, hu'.1 0, hu'.2 1 0 (by decide)]
        simp only [mul_one, mul_zero, add_zero]
      · rw [hm, hu'.1 0, hu'.2 1 0 (by decide), hu'.1 1]
        simp only [one_mul, mul_one, zero_mul, zero_add]
    have hΛ₀_mem : Λ₀ ∈ whittakerSubmodule principalSeriesGL2F3 1 := mem_whittakerSubmodule_iff.mpr
      fun u F =>
        let ⟨_, ht0, _⟩ := hun u
        (by rw [ht0, one_mul] : F.1 (u.1⁻¹.val.mulVec ![1, 0]) = 1 * F.1 ![1, 0])
    have hΛ₁_mem : Λ₁ ∈ whittakerSubmodule principalSeriesGL2F3 1 := mem_whittakerSubmodule_iff.mpr
      fun u F => by
        obtain ⟨t, _, hta⟩ := hun u
        change F.1 (u.1⁻¹.val.mulVec ![0, 1]) + F.1 (u.1⁻¹.val.mulVec ![1, 1]) + F.1
          (u.1⁻¹.val.mulVec ![2, 1]) = 1 * (F.1 ![0, 1] + F.1 ![1, 1] + F.1 ![2, 1])
        rw [hta 0, hta 1, hta 2, one_mul]
        rcases (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2) t with rfl | rfl | rfl
        · rfl
        · exact (add_rotate (F.1 ![0, 1]) (F.1 ![1, 1]) (F.1 ![2, 1])).symm
        · exact add_rotate (F.1 ![2, 1]) (F.1 ![0, 1]) (F.1 ![1, 1])
    obtain ⟨g₀, hg₀⟩ := (rank_le_one_iff _).mp (not_lt.mp hng)
    obtain ⟨a₀, ha₀⟩ := hg₀ Λ₀ hΛ₀_mem
    obtain ⟨a₁, ha₁⟩ := hg₀ Λ₁ hΛ₁_mem
    let m1 := mkO ![0, 1]
    have h0 : a₀ * g₀ (mkO ![1, 0]) = 1 := by
      simpa [Λ₀, ev3, mkO, h1n1] using LinearMap.congr_fun ha₀ (mkO ![1, 0])
    have h1 : a₀ * g₀ m1 = 0 := by simpa [Λ₀, ev3, m1, mkO] using LinearMap.congr_fun ha₀ m1
    have h2 : a₁ * g₀ m1 = 1 := by
      simpa [Λ₁, ev3, m1, mkO, h1n1, h20] using LinearMap.congr_fun ha₁ m1
    rw [(mul_eq_zero.mp h1).resolve_left fun hz => by norm_num [hz] at h0, mul_zero] at h2
    norm_num at h2
  · change (if (uL.1.val * g.val * uR.1.val) 1 0 = 0 ∧ (uL.1.val * g.val * uR.1.val) 0 0 = 1 then (1
      : ℚ) else 0) = 1 * (if g.val 1 0 = 0 ∧ g.val 0 0 = 1 then 1 else 0) * 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, uL.2.1 0, uL.2.1 1, uL.2.2 1 0 (by decide),
      uR.2.1 0, uR.2.2 1 0 (by decide), zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
    exact if hg10 : g.val 1 0 = 0 then (by simp [hg10]) else (by simp [hg10])
/-- Cubic additive character $\psi_3 : \mathbb{F}_3 \to \mathbb{C}^{\times}$. -/
noncomputable def zmod3AddChar : AddChar (ZMod 3) ℂˣ :=
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  let s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  let ω : ℂˣ := ⟨(-1 + Complex.I * s) / 2, (-1 - Complex.I * s) / 2,
    (by linear_combination -(3 / 4) * hI - (Complex.I ^ 2 / 4) * hs),
    (by linear_combination -(3 / 4) * hI - (Complex.I ^ 2 / 4) * hs)⟩
  ⟨fun x => if x = 0 then 1 else if x = 1 then ω else ω⁻¹, rfl, fun x y => if hx : x = 0 then by
    simp [hx] else if hy : y = 0 then by simp [hy] else by
      have hsq : ω * ω = ω⁻¹ := Units.ext (by
        change ((-1 + Complex.I * s) / 2) * ((-1 + Complex.I * s) / 2) = (-1 - Complex.I * s) / 2
        linear_combination (3 / 4) * hI + (Complex.I ^ 2 / 4) * hs)
      have ⟨h20, h21, h10⟩ : (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧ (1 : ZMod 3) ≠ 0 := by decide
      rcases (by decide : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
          (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) x y hx hy with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [show (1 + 1 : ZMod 3) = 2 from rfl, h20, h21, h10, hsq]
      · simp [show (1 + 2 : ZMod 3) = 0 from rfl, h20, h21, h10]
      · simp [show (2 + 1 : ZMod 3) = 0 from rfl, h20, h21, h10]
      · simp [show (2 + 2 : ZMod 3) = 1 from rfl, h20, h21, h10,
          show ω⁻¹ * ω⁻¹ = ω by rw [← mul_inv, hsq, inv_inv]]⟩
/-- Upper unitriangular embedding $t \mapsto I_2 + t e_{0, 1}$ in $\mathrm{SL}_2(\mathbb{F}_3)$. -/
def sl2UnipF3 (t : ZMod 3) : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨1 + Matrix.single 0 1 t,
  (by simp [Matrix.det_fin_two])⟩
/-- Restriction of $\theta_2(s) = \tau_2(s^{-1})$ to $\mathrm{SL}_2(\mathbb{F}_3)$. -/
def gkSL2AutF3 : SpecialLinearGroup (Fin 2) (ZMod 3) ≃* SpecialLinearGroup (Fin 2) (ZMod 3) :=
  let vS := fun x : SpecialLinearGroup (Fin 2) (ZMod 3) => x.1
  let f : SpecialLinearGroup (Fin 2) (ZMod 3) → SpecialLinearGroup (Fin 2) (ZMod 3) := fun s =>
    ⟨gkMatInvolution s⁻¹.1, (by rw [det_gkMatInvolution, s⁻¹.2])⟩
  have hinv : Function.LeftInverse f f := fun s => Subtype.ext (by
    have hm : f s * ⟨gkMatInvolution s.1, (by rw [det_gkMatInvolution, s.2])⟩ = 1 :=
      Subtype.ext (by
        have hs : s.1 * s⁻¹.1 = 1 := congr_arg vS (mul_inv_cancel s)
        exact (by rw [← gkMatInvolution_mul, hs, gkMatInv_one] :
          gkMatInvolution s⁻¹.1 * gkMatInvolution s.1 = 1))
    have hi : (f s)⁻¹.1 = gkMatInvolution s.1 := congr_arg vS (inv_eq_of_mul_eq_one_right hm)
    exact (by rw [hi, gkMatInvolution_involutive] : gkMatInvolution (f s)⁻¹.1 = s.1))
  ⟨⟨f, f, hinv, hinv⟩, fun s₁ s₂ => Subtype.ext (by
    have hm : (s₁ * s₂)⁻¹.1 = s₂⁻¹.1 * s₁⁻¹.1 := congr_arg vS (mul_inv_rev s₁ s₂)
    exact (by rw [hm, gkMatInvolution_mul] :
      gkMatInvolution (s₁ * s₂)⁻¹.1 = gkMatInvolution s₁⁻¹.1 * gkMatInvolution s₂⁻¹.1))⟩
/-- Sharpness 2 ($\mathrm{GL}_n$ vs. $\mathrm{SL}_2$ failure of Gelfand-Kazhdan self-duality). -/
theorem sharpness_sl2_f3_not_conjugate : (zmod3AddChar 1 ≠ invAddChar zmod3AddChar 1) ∧ (diagGL
  ![-1, 1] * rootUnipGL 0 1 (by decide) 1 * (diagGL ![-1, 1])⁻¹ = gkGLAut (ZMod 3) 2 (rootUnipGL 0 1
  (by decide) 1)) ∧ (∀ a : (ZMod 3)ˣ, (a : ZMod 3) ^ 2 = 1) ∧ (∀ s : SpecialLinearGroup (Fin 2)
  (ZMod 3), s * sl2UnipF3 1 * s⁻¹ ≠ gkSL2AutF3 (sl2UnipF3 1)) := by
  refine ⟨fun h => ?_, Units.ext (Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
    ⟨(by decide), (by decide)⟩, Fin.forall_fin_two.mpr ⟨(by decide), (by decide)⟩⟩)), fun a =>
    (by decide : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1) (a : ZMod 3) (Units.ne_zero a), fun s hs => ?_⟩
  · let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    have hv : (-1 + Complex.I * s3) / 2 = (-1 - Complex.I * s3) / 2 := congr_arg Units.val h
    rcases mul_eq_zero.mp (by linear_combination hv : Complex.I * s3 = 0) with hI0 | hs0
    · exact Complex.I_ne_zero hI0
    · exact absurd (by rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Complex.ofReal_eq_zero.mp hs0, zero_pow (by norm_num)] : (3 : ℝ) = 0) (by norm_num)
  · have htheta : gkSL2AutF3 (sl2UnipF3 1) = sl2UnipF3 2 := Subtype.ext (by
      change gkMatInvolution (sl2UnipF3 1)⁻¹.1 = (sl2UnipF3 2).1
      rw [show (sl2UnipF3 1)⁻¹ = sl2UnipF3 2 from inv_eq_of_mul_eq_one_right (Subtype.ext
        (by decide))]
      decide)
    rw [htheta] at hs
    have hmul_eq : s.1 * (sl2UnipF3 1).1 = (sl2UnipF3 2).1 * s.1 := congr_arg (fun x :
      SpecialLinearGroup (Fin 2) (ZMod 3) => x.1) (mul_inv_eq_iff_eq_mul.mp hs)
    have he11 := congr_fun (congr_fun hmul_eq 1) 1
    have he01 := congr_fun (congr_fun hmul_eq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2UnipF3] at he11 he01
    change s.1 1 0 * 1 + s.1 1 1 * 1 = 0 * s.1 0 1 + 1 * s.1 1 1 at he11
    change s.1 0 0 * 1 + s.1 0 1 * 1 = 1 * s.1 0 1 + 2 * s.1 1 1 at he01
    have hdet := s.2
    rw [Matrix.det_fin_two, show s.1 1 0 = 0 by linear_combination he11,
      show s.1 0 0 = 2 * s.1 1 1 by linear_combination he01, mul_zero, sub_zero] at hdet
    exact (by decide : ∀ x : ZMod 3, 2 * x * x ≠ 1) (s.1 1 1) hdet
end RepresentationTheory.PAdicGroups.GelfandKazhdanInv
