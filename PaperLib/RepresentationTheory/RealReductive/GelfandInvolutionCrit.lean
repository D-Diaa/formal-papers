module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder
public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gelfand's Anti-Involution Criterion and Codimension-One Unitary Pairs

Gelfand's anti-involution criterion for commutativity of bi-invariant convolution algebras and
invariant distributions on $U(n) \hookrightarrow U(n + 1)$ and $U(p, q)$, following Aizenbud,
Gourevitch, Rallis, and Schiffmann (2010), *Ann. of Math.* (2) **172**, 1407–1434, Theorem A, and
Sun and Zhu (2012), *Ann. of Math.* (2) **175**, 23–44, Theorem A.
-/

@[expose] public section

open ComplexConjugate MeasureTheory
open scoped Matrix InnerProductSpace

namespace RepresentationTheory.RealReductive.GelfandInvolutionCrit

/-! ### 1. Codimension-one unitary and indefinite Hermitian embeddings -/
/-- Codimension-one block matrix embedding $\iota_n : M_n(\mathbb{C}) \to M_{n+1}(\mathbb{C})$. -/
def codimEmbed (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ ↦ 0) j)
    (fun i₀ ↦ Fin.lastCases (0 : ℂ) (fun j₀ ↦ A i₀ j₀) j) i
/-- Top-left $(i, j)$-entry of `codimEmbed n A` for $i, j \in \mathrm{Fin}\,n$. -/
@[scoped simp] theorem codimEmbed_castSucc_castSucc (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : codimEmbed n A i.castSucc j.castSucc = A i j := by simp [codimEmbed]
/-- Last-column border entry of `codimEmbed n A` vanishes for every $i \in \mathrm{Fin}\,n$. -/
@[scoped simp] theorem codimEmbed_castSucc_last (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : codimEmbed n A i.castSucc (Fin.last n) = 0 := by simp [codimEmbed]
/-- Last-row border entry of `codimEmbed n A` vanishes for every $j \in \mathrm{Fin}\,n$. -/
@[scoped simp] theorem codimEmbed_last_castSucc (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : codimEmbed n A (Fin.last n) j.castSucc = 0 := by simp [codimEmbed]
/-- Bottom-right corner entry of `codimEmbed n A` equals $1$. -/
@[scoped simp] theorem codimEmbed_last_last (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    codimEmbed n A (Fin.last n) (Fin.last n) = 1 := by simp [codimEmbed]
/-- `codimEmbed n` sends the identity matrix to the identity matrix. -/
@[scoped simp] theorem codimEmbed_one (n : ℕ) : codimEmbed n (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Matrix.ext fun i j ↦ Fin.lastCases
    (Fin.lastCases (by simp) (fun j₀ ↦ by
      rw [codimEmbed_last_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm]) j)
    (fun i₀ ↦ Fin.lastCases
      (by rw [codimEmbed_castSucc_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i₀)])
      (fun j₀ ↦ by
        by_cases hij : i₀ = j₀
        · subst hij
          simp
        · rw [codimEmbed_castSucc_castSucc, Matrix.one_apply_ne hij,
            Matrix.one_apply_ne (Fin.castSucc_inj.not.mpr hij)]) j) i
/-- `codimEmbed n` is multiplicative on $n \times n$ complex matrices. -/
@[scoped simp] theorem codimEmbed_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    codimEmbed n (A * B) = codimEmbed n A * codimEmbed n B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  exact Fin.lastCases (Fin.lastCases (by simp) (fun _ ↦ by simp) j)
    (fun _ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Matrix.mul_apply]) j) i
/-- `codimEmbed n` commutes with conjugate transposition. -/
@[scoped simp] theorem codimEmbed_conjTranspose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (codimEmbed n A)ᴴ = codimEmbed n Aᴴ :=
  Matrix.ext fun i j ↦ Fin.lastCases (Fin.lastCases (by simp [Matrix.conjTranspose_apply])
    (fun _ ↦ by simp [Matrix.conjTranspose_apply]) j) (fun _ ↦ Fin.lastCases
    (by simp [Matrix.conjTranspose_apply]) (fun _ ↦ by simp [Matrix.conjTranspose_apply]) j) i
/-- `codimEmbed n` commutes with matrix transposition. -/
@[scoped simp] theorem codimEmbed_transpose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (codimEmbed n A)ᵀ = codimEmbed n Aᵀ :=
  Matrix.ext fun i j ↦ Fin.lastCases (Fin.lastCases (by simp [Matrix.transpose_apply])
    (fun _ ↦ by simp [Matrix.transpose_apply]) j) (fun _ ↦ Fin.lastCases
    (by simp [Matrix.transpose_apply]) (fun _ ↦ by simp [Matrix.transpose_apply]) j) i
/-- `codimEmbed n` is injective on $M_n(\mathbb{C})$. -/
theorem codimEmbed_injective (n : ℕ) : Function.Injective (codimEmbed n) := fun _ _ hAB ↦
  Matrix.ext fun i j ↦ by simpa using congrFun (congrFun hAB i.castSucc) j.castSucc
/-- `codimEmbed n A` belongs to $U(n + 1)$ if and only if $A$ belongs to $U(n)$. -/
theorem codimEmbed_mem_unitary_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    codimEmbed n A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ↔ A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, codimEmbed_conjTranspose, ← codimEmbed_mul, ← codimEmbed_one n]
  exact (codimEmbed_injective n).eq_iff
/-- Canonical codimension-one group monomorphism $U(n) \hookrightarrow U(n + 1)$. -/
def unitaryCodimHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin (n + 1)) ℂ where
  toFun u := ⟨codimEmbed n u.1, (codimEmbed_mem_unitary_iff n u.1).mpr u.2⟩
  map_one' := Subtype.ext (codimEmbed_one n)
  map_mul' u₁ u₂ := Subtype.ext (codimEmbed_mul n u₁.1 u₂.1)
/-- Underlying matrix of `unitaryCodimHom n u` is `codimEmbed n u.1`. -/
@[scoped simp] theorem coe_unitaryCodimHom (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryCodimHom n u).1 = codimEmbed n u.1 := rfl
/-- `unitaryCodimHom n` is an injective group homomorphism. -/
theorem unitaryCodimHom_injective (n : ℕ) : Function.Injective (unitaryCodimHom n) :=
  fun _ _ h ↦ Subtype.ext (codimEmbed_injective n (congrArg Subtype.val h))
private theorem star_mul_self_re_norm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private theorem mul_star_self_re_norm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
/-- Squared $\ell^2$-norms of both borders of $g \in U(n + 1)$ equal $1 - |g_{\mathrm{last}}|^2$. -/
theorem unitary_border_norm_sq_eq {n : ℕ} (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (∑ i : Fin n, ‖g.1 i.castSucc (Fin.last n)‖ ^ 2 = 1 - ‖g.1 (Fin.last n) (Fin.last n)‖ ^ 2) ∧
    (∑ j : Fin n, ‖g.1 (Fin.last n) j.castSucc‖ ^ 2 = 1 - ‖g.1 (Fin.last n) (Fin.last n)‖ ^ 2) := by
  have hcol : (g.1ᴴ * g.1) (Fin.last n) (Fin.last n) = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp g.2
    rw [Matrix.star_eq_conjTranspose] at hu
    simpa using congrFun (congrFun hu (Fin.last n)) (Fin.last n)
  have hrow : (g.1 * g.1ᴴ) (Fin.last n) (Fin.last n) = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp g.2
    rw [Matrix.star_eq_conjTranspose] at hu
    simpa using congrFun (congrFun hu (Fin.last n)) (Fin.last n)
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hcol hrow
  have hcol_re := congrArg Complex.re hcol
  have hrow_re := congrArg Complex.re hrow
  simp only [Complex.add_re, Complex.re_sum, Matrix.conjTranspose_apply, star_mul_self_re_norm,
    mul_star_self_re_norm, Complex.one_re] at hcol_re hrow_re
  exact ⟨by linarith, by linarith⟩
/-- Membership in `(unitaryCodimHom n).range` holds iff $g_{\mathrm{last},\mathrm{last}} = 1$. -/
theorem mem_range_unitaryCodimHom_iff (n : ℕ) (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    g ∈ (unitaryCodimHom n).range ↔ g.1 (Fin.last n) (Fin.last n) = 1 := by
  constructor
  · rintro ⟨_, rfl⟩
    simp
  · intro hlast
    obtain ⟨hcol, hrow⟩ := unitary_border_norm_sq_eq g
    rw [hlast, norm_one, one_pow, sub_self] at hcol hrow
    have hcol0 (i : Fin n) : g.1 i.castSucc (Fin.last n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hcol i (Finset.mem_univ i)))
    have hrow0 (j : Fin n) : g.1 (Fin.last n) j.castSucc = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrow j (Finset.mem_univ j)))
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ g.1 i.castSucc j.castSucc
    have hg_eq : codimEmbed n A = g.1 := Matrix.ext fun i j ↦ Fin.lastCases
      (Fin.lastCases (by simpa using hlast.symm) (fun j₀ ↦ by simpa using (hrow0 j₀).symm) j)
      (fun i₀ ↦ Fin.lastCases (by simpa using (hcol0 i₀).symm) (fun _ ↦ by simp [A]) j) i
    exact ⟨⟨A, (codimEmbed_mem_unitary_iff n A).mp (hg_eq.symm ▸ g.2)⟩, Subtype.ext hg_eq⟩
/-- Positive-definite and negative-definite dimensions $(p, q)$ of an indefinite Hermitian form. -/
structure HermitianSignature where
  /-- Number $p$ of $+1$ diagonal signature entries. -/
  posDim : ℕ
  /-- Number $q$ of $-1$ diagonal signature entries. -/
  negDim : ℕ
/-- Diagonal Hermitian signature matrix $J_{p,q}$ on `Fin (p + q)`. -/
def signatureMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal fun i ↦ if (i : ℕ) < p then 1 else -1
/-- Diagonal Hermitian signature matrix attached to $S : \mathrm{HermitianSignature}$. -/
def signatureMatOf (S : HermitianSignature) :
    Matrix (Fin (S.posDim + S.negDim)) (Fin (S.posDim + S.negDim)) ℂ :=
  signatureMatrix S.posDim S.negDim
/-- Every signature matrix $J_{p,q}$ satisfies $J_{p,q}^2 = 1$. -/
@[scoped simp] theorem signatureMatrix_mul_self (p q : ℕ) :
    signatureMatrix p q * signatureMatrix p q = 1 := by
  rw [signatureMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi]
/-- Every signature matrix $J_{p,q}$ equals its conjugate transpose. -/
@[scoped simp] theorem signatureMatrix_conjTranspose (p q : ℕ) :
    (signatureMatrix p q)ᴴ = signatureMatrix p q := by
  rw [signatureMatrix, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi]
/-- The signature matrix $J_S$ of any signature pair $S = (p, q)$ is involutive and Hermitian. -/
theorem signatureMatOf_mul_self_and_adj (S : HermitianSignature) :
    signatureMatOf S * signatureMatOf S = 1 ∧ (signatureMatOf S)ᴴ = signatureMatOf S :=
  ⟨signatureMatrix_mul_self S.posDim S.negDim, signatureMatrix_conjTranspose S.posDim S.negDim⟩
private theorem signatureMatrix_transpose (p q : ℕ) :
    (signatureMatrix p q)ᵀ = signatureMatrix p q := by simp [signatureMatrix]
/-- Indefinite unitary group predicate $g^* J_{p,q} g = J_{p,q}$ on $M_{p+q}(\mathbb{C})$. -/
def IsIndefiniteUnitary (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop :=
  gᴴ * signatureMatrix p q * g = signatureMatrix p q
/-- The identity matrix preserves every Hermitian signature $J_{p,q}$. -/
theorem isIndefiniteUnitary_one (p q : ℕ) : IsIndefiniteUnitary p q 1 := by
  rw [IsIndefiniteUnitary, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
/-- Indefinite unitary matrices $U(p, q)$ are closed under matrix multiplication. -/
theorem mul_isIndefiniteUnitary {p q : ℕ} {g₁ g₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (h₁ : IsIndefiniteUnitary p q g₁) (h₂ : IsIndefiniteUnitary p q g₂) :
    IsIndefiniteUnitary p q (g₁ * g₂) := by
  rw [IsIndefiniteUnitary, Matrix.conjTranspose_mul]
  calc g₂ᴴ * g₁ᴴ * signatureMatrix p q * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * signatureMatrix p q * g₁) * g₂ := by simp only [Matrix.mul_assoc]
    _ = signatureMatrix p q := by rw [h₁, h₂]
private theorem left_inv_indefiniteUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsIndefiniteUnitary p q g) :
    (signatureMatrix p q * gᴴ * signatureMatrix p q) * g = 1 := by
  calc (signatureMatrix p q * gᴴ * signatureMatrix p q) * g
      = signatureMatrix p q * (gᴴ * signatureMatrix p q * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, signatureMatrix_mul_self]
private theorem dual_isIndefiniteUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsIndefiniteUnitary p q g) : g * signatureMatrix p q * gᴴ = signatureMatrix p q := by
  have hright := mul_eq_one_comm.mp (left_inv_indefiniteUnitary hg)
  calc g * signatureMatrix p q * gᴴ
      = g * (signatureMatrix p q * gᴴ * signatureMatrix p q) * signatureMatrix p q := by
        simp only [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
    _ = signatureMatrix p q := by rw [hright, Matrix.one_mul]
/-- Every matrix satisfying `IsIndefiniteUnitary p q g` is an invertible unit. -/
theorem isUnit_of_isIndefiniteUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsIndefiniteUnitary p q g) : IsUnit g := by
  have hleft := left_inv_indefiniteUnitary hg
  exact ⟨⟨g, signatureMatrix p q * gᴴ * signatureMatrix p q, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩
/-- Indefinite unitary matrices $U(p, q)$ are closed under guarded matrix inversion. -/
theorem inv_isIndefiniteUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (h : IsIndefiniteUnitary p q g) (hg : IsUnit g) : IsIndefiniteUnitary p q g⁻¹ := by
  have hdet : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have hleft := left_inv_indefiniteUnitary h
  have hinv_eq : g⁻¹ = signatureMatrix p q * gᴴ * signatureMatrix p q := by
    calc g⁻¹ = ((signatureMatrix p q * gᴴ * signatureMatrix p q) * g) * g⁻¹ := by
          rw [hleft, Matrix.one_mul]
      _ = signatureMatrix p q * gᴴ * signatureMatrix p q := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hdet, Matrix.mul_one]
  rw [IsIndefiniteUnitary, hinv_eq]
  calc (signatureMatrix p q * gᴴ * signatureMatrix p q)ᴴ * signatureMatrix p q *
        (signatureMatrix p q * gᴴ * signatureMatrix p q)
      = signatureMatrix p q * (g * signatureMatrix p q * gᴴ) * signatureMatrix p q := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          signatureMatrix_conjTranspose, Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
    _ = signatureMatrix p q := by
        rw [dual_isIndefiniteUnitary h, signatureMatrix_mul_self, Matrix.one_mul]
/-- `codimEmbed (p + q)` maps $U(p, q)$ into $U(p, q + 1)$. -/
theorem codimEmbed_isIndefiniteUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsIndefiniteUnitary p q g) : IsIndefiniteUnitary p (q + 1) (codimEmbed (p + q) g) := by
  let d' : Fin ((p + q) + 1) → ℂ := fun k ↦ if (k : ℕ) < p then 1 else -1
  change (codimEmbed (p + q) g)ᴴ * Matrix.diagonal d' * codimEmbed (p + q) g = Matrix.diagonal d'
  rw [codimEmbed_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp_rw [Matrix.mul_diagonal]
  refine Fin.lastCases ?_ (fun i₀ ↦ Fin.lastCases (by simp) (fun j₀ ↦ ?_) j) i
  · exact Fin.lastCases (by simp)
      (fun j₀ ↦ by simp [Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j₀).symm]) j
  · simp only [codimEmbed_castSucc_castSucc, codimEmbed_last_castSucc, mul_zero, add_zero]
    have hsum : ∑ x : Fin (p + q), gᴴ i₀ x * d' x.castSucc * g x j₀ =
        (gᴴ * signatureMatrix p q * g) i₀ j₀ := by
      rw [signatureMatrix, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [Matrix.mul_diagonal, d']
    rw [hsum, hg, signatureMatrix]
    by_cases hij : i₀ = j₀
    · subst hij
      simp [d']
    · rw [Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Fin.castSucc_inj.not.mpr hij)]

/-! ### 2. Matrix transpose and signature-twisted anti-involutions -/
/-- Matrix transposition preserves membership in `Matrix.unitaryGroup (Fin m) ℂ`. -/
theorem transpose_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) : Uᵀ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have htr := congrArg Matrix.transpose
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU : U * Uᴴ = 1)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
  rwa [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
/-- Matrix transpose anti-involution $\tau(u) = u^{\mathsf{T}}$ on $U(m)$. -/
def unitaryTranspose (m : ℕ) (u : Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.unitaryGroup (Fin m) ℂ := ⟨u.1ᵀ, transpose_mem_unitaryGroup u.2⟩
/-- Underlying matrix of `unitaryTranspose m u` is `u.1ᵀ`. -/
@[scoped simp] theorem coe_unitaryTranspose (m : ℕ) (u : Matrix.unitaryGroup (Fin m) ℂ) :
    (unitaryTranspose m u).1 = u.1ᵀ := rfl
/-- Applying `unitaryTranspose m` twice yields the original unitary matrix. -/
@[scoped simp] theorem unitaryTranspose_self (m : ℕ) (u : Matrix.unitaryGroup (Fin m) ℂ) :
    unitaryTranspose m (unitaryTranspose m u) = u := Subtype.ext rfl
/-- `unitaryTranspose m` reverses multiplication on $U(m)$. -/
theorem unitaryTranspose_mul (m : ℕ) (u₁ u₂ : Matrix.unitaryGroup (Fin m) ℂ) :
    unitaryTranspose m (u₁ * u₂) = unitaryTranspose m u₂ * unitaryTranspose m u₁ :=
  Subtype.ext (Matrix.transpose_mul u₁.1 u₂.1)
/-- `unitaryTranspose` intertwines `unitaryCodimHom n`. -/
theorem unitaryTranspose_codimHom (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryTranspose (n + 1) (unitaryCodimHom n u) =
      unitaryCodimHom n (unitaryTranspose n u) := Subtype.ext (by simp)
/-- Signature-twisted matrix transpose $\theta_{p,q}(g) = J_{p,q} g^{\mathsf{T}} J_{p,q}$. -/
def sigTwistedTranspose (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℂ := signatureMatrix p q * gᵀ * signatureMatrix p q
/-- Applying `sigTwistedTranspose p q` twice returns $g$. -/
@[scoped simp] theorem sigTwistedTranspose_self (p q : ℕ)
    (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) :
    sigTwistedTranspose p q (sigTwistedTranspose p q g) = g := by
  simp only [sigTwistedTranspose, Matrix.transpose_mul, Matrix.transpose_transpose,
    signatureMatrix_transpose]
  calc signatureMatrix p q * (signatureMatrix p q * (g * signatureMatrix p q)) * signatureMatrix p q
      = (signatureMatrix p q * signatureMatrix p q) * g *
          (signatureMatrix p q * signatureMatrix p q) := by simp only [Matrix.mul_assoc]
    _ = g := by simp
/-- `sigTwistedTranspose p q` is anti-multiplicative. -/
theorem sigTwistedTranspose_mul (p q : ℕ) (g₁ g₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) :
    sigTwistedTranspose p q (g₁ * g₂) =
      sigTwistedTranspose p q g₂ * sigTwistedTranspose p q g₁ := by
  simp only [sigTwistedTranspose, Matrix.transpose_mul]
  calc signatureMatrix p q * (g₂ᵀ * g₁ᵀ) * signatureMatrix p q
      = signatureMatrix p q * g₂ᵀ * (signatureMatrix p q * signatureMatrix p q) *
          g₁ᵀ * signatureMatrix p q := by
        simp only [signatureMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = (signatureMatrix p q * g₂ᵀ * signatureMatrix p q) *
          (signatureMatrix p q * g₁ᵀ * signatureMatrix p q) := by simp only [Matrix.mul_assoc]
/-- The signature-twisted anti-involution $\theta_{p,q}$ preserves $U(p, q)$. -/
theorem sigTwistedTranspose_indefinite {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsIndefiniteUnitary p q g) : IsIndefiniteUnitary p q (sigTwistedTranspose p q g) := by
  have htr := congrArg Matrix.transpose (dual_isIndefiniteUnitary hg)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, signatureMatrix_transpose,
    ← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.mul_assoc] at htr
  rw [IsIndefiniteUnitary, sigTwistedTranspose]
  calc (signatureMatrix p q * gᵀ * signatureMatrix p q)ᴴ * signatureMatrix p q *
        (signatureMatrix p q * gᵀ * signatureMatrix p q)
      = signatureMatrix p q * ((gᵀ)ᴴ * signatureMatrix p q * gᵀ) * signatureMatrix p q := by
        simp only [Matrix.conjTranspose_mul, signatureMatrix_conjTranspose,
          signatureMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = signatureMatrix p q := by rw [htr, signatureMatrix_mul_self, Matrix.one_mul]
/-- Compatibility of `sigTwistedTranspose` with `codimEmbed`. -/
theorem sigTwistedTranspose_codimEmbed (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) :
    sigTwistedTranspose p (q + 1) (codimEmbed (p + q) g) =
      codimEmbed (p + q) (sigTwistedTranspose p q g) := by
  let d' : Fin ((p + q) + 1) → ℂ := fun k ↦ if (k : ℕ) < p then 1 else -1
  change Matrix.diagonal d' * (codimEmbed (p + q) g)ᵀ * Matrix.diagonal d' =
    codimEmbed (p + q) (signatureMatrix p q * gᵀ * signatureMatrix p q)
  ext i j
  rw [codimEmbed_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.lastCases (Fin.lastCases ?_ (fun _ ↦ by simp) j)
    (fun _ ↦ Fin.lastCases (by simp)
      (fun _ ↦ by simp [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, d']) j) i
  simp [codimEmbed_last_last, d', Fin.val_last]

/-! ### 3. Bordered block decomposition, Cayley linearization, and unitary sphere transitivity -/
/-- Bordered $(n + 1) \times (n + 1)$ matrix decomposition into core, borders, and corner. -/
structure BorderedBlock (n : ℕ) where
  /-- Top-left $n \times n$ matrix block. -/
  core : Matrix (Fin n) (Fin n) ℂ
  /-- Top-right $n \times 1$ column border vector. -/
  colBorder : Fin n → ℂ
  /-- Bottom-left $1 \times n$ row border vector. -/
  rowBorder : Fin n → ℂ
  /-- Bottom-right corner scalar entry. -/
  corner : ℂ

/-- Componentwise equality criterion for two bordered block quadruples. -/
theorem borderedBlock_ext {n : ℕ} {B₁ B₂ : BorderedBlock n}
    (h₁ : B₁.core = B₂.core) (h₂ : B₁.colBorder = B₂.colBorder)
    (h₃ : B₁.rowBorder = B₂.rowBorder) (h₄ : B₁.corner = B₂.corner) : B₁ = B₂ := by
  cases B₁
  cases B₂
  subst h₁
  subst h₂
  subst h₃
  subst h₄
  rfl
/-- Componentwise additive group structure on `BorderedBlock n`. -/
scoped instance instAddCommGroupBorderedBlock (n : ℕ) : AddCommGroup (BorderedBlock n) where
  add B₁ B₂ := ⟨B₁.core + B₂.core, B₁.colBorder + B₂.colBorder,
    B₁.rowBorder + B₂.rowBorder, B₁.corner + B₂.corner⟩
  zero := ⟨0, 0, 0, 0⟩
  neg B := ⟨-B.core, -B.colBorder, -B.rowBorder, -B.corner⟩
  sub B₁ B₂ := ⟨B₁.core - B₂.core, B₁.colBorder - B₂.colBorder,
    B₁.rowBorder - B₂.rowBorder, B₁.corner - B₂.corner⟩
  nsmul k B := ⟨k • B.core, k • B.colBorder, k • B.rowBorder, k • B.corner⟩
  zsmul k B := ⟨k • B.core, k • B.colBorder, k • B.rowBorder, k • B.corner⟩
  add_assoc _ _ _ :=
    borderedBlock_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := borderedBlock_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := borderedBlock_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := borderedBlock_ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := borderedBlock_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := borderedBlock_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := borderedBlock_ext (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ k _ := borderedBlock_ext (succ_nsmul _ k) (succ_nsmul _ k)
    (succ_nsmul _ k) (succ_nsmul _ k)
  zsmul_zero' _ := borderedBlock_ext (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' k _ := borderedBlock_ext (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
    (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := borderedBlock_ext (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
    (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
/-- Componentwise complex vector-module structure on `BorderedBlock n`. -/
scoped instance instModuleBorderedBlock (n : ℕ) : Module ℂ (BorderedBlock n) where
  smul c B := ⟨c • B.core, c • B.colBorder, c • B.rowBorder, c • B.corner⟩
  one_smul _ := borderedBlock_ext (one_smul ℂ _) (one_smul ℂ _) (one_smul ℂ _) (one_smul ℂ _)
  mul_smul c₁ c₂ _ := borderedBlock_ext (mul_smul c₁ c₂ _) (mul_smul c₁ c₂ _)
    (mul_smul c₁ c₂ _) (mul_smul c₁ c₂ _)
  smul_zero c := borderedBlock_ext (smul_zero c) (smul_zero c) (smul_zero c) (smul_zero c)
  smul_add c _ _ := borderedBlock_ext (smul_add c _ _) (smul_add c _ _)
    (smul_add c _ _) (smul_add c _ _)
  add_smul c₁ c₂ _ := borderedBlock_ext (add_smul c₁ c₂ _) (add_smul c₁ c₂ _)
    (add_smul c₁ c₂ _) (add_smul c₁ c₂ _)
  zero_smul _ := borderedBlock_ext (zero_smul ℂ _) (zero_smul ℂ _) (zero_smul ℂ _) (zero_smul ℂ _)
/-- Reconstructs an $(n + 1) \times (n + 1)$ matrix from its `BorderedBlock n` components. -/
def blockToMatrix {n : ℕ} (B : BorderedBlock n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases B.corner (fun j₀ ↦ B.rowBorder j₀) j)
    (fun i₀ ↦ Fin.lastCases (B.colBorder i₀) (fun j₀ ↦ B.core i₀ j₀) j) i
/-- Extracts the `BorderedBlock n` decomposition of an $(n + 1) \times (n + 1)$ complex matrix. -/
def blockOfMatrix {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : BorderedBlock n where
  core := Matrix.of fun i j ↦ M i.castSucc j.castSucc
  colBorder i := M i.castSucc (Fin.last n)
  rowBorder j := M (Fin.last n) j.castSucc
  corner := M (Fin.last n) (Fin.last n)
/-- Left inverse identity `blockOfMatrix (blockToMatrix B) = B`. -/
@[scoped simp] theorem blockOfMatrix_blockToMatrix {n : ℕ} (B : BorderedBlock n) :
    blockOfMatrix (blockToMatrix B) = B :=
  borderedBlock_ext (Matrix.ext fun _ _ ↦ by simp [blockOfMatrix, blockToMatrix])
    (funext fun _ ↦ by simp [blockOfMatrix, blockToMatrix])
    (funext fun _ ↦ by simp [blockOfMatrix, blockToMatrix]) (by simp [blockOfMatrix, blockToMatrix])
/-- Right inverse identity `blockToMatrix (blockOfMatrix M) = M`. -/
@[scoped simp] theorem blockToMatrix_blockOfMatrix {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : blockToMatrix (blockOfMatrix M) = M :=
  Matrix.ext fun i j ↦ Fin.lastCases
    (Fin.lastCases (by simp [blockToMatrix, blockOfMatrix]) (fun _ ↦ by
      simp [blockToMatrix, blockOfMatrix]) j)
    (fun _ ↦ Fin.lastCases (by simp [blockToMatrix, blockOfMatrix]) (fun _ ↦ by
      simp [blockToMatrix, blockOfMatrix]) j) i
private theorem blockToMatrix_tr {n : ℕ} (B : BorderedBlock n) :
    blockToMatrix ⟨B.coreᵀ, B.rowBorder, B.colBorder, B.corner⟩ = (blockToMatrix B)ᵀ :=
  Matrix.ext fun i j ↦ Fin.lastCases
    (Fin.lastCases (by simp [blockToMatrix]) (fun _ ↦ by simp [blockToMatrix]) j)
    (fun _ ↦ Fin.lastCases (by simp [blockToMatrix]) (fun _ ↦ by simp [blockToMatrix]) j) i
/-- Complex linear equivalence between `BorderedBlock n` and $M_{n+1}(\mathbb{C})$. -/
def borderedBlockLinearEquiv (n : ℕ) :
    BorderedBlock n ≃ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun := blockToMatrix
  invFun := blockOfMatrix
  left_inv := blockOfMatrix_blockToMatrix
  right_inv := blockToMatrix_blockOfMatrix
  map_add' _ _ := Matrix.ext fun i j ↦ Fin.lastCases
    (Fin.lastCases (by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_last, Matrix.add_apply]
        rfl)
      (fun _ ↦ by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          Matrix.add_apply]
        rfl) j)
    (fun _ ↦ Fin.lastCases (by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          Matrix.add_apply]
        rfl)
      (fun _ ↦ by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Matrix.add_apply]
        rfl) j) i
  map_smul' _ _ := Matrix.ext fun i j ↦ Fin.lastCases
    (Fin.lastCases (by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_last, Matrix.smul_apply,
          RingHom.id_apply]
        rfl)
      (fun _ ↦ by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          Matrix.smul_apply, RingHom.id_apply]
        rfl) j)
    (fun _ ↦ Fin.lastCases (by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          Matrix.smul_apply, RingHom.id_apply]
        rfl)
      (fun _ ↦ by
        simp only [blockToMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Matrix.smul_apply,
          RingHom.id_apply]
        rfl) j) i
/-- Evaluation of `borderedBlockLinearEquiv n` coincides with `blockToMatrix`. -/
@[scoped simp] theorem coe_borderedBlockLinearEquiv (n : ℕ) (B : BorderedBlock n) :
    borderedBlockLinearEquiv n B = blockToMatrix B := rfl
/-- Componentwise conjugation of $B = (A, v, w, z)$ by $u \in U(n)$. -/
def blockConjByUnitary {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ)
    (B : BorderedBlock n) : BorderedBlock n where
  core := u.1 * B.core * u.1ᴴ
  colBorder := u.1 *ᵥ B.colBorder
  rowBorder := (u.1.map star) *ᵥ B.rowBorder
  corner := B.corner
/-- Matrix conjugation formula intertwining `blockConjByUnitary` with $\mathrm{Ad}(\iota_n)$. -/
theorem blockToMatrix_conjByUnitary {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ)
    (B : BorderedBlock n) :
    blockToMatrix (blockConjByUnitary u B) =
      (unitaryCodimHom n u).1 * blockToMatrix B * (unitaryCodimHom n u).1ᴴ := by
  ext i j
  rw [coe_unitaryCodimHom, codimEmbed_conjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp [Matrix.mul_apply, Fin.sum_univ_castSucc, blockToMatrix,
        blockConjByUnitary]) (fun _ ↦ ?_) j
    simp only [codimEmbed_castSucc_castSucc, codimEmbed_last_last, mul_zero, add_zero,
      Matrix.mul_apply, Fin.sum_univ_castSucc, codimEmbed_last_castSucc, zero_mul,
      Finset.sum_const_zero, zero_add, one_mul, blockToMatrix, blockConjByUnitary,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.map_apply, Matrix.conjTranspose_apply, mul_comm]
  · refine Fin.lastCases (by simp [Matrix.mul_apply, Fin.sum_univ_castSucc, blockToMatrix,
        blockConjByUnitary, Matrix.mulVec, dotProduct]) (fun _ ↦ ?_) j
    simp only [codimEmbed_castSucc_castSucc, codimEmbed_last_castSucc, mul_zero, add_zero,
      blockToMatrix, blockConjByUnitary, Matrix.of_apply, Fin.lastCases_castSucc,
      Matrix.mul_apply, Fin.sum_univ_castSucc, codimEmbed_castSucc_last, zero_mul]
/-- Skew-Hermiticity $(M^* = -M)$ of `blockToMatrix B` in terms of its bordered components. -/
theorem isSkewHermitian_blockToMatrix {n : ℕ} (B : BorderedBlock n) :
    (blockToMatrix B)ᴴ = -blockToMatrix B ↔
      B.coreᴴ = -B.core ∧ B.rowBorder = -star B.colBorder ∧ star B.corner = -B.corner := by
  constructor
  · intro hB
    refine ⟨Matrix.ext fun i j ↦ by
        simpa [blockToMatrix, Matrix.conjTranspose_apply] using
          congrFun (congrFun hB i.castSucc) j.castSucc,
      funext fun j ↦ ?_,
      by simpa [blockToMatrix, Matrix.conjTranspose_apply] using
          congrFun (congrFun hB (Fin.last n)) (Fin.last n)⟩
    have hj : star (B.colBorder j) = -B.rowBorder j := by
      simpa [blockToMatrix, Matrix.conjTranspose_apply] using
        congrFun (congrFun hB (Fin.last n)) j.castSucc
    simpa using (congrArg Neg.neg hj).symm
  · rintro ⟨hcore, hrow, hcorner⟩
    exact Matrix.ext fun i j ↦ Fin.lastCases
      (Fin.lastCases (by simpa [blockToMatrix, Matrix.conjTranspose_apply] using hcorner)
        (fun _ ↦ by simp [blockToMatrix, Matrix.conjTranspose_apply, hrow]) j)
      (fun _ ↦ Fin.lastCases (by simp [blockToMatrix, Matrix.conjTranspose_apply, hrow])
        (fun j₀ ↦ by
          simpa [blockToMatrix, Matrix.conjTranspose_apply] using
            congrFun (congrFun hcore _) j₀) j) i
/-- Guarded Cayley transform $C(X) = (1 - X)(1 + X)^{-1}$ under `h : IsUnit (1 + X)`. -/
noncomputable def guardedCayley {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (h : IsUnit (1 + X)) : Matrix (Fin m) (Fin m) ℂ := (1 - X) * h.unit.inv
private theorem guardedCayley_mul_one_add {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (h : IsUnit (1 + X)) : guardedCayley X h * (1 + X) = 1 - X := by
  have hinv' : h.unit.inv * (1 + X) = 1 := by simpa [h.unit_spec] using h.unit.inv_val
  rw [guardedCayley, Matrix.mul_assoc, hinv', Matrix.mul_one]
private theorem one_add_mul_guardedCayley {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (h : IsUnit (1 + X)) : (1 + X) * guardedCayley X h = 1 - X := by
  have hinv : (1 + X) * h.unit.inv = 1 := by simpa [h.unit_spec] using h.unit.val_inv
  have hcomm : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by
    simp only [mul_sub, sub_mul, add_mul, mul_add, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [guardedCayley, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hinv, Matrix.mul_one]
/-- Every complex skew-Hermitian matrix $X$ ($X^* = -X$) satisfies `IsUnit (1 + X)`. -/
theorem isUnit_one_add_of_skewHerm {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : Xᴴ = -X) : IsUnit (1 + X) := by
  refine (Matrix.mulVec_injective_iff_isUnit (A := 1 + X)).mp fun v w hvw ↦ ?_
  set u := v - w
  have hz : (1 + X) *ᵥ u = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hXu : X *ᵥ u = -u := funext fun i ↦ by
    have hi := congrFun hz i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hi
    simpa [Pi.neg_apply] using eq_neg_of_add_eq_zero_right hi
  have hdot2 : star (star u ⬝ᵥ (X *ᵥ u)) = star u ⬝ᵥ u := by
    calc star (star u ⬝ᵥ (X *ᵥ u)) = star (X *ᵥ u) ⬝ᵥ u := by simp [dotProduct, mul_comm]
      _ = (star u ᵥ* Xᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Xᴴ *ᵥ u) := (Matrix.dotProduct_mulVec (star u) Xᴴ u).symm
      _ = star u ⬝ᵥ u := by rw [hX, Matrix.neg_mulVec, hXu, neg_neg]
  have hre : ∑ i : Fin m, Complex.normSq (u i) = 0 := by
    have hsum_eq : star u ⬝ᵥ u = ((∑ i : Fin m, Complex.normSq (u i) : ℝ) : ℂ) := by
      simp [dotProduct, RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    rw [hXu, dotProduct_neg, star_neg, hsum_eq, RCLike.star_def, Complex.conj_ofReal] at hdot2
    have hre2 := congrArg Complex.re hdot2
    simp only [Complex.neg_re, Complex.ofReal_re] at hre2
    linarith
  exact sub_eq_zero.mp (funext fun i ↦ Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hre i
      (Finset.mem_univ i)))
/-- The guarded Cayley transform maps every skew-Hermitian matrix $X$ ($X^* = -X$) into $U(m)$. -/
theorem mem_unitaryGroup_guardedCayley {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : Xᴴ = -X) (h : IsUnit (1 + X)) :
    guardedCayley X h ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hinv' : h.unit.inv * (1 + X) = 1 := by simpa [h.unit_spec] using h.unit.inv_val
  have hconj_inv : (1 - X) * (h.unit.inv)ᴴ = 1 := by
    have hc := congrArg Matrix.conjTranspose hinv'
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hX,
      ← sub_eq_add_neg] at hc
  have hcomm_inv : guardedCayley X h = h.unit.inv * (1 - X) := by
    rw [← one_add_mul_guardedCayley X h, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
  rw [guardedCayley, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hX, sub_neg_eq_add]
  change guardedCayley X h * ((h.unit.inv)ᴴ * (1 + X)) = 1
  rw [hcomm_inv]
  calc h.unit.inv * (1 - X) * ((h.unit.inv)ᴴ * (1 + X))
      = h.unit.inv * ((1 - X) * (h.unit.inv)ᴴ) * (1 + X) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hconj_inv, Matrix.mul_one, hinv']
/-- Matrix transposition preserves `IsUnit (1 + X)`. -/
theorem isUnit_one_add_transpose {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (h : IsUnit (1 + X)) : IsUnit (1 + Xᵀ) :=
  ⟨⟨1 + Xᵀ, (h.unit.inv)ᵀ,
    by simpa [h.unit_spec, Matrix.transpose_mul, Matrix.transpose_add] using
      congrArg Matrix.transpose h.unit.inv_val,
    by simpa [h.unit_spec, Matrix.transpose_mul, Matrix.transpose_add] using
      congrArg Matrix.transpose h.unit.val_inv⟩, rfl⟩
/-- Guarded Cayley transform intertwines transposition: $C(X^{\mathsf{T}}) = C(X)^{\mathsf{T}}$. -/
theorem guardedCayley_transpose {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (h : IsUnit (1 + X)) :
    guardedCayley Xᵀ (isUnit_one_add_transpose h) = (guardedCayley X h)ᵀ := by
  set hT := isUnit_one_add_transpose h
  have hT_inv : (1 + Xᵀ) * hT.unit.inv = 1 := by simpa [hT.unit_spec] using hT.unit.val_inv
  have hmul : guardedCayley Xᵀ hT * (1 + Xᵀ) = (guardedCayley X h)ᵀ * (1 + Xᵀ) := by
    rw [guardedCayley_mul_one_add Xᵀ hT]
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub] using
      (congrArg Matrix.transpose (one_add_mul_guardedCayley X h)).symm
  calc guardedCayley Xᵀ hT = (guardedCayley Xᵀ hT * (1 + Xᵀ)) * hT.unit.inv := by
        rw [Matrix.mul_assoc, hT_inv, Matrix.mul_one]
    _ = (guardedCayley X h)ᵀ := by rw [hmul, Matrix.mul_assoc, hT_inv, Matrix.mul_one]
/-- Norm-one complex phase factor sending $z \in \mathbb{C}$ to $-\overline{z}$. -/
noncomputable def negConjPhase (z : ℂ) : ℂ := if z ≠ 0 then -star z / z else -1
/-- Every `negConjPhase z` has complex norm equal to $1$. -/
@[scoped simp] theorem norm_negConjPhase (z : ℂ) : ‖negConjPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [negConjPhase, hz]
  · simp [negConjPhase, hz]
/-- Multiplying $z \in \mathbb{C}$ by `negConjPhase z` produces $-\overline{z}$. -/
@[scoped simp] theorem negConjPhase_mul_self (z : ℂ) : negConjPhase z * z = -star z := by
  by_cases hz : z = 0
  · simp [negConjPhase, hz]
  · simp [negConjPhase, hz]
/-- Diagonal unitary matrix in $U(n)$ sending $v_i \mapsto -\overline{v_i}$ entrywise. -/
noncomputable def negConjDiag {n : ℕ} (v : Fin n → ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal fun i ↦ negConjPhase (v i), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_negConjPhase]
    norm_num⟩
/-- `negConjDiag v` maps $v$ entrywise to $-\overline{v}$. -/
theorem negConjDiag_mulVec {n : ℕ} (v : Fin n → ℂ) : (negConjDiag v).1 *ᵥ v = -star v :=
  funext fun _ ↦ by simp [negConjDiag, Matrix.mulVec_diagonal]
private theorem householder_refl_swap_aux {n : ℕ} (x y : EuclideanSpace ℂ (Fin n))
    (hnorm : ‖x‖ = ‖y‖) (him : (@inner ℂ _ _ x y).im = 0) (c : ℝ)
    (hc : c = if ‖x - y‖ ^ 2 ≠ 0 then 2 / (‖x - y‖ ^ 2) else 0) :
    let u := x - y
    let M : Matrix (Fin n) (Fin n) ℂ := 1 - c • Matrix.vecMulVec u.ofLp (star u.ofLp)
    M ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ M *ᵥ x.ofLp = y.ofLp ∧ M *ᵥ y.ofLp = x.ofLp := by
  intro u M
  by_cases hxy : x = y
  · have hs0 : ‖u‖ ^ 2 = 0 := by simp [u, hxy]
    have hM1 : M = 1 := by simp [M, hc, u, hs0]
    exact ⟨hM1 ▸ Submonoid.one_mem _, by simp [hM1, hxy], by simp [hM1, hxy]⟩
  · have hs_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    have hc_pos : c = 2 / (‖u‖ ^ 2) := by simp [hc, u, hs_ne]
    have huu : star u.ofLp ⬝ᵥ u.ofLp = algebraMap ℝ ℂ (‖u‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, RCLike.algebraMap_eq_ofReal]
      simp [dotProduct, RCLike.conj_mul]
    have hceq : c * c * ‖u‖ ^ 2 = 2 * c := by
      rw [hc_pos]
      field_simp
    have hM_mem : M ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.one_sub_smul_vecMulVec_mem_unitary huu hceq
    have horth : star u.ofLp ⬝ᵥ (x + y).ofLp = 0 := by
      have hin_eq : star u.ofLp ⬝ᵥ (x + y).ofLp = @inner ℂ _ _ u (x + y) := by
        rw [PiLp.inner_apply]
        simp [dotProduct, mul_comm]
      have hyx : @inner ℂ _ _ y x = @inner ℂ _ _ x y := by
        rw [← inner_conj_symm y x, Complex.conj_eq_iff_im.mpr him]
      rw [hin_eq, show u = x - y from rfl, inner_sub_left, inner_add_right, inner_add_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm, hyx]
      ring
    have hMu : M *ᵥ u.ofLp = -u.ofLp := funext fun j ↦ by
      simp only [M, hc_pos, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, huu, RCLike.algebraMap_eq_ofReal, Pi.sub_apply, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.neg_apply, Complex.real_smul]
      have hprod : ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) = 2 := by
        norm_cast
        exact div_mul_cancel₀ 2 hs_ne
      linear_combination -u.ofLp j * hprod
    have hMsum : M *ᵥ (x + y).ofLp = (x + y).ofLp := by
      rw [show M = 1 - c • Matrix.vecMulVec u.ofLp (star u.ofLp) from rfl, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, horth]
      simp
    have hx_d : (2 : ℂ) • x.ofLp = u.ofLp + (x + y).ofLp := funext fun j ↦ by
      simp only [u, Pi.smul_apply, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.sub_apply,
        smul_eq_mul]
      ring
    have hy_d : (2 : ℂ) • y.ofLp = (x + y).ofLp - u.ofLp := funext fun j ↦ by
      simp only [u, Pi.smul_apply, Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        smul_eq_mul]
      ring
    have h2x : (2 : ℂ) • (M *ᵥ x.ofLp) = (2 : ℂ) • y.ofLp := by
      rw [← Matrix.mulVec_smul, hx_d, Matrix.mulVec_add, hMu, hMsum, hy_d]
      abel
    have h2y : (2 : ℂ) • (M *ᵥ y.ofLp) = (2 : ℂ) • x.ofLp := by
      rw [← Matrix.mulVec_smul, hy_d, Matrix.mulVec_sub, hMsum, hMu, hx_d]
      abel
    exact ⟨hM_mem, smul_right_injective _ (two_ne_zero' ℂ) h2x,
      smul_right_injective _ (two_ne_zero' ℂ) h2y⟩
/-- Householder unitary reflection swapping equal-norm vectors with real inner product. -/
theorem householder_swap_real_inner {n : ℕ} (x y : EuclideanSpace ℂ (Fin n))
    (hnorm : ‖x‖ = ‖y‖) (him : (@inner ℂ _ _ x y).im = 0) :
    ∃ H : Matrix.unitaryGroup (Fin n) ℂ,
      H.1 *ᵥ x.ofLp = y.ofLp ∧ H.1 *ᵥ y.ofLp = x.ofLp := by
  obtain ⟨hM, hx, hy⟩ := householder_refl_swap_aux x y hnorm him
    (if ‖x - y‖ ^ 2 ≠ 0 then 2 / (‖x - y‖ ^ 2) else 0) rfl
  exact ⟨⟨_, hM⟩, hx, hy⟩
private theorem unitPhase_norm (z : ℂ) :
    ‖(if ‖z‖ ≠ 0 then z / (‖z‖ : ℂ) else 1 : ℂ)‖ = 1 := by
  by_cases hr0 : ‖z‖ = 0
  · simp [hr0]
  · simp [hr0]
/-- Constructive unitary compression of $x \in \mathbb{C}^n$ onto $\|x\| e_k$. -/
noncomputable def axisCompressUnitary {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  let r : ℝ := ‖x.ofLp k‖
  let ω : ℂ := if r ≠ 0 then x.ofLp k / (r : ℂ) else 1
  let u : EuclideanSpace ℂ (Fin n) := (star ω) • x - (‖x‖ : ℂ) • EuclideanSpace.single k 1
  let s : ℝ := ‖u‖ ^ 2
  let c : ℝ := if s ≠ 0 then 2 / s else 0
  ⟨(1 - c • Matrix.vecMulVec u.ofLp (star u.ofLp)) *
      ((star ω) • (1 : Matrix (Fin n) (Fin n) ℂ)), by
    have hscale : (star ω) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        star_star, Matrix.conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul,
        RCLike.star_def, Complex.conj_mul', show ‖ω‖ = 1 from unitPhase_norm (x.ofLp k)]
      norm_num
    have hrefl : (1 - c • Matrix.vecMulVec u.ofLp (star u.ofLp)) ∈
        Matrix.unitaryGroup (Fin n) ℂ := by
      by_cases hs0 : s = 0
      · simp [c, hs0]
      · have hc_eq : c = 2 / s := by simp [c, hs0]
        rw [hc_eq]
        have huu : star u.ofLp ⬝ᵥ u.ofLp = algebraMap ℝ ℂ s := by
          rw [show s = ‖u‖ ^ 2 from rfl, EuclideanSpace.norm_sq_eq, RCLike.algebraMap_eq_ofReal]
          simp [dotProduct, RCLike.conj_mul]
        exact Matrix.one_sub_smul_vecMulVec_mem_unitary huu (by field_simp)
    exact Submonoid.mul_mem _ hrefl hscale⟩
/-- `axisCompressUnitary k x` sends $x$ onto the nonnegative real ray $\|x\| e_k$. -/
theorem axisCompressUnitary_apply {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    (axisCompressUnitary k x).1 *ᵥ x.ofLp =
      ((‖x‖ : ℂ) • EuclideanSpace.single k (1 : ℂ)).ofLp := by
  let r : ℝ := ‖x.ofLp k‖
  let ω : ℂ := if r ≠ 0 then x.ofLp k / (r : ℂ) else 1
  let x' : EuclideanSpace ℂ (Fin n) := (star ω) • x
  let y : EuclideanSpace ℂ (Fin n) := (‖x‖ : ℂ) • EuclideanSpace.single k 1
  have hω_polar : star ω * x.ofLp k = (r : ℂ) := by
    by_cases hr0 : r = 0
    · simp [norm_eq_zero.mp hr0, hr0]
    · have hω_eq : ω = x.ofLp k / (r : ℂ) := by simp [ω, hr0]
      rw [hω_eq, star_div₀, RCLike.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', show ‖x.ofLp k‖ = r from rfl, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr0)]
  have hx'_norm : ‖x'‖ = ‖y‖ := by
    simp [x', y, norm_smul, show ‖ω‖ = 1 from unitPhase_norm (x.ofLp k)]
  have him : (@inner ℂ _ _ x' y).im = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp only [x', y, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, RCLike.inner_apply]
      rw [← RCLike.star_def, hω_polar, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    · exact fun j _ hjk ↦ by simp [y, hjk]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  obtain ⟨_, hswap, _⟩ := householder_refl_swap_aux x' y hx'_norm him
    (if ‖x' - y‖ ^ 2 ≠ 0 then 2 / (‖x' - y‖ ^ 2) else 0) rfl
  change ((1 - (if ‖x' - y‖ ^ 2 ≠ 0 then 2 / (‖x' - y‖ ^ 2) else 0) •
    Matrix.vecMulVec (x' - y).ofLp (star (x' - y).ofLp)) *
    ((star ω) • (1 : Matrix (Fin n) (Fin n) ℂ))) *ᵥ x.ofLp = y.ofLp
  rw [← Matrix.mulVec_mulVec,
    show ((star ω) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x.ofLp = x'.ofLp by
      simp [x', Matrix.smul_mulVec], hswap]
/-- Norm-orbit transitivity on $\mathbb{C}^n$ under `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_unitary_mulVec_eq_iff {n : ℕ} (v w : Fin n → ℂ) :
    (∃ u : Matrix.unitaryGroup (Fin n) ℂ, u.1 *ᵥ v = w) ↔
      ∑ i : Fin n, ‖v i‖ ^ 2 = ∑ i : Fin n, ‖w i‖ ^ 2 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hdot : star (u.1 *ᵥ v) ⬝ᵥ (u.1 *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        show u.1ᴴ * u.1 = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2,
        Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, star_mul_self_re_norm] at hre
    exact hre.symm
  · intro hsum
    cases n with
    | zero => exact ⟨1, Subsingleton.elim _ _⟩
    | succ m =>
      let xv : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 v
      let xw : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 w
      have hnorm_eq : ‖xv‖ = ‖xw‖ := (sq_eq_sq₀ (norm_nonneg xv) (norm_nonneg xw)).mp
        (by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsum])
      let u₁ := axisCompressUnitary (Fin.last m) xv
      let u₂ := axisCompressUnitary (Fin.last m) xw
      refine ⟨star u₂ * u₁, ?_⟩
      have hinv : (star u₂).1 * u₂.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp u₂.2
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec v (star u₂).1 u₁.1,
        show v = xv.ofLp from rfl, axisCompressUnitary_apply (Fin.last m) xv, hnorm_eq,
        ← axisCompressUnitary_apply (Fin.last m) xw, show xw.ofLp = w from rfl,
        Matrix.mulVec_mulVec w (star u₂).1 u₂.1, hinv, Matrix.one_mulVec]
private theorem diag_conj_by_negConjDiag {n : ℕ} (d v : Fin n → ℂ) :
    (negConjDiag v).1 * Matrix.diagonal d * (negConjDiag v).1ᴴ = Matrix.diagonal d := by
  have hcomm : (negConjDiag v).1 * Matrix.diagonal d = Matrix.diagonal d * (negConjDiag v).1 := by
    simp only [negConjDiag, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)
  have hΔu : (negConjDiag v).1 * (negConjDiag v).1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (negConjDiag v).2
  rw [hcomm, Matrix.mul_assoc, hΔu, Matrix.mul_one]
/-- Adjoint $U(n)$-orbit equivalence sending every skew-Hermitian $X$ to $X^{\mathsf{T}}$. -/
theorem exists_codim_conj_skew_eq_tr {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hX : Xᴴ = -X) :
    ∃ u : Matrix.unitaryGroup (Fin n) ℂ,
      (unitaryCodimHom n u).1 * X * (unitaryCodimHom n u).1ᴴ = Xᵀ := by
  let B := blockOfMatrix X
  have hB_eq : blockToMatrix B = X := blockToMatrix_blockOfMatrix X
  rw [← hB_eq] at hX
  obtain ⟨hcore, hrow, _⟩ := (isSkewHermitian_blockToMatrix B).mp hX
  have hHerm : (Complex.I • B.core).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I, hcore,
      smul_neg, neg_smul, neg_neg]
  obtain ⟨U₀, d_real, hsp⟩ : ∃ (U₀ : Matrix.unitaryGroup (Fin n) ℂ) (d_real : Fin n → ℝ),
      U₀.1 * (Complex.I • B.core) * U₀.1ᴴ = Matrix.diagonal (RCLike.ofReal ∘ d_real) :=
    ⟨star hHerm.eigenvectorUnitary, hHerm.eigenvalues,
      hHerm.conjStarAlgAut_star_eigenvectorUnitary⟩
  let d : Fin n → ℂ := fun i ↦ -Complex.I * (d_real i : ℂ)
  have hdiag : U₀.1 * B.core * U₀.1ᴴ = Matrix.diagonal d := by
    have hmul := congrArg ((-Complex.I) • ·) hsp
    have hI : -Complex.I * Complex.I = (1 : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hI, one_smul] at hmul
    rw [hmul]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [d]
    · simp [Matrix.diagonal_apply_ne _ hij]
  let Δ : Matrix.unitaryGroup (Fin n) ℂ := negConjDiag (U₀.1 *ᵥ B.colBorder)
  let u : Matrix.unitaryGroup (Fin n) ℂ := unitaryTranspose n U₀ * Δ * U₀
  refine ⟨u, ?_⟩
  rw [← hB_eq, ← blockToMatrix_conjByUnitary u B, ← blockToMatrix_tr B]
  have hU₀_inv : U₀.1ᴴ * U₀.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₀.2
  have hcore_eq : u.1 * B.core * u.1ᴴ = B.coreᵀ := by
    have hu_conj : u.1ᴴ = U₀.1ᴴ * Δ.1ᴴ * (U₀.1ᵀ)ᴴ := by
      change (U₀.1ᵀ * Δ.1 * U₀.1)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc u.1 * B.core * u.1ᴴ
        = U₀.1ᵀ * (Δ.1 * (U₀.1 * B.core * U₀.1ᴴ) * Δ.1ᴴ) * (U₀.1ᵀ)ᴴ := by
          rw [hu_conj]
          simp only [u, Submonoid.coe_mul, coe_unitaryTranspose, Matrix.mul_assoc]
      _ = (U₀.1ᴴ * Matrix.diagonal d * U₀.1)ᵀ := by
          rw [hdiag, diag_conj_by_negConjDiag,
            Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.coreᵀ := by
          apply congrArg Matrix.transpose
          rw [← hdiag]
          calc U₀.1ᴴ * (U₀.1 * B.core * U₀.1ᴴ) * U₀.1
              = (U₀.1ᴴ * U₀.1) * B.core * (U₀.1ᴴ * U₀.1) := by simp only [Matrix.mul_assoc]
            _ = B.core := by rw [hU₀_inv, Matrix.one_mul, Matrix.mul_one]
  have hcol_eq : u.1 *ᵥ B.colBorder = B.rowBorder := by
    change (U₀.1ᵀ * Δ.1 * U₀.1) *ᵥ B.colBorder = B.rowBorder
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, negConjDiag_mulVec]
    have hstar_mv : -star (U₀.1 *ᵥ B.colBorder) = -(U₀.1.map star *ᵥ star B.colBorder) :=
      congrArg Neg.neg (funext fun _ ↦ by simp [Matrix.mulVec, dotProduct])
    have htr_id : U₀.1ᵀ * U₀.1.map star = 1 := by
      rw [← Matrix.conjTranspose_transpose]
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hU₀_inv
    rw [hstar_mv, Matrix.mulVec_neg, Matrix.mulVec_mulVec, htr_id, Matrix.one_mulVec, hrow]
  have hrow_eq : (u.1.map star) *ᵥ B.rowBorder = B.colBorder := by
    have hconj_col := congrArg star hcol_eq
    rw [show star (u.1 *ᵥ B.colBorder) = (u.1.map star) *ᵥ star B.colBorder from
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]] at hconj_col
    have hneg := congrArg Neg.neg hconj_col
    rw [← Matrix.mulVec_neg, ← hrow] at hneg
    rw [hneg, hrow, star_neg, star_star, neg_neg]
  exact congrArg blockToMatrix (borderedBlock_ext hcore_eq hcol_eq hrow_eq rfl)

/-! ### 4. Gelfand's anti-involution trick and codimension-one bi-invariant distributions -/

/-- Borel measurable sigma-algebra on `Matrix.unitaryGroup (Fin m) ℂ`. -/
noncomputable scoped instance instMeasurableUnitaryGroup (m : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ) := borel (Matrix.unitaryGroup (Fin m) ℂ)
/-- Borel measurable compatibility on `Matrix.unitaryGroup (Fin m) ℂ`. -/
scoped instance instBorelUnitaryGroup (m : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin m) ℂ) := ⟨rfl⟩
/-- **Gelfand's Anti-Involution Trick**: an anti-involution fixing $S$ forces $S$ to commute. -/
theorem gelfand_antiInvolution_comm {R : Type*} [Mul R] (τ : R → R)
    (hanti : ∀ x y : R, τ (x * y) = τ y * τ x) {S : Set R}
    (hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hS_fix : ∀ x ∈ S, τ x = x)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) : a * b = b * a :=
  (hS_fix (a * b) (hS_mul a ha b hb)).symm.trans
    ((hanti a b).trans (congrArg₂ (· * ·) (hS_fix b hb) (hS_fix a ha)))
/-- Continuous linear functional $T : E \toL[\mathbb{C}] \mathbb{C}$ invariant under `biAct`. -/
def IsAbstractBiInvariantDist {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (biAct : H → H → (E →L[ℂ] E)) (T : E →L[ℂ] ℂ) : Prop :=
  ∀ h₁ h₂ : H, ∀ φ : E, T (biAct h₁ h₂ φ) = T φ
/-- Abstract orbital-projection Gelfand criterion for continuous linear functionals. -/
theorem abstract_gelfand_dist_crit {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (biAct : H → H → (E →L[ℂ] E)) (orbProj tauOp : E →L[ℂ] E)
    (hproj_tau : orbProj.comp tauOp = orbProj) {T : E →L[ℂ] ℂ}
    (hT : IsAbstractBiInvariantDist biAct T)
    (hT_proj : ∀ φ : E, (∀ h₁ h₂ : H, T (biAct h₁ h₂ φ) = T φ) → T (orbProj φ) = T φ) :
    T.comp tauOp = T :=
  ContinuousLinearMap.ext fun φ ↦
    (hT_proj (tauOp φ) fun h₁ h₂ ↦ hT h₁ h₂ (tauOp φ)).symm.trans
      ((congrArg T (DFunLike.congr_fun hproj_tau φ)).trans (hT_proj φ fun h₁ h₂ ↦ hT h₁ h₂ φ))
/-- Double-coset classification for $U(n) \hookrightarrow U(n + 1)$ by corner entry. -/
theorem codim_doubleCoset_iff_last_eq {n : ℕ} (g₁ g₂ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (∃ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ,
      unitaryCodimHom n h₁ * g₁ * unitaryCodimHom n h₂ = g₂) ↔
      g₁.1 (Fin.last n) (Fin.last n) = g₂.1 (Fin.last n) (Fin.last n) := by
  constructor
  · rintro ⟨h₁, h₂, rfl⟩
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · intro hlast
    let v₁ : Fin n → ℂ := fun i ↦ g₁.1 i.castSucc (Fin.last n)
    let v₂ : Fin n → ℂ := fun i ↦ g₂.1 i.castSucc (Fin.last n)
    have hnorm : ∑ i : Fin n, ‖v₁ i‖ ^ 2 = ∑ i : Fin n, ‖v₂ i‖ ^ 2 := by
      rw [(unitary_border_norm_sq_eq g₁).1, (unitary_border_norm_sq_eq g₂).1, hlast]
    obtain ⟨u, hu⟩ := (exists_unitary_mulVec_eq_iff v₁ v₂).mpr hnorm
    set g' : Matrix.unitaryGroup (Fin (n + 1)) ℂ := unitaryCodimHom n u * g₁
    have hcol (x : Fin (n + 1)) : g'.1 x (Fin.last n) = g₂.1 x (Fin.last n) := Fin.lastCases
      (by simpa [g', Matrix.mul_apply, Fin.sum_univ_castSucc] using hlast)
      (fun i ↦ by
        simpa [g', v₁, v₂, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
          using congrFun hu i) x
    set k : Matrix.unitaryGroup (Fin (n + 1)) ℂ := star g' * g₂
    have hk_last : k.1 (Fin.last n) (Fin.last n) = 1 := by
      have hg₂u : (g₂.1ᴴ * g₂.1) (Fin.last n) (Fin.last n) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp g₂.2) (Fin.last n)) (Fin.last n)
      rw [show k.1 = g'.1ᴴ * g₂.1 by simp [k, Matrix.star_eq_conjTranspose], Matrix.mul_apply]
      rw [Matrix.mul_apply] at hg₂u
      simpa [Matrix.conjTranspose_apply, hcol] using hg₂u
    obtain ⟨h₂, hh₂⟩ := (mem_range_unitaryCodimHom_iff n k).mpr hk_last
    have hinv : g' * star g' = 1 := mul_inv_cancel g'
    exact ⟨u, h₂, by
      rw [show unitaryCodimHom n u * g₁ = g' from rfl, hh₂, ← mul_assoc g' (star g') g₂, hinv,
        one_mul]⟩
/-- Every $g \in U(n + 1)$ lies in the same $U(n) \times U(n)$ double coset as $g^{\mathsf{T}}$. -/
theorem exists_codim_doubleCoset_tr {n : ℕ} (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ,
      unitaryCodimHom n h₁ * g * unitaryCodimHom n h₂ = unitaryTranspose (n + 1) g :=
  (codim_doubleCoset_iff_last_eq g (unitaryTranspose (n + 1) g)).mpr rfl
/-- Two-sided translation action of $U(n) \times U(n)$ on $C(U(n + 1), \mathbb{C})$. -/
noncomputable def codimBiAct (n : ℕ) (h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ) →L[ℂ] C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fun g ↦ φ (unitaryCodimHom n h₁ * g * unitaryCodimHom n h₂),
        φ.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl }
    1 fun φ ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun _ ↦ φ.norm_coe_le_norm _
private theorem codimBiAct_apply (n : ℕ) (h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ)
    (φ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ)) (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    codimBiAct n h₁ h₂ φ g = φ (unitaryCodimHom n h₁ * g * unitaryCodimHom n h₂) := rfl
/-- Transpose pullback operator $(\tau^* \varphi)(g) = \varphi(g^{\mathsf{T}})$ on $C(U(m))$. -/
noncomputable def unitaryTransposePullback (m : ℕ) :
    C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) →L[ℂ] C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fun g ↦ φ (unitaryTranspose m g),
        φ.continuous.comp (continuous_induced_rng.mpr (continuous_subtype_val.matrix_transpose))⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl }
    1 fun φ ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun _ ↦ φ.norm_coe_le_norm _
private theorem unitaryTransposePullback_apply (m : ℕ)
    (φ : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ)) (g : Matrix.unitaryGroup (Fin m) ℂ) :
    unitaryTransposePullback m φ g = φ (unitaryTranspose m g) := rfl
private theorem integral_unitaryTranspose_eq {m : ℕ} (F : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ)) :
    ∫ u, F (unitaryTranspose m u) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ) =
      ∫ u, F u ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ) := by
  set μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ)
  let e : Matrix.unitaryGroup (Fin m) ℂ ≃* Matrix.unitaryGroup (Fin m) ℂ :=
    { toFun := fun u ↦ ⟨u.1.map star, Matrix.map_star_mem_unitaryGroup_iff.mpr u.2⟩
      invFun := fun u ↦ ⟨u.1.map star, Matrix.map_star_mem_unitaryGroup_iff.mpr u.2⟩
      left_inv := fun u ↦ Subtype.ext (Matrix.ext fun _ _ ↦ star_star _)
      right_inv := fun u ↦ Subtype.ext (Matrix.ext fun _ _ ↦ star_star _)
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]) }
  have he_cont : Continuous e :=
    continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp (continuous_subtype_val.matrix_elem i j))
  have he_meas : Measurable e := he_cont.measurable
  have hleft : (Measure.map e μ).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (measurable_const_mul g) he_meas,
      show (fun x ↦ g * x) ∘ e = e ∘ (fun x ↦ e.symm g * x) from funext fun _ ↦ by simp [map_mul],
      ← Measure.map_map he_meas (measurable_const_mul (e.symm g)),
      map_mul_left_eq_self μ (e.symm g)]⟩
  have hmap : Measure.map e μ = μ :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq (Measure.map e μ) μ
      (by rw [Measure.map_apply he_meas MeasurableSet.univ, Set.preimage_univ])
  have heq_fn (u : Matrix.unitaryGroup (Fin m) ℂ) : unitaryTranspose m u = (e u)⁻¹ :=
    Subtype.ext (Matrix.ext fun i j ↦ by
      change u.1 j i = star ((u.1.map star) j i)
      simp)
  simp_rw [heq_fn]
  let F_inv : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) :=
    F.comp (Homeomorph.inv (Matrix.unitaryGroup (Fin m) ℂ) : C(_, _))
  calc ∫ u, F_inv (e u) ∂μ = ∫ u, F_inv u ∂Measure.map e μ :=
        (integral_map he_meas.aemeasurable F_inv.continuous.aestronglyMeasurable).symm
    _ = ∫ u, F u⁻¹ ∂μ := by
        rw [hmap]
        rfl
    _ = ∫ u, F u ∂μ := integral_inv_eq_self F μ
/-- Normalized Haar convolution $(f_1 * f_2)(x) = \int_{U(m)} f_1(z) f_2(z^* x)\,d\mu(z)$. -/
noncomputable def unitaryGroupConv (m : ℕ) (f₁ f₂ : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ)) :
    C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) :=
  (TauCeti.haarAverage (Matrix.unitaryGroup (Fin m) ℂ) (𝕜 := ℂ) (V := ℂ) :
      C(C(Matrix.unitaryGroup (Fin m) ℂ, ℂ), ℂ)).comp
    (ContinuousMap.curry ⟨fun p : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin m) ℂ ↦
      f₁ p.2 * f₂ (star p.2 * p.1), (f₁.continuous.comp continuous_snd).mul
        (f₂.continuous.comp ((continuous_snd.star).mul continuous_fst))⟩)
private theorem unitaryGroupConv_apply (m : ℕ) (f₁ f₂ : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ))
    (x : Matrix.unitaryGroup (Fin m) ℂ) : unitaryGroupConv m f₁ f₂ x =
      ∫ z, f₁ z * f₂ (star z * x) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ) := by
  simp [unitaryGroupConv, TauCeti.haarAverage_apply]
/-- Transpose pullback reverses normalized Haar convolution on $C(U(m), \mathbb{C})$. -/
theorem continuousConv_transposePull (m : ℕ) (f₁ f₂ : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ)) :
    unitaryGroupConv m (unitaryTransposePullback m f₂) (unitaryTransposePullback m f₁) =
      unitaryTransposePullback m (unitaryGroupConv m f₁ f₂) := by
  ext x
  rw [unitaryGroupConv_apply, unitaryTransposePullback_apply, unitaryGroupConv_apply]
  simp only [unitaryTransposePullback_apply]
  let G : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) :=
    ⟨fun u ↦ f₂ u * f₁ (unitaryTranspose m x * star u),
      f₂.continuous.mul (f₁.continuous.comp (continuous_const.mul continuous_id.star))⟩
  have h1 : (∫ z, f₂ (unitaryTranspose m z) * f₁ (unitaryTranspose m (star z * x))
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ)) =
      ∫ u, G (unitaryTranspose m u) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [G, ContinuousMap.coe_mk]
      rw [unitaryTranspose_mul,
        show unitaryTranspose m (star z) = star (unitaryTranspose m z) from rfl])
  rw [h1, integral_unitaryTranspose_eq G]
  have hstar_inv (u : Matrix.unitaryGroup (Fin m) ℂ) : star u = u⁻¹ := rfl
  simp_rw [G, ContinuousMap.coe_mk, hstar_inv]
  rw [← integral_inv_eq_self (fun u ↦ f₂ u * f₁ (unitaryTranspose m x * u⁻¹))
      (TauCeti.haarProb _),
    show (fun u ↦ f₂ u⁻¹ * f₁ (unitaryTranspose m x * u⁻¹⁻¹)) =
      fun u ↦ f₂ u⁻¹ * f₁ (unitaryTranspose m x * u) from funext fun _ ↦ by simp,
    ← integral_mul_left_eq_self
      (fun u ↦ f₂ u⁻¹ * f₁ (unitaryTranspose m x * u)) (unitaryTranspose m x)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [mul_inv_cancel_left (unitaryTranspose m x) z,
    show ((unitaryTranspose m x)⁻¹ * z)⁻¹ = z⁻¹ * unitaryTranspose m x by group, mul_comm]
/-- Continuous linear functionals on $C(U(n + 1), \mathbb{C})$ bi-invariant under $U(n)$. -/
def IsCodimBiInvariantDist (n : ℕ)
    (T : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ,
    ∀ φ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ), T (codimBiAct n h₁ h₂ φ) = T φ
/-- Transpose pullback $T^\tau(\varphi) = T(\varphi \circ \tau)$ on $C(U(m), \mathbb{C})$. -/
noncomputable def distTransposePullback (m : ℕ)
    (T : C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) →L[ℂ] ℂ) :
    C(Matrix.unitaryGroup (Fin m) ℂ, ℂ) →L[ℂ] ℂ := T.comp (unitaryTransposePullback m)
private theorem continuous_unitaryCodimHom (n : ℕ) : Continuous (unitaryCodimHom n) :=
  continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
    Fin.lastCases
      (Fin.lastCases (by simpa [codimEmbed] using continuous_const)
        (fun _ ↦ by simpa [codimEmbed] using continuous_const) j)
      (fun i₀ ↦ Fin.lastCases (by simpa [codimEmbed] using continuous_const)
        (fun j₀ ↦ by simpa [codimEmbed] using continuous_subtype_val.matrix_elem i₀ j₀) j) i)
section GroupOrbitalAvg
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
  [BorelSpace H]
private theorem exists_compactActionAvg (act : H → G → G)
    (hact : Continuous fun p : H × G ↦ act p.1 p.2) :
    ∃ A : C(G, ℂ) →L[ℂ] C(G, ℂ),
      (∀ (φ : C(G, ℂ)) (g : G), A φ g = ∫ h, φ (act h g) ∂TauCeti.haarProb H) ∧
      (∀ (T : C(G, ℂ) →L[ℂ] ℂ) (φ : C(G, ℂ)),
        (∀ h : H, ∀ ψ : C(G, ℂ), (∀ g : G, ψ g = φ (act h g)) → T ψ = T φ) → T (A φ) = T φ) := by
  let A : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
    (TauCeti.haarAverage H (𝕜 := ℂ) (V := C(G, ℂ))).comp
      (LinearMap.mkContinuous
        ({ toFun := fun φ ↦ ContinuousMap.curry ⟨fun p : H × G ↦ φ (act p.1 p.2),
             φ.continuous.comp hact⟩
           map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
           map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl } :
          C(G, ℂ) →ₗ[ℂ] C(H, C(G, ℂ)))
        1 fun φ ↦ by
          rw [one_mul]
          exact (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun _ ↦
            (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun _ ↦ φ.norm_coe_le_norm _)
  refine ⟨A, fun φ g ↦ ?_, fun T φ hT ↦ ?_⟩
  · simpa [A, TauCeti.haarAverage_apply] using
      (ContinuousLinearMap.haarAverage_comp_comm H (ContinuousMap.evalCLM ℂ g)
        (ContinuousMap.curry ⟨fun p : H × G ↦ φ (act p.1 p.2), φ.continuous.comp hact⟩)).symm
  · let F := ContinuousMap.curry ⟨fun p : H × G ↦ φ (act p.1 p.2), φ.continuous.comp hact⟩
    have hconst : (T : C(C(G, ℂ), ℂ)).comp F = ContinuousMap.const H (T φ) :=
      ContinuousMap.ext fun h ↦ hT h (F h) fun _ ↦ rfl
    simpa [A, hconst] using (ContinuousLinearMap.haarAverage_comp_comm H T F).symm
end GroupOrbitalAvg
/-- Every $U(n)$-bi-invariant continuous linear functional on $C(U(n + 1), \mathbb{C})$ is
invariant under transpose pullback. -/
theorem distTransposePullback_eq_self {n : ℕ}
    {T : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ) →L[ℂ] ℂ}
    (hT : IsCodimBiInvariantDist n T) : distTransposePullback (n + 1) T = T := by
  obtain ⟨L, hL_eval, hL_clm⟩ := exists_compactActionAvg (fun h g ↦ unitaryCodimHom n h * g)
    (((continuous_unitaryCodimHom n).comp continuous_fst).mul continuous_snd)
  obtain ⟨R, hR_eval, hR_clm⟩ := exists_compactActionAvg (fun h g ↦ g * unitaryCodimHom n h)
    (continuous_snd.mul ((continuous_unitaryCodimHom n).comp continuous_fst))
  let orbProj := R.comp L
  have hT_L (ψ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ)) : T (L ψ) = T ψ :=
    hL_clm T ψ fun h₁ χ hχ ↦ by
      rw [show χ = codimBiAct n h₁ 1 ψ from
        ContinuousMap.ext fun g ↦ by simp [hχ g, codimBiAct_apply]]
      exact hT h₁ 1 ψ
  have hT_R (ψ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ)) : T (R ψ) = T ψ :=
    hR_clm T ψ fun h₂ χ hχ ↦ by
      rw [show χ = codimBiAct n 1 h₂ ψ from
        ContinuousMap.ext fun g ↦ by simp [hχ g, codimBiAct_apply]]
      exact hT 1 h₂ ψ
  have hR_tau (φ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ)) :
      R (unitaryTransposePullback (n + 1) φ) = unitaryTransposePullback (n + 1) (L φ) :=
    ContinuousMap.ext fun g ↦ by
      rw [unitaryTransposePullback_apply, hR_eval, hL_eval]
      let H : C(Matrix.unitaryGroup (Fin n) ℂ, ℂ) :=
        ⟨fun h ↦ φ (unitaryCodimHom n h * unitaryTranspose (n + 1) g),
          φ.continuous.comp
            (((continuous_unitaryCodimHom n).comp continuous_id).mul continuous_const)⟩
      rw [show (∫ h₂, unitaryTransposePullback (n + 1) φ (g * unitaryCodimHom n h₂)
          ∂TauCeti.haarProb _) = ∫ h₂, H (unitaryTranspose n h₂) ∂TauCeti.haarProb _ from
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          simp [H, unitaryTransposePullback_apply, unitaryTranspose_mul,
            unitaryTranspose_codimHom]), integral_unitaryTranspose_eq H]
      rfl
  have hL_tau (φ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ)) :
      L (unitaryTransposePullback (n + 1) φ) = unitaryTransposePullback (n + 1) (R φ) :=
    ContinuousMap.ext fun g ↦ by
      rw [unitaryTransposePullback_apply, hL_eval, hR_eval]
      let H : C(Matrix.unitaryGroup (Fin n) ℂ, ℂ) :=
        ⟨fun h ↦ φ (unitaryTranspose (n + 1) g * unitaryCodimHom n h),
          φ.continuous.comp
            (continuous_const.mul ((continuous_unitaryCodimHom n).comp continuous_id))⟩
      rw [show (∫ h₁, unitaryTransposePullback (n + 1) φ (unitaryCodimHom n h₁ * g)
          ∂TauCeti.haarProb _) = ∫ h₁, H (unitaryTranspose n h₁) ∂TauCeti.haarProb _ from
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          simp [H, unitaryTransposePullback_apply, unitaryTranspose_mul,
            unitaryTranspose_codimHom]), integral_unitaryTranspose_eq H]
      rfl
  have horb_bi (φ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ))
      (u₁ u₂ : Matrix.unitaryGroup (Fin n) ℂ) (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
      orbProj φ (unitaryCodimHom n u₁ * g * unitaryCodimHom n u₂) = orbProj φ g := by
    change R (L φ) (unitaryCodimHom n u₁ * g * unitaryCodimHom n u₂) = R (L φ) g
    rw [hR_eval, hR_eval]
    have hstepR :
        (∫ h₂, L φ (unitaryCodimHom n u₁ * g * unitaryCodimHom n u₂ * unitaryCodimHom n h₂)
          ∂TauCeti.haarProb _) =
        ∫ h₂, L φ (unitaryCodimHom n u₁ * g * unitaryCodimHom n h₂) ∂TauCeti.haarProb _ := by
      simp_rw [mul_assoc (unitaryCodimHom n u₁ * g), ← map_mul]
      exact integral_mul_left_eq_self
        (fun h₂ ↦ L φ (unitaryCodimHom n u₁ * g * unitaryCodimHom n h₂)) u₂
    rw [hstepR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h₂ ↦ ?_)
    dsimp only
    rw [mul_assoc, hL_eval, hL_eval]
    simp_rw [← mul_assoc (unitaryCodimHom n _), ← map_mul]
    exact integral_mul_right_eq_self (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
      (fun h₁ ↦ φ (unitaryCodimHom n h₁ * g * unitaryCodimHom n h₂)) u₁
  ext φ
  calc (distTransposePullback (n + 1) T) φ
      = T (L (R (unitaryTransposePullback (n + 1) φ))) := by
        rw [hT_L, hT_R]
        rfl
    _ = T (unitaryTransposePullback (n + 1) (orbProj φ)) := by
        rw [hR_tau, hL_tau]
        rfl
    _ = T (orbProj φ) := congrArg T (ContinuousMap.ext fun g ↦ by
        obtain ⟨u₁, u₂, hu⟩ := exists_codim_doubleCoset_tr g
        rw [unitaryTransposePullback_apply, ← hu, horb_bi φ u₁ u₂ g])
    _ = T φ := by rw [show orbProj φ = R (L φ) from rfl, hT_R, hT_L]
/-- **Commutativity of the $U(n)$-Bi-Invariant Hecke Convolution Algebra on $U(n + 1)$**. -/
theorem codim_hecke_conv_comm {n : ℕ} (f₁ f₂ : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ))
    (hf₁ : ∀ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ, codimBiAct n h₁ h₂ f₁ = f₁)
    (hf₂ : ∀ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ, codimBiAct n h₁ h₂ f₂ = f₂) :
    unitaryGroupConv (n + 1) f₁ f₂ = unitaryGroupConv (n + 1) f₂ f₁ := by
  have hfix (f : C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ))
      (hf : ∀ h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ, codimBiAct n h₁ h₂ f = f) :
      unitaryTransposePullback (n + 1) f = f := ContinuousMap.ext fun g ↦ by
    obtain ⟨u₁, u₂, hu⟩ := exists_codim_doubleCoset_tr g
    rw [unitaryTransposePullback_apply, ← hu, ← codimBiAct_apply]
    exact DFunLike.congr_fun (hf u₁ u₂) g
  calc unitaryGroupConv (n + 1) f₁ f₂
      = unitaryTransposePullback (n + 1)
          (unitaryTransposePullback (n + 1) (unitaryGroupConv (n + 1) f₁ f₂)) :=
        ContinuousMap.ext fun _ ↦ by simp [unitaryTransposePullback_apply]
    _ = unitaryTransposePullback (n + 1) (unitaryGroupConv (n + 1)
          (unitaryTransposePullback (n + 1) f₂) (unitaryTransposePullback (n + 1) f₁)) := by
        rw [← continuousConv_transposePull]
    _ = unitaryTransposePullback (n + 1) (unitaryGroupConv (n + 1) f₂ f₁) := by
        rw [hfix f₂ hf₂, hfix f₁ hf₁]
    _ = unitaryGroupConv (n + 1) f₂ f₁ := hfix _ fun h₁ h₂ ↦ ContinuousMap.ext fun x ↦ by
        rw [codimBiAct_apply, unitaryGroupConv_apply, unitaryGroupConv_apply,
          ← integral_mul_left_eq_self
            (fun z ↦ f₂ z * f₁ (star z * (unitaryCodimHom n h₁ * x * unitaryCodimHom n h₂)))
            (unitaryCodimHom n h₁)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        have hstar_mul : star (unitaryCodimHom n h₁ * z) *
            (unitaryCodimHom n h₁ * x * unitaryCodimHom n h₂) =
            unitaryCodimHom n 1 * (star z * x) * unitaryCodimHom n h₂ := by
          have hstar (u : Matrix.unitaryGroup (Fin (n + 1)) ℂ) : star u = u⁻¹ := rfl
          simp only [map_one, hstar]
          group
        rw [hstar_mul,
          show f₂ (unitaryCodimHom n h₁ * z) = f₂ z by
            simpa [codimBiAct_apply] using DFunLike.congr_fun (hf₂ h₁ 1) z,
          show f₁ (unitaryCodimHom n 1 * (star z * x) * unitaryCodimHom n h₂) =
            f₁ (star z * x) from DFunLike.congr_fun (hf₁ 1 h₂) (star z * x)]

/-! ### 5. Concrete ground producers and sharpness counterexamples -/
/-- Indefinite signature $(2, 1)$ record for $U(2, 1)$. -/
def sigU21 : HermitianSignature := ⟨2, 1⟩
/-- Indefinite signature $(2, 2)$ record for $U(2, 2)$. -/
def sigU22 : HermitianSignature := ⟨2, 2⟩
/-- Trace of `signatureMatOf sigU21` equals $1$. -/
theorem signatureMatOf_sigU21_trace : (signatureMatOf sigU21).trace = 1 := by
  change (signatureMatrix 2 1).trace = 1
  simp [signatureMatrix, Matrix.trace, Fin.sum_univ_three]
/-- Trace of `signatureMatOf sigU22` equals $0$. -/
theorem signatureMatOf_sigU22_trace : (signatureMatOf sigU22).trace = 0 := by
  change (signatureMatrix 2 2).trace = 0
  simp [signatureMatrix, Matrix.trace, Fin.sum_univ_four]
/-- Explicit rational hyperbolic boost matrix in $U(2, 1)$ with $(5 / 4)^2 - (3 / 4)^2 = 1$. -/
noncomputable def boostU21 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 5 / 4, 3 / 4], ![0, 3 / 4, 5 / 4]]
/-- Explicit rational hyperbolic boost matrix in $U(2, 2)$ with $(5 / 3)^2 - (4 / 3)^2 = 1$. -/
noncomputable def boostU22 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![5 / 3, 0, 4 / 3, 0], ![0, 1, 0, 0], ![4 / 3, 0, 5 / 3, 0], ![0, 0, 0, 1]]
/-- `boostU21` belongs to the indefinite unitary group $U(2, 1)$. -/
theorem isIndefiniteUnitary_boostU21 :
    IsIndefiniteUnitary sigU21.posDim sigU21.negDim boostU21 := by
  change boostU21ᴴ * signatureMatrix 2 1 * boostU21 = signatureMatrix 2 1
  suffices ∀ i j : Fin 3, (boostU21ᴴ * signatureMatrix 2 1 * boostU21) i j =
      signatureMatrix 2 1 i j from Matrix.ext this
  simp [Fin.forall_fin_succ, boostU21, signatureMatrix, Matrix.mul_apply, Fin.sum_univ_three,
    map_ofNat]
  norm_num
/-- `boostU22` belongs to the indefinite unitary group $U(2, 2)$. -/
theorem isIndefiniteUnitary_boostU22 :
    IsIndefiniteUnitary sigU22.posDim sigU22.negDim boostU22 := by
  change boostU22ᴴ * signatureMatrix 2 2 * boostU22 = signatureMatrix 2 2
  suffices ∀ i j : Fin 4, (boostU22ᴴ * signatureMatrix 2 2 * boostU22) i j =
      signatureMatrix 2 2 i j from Matrix.ext this
  simp [Fin.forall_fin_succ, boostU22, signatureMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    map_ofNat]
  norm_num
/-- Explicit closed skew-Hermitian `BorderedBlock 2` producer for $U(2) \hookrightarrow U(3)$. -/
def skewBorderU2 : BorderedBlock 2 :=
  ⟨Matrix.of ![![Complex.I, 0], ![0, -(2 : ℂ) * Complex.I]], ![1, Complex.I],
    ![-1, Complex.I], Complex.I⟩
/-- Explicit closed skew-Hermitian `BorderedBlock 3` producer for $U(3) \hookrightarrow U(4)$. -/
def skewBorderU3 : BorderedBlock 3 :=
  ⟨Matrix.diagonal ![Complex.I, -Complex.I, (2 : ℂ) * Complex.I],
    ![1, Complex.I, 1 + Complex.I], ![-1, Complex.I, -1 + Complex.I], -Complex.I⟩
/-- `skewBorderU2` is skew-Hermitian and maps into $U(3)$ under `guardedCayley`. -/
theorem skewBorderU2_cayley_unitary :
    (blockToMatrix skewBorderU2)ᴴ = -blockToMatrix skewBorderU2 ∧
      ∃ h : IsUnit (1 + blockToMatrix skewBorderU2),
        guardedCayley (blockToMatrix skewBorderU2) h ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hskew : (blockToMatrix skewBorderU2)ᴴ = -blockToMatrix skewBorderU2 := by
    rw [isSkewHermitian_blockToMatrix]
    refine ⟨?_, ?_, by simp [skewBorderU2]⟩
    · suffices ∀ i j : Fin 2, skewBorderU2.coreᴴ i j = (-skewBorderU2.core) i j from Matrix.ext this
      simp [Fin.forall_fin_succ, skewBorderU2, map_ofNat]
    · suffices ∀ j : Fin 2, skewBorderU2.rowBorder j = (-star skewBorderU2.colBorder) j from
        funext this
      simp [Fin.forall_fin_succ, skewBorderU2]
  exact ⟨hskew, isUnit_one_add_of_skewHerm hskew,
    mem_unitaryGroup_guardedCayley hskew (isUnit_one_add_of_skewHerm hskew)⟩
/-- Conjugating `skewBorderU3` by `negConjDiag skewBorderU3.colBorder` yields its transpose. -/
theorem skewBorderU3_conj_transpose :
    (unitaryCodimHom 3 (negConjDiag skewBorderU3.colBorder)).1 * blockToMatrix skewBorderU3 *
      (unitaryCodimHom 3 (negConjDiag skewBorderU3.colBorder)).1ᴴ =
      (blockToMatrix skewBorderU3)ᵀ := by
  rw [← blockToMatrix_conjByUnitary, ← blockToMatrix_tr skewBorderU3]
  have hrow : skewBorderU3.rowBorder = -star skewBorderU3.colBorder := by
    suffices ∀ j : Fin 3, skewBorderU3.rowBorder j = (-star skewBorderU3.colBorder) j from
      funext this
    simp [Fin.forall_fin_succ, skewBorderU3]
    ring
  have hcore : (negConjDiag skewBorderU3.colBorder).1 * skewBorderU3.core *
      (negConjDiag skewBorderU3.colBorder).1ᴴ = skewBorderU3.coreᵀ := by
    simpa [skewBorderU3] using
      diag_conj_by_negConjDiag ![Complex.I, -Complex.I, (2 : ℂ) * Complex.I] skewBorderU3.colBorder
  have hcol : (negConjDiag skewBorderU3.colBorder).1 *ᵥ skewBorderU3.colBorder =
      skewBorderU3.rowBorder := by rw [negConjDiag_mulVec, hrow]
  have hrow' : ((negConjDiag skewBorderU3.colBorder).1.map star) *ᵥ skewBorderU3.rowBorder =
      skewBorderU3.colBorder := by
    have hc := congrArg star hcol
    rw [show star ((negConjDiag skewBorderU3.colBorder).1 *ᵥ skewBorderU3.colBorder) =
        ((negConjDiag skewBorderU3.colBorder).1.map star) *ᵥ star skewBorderU3.colBorder from
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]] at hc
    have hneg := congrArg Neg.neg hc
    rw [← Matrix.mulVec_neg, ← hrow] at hneg
    rw [hneg, hrow, star_neg, star_star, neg_neg]
  exact congrArg blockToMatrix (borderedBlock_ext hcore hcol hrow' rfl)
/-- Normalized Haar functional on $C(U(n + 1), \mathbb{C})$. -/
noncomputable def haarCodimBiInvariantDist (n : ℕ) :
    C(Matrix.unitaryGroup (Fin (n + 1)) ℂ, ℂ) →L[ℂ] ℂ :=
  TauCeti.haarAverage (Matrix.unitaryGroup (Fin (n + 1)) ℂ) (𝕜 := ℂ) (V := ℂ)
/-- `haarCodimBiInvariantDist 2` satisfies `IsAbstractBiInvariantDist (codimBiAct 2)`. -/
theorem isAbstractBiInvariantDist_haar :
    IsAbstractBiInvariantDist (codimBiAct 2) (haarCodimBiInvariantDist 2) := fun h₁ h₂ φ ↦ by
  simp only [haarCodimBiInvariantDist, TauCeti.haarAverage_apply, codimBiAct_apply]
  rw [integral_mul_left_eq_self (fun g ↦ φ (g * unitaryCodimHom 2 h₂)) (unitaryCodimHom 2 h₁),
    integral_mul_right_eq_self φ (unitaryCodimHom 2 h₂)]
/-- `haarCodimBiInvariantDist 2` satisfies `IsCodimBiInvariantDist 2`. -/
theorem isCodimBiInvariantDist_haar :
    IsCodimBiInvariantDist 2 (haarCodimBiInvariantDist 2) := isAbstractBiInvariantDist_haar
/-- Codimension-two group monomorphism $U(1) \hookrightarrow U(3)$ at $(0, 0)$. -/
def cornerCircleHom : Circle →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun u := ⟨Matrix.diagonal ![u.1, 1, 1], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have hu : (u : ℂ) * star (u : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
        Complex.ofReal_one]
    suffices ∀ i j : Fin 3,
        (Matrix.diagonal (![u.1, 1, 1] * star ![u.1, 1, 1]) : Matrix (Fin 3) (Fin 3) ℂ) i j =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) i j from Matrix.ext this
    simp only [Fin.forall_fin_succ, Fin.isValue]
    simpa using hu⟩
  map_one' := Subtype.ext (by
    suffices ∀ i j : Fin 3,
        (Matrix.diagonal ![(1 : ℂ), 1, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) i j from Matrix.ext this
    simp [Fin.forall_fin_succ])
  map_mul' u₁ u₂ := by
    apply Subtype.ext
    change Matrix.diagonal ![((u₁ * u₂ : Circle) : ℂ), 1, 1] =
      Matrix.diagonal ![(u₁ : ℂ), 1, 1] * Matrix.diagonal ![(u₂ : ℂ), 1, 1]
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal ?_
    suffices ∀ i : Fin 3,
        ![(u₁ * u₂ : Circle).1, 1, 1] i = (![u₁.1, 1, 1] * ![u₂.1, 1, 1]) i from funext this
    simp [Fin.forall_fin_succ]
private theorem coe_cornerCircleHom (u : Circle) :
    (cornerCircleHom u).1 = Matrix.diagonal ![u.1, 1, 1] := rfl
/-- Cyclic permutation matrix in $U(3)$ separating codimension-two $U(1)$ double cosets. -/
def cyclicPermU3 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    suffices ∀ i j : Fin 3,
        (Matrix.of ![![(0 : ℂ), 1, 0], ![0, 0, 1], ![1, 0, 0]] *
          (Matrix.of ![![(0 : ℂ), 1, 0], ![0, 0, 1], ![1, 0, 0]])ᴴ) i j =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) i j from Matrix.ext this
    simp [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three]⟩
/-- Continuous linear functional $M \mapsto M_{1, 2}$ on $M_3(\mathbb{C})$. -/
def codimTwoFunctional : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] ℂ where
  toFun M := M 1 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem 1 2
private theorem codimTwoFunctional_apply (M : Matrix (Fin 3) (Fin 3) ℂ) :
    codimTwoFunctional M = M 1 2 := rfl
/-- **Sharpness Counterexample 1a**: codimension-two $U(1) \hookrightarrow U(3)$ failure. -/
theorem codimTwo_not_doubleCoset :
    ‖cyclicPermU3.1 1 2‖ ≠ ‖cyclicPermU3.1 2 1‖ ∧
      ∀ u₁ u₂ : Circle,
        cornerCircleHom u₁ * cyclicPermU3 * cornerCircleHom u₂ ≠
          unitaryTranspose 3 cyclicPermU3 := by
  refine ⟨by simp [cyclicPermU3], fun u₁ u₂ h ↦ ?_⟩
  have h12 := congrFun (congrFun (congrArg Subtype.val h) 1) 2
  simp [coe_cornerCircleHom, cyclicPermU3, unitaryTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h12
/-- **Sharpness Counterexample 1b**: $U(1)$-bi-invariant functional on $U(3)$ failing transpose. -/
theorem codimTwo_functional_ne_tr :
    (∀ u₁ u₂ : Circle, ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      codimTwoFunctional ((cornerCircleHom u₁).1 * M * (cornerCircleHom u₂).1) =
        codimTwoFunctional M) ∧
      codimTwoFunctional (cyclicPermU3.1ᵀ) ≠ codimTwoFunctional cyclicPermU3.1 :=
  ⟨fun _ _ _ ↦ by simp [codimTwoFunctional_apply, coe_cornerCircleHom, Matrix.mul_diagonal,
      Matrix.diagonal_mul],
    by simp [codimTwoFunctional_apply, cyclicPermU3]⟩
/-- Continuous linear functional $M \mapsto M_{2, 0}$ on $M_3(\mathbb{C})$. -/
def leftBorderFunctional : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] ℂ where
  toFun M := M 2 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem 2 0
private theorem leftBorderFunctional_apply (M : Matrix (Fin 3) (Fin 3) ℂ) :
    leftBorderFunctional M = M 2 0 := rfl
/-- **Sharpness Counterexample 2**: left-$U(2)$-invariance alone fails transpose invariance. -/
theorem leftOnly_not_transpose_inv :
    (∀ u : Matrix.unitaryGroup (Fin 2) ℂ, ∀ g : Matrix.unitaryGroup (Fin 3) ℂ,
      leftBorderFunctional ((unitaryCodimHom 2 u * g).1) = leftBorderFunctional g.1) ∧
    (∃ u : Matrix.unitaryGroup (Fin 2) ℂ, ∃ g : Matrix.unitaryGroup (Fin 3) ℂ,
      leftBorderFunctional ((g * unitaryCodimHom 2 u).1) ≠ leftBorderFunctional g.1) ∧
    leftBorderFunctional ((unitaryTranspose 3 cyclicPermU3).1) ≠
      leftBorderFunctional cyclicPermU3.1 := by
  refine ⟨fun u g ↦ ?_, ?_, by simp [leftBorderFunctional_apply, cyclicPermU3, unitaryTranspose]⟩
  · have heq : leftBorderFunctional ((unitaryCodimHom 2 u * g).1) =
        (codimEmbed 2 u.1 * g.1) (Fin.last 2) (0 : Fin 2).castSucc := rfl
    have heq' : leftBorderFunctional g.1 = g.1 (Fin.last 2) (0 : Fin 2).castSucc := rfl
    rw [heq, heq', Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [codimEmbed_last_castSucc, codimEmbed_last_last, zero_mul,
      Finset.sum_const_zero, zero_add, one_mul]
  · let swapU2 : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Matrix.of ![![0, 1], ![1, 0]], by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      suffices ∀ i j : Fin 2,
          (Matrix.of ![![(0 : ℂ), 1], ![1, 0]] * (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])ᴴ) i j =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j from Matrix.ext this
      simp [Fin.forall_fin_succ, Matrix.mul_apply]⟩
    refine ⟨swapU2, cyclicPermU3, ?_⟩
    rw [leftBorderFunctional_apply, leftBorderFunctional_apply, Submonoid.coe_mul,
      coe_unitaryCodimHom, Matrix.mul_apply, Fin.sum_univ_three]
    have h00 : codimEmbed 2 swapU2.1 0 0 = 0 := codimEmbed_castSucc_castSucc 2 swapU2.1 0 0
    have h10 : codimEmbed 2 swapU2.1 1 0 = 1 := codimEmbed_castSucc_castSucc 2 swapU2.1 1 0
    have h20 : codimEmbed 2 swapU2.1 2 0 = 0 := codimEmbed_last_castSucc 2 swapU2.1 0
    rw [h00, h10, h20]
    simp [cyclicPermU3]
/-- Diagonal unitary matrix in $U(n + 1)$ with $1$ on $n$ entries and $i$ at the corner. -/
def imagCornerUnitary (n : ℕ) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨Matrix.diagonal (Fin.lastCases Complex.I fun _ ↦ 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)⟩
/-- Corner entry of `imagCornerUnitary n` equals $i$, while its adjoint has corner $-i$. -/
theorem imagCornerUnitary_last (n : ℕ) :
    (imagCornerUnitary n).1 (Fin.last n) (Fin.last n) = Complex.I ∧
      ((imagCornerUnitary n).1ᴴ) (Fin.last n) (Fin.last n) = -Complex.I :=
  ⟨by simp [imagCornerUnitary], by simp [imagCornerUnitary]⟩
/-- **Sharpness Counterexample 3**: adjoint $g \mapsto g^*$ fails double-coset invariance. -/
theorem conjTranspose_not_doubleCoset (n : ℕ) (h₁ h₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryCodimHom n h₁).1 * (imagCornerUnitary n).1 * (unitaryCodimHom n h₂).1 ≠
      (imagCornerUnitary n).1ᴴ := fun heq ↦ by
  have hlast := congrFun (congrFun heq (Fin.last n)) (Fin.last n)
  simp only [coe_unitaryCodimHom, Matrix.mul_apply, Fin.sum_univ_castSucc,
    codimEmbed_last_castSucc, codimEmbed_castSucc_last, codimEmbed_last_last, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, one_mul, mul_one, imagCornerUnitary, Matrix.diagonal_apply_eq,
    Fin.lastCases_last, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_I] at hlast
  have him := congrArg Complex.im hlast
  norm_num at him

end RepresentationTheory.RealReductive.GelfandInvolutionCrit
