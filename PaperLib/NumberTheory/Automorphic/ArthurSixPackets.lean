module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exhaustive Six-Class Global Arthur Packet Partition and Multiplicity Formula on $\mathrm{PGSp}_4$

This module formalizes the discrete global Arthur parameter partition, centralizer involution
calculus, component-group multiplicity formula, temperedness-versus-CAP spectral trichotomy, and
dual $\mathrm{Sp}_4 \to \mathrm{SO}_5$ standard Satake transfer for $\mathrm{PGSp}_4$ and
$\mathrm{Sp}_4$, following R. Schmidt, *Trans. Amer. Math. Soc.* **370** (2018), 3085–3112
(Sections 1–3, Table 1) and T. Gee and O. Taibi, *J. Eur. Math. Soc.* **21** (2019), 1087–1181
(Theorem 1.1 and Section 2.1).
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.Automorphic.ArthurSixPackets

/-! ### 1. Symplectic Form $J_4$, Bilinear Pairing, and Centralizer Sign Matrices -/

section SymplecticBlockCalculus
/-- Block-symplectic $4 \times 4$ alternating matrix $\mathrm{diag}(J_2, J_2)$ over `R`. -/
def symplecticFormJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
/-- Skew-symmetry, diagonal vanishing, and $J_4^2 = -I_4$ of `symplecticFormJ4`. -/
@[scoped simp]
theorem symplecticFormJ4_basic_identities (R : Type*) [CommRing R] (i : Fin 4) :
    (symplecticFormJ4 R)ᵀ = -symplecticFormJ4 R ∧
      symplecticFormJ4 R i i = 0 ∧ symplecticFormJ4 R * symplecticFormJ4 R = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a
    all_goals fin_cases b
    all_goals simp [symplecticFormJ4]
  · fin_cases i
    all_goals simp [symplecticFormJ4]
  · ext a b
    fin_cases a
    all_goals fin_cases b
    all_goals simp [symplecticFormJ4, Matrix.mul_apply, Fin.sum_univ_four]
/-- Explicit determinant $\det(J_4) = 1$ over any commutative ring `R`. -/
@[scoped simp]
theorem det_symplecticFormJ4 (R : Type*) [CommRing R] : (symplecticFormJ4 R).det = 1 := by
  have hmap : (Int.castRingHom R).mapMatrix (symplecticFormJ4 ℤ) = symplecticFormJ4 R := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [symplecticFormJ4]
  rw [← hmap, ← RingHom.map_det]
  have hdet : (symplecticFormJ4 ℤ).det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, symplecticFormJ4, Matrix.submatrix,
      Fin.succAbove]
  rw [hdet, map_one]
/-- Alternating coordinate pairing $\omega_4(u, v) = u \cdot (J_4 v)$ on $R^4$. -/
def symplecticPairing4 (R : Type*) [CommRing R] (u v : Fin 4 → R) : R :=
  dotProduct u (Matrix.mulVec (symplecticFormJ4 R) v)
/-- Explicit coordinate expansion of `symplecticPairing4`. -/
theorem symplecticPairing4_eq_coords {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    symplecticPairing4 R u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold symplecticPairing4
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, symplecticFormJ4, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
/-- Bundled alternating $R$-bilinear form `(Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R`. -/
def symplecticBilinForm4 (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R where
  toFun u :=
    { toFun := fun v => symplecticPairing4 R u v
      map_add' := fun v₁ v₂ => by simp [symplecticPairing4, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c v => by
        simp [symplecticPairing4, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v => by simp [symplecticPairing4, add_dotProduct]
  map_smul' c u := LinearMap.ext fun v => by simp [symplecticPairing4, smul_dotProduct, smul_eq_mul]
/-- Evaluation, alternating vanishing, and skew-symmetry of `symplecticBilinForm4`. -/
@[scoped simp]
theorem symplecticBilinForm4_properties {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    symplecticBilinForm4 R u v = symplecticPairing4 R u v ∧
      symplecticBilinForm4 R u u = 0 ∧
      symplecticBilinForm4 R v u = -symplecticBilinForm4 R u v := by
  refine ⟨rfl, ?_, ?_⟩
  · change symplecticPairing4 R u u = 0
    rw [symplecticPairing4_eq_coords]
    ring
  · change symplecticPairing4 R v u = -symplecticPairing4 R u v
    rw [symplecticPairing4_eq_coords, symplecticPairing4_eq_coords]
    ring
/-- Predicate asserting that $M \in M_4(R)$ preserves `symplecticFormJ4`. -/
def IsSymplecticMatrix4 (R : Type*) [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  Mᵀ * symplecticFormJ4 R * M = symplecticFormJ4 R
/-- Identity and central $-I_4$ matrices lie in $\mathrm{Sp}_4(R)$. -/
theorem isSymplecticMatrix4_one_and_neg_one (R : Type*) [CommRing R] :
    IsSymplecticMatrix4 R (1 : Matrix (Fin 4) (Fin 4) R) ∧
      IsSymplecticMatrix4 R (-1 : Matrix (Fin 4) (Fin 4) R) := by
  unfold IsSymplecticMatrix4
  refine ⟨by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one], ?_⟩
  rw [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_neg, Matrix.mul_one, neg_neg]
/-- Multiplication closure of `IsSymplecticMatrix4`. -/
theorem isSymplecticMatrix4_mul {R : Type*} [CommRing R] {A B : Matrix (Fin 4) (Fin 4) R}
    (hA : IsSymplecticMatrix4 R A) (hB : IsSymplecticMatrix4 R B) :
    IsSymplecticMatrix4 R (A * B) := by
  unfold IsSymplecticMatrix4 at hA hB ⊢
  calc (A * B)ᵀ * symplecticFormJ4 R * (A * B)
      = Bᵀ * (Aᵀ * symplecticFormJ4 R * A) * B := by simp only [Matrix.transpose_mul,
          Matrix.mul_assoc]
    _ = symplecticFormJ4 R := by rw [hA, hB]
/-- Equivalence between `IsSymplecticMatrix4 R M` and invariance of `symplecticBilinForm4`. -/
theorem isSymplecticMatrix4_iff_preserves_bilin {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsSymplecticMatrix4 R M ↔ ∀ u v : Fin 4 → R,
      symplecticBilinForm4 R (Matrix.mulVec M u) (Matrix.mulVec M v) =
        symplecticBilinForm4 R u v := by
  have hquad : ∀ u v : Fin 4 → R,
      symplecticBilinForm4 R (Matrix.mulVec M u) (Matrix.mulVec M v) =
        dotProduct u (Matrix.mulVec (Mᵀ * symplecticFormJ4 R * M) v) := fun u v => by
    change dotProduct (Matrix.mulVec M u) (Matrix.mulVec (symplecticFormJ4 R) (Matrix.mulVec M v))
      = _
    rw [← Matrix.vecMul_transpose M u, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
  refine ⟨fun hM u v => ?_, fun hpres => ?_⟩
  · rw [hquad u v]
    change _ = dotProduct u (Matrix.mulVec (symplecticFormJ4 R) v)
    rw [hM]
  · unfold IsSymplecticMatrix4
    ext i j
    have hij := hpres (Pi.single i 1) (Pi.single j 1)
    rw [hquad] at hij
    change dotProduct (Pi.single i 1)
        (Matrix.mulVec (Mᵀ * symplecticFormJ4 R * M) (Pi.single j 1)) =
      dotProduct (Pi.single i 1) (Matrix.mulVec (symplecticFormJ4 R) (Pi.single j 1)) at hij
    simpa [Matrix.mulVec_single_one] using hij
/-- Block-diagonal centralizer matrix $\mathrm{diag}(e_1 I_2, e_2 I_2)$ on $R^4$. -/
def blockSignMatrix4 (R : Type*) [CommRing R] (e₁ e₂ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![e₁, e₁, e₂, e₂]
/-- Multiplicativity and determinant $\det D(e_1, e_2) = e_1^2 e_2^2$ of `blockSignMatrix4`. -/
@[scoped simp]
theorem blockSignMatrix4_mul_and_det {R : Type*} [CommRing R] (a₁ a₂ b₁ b₂ : R) :
    blockSignMatrix4 R a₁ a₂ * blockSignMatrix4 R b₁ b₂ =
      blockSignMatrix4 R (a₁ * b₁) (a₂ * b₂) ∧
      (blockSignMatrix4 R a₁ a₂).det = a₁ ^ 2 * a₂ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [blockSignMatrix4, blockSignMatrix4, blockSignMatrix4, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    all_goals rfl
  · rw [blockSignMatrix4, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
/-- Evaluation of `blockSignMatrix4` on $(1, 1)$ and $(-1, -1)$ giving $\{\pm I_4\}$. -/
@[scoped simp]
theorem blockSignMatrix4_center_signs (R : Type*) [CommRing R] :
    blockSignMatrix4 R 1 1 = 1 ∧ blockSignMatrix4 R (-1) (-1) = -1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [blockSignMatrix4, Matrix.diagonal]
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [blockSignMatrix4, Matrix.diagonal]
/-- `blockSignMatrix4 R e₁ e₂` is symplectic if and only if $e_1^2 = 1$ and $e_2^2 = 1$. -/
theorem isSymplecticMatrix4_blockSign_iff {R : Type*} [CommRing R] (e₁ e₂ : R) :
    IsSymplecticMatrix4 R (blockSignMatrix4 R e₁ e₂) ↔ e₁ ^ 2 = 1 ∧ e₂ ^ 2 = 1 := by
  refine ⟨fun hS => ?_, fun ⟨he₁, he₂⟩ => ?_⟩
  · unfold IsSymplecticMatrix4 at hS
    have h01 := congrFun (congrFun hS 0) 1
    have h23 := congrFun (congrFun hS 2) 3
    simp only [blockSignMatrix4, symplecticFormJ4, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply] at h01 h23
    exact ⟨by simpa [sq] using h01, by simpa [sq] using h23⟩
  · have hm₁ : e₁ * e₁ = 1 := by simpa [sq] using he₁
    have hm₂ : e₂ * e₂ = 1 := by simpa [sq] using he₂
    unfold IsSymplecticMatrix4
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [blockSignMatrix4, symplecticFormJ4, Matrix.mul_apply, Fin.sum_univ_four,
      hm₁, hm₂]
/-- Canonical endoscopic involution $s_0 = \mathrm{diag}(I_2, -I_2) \in \mathrm{Sp}_4(R)$. -/
def endoscopicInvolution4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  blockSignMatrix4 R 1 (-1)
/-- `endoscopicInvolution4 R` lies in $\mathrm{Sp}_4(R)$ and satisfies $s_0^2 = I_4$. -/
theorem endoscopicInvolution4_symplectic_and_sq (R : Type*) [CommRing R] :
    IsSymplecticMatrix4 R (endoscopicInvolution4 R) ∧
      endoscopicInvolution4 R * endoscopicInvolution4 R = 1 := by
  refine ⟨?_, ?_⟩
  · rw [endoscopicInvolution4, isSymplecticMatrix4_blockSign_iff]
    norm_num
  · rw [endoscopicInvolution4, (blockSignMatrix4_mul_and_det (1 : R) (-1) 1 (-1)).1]
    norm_num
/-- Over any characteristic-zero ring, $s_0$ lies strictly outside $\{\pm I_4\}$. -/
theorem endoscopicInvolution4_nontrivial_mod_center (R : Type*) [CommRing R] [CharZero R] :
    endoscopicInvolution4 R ≠ 1 ∧ endoscopicInvolution4 R ≠ -1 := by
  refine ⟨fun h1 => ?_, fun hm1 => ?_⟩
  · have h22 := congrFun (congrFun h1 2) 2
    simp only [endoscopicInvolution4, blockSignMatrix4, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val, Matrix.one_apply_eq] at h22
    norm_num at h22
  · have h00 := congrFun (congrFun hm1 0) 0
    simp only [endoscopicInvolution4, blockSignMatrix4, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
/-- Predicate asserting that $M \in M_4(R)$ is $2 \oplus 2$ block-diagonal. -/
def IsTwoByTwoBlockDiagonal4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ i j : Fin 4, (i.val < 2 ↔ 2 ≤ j.val) → M i j = 0
/-- Every `blockSignMatrix4 R e₁ e₂` is $2 \oplus 2$ block-diagonal. -/
theorem isTwoByTwoBlockDiagonal4_blockSign {R : Type*} [CommRing R] (e₁ e₂ : R) :
    IsTwoByTwoBlockDiagonal4 (blockSignMatrix4 R e₁ e₂) := by
  intro i j hij
  have hne : i ≠ j := fun heq => by
    rw [heq] at hij
    omega
  simp [blockSignMatrix4, Matrix.diagonal_apply_ne _ hne]
/-- Over a characteristic-zero domain, $M$ commutes with $s_0$ iff $M$ is $2 \oplus 2$
block-diagonal. -/
theorem commutes_endoscopicInvolution4_iff_blockDiagonal {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] (M : Matrix (Fin 4) (Fin 4) R) :
    M * endoscopicInvolution4 R = endoscopicInvolution4 R * M ↔ IsTwoByTwoBlockDiagonal4 M := by
  have htwo : (2 : R) ≠ 0 := two_ne_zero
  have hsign : ∀ x : R, (-x = x ∨ x = -x) → x = 0 := fun x hs => by
    have h2x : (2 : R) * x = 0 := by
      rcases hs with h | h
      · calc (2 : R) * x = x - (-x) := by ring
          _ = 0 := by rw [h, sub_self]
      · calc (2 : R) * x = x - (-x) := by ring
          _ = 0 := by rw [← h, sub_self]
    exact (mul_eq_zero.mp h2x).resolve_left htwo
  refine ⟨fun hcomm i j hij => ?_, fun hbd => ?_⟩
  · have heij := congrFun (congrFun hcomm i) j
    rw [endoscopicInvolution4, blockSignMatrix4, Matrix.mul_diagonal, Matrix.diagonal_mul] at heij
    fin_cases i
    all_goals fin_cases j
    all_goals simp at hij
    all_goals simp at heij
    all_goals exact hsign _ (by tauto)
  · rw [endoscopicInvolution4, blockSignMatrix4]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : (i.val < 2 ↔ 2 ≤ j.val)
    · rw [hbd i j hij, zero_mul, mul_zero]
    · fin_cases i
      all_goals fin_cases j
      all_goals simp at hij
      all_goals simp
end SymplecticBlockCalculus

/-! ### 2. Arthur Isotypic Blocks, Symplectic Parity Law, and Rank Lower Bounds -/

section ArthurIsotypicBlocks

/-- Pure data record $(m, d, \varepsilon, \mathrm{tag})$ for a formal self-dual Arthur block. -/
structure ArthurIsotypicBlock where
  /-- Cuspidal $\mathrm{GL}_m$ dimension $m$. -/
  cuspDim : ℕ
  /-- Dimension $d = \dim \mathrm{Sym}^{d-1}(\mathbb{C}^2)$ on Arthur $\mathrm{SL}_2$. -/
  arthurDim : ℕ
  /-- Self-duality sign $\varepsilon \in \{+1, -1\}$ ($-1$ symplectic, $+1$ orthogonal). -/
  dualitySign : ℤ
  /-- Integer label distinguishing non-isomorphic self-dual cuspidal representations. -/
  cuspTag : ℕ
/-- Explicit decidable equality on `ArthurIsotypicBlock`. -/
scoped instance instDecidableEqArthurIsotypicBlock : DecidableEq ArthurIsotypicBlock :=
  fun a b =>
    match decEq a.cuspDim b.cuspDim, decEq a.arthurDim b.arthurDim,
        decEq a.dualitySign b.dualitySign, decEq a.cuspTag b.cuspTag with
    | isTrue hm, isTrue hd, isTrue hs, isTrue ht =>
        isTrue (by
          cases a
          cases b
          simp only at hm hd hs ht
          subst hm hd hs ht
          rfl)
    | isFalse hm, _, _, _ => isFalse (fun h => hm (congrArg ArthurIsotypicBlock.cuspDim h))
    | _, isFalse hd, _, _ => isFalse (fun h => hd (congrArg ArthurIsotypicBlock.arthurDim h))
    | _, _, isFalse hs, _ => isFalse (fun h => hs (congrArg ArthurIsotypicBlock.dualitySign h))
    | _, _, _, isFalse ht => isFalse (fun h => ht (congrArg ArthurIsotypicBlock.cuspTag h))
/-- Total dual-group rank contribution $m \cdot d$ of an `ArthurIsotypicBlock`. -/
def blockRank (b : ArthurIsotypicBlock) : ℕ := b.cuspDim * b.arthurDim
/-- Tensor-product bilinear parity $(-1)^{d - 1} \varepsilon \in \mathbb{Z}$ of `b`. -/
def blockParityProduct (b : ArthurIsotypicBlock) : ℤ :=
  (-1 : ℤ) ^ (b.arthurDim - 1) * b.dualitySign
/-- Evaluations of `blockRank` and `blockParityProduct` on explicit constructors. -/
@[scoped simp]
theorem blockRank_and_parity_mk (m d : ℕ) (s : ℤ) (tag : ℕ) :
    blockRank ⟨m, d, s, tag⟩ = m * d ∧
      blockParityProduct ⟨m, d, s, tag⟩ = (-1 : ℤ) ^ (d - 1) * s := ⟨rfl, rfl⟩
/-- Predicate asserting that an integer sign lies in $\{+1, -1\}$. -/
def IsDualitySign (s : ℤ) : Prop := s = 1 ∨ s = -1
/-- Both $+1$ and $-1$ satisfy `IsDualitySign`. -/
theorem isDualitySign_one_and_neg_one : IsDualitySign 1 ∧ IsDualitySign (-1) := by
  simp [IsDualitySign]
/-- Symplectic embedding admissibility: $(-1)^{d-1}\varepsilon = -1$ and $m = 1 \to \varepsilon =
1$. -/
def IsSymplecticArthurBlock (b : ArthurIsotypicBlock) : Prop :=
  1 ≤ b.cuspDim ∧ 1 ≤ b.arthurDim ∧ IsDualitySign b.dualitySign ∧
    blockParityProduct b = -1 ∧ (b.cuspDim = 1 → b.dualitySign = 1)
/-- Every symplectic Arthur block has total rank $m \cdot d \ge 2$ (`blockRank b ≠ 1`). -/
theorem two_le_blockRank_of_symplectic {b : ArthurIsotypicBlock}
    (hb : IsSymplecticArthurBlock b) : 2 ≤ blockRank b := by
  rcases hb with ⟨hm, hd, _, hpar, hm1⟩
  unfold blockRank
  by_contra hlt
  have hmul1 : b.cuspDim * 1 ≤ b.cuspDim * b.arthurDim := Nat.mul_le_mul_left b.cuspDim hd
  have hcm1 : b.cuspDim = 1 := by omega
  rw [hcm1, one_mul] at hlt
  have hdm1 : b.arthurDim = 1 := by omega
  unfold blockParityProduct at hpar
  rw [hdm1, hm1 hcm1] at hpar
  norm_num at hpar
/-- Every rank-$1$ cuspidal block ($m = 1$) in a symplectic parameter has even Arthur dimension. -/
theorem even_arthurDim_of_cuspDim_one {b : ArthurIsotypicBlock}
    (hb : IsSymplecticArthurBlock b) (hm1 : b.cuspDim = 1) : Even b.arthurDim := by
  rcases hb with ⟨_, hd, _, hpar, horth⟩
  unfold blockParityProduct at hpar
  rw [horth hm1, mul_one] at hpar
  rcases (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).mp hpar with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩
/-- Impossibility of $(1, 1, s)$ and $(1, 3, s)$ blocks in $\mathrm{Sp}_{2n}(\mathbb{C})$. -/
theorem not_isSymplecticArthurBlock_one_one_or_three (s : ℤ) (tag : ℕ) :
    ¬ IsSymplecticArthurBlock ⟨1, 1, s, tag⟩ ∧ ¬ IsSymplecticArthurBlock ⟨1, 3, s, tag⟩ := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have h2 := two_le_blockRank_of_symplectic hb
    simp only [blockRank_and_parity_mk] at h2
    omega
  · rcases even_arthurDim_of_cuspDim_one hb rfl with ⟨k, hk⟩
    simp only at hk
    omega
/-- Exact classification of symplectic Arthur blocks of total rank $m d = 2$. -/
theorem symplecticBlock_rank_two_iff (b : ArthurIsotypicBlock) :
    IsSymplecticArthurBlock b ∧ blockRank b = 2 ↔
      (b.cuspDim = 2 ∧ b.arthurDim = 1 ∧ b.dualitySign = -1) ∨
        (b.cuspDim = 1 ∧ b.arthurDim = 2 ∧ b.dualitySign = 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hm, hd, _, hpar, hm1⟩, hrank⟩
    unfold blockRank at hrank
    unfold blockParityProduct at hpar
    have hmul : b.cuspDim * 1 ≤ b.cuspDim * b.arthurDim := Nat.mul_le_mul_left b.cuspDim hd
    rcases (by omega : b.cuspDim = 1 ∨ b.cuspDim = 2) with hc1 | hc2
    · rw [hc1, one_mul] at hrank
      exact Or.inr ⟨hc1, hrank, hm1 hc1⟩
    · rw [hc2] at hrank
      have hd1 : b.arthurDim = 1 := by omega
      rw [hd1] at hpar
      exact Or.inl ⟨hc2, hd1, by simpa using hpar⟩
  · rintro (⟨hm, hd, hs⟩ | ⟨hm, hd, hs⟩)
    · refine ⟨⟨by omega, by omega, Or.inr hs, ?_, by omega⟩, by simp [blockRank, hm, hd]⟩
      simp [blockParityProduct, hd, hs]
    · refine ⟨⟨by omega, by omega, Or.inl hs, ?_, fun _ => hs⟩, by simp [blockRank, hm, hd]⟩
      simp [blockParityProduct, hd, hs]
/-- Exact classification of symplectic Arthur blocks of total rank $m d = 4$. -/
theorem symplecticBlock_rank_four_iff (b : ArthurIsotypicBlock) :
    IsSymplecticArthurBlock b ∧ blockRank b = 4 ↔
      (b.cuspDim = 4 ∧ b.arthurDim = 1 ∧ b.dualitySign = -1) ∨
        (b.cuspDim = 2 ∧ b.arthurDim = 2 ∧ b.dualitySign = 1) ∨
        (b.cuspDim = 1 ∧ b.arthurDim = 4 ∧ b.dualitySign = 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hm, hd, _, hpar, hm1⟩, hrank⟩
    unfold blockRank at hrank
    unfold blockParityProduct at hpar
    have hmul : b.cuspDim * 1 ≤ b.cuspDim * b.arthurDim := Nat.mul_le_mul_left b.cuspDim hd
    rcases (by omega : b.cuspDim = 1 ∨ b.cuspDim = 2 ∨ b.cuspDim = 3 ∨ b.cuspDim = 4) with
      hc1 | hc2 | hc3 | hc4
    · rw [hc1, one_mul] at hrank
      exact Or.inr (Or.inr ⟨hc1, hrank, hm1 hc1⟩)
    · rw [hc2] at hrank
      have hd2 : b.arthurDim = 2 := by omega
      rw [hd2] at hpar
      norm_num at hpar
      exact Or.inr (Or.inl ⟨hc2, hd2, by linarith⟩)
    · rw [hc3] at hrank
      omega
    · rw [hc4] at hrank
      have hd1 : b.arthurDim = 1 := by omega
      rw [hd1] at hpar
      exact Or.inl ⟨hc4, hd1, by simpa using hpar⟩
  · rintro (⟨hm, hd, hs⟩ | ⟨hm, hd, hs⟩ | ⟨hm, hd, hs⟩)
    · refine ⟨⟨by omega, by omega, Or.inr hs, ?_, by omega⟩, by simp [blockRank, hm, hd]⟩
      simp [blockParityProduct, hd, hs]
    · refine ⟨⟨by omega, by omega, Or.inl hs, ?_, by omega⟩, by simp [blockRank, hm, hd]⟩
      simp [blockParityProduct, hd, hs]
    · refine ⟨⟨by omega, by omega, Or.inl hs, ?_, fun _ => hs⟩, by simp [blockRank, hm, hd]⟩
      simp [blockParityProduct, hd, hs]
/-- Ground block $(4, 1, -1, 0)$ of general type `(G)`. -/
def generalCuspBlock : ArthurIsotypicBlock := ⟨4, 1, -1, 0⟩
/-- Ground block $(2, 1, -1, 0)$ for the first $\mathrm{GL}_2$ cusp factor in `(Y)` or `(P)`. -/
def yoshidaFirstBlock : ArthurIsotypicBlock := ⟨2, 1, -1, 0⟩
/-- Ground block $(2, 1, -1, 1)$ for a second distinct $\mathrm{GL}_2$ cusp factor in `(Y)`. -/
def yoshidaSecondBlock : ArthurIsotypicBlock := ⟨2, 1, -1, 1⟩
/-- Ground block $(1, 2, +1, 0)$ for a quadratic character block $\chi \boxtimes [2]$. -/
def saitoKurokawaCharBlock : ArthurIsotypicBlock := ⟨1, 2, 1, 0⟩
/-- Ground block $(1, 2, +1, 1)$ for a second distinct quadratic character block in `(B)`. -/
def borelSecondCharBlock : ArthurIsotypicBlock := ⟨1, 2, 1, 1⟩
/-- Ground block $(2, 2, +1, 0)$ for an orthogonal dihedral Klingen block `(Q)`. -/
def klingenDihedralBlock : ArthurIsotypicBlock := ⟨2, 2, 1, 0⟩
/-- Ground block $(1, 4, +1, 0)$ for a finite one-dimensional parameter `(F)`. -/
def finiteTrivialBlock : ArthurIsotypicBlock := ⟨1, 4, 1, 0⟩
/-- Explicit field evaluations on ground `ArthurIsotypicBlock` constants. -/
theorem groundBlocks_field_values :
    ArthurIsotypicBlock.cuspDim generalCuspBlock = 4 ∧
      ArthurIsotypicBlock.arthurDim finiteTrivialBlock = 4 ∧
      ArthurIsotypicBlock.dualitySign generalCuspBlock = -1 := ⟨rfl, rfl, rfl⟩
/-- Symplectic admissibility of rank-$4$ ground blocks. -/
theorem groundBlocks_rank_four_admissible :
    IsSymplecticArthurBlock generalCuspBlock ∧
      IsSymplecticArthurBlock klingenDihedralBlock ∧
      IsSymplecticArthurBlock finiteTrivialBlock :=
  ⟨((symplecticBlock_rank_four_iff generalCuspBlock).mpr (Or.inl ⟨rfl, rfl, rfl⟩)).1,
    ((symplecticBlock_rank_four_iff klingenDihedralBlock).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1,
    ((symplecticBlock_rank_four_iff finiteTrivialBlock).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).1⟩
/-- Symplectic admissibility and distinctness of `yoshidaFirstBlock` and `yoshidaSecondBlock`. -/
theorem groundBlocks_rank_two_admissible_and_distinct :
    IsSymplecticArthurBlock yoshidaFirstBlock ∧ IsSymplecticArthurBlock yoshidaSecondBlock ∧
      ArthurIsotypicBlock.cuspTag yoshidaFirstBlock ≠
        ArthurIsotypicBlock.cuspTag yoshidaSecondBlock :=
  ⟨((symplecticBlock_rank_two_iff yoshidaFirstBlock).mpr (Or.inl ⟨rfl, rfl, rfl⟩)).1,
    ((symplecticBlock_rank_two_iff yoshidaSecondBlock).mpr (Or.inl ⟨rfl, rfl, rfl⟩)).1,
    by simp [yoshidaFirstBlock, yoshidaSecondBlock]⟩
/-- Symplectic admissibility and distinctness of `saitoKurokawaCharBlock` and
`borelSecondCharBlock`. -/
theorem groundCharBlocks_admissible_and_distinct :
    IsSymplecticArthurBlock saitoKurokawaCharBlock ∧ IsSymplecticArthurBlock borelSecondCharBlock ∧
      ArthurIsotypicBlock.cuspTag saitoKurokawaCharBlock ≠
        ArthurIsotypicBlock.cuspTag borelSecondCharBlock :=
  ⟨((symplecticBlock_rank_two_iff saitoKurokawaCharBlock).mpr (Or.inr ⟨rfl, rfl, rfl⟩)).1,
    ((symplecticBlock_rank_two_iff borelSecondCharBlock).mpr (Or.inr ⟨rfl, rfl, rfl⟩)).1,
    by simp [saitoKurokawaCharBlock, borelSecondCharBlock]⟩
end ArthurIsotypicBlocks

/-! ### 3. Exhaustive and Mutually Exclusive Six-Class Global Arthur Partition -/

section SixClassPartition

/-- Enumeration of the six discrete global Arthur packet classes `(G, Y, P, Q, B, F)`. -/
inductive ArthurPacketClass : Type
  | generalG : ArthurPacketClass
  | yoshidaY : ArthurPacketClass
  | saitoKurokawaP : ArthurPacketClass
  | klingenQ : ArthurPacketClass
  | borelB : ArthurPacketClass
  | finiteF : ArthurPacketClass
/-- Numerical index in `Fin 6` assigned to each `ArthurPacketClass`. -/
def arthurClassIndex (c : ArthurPacketClass) : Fin 6 :=
  match c with
  | .generalG => 0
  | .yoshidaY => 1
  | .saitoKurokawaP => 2
  | .klingenQ => 3
  | .borelB => 4
  | .finiteF => 5
/-- Inverse map reconstructing an `ArthurPacketClass` from its `Fin 6` index. -/
def arthurClassOfIndex (i : Fin 6) : ArthurPacketClass :=
  match i with
  | ⟨0, _⟩ => .generalG
  | ⟨1, _⟩ => .yoshidaY
  | ⟨2, _⟩ => .saitoKurokawaP
  | ⟨3, _⟩ => .klingenQ
  | ⟨4, _⟩ => .borelB
  | ⟨5, _⟩ => .finiteF
/-- Canonical equivalence `ArthurPacketClass ≃ Fin 6`. -/
def arthurClassEquivFin6 : ArthurPacketClass ≃ Fin 6 where
  toFun := arthurClassIndex
  invFun := arthurClassOfIndex
  left_inv c := by
    cases c
    all_goals rfl
  right_inv i := by
    fin_cases i
    all_goals rfl
/-- Explicit decidable equality on `ArthurPacketClass`. -/
scoped instance instDecidableEqArthurPacketClass : DecidableEq ArthurPacketClass :=
  fun a b => decidable_of_iff (arthurClassIndex a = arthurClassIndex b)
    arthurClassEquivFin6.injective.eq_iff
/-- Explicit `Fintype` instance on `ArthurPacketClass` via `arthurClassEquivFin6`. -/
scoped instance instFintypeArthurPacketClass : Fintype ArthurPacketClass :=
  Fintype.ofEquiv (Fin 6) arthurClassEquivFin6.symm
/-- Exact cardinality `Fintype.card ArthurPacketClass = 6` and equivalence round-trip. -/
@[scoped simp]
theorem card_and_equiv_arthurPacketClass (c : ArthurPacketClass) :
    Fintype.card ArthurPacketClass = 6 ∧
      arthurClassOfIndex (arthurClassIndex c) = c ∧ arthurClassEquivFin6 .generalG = 0 :=
  ⟨by rw [Fintype.card_congr arthurClassEquivFin6, Fintype.card_fin],
    arthurClassEquivFin6.left_inv c, rfl⟩
/-- Total symplectic rank $\sum_{b \in L} m_b d_b$ of a formal block list `L`. -/
def blockListRank (L : List ArthurIsotypicBlock) : ℕ := (L.map blockRank).sum
/-- `blockListRank` on the empty list and cons cells. -/
@[scoped simp]
theorem blockListRank_nil_and_cons (b : ArthurIsotypicBlock) (L : List ArthurIsotypicBlock) :
    blockListRank [] = 0 ∧ blockListRank (b :: L) = blockRank b + blockListRank L :=
  ⟨rfl, by simp [blockListRank]⟩
/-- Predicate characterizing a discrete multiplicity-free $\mathrm{Sp}_4$-Arthur block list. -/
def IsDiscreteSp4BlockList (L : List ArthurIsotypicBlock) : Prop :=
  (∀ b ∈ L, IsSymplecticArthurBlock b) ∧ L.Nodup ∧ blockListRank L = 4
/-- Exact Schmidt–Gee–Taibi block-shape predicate for each of the six `ArthurPacketClass`es. -/
def MatchesPacketClassBlocks (L : List ArthurIsotypicBlock) (c : ArthurPacketClass) : Prop :=
  match c with
  | .generalG =>
      ∃ b : ArthurIsotypicBlock, L = [b] ∧ b.cuspDim = 4 ∧ b.arthurDim = 1 ∧ b.dualitySign = -1
  | .yoshidaY =>
      ∃ b₁ b₂ : ArthurIsotypicBlock, L = [b₁, b₂] ∧ b₁ ≠ b₂ ∧
        b₁.cuspDim = 2 ∧ b₁.arthurDim = 1 ∧ b₁.dualitySign = -1 ∧
        b₂.cuspDim = 2 ∧ b₂.arthurDim = 1 ∧ b₂.dualitySign = -1
  | .saitoKurokawaP =>
      ∃ b₁ b₂ : ArthurIsotypicBlock, (L = [b₁, b₂] ∨ L = [b₂, b₁]) ∧
        b₁.cuspDim = 2 ∧ b₁.arthurDim = 1 ∧ b₁.dualitySign = -1 ∧
        b₂.cuspDim = 1 ∧ b₂.arthurDim = 2 ∧ b₂.dualitySign = 1
  | .klingenQ =>
      ∃ b : ArthurIsotypicBlock, L = [b] ∧ b.cuspDim = 2 ∧ b.arthurDim = 2 ∧ b.dualitySign = 1
  | .borelB =>
      ∃ b₁ b₂ : ArthurIsotypicBlock, L = [b₁, b₂] ∧ b₁ ≠ b₂ ∧
        b₁.cuspDim = 1 ∧ b₁.arthurDim = 2 ∧ b₁.dualitySign = 1 ∧
        b₂.cuspDim = 1 ∧ b₂.arthurDim = 2 ∧ b₂.dualitySign = 1
  | .finiteF =>
      ∃ b : ArthurIsotypicBlock, L = [b] ∧ b.cuspDim = 1 ∧ b.arthurDim = 4 ∧ b.dualitySign = 1
/-- Computable total classifier returning `some c` iff `MatchesPacketClassBlocks L c` holds. -/
def classifyArthurBlocks (L : List ArthurIsotypicBlock) : Option ArthurPacketClass :=
  match L with
  | [b] =>
      if b.cuspDim = 4 ∧ b.arthurDim = 1 ∧ b.dualitySign = -1 then some .generalG
      else if b.cuspDim = 2 ∧ b.arthurDim = 2 ∧ b.dualitySign = 1 then some .klingenQ
      else if b.cuspDim = 1 ∧ b.arthurDim = 4 ∧ b.dualitySign = 1 then some .finiteF
      else none
  | [b₁, b₂] =>
      if b₁ ≠ b₂ ∧ b₁.cuspDim = 2 ∧ b₁.arthurDim = 1 ∧ b₁.dualitySign = -1 ∧
          b₂.cuspDim = 2 ∧ b₂.arthurDim = 1 ∧ b₂.dualitySign = -1 then some .yoshidaY
      else if (b₁.cuspDim = 2 ∧ b₁.arthurDim = 1 ∧ b₁.dualitySign = -1 ∧
          b₂.cuspDim = 1 ∧ b₂.arthurDim = 2 ∧ b₂.dualitySign = 1) ∨
          (b₂.cuspDim = 2 ∧ b₂.arthurDim = 1 ∧ b₂.dualitySign = -1 ∧
          b₁.cuspDim = 1 ∧ b₁.arthurDim = 2 ∧ b₁.dualitySign = 1) then some .saitoKurokawaP
      else if b₁ ≠ b₂ ∧ b₁.cuspDim = 1 ∧ b₁.arthurDim = 2 ∧ b₁.dualitySign = 1 ∧
          b₂.cuspDim = 1 ∧ b₂.arthurDim = 2 ∧ b₂.dualitySign = 1 then some .borelB
      else none
  | _ => none
/-- Whenever `MatchesPacketClassBlocks L c` holds, `classifyArthurBlocks L = some c`. -/
theorem classifyArthurBlocks_of_matches {L : List ArthurIsotypicBlock} {c : ArthurPacketClass}
    (hc : MatchesPacketClassBlocks L c) : classifyArthurBlocks L = some c := by
  cases c
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    simp [classifyArthurBlocks, hm, hd, hs]
  · rcases hc with ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    simp [classifyArthurBlocks, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂]
  · rcases hc with ⟨b₁, b₂, rfl | rfl, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    all_goals simp [classifyArthurBlocks, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂]
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    simp [classifyArthurBlocks, hm, hd, hs]
  · rcases hc with ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    simp [classifyArthurBlocks, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂]
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    simp [classifyArthurBlocks, hm, hd, hs]
/-- Mutual exclusivity of the six Arthur packet classes. -/
theorem matchesPacketClassBlocks_unique {L : List ArthurIsotypicBlock}
    {c₁ c₂ : ArthurPacketClass}
    (h₁ : MatchesPacketClassBlocks L c₁) (h₂ : MatchesPacketClassBlocks L c₂) : c₁ = c₂ :=
  Option.some.inj ((classifyArthurBlocks_of_matches h₁).symm.trans
    (classifyArthurBlocks_of_matches h₂))
private theorem two_mul_length_le_blockListRank :
    ∀ {L : List ArthurIsotypicBlock},
      (∀ b ∈ L, IsSymplecticArthurBlock b) → 2 * L.length ≤ blockListRank L
  | [], _ => by simp [blockListRank]
  | b :: bs, hL => by
      have hb := two_le_blockRank_of_symplectic (hL b List.mem_cons_self)
      have hbs := two_mul_length_le_blockListRank (fun x hx => hL x (List.mem_cons_of_mem b hx))
      rw [List.length_cons, (blockListRank_nil_and_cons b bs).2]
      omega
/-- Every discrete $\mathrm{Sp}_4$ block list has length $1$ or $2$. -/
theorem discreteSp4BlockList_length_eq_one_or_two {L : List ArthurIsotypicBlock}
    (hL : IsDiscreteSp4BlockList L) : L.length = 1 ∨ L.length = 2 := by
  rcases hL with ⟨hvalid, _, hrank⟩
  have hle : 2 * L.length ≤ 4 := hrank ▸ two_mul_length_le_blockListRank hvalid
  cases L with
  | nil => simp [blockListRank] at hrank
  | cons b bs =>
      simp only [List.length_cons] at hle ⊢
      omega
/-- Converse soundness: every block list matching one of the six `ArthurPacketClass` shapes is a
valid discrete multiplicity-free $\mathrm{Sp}_4$ block decomposition. -/
theorem isDiscreteSp4BlockList_of_matchesClass {L : List ArthurIsotypicBlock}
    {c : ArthurPacketClass} (hc : MatchesPacketClassBlocks L c) :
    IsDiscreteSp4BlockList L := by
  have hpair : ∀ {x y : ArthurIsotypicBlock},
      IsSymplecticArthurBlock x → blockRank x = 2 →
      IsSymplecticArthurBlock y → blockRank y = 2 → x ≠ y →
      IsDiscreteSp4BlockList [x, y] := fun hx rx hy ry hne => by
    refine ⟨?_, by simp [hne], by simp [blockListRank, rx, ry]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact hx
    · exact List.mem_singleton.mp hz2 ▸ hy
  cases c
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    have hb := (symplecticBlock_rank_four_iff b).mpr (Or.inl ⟨hm, hd, hs⟩)
    exact ⟨by simp [hb.1], List.nodup_singleton b, by simp [blockListRank, hb.2]⟩
  · rcases hc with ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    have hb₁ := (symplecticBlock_rank_two_iff b₁).mpr (Or.inl ⟨hm₁, hd₁, hs₁⟩)
    have hb₂ := (symplecticBlock_rank_two_iff b₂).mpr (Or.inl ⟨hm₂, hd₂, hs₂⟩)
    exact hpair hb₁.1 hb₁.2 hb₂.1 hb₂.2 hne
  · rcases hc with ⟨b₁, b₂, hL, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    have hb₁ := (symplecticBlock_rank_two_iff b₁).mpr (Or.inl ⟨hm₁, hd₁, hs₁⟩)
    have hb₂ := (symplecticBlock_rank_two_iff b₂).mpr (Or.inr ⟨hm₂, hd₂, hs₂⟩)
    have hne : b₁ ≠ b₂ := fun heq => by
      have hcm := congrArg ArthurIsotypicBlock.cuspDim heq
      omega
    rcases hL with rfl | rfl
    · exact hpair hb₁.1 hb₁.2 hb₂.1 hb₂.2 hne
    · exact hpair hb₂.1 hb₂.2 hb₁.1 hb₁.2 hne.symm
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    have hb := (symplecticBlock_rank_four_iff b).mpr (Or.inr (Or.inl ⟨hm, hd, hs⟩))
    exact ⟨by simp [hb.1], List.nodup_singleton b, by simp [blockListRank, hb.2]⟩
  · rcases hc with ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
    have hb₁ := (symplecticBlock_rank_two_iff b₁).mpr (Or.inr ⟨hm₁, hd₁, hs₁⟩)
    have hb₂ := (symplecticBlock_rank_two_iff b₂).mpr (Or.inr ⟨hm₂, hd₂, hs₂⟩)
    exact hpair hb₁.1 hb₁.2 hb₂.1 hb₂.2 hne
  · rcases hc with ⟨b, rfl, hm, hd, hs⟩
    have hb := (symplecticBlock_rank_four_iff b).mpr (Or.inr (Or.inr ⟨hm, hd, hs⟩))
    exact ⟨by simp [hb.1], List.nodup_singleton b, by simp [blockListRank, hb.2]⟩
/-- **Complete Discrete Symplectic Partition Theorem (Schmidt 2018 Table 1, Gee–Taibi 2019 §2.1)**:
every discrete multiplicity-free $\mathrm{Sp}_4$-Arthur block list `L` belongs to one and only one
of the six global Arthur packet classes `(G, Y, P, Q, B, F)`. -/
theorem existsUnique_packetClass_of_discreteBlocks {L : List ArthurIsotypicBlock}
    (hL : IsDiscreteSp4BlockList L) :
    ∃! c : ArthurPacketClass, MatchesPacketClassBlocks L c := by
  have hlen := discreteSp4BlockList_length_eq_one_or_two hL
  rcases hL with ⟨hvalid, hnodup, hrank⟩
  rcases hlen with h1 | h2
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1
    have hbr : blockRank b = 4 := by simpa [blockListRank] using hrank
    have hb : IsSymplecticArthurBlock b := hvalid b List.mem_cons_self
    rcases (symplecticBlock_rank_four_iff b).mp ⟨hb, hbr⟩ with
      ⟨hm, hd, hs⟩ | ⟨hm, hd, hs⟩ | ⟨hm, hd, hs⟩
    · exact ⟨.generalG, ⟨b, rfl, hm, hd, hs⟩,
        fun _ hy => matchesPacketClassBlocks_unique hy ⟨b, rfl, hm, hd, hs⟩⟩
    · exact ⟨.klingenQ, ⟨b, rfl, hm, hd, hs⟩,
        fun _ hy => matchesPacketClassBlocks_unique hy ⟨b, rfl, hm, hd, hs⟩⟩
    · exact ⟨.finiteF, ⟨b, rfl, hm, hd, hs⟩,
        fun _ hy => matchesPacketClassBlocks_unique hy ⟨b, rfl, hm, hd, hs⟩⟩
  · cases L with
    | nil => simp at h2
    | cons b₁ bs =>
        obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h2 : bs.length = 1)
        have hb₁ : IsSymplecticArthurBlock b₁ := hvalid b₁ List.mem_cons_self
        have hb₂ : IsSymplecticArthurBlock b₂ :=
          hvalid b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)
        have hge₁ := two_le_blockRank_of_symplectic hb₁
        have hge₂ := two_le_blockRank_of_symplectic hb₂
        have hsum : blockRank b₁ + blockRank b₂ = 4 := by simpa [blockListRank] using hrank
        have hne : b₁ ≠ b₂ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
        rcases (symplecticBlock_rank_two_iff b₁).mp ⟨hb₁, by omega⟩ with
          ⟨hm₁, hd₁, hs₁⟩ | ⟨hm₁, hd₁, hs₁⟩
        · rcases (symplecticBlock_rank_two_iff b₂).mp ⟨hb₂, by omega⟩ with
            ⟨hm₂, hd₂, hs₂⟩ | ⟨hm₂, hd₂, hs₂⟩
          · have hY : MatchesPacketClassBlocks [b₁, b₂] .yoshidaY :=
              ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
            exact ⟨.yoshidaY, hY, fun _ hy => matchesPacketClassBlocks_unique hy hY⟩
          · have hP : MatchesPacketClassBlocks [b₁, b₂] .saitoKurokawaP :=
              ⟨b₁, b₂, Or.inl rfl, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
            exact ⟨.saitoKurokawaP, hP, fun _ hy => matchesPacketClassBlocks_unique hy hP⟩
        · rcases (symplecticBlock_rank_two_iff b₂).mp ⟨hb₂, by omega⟩ with
            ⟨hm₂, hd₂, hs₂⟩ | ⟨hm₂, hd₂, hs₂⟩
          · have hP : MatchesPacketClassBlocks [b₁, b₂] .saitoKurokawaP :=
              ⟨b₂, b₁, Or.inr rfl, hm₂, hd₂, hs₂, hm₁, hd₁, hs₁⟩
            exact ⟨.saitoKurokawaP, hP, fun _ hy => matchesPacketClassBlocks_unique hy hP⟩
          · have hB : MatchesPacketClassBlocks [b₁, b₂] .borelB :=
              ⟨b₁, b₂, rfl, hne, hm₁, hd₁, hs₁, hm₂, hd₂, hs₂⟩
            exact ⟨.borelB, hB, fun _ hy => matchesPacketClassBlocks_unique hy hB⟩
/-- Exact biconditional between `IsDiscreteSp4BlockList L` and unique membership in `(G..F)`. -/
theorem isDiscreteSp4BlockList_iff_existsUnique_class (L : List ArthurIsotypicBlock) :
    IsDiscreteSp4BlockList L ↔ ∃! c : ArthurPacketClass, MatchesPacketClassBlocks L c :=
  ⟨existsUnique_packetClass_of_discreteBlocks, fun ⟨_, hc, _⟩ =>
    isDiscreteSp4BlockList_of_matchesClass hc⟩
/-- Ground discreteness and class-matching verification on `[generalCuspBlock]` and `(Y)`. -/
theorem isDiscreteSp4BlockList_and_matches_ground :
    MatchesPacketClassBlocks [generalCuspBlock] .generalG ∧
      IsDiscreteSp4BlockList [generalCuspBlock] ∧
      MatchesPacketClassBlocks [yoshidaFirstBlock, yoshidaSecondBlock] .yoshidaY := by
  have hG : MatchesPacketClassBlocks [generalCuspBlock] .generalG := by
    simp [MatchesPacketClassBlocks, generalCuspBlock]
  refine ⟨hG, isDiscreteSp4BlockList_of_matchesClass hG, ?_⟩
  refine ⟨yoshidaFirstBlock, yoshidaSecondBlock, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro heq
  have ht := congrArg ArthurIsotypicBlock.cuspTag heq
  simp [yoshidaFirstBlock, yoshidaSecondBlock] at ht
/-- Strict absence of $d = 3$ and $m = 3$ blocks in every discrete $\mathrm{Sp}_4$ parameter. -/
theorem no_dim_three_in_discreteSp4BlockList {L : List ArthurIsotypicBlock}
    (hL : IsDiscreteSp4BlockList L) {b : ArthurIsotypicBlock} (hb : b ∈ L) :
    b.arthurDim ≠ 3 ∧ b.cuspDim ≠ 3 := by
  obtain ⟨c, hc, _⟩ := existsUnique_packetClass_of_discreteBlocks hL
  cases c
  · rcases hc with ⟨x, rfl, hm, hd, _⟩
    simp_all
  · rcases hc with ⟨x₁, x₂, rfl, _, hm₁, hd₁, _, hm₂, hd₂, _⟩
    rcases List.mem_cons.mp hb with rfl | hb2
    · omega
    · rw [List.mem_singleton.mp hb2]
      omega
  · rcases hc with ⟨x₁, x₂, rfl | rfl, hm₁, hd₁, _, hm₂, hd₂, _⟩
    all_goals rcases List.mem_cons.mp hb with rfl | hb2
    all_goals try omega
    all_goals rw [List.mem_singleton.mp hb2]
    all_goals omega
  · rcases hc with ⟨x, rfl, hm, hd, _⟩
    simp_all
  · rcases hc with ⟨x₁, x₂, rfl, _, hm₁, hd₁, _, hm₂, hd₂, _⟩
    rcases List.mem_cons.mp hb with rfl | hb2
    · omega
    · rw [List.mem_singleton.mp hb2]
      omega
  · rcases hc with ⟨x, rfl, hm, hd, _⟩
    simp_all
/-- Explicit $3 + 1$ sharpness counterexamples in $\mathrm{Sp}_4(\mathbb{C})$. -/
theorem not_isDiscreteSp4BlockList_three_plus_one_pairs (s₁ s₂ : ℤ) (t₁ t₂ : ℕ) :
    ¬ IsDiscreteSp4BlockList [⟨1, 3, s₁, t₁⟩, ⟨1, 1, s₂, t₂⟩] ∧
      ¬ IsDiscreteSp4BlockList [⟨3, 1, s₁, t₁⟩, ⟨1, 1, s₂, t₂⟩] :=
  ⟨fun hL => (not_isSymplecticArthurBlock_one_one_or_three s₁ t₁).2 (hL.1 _ List.mem_cons_self),
    fun hL => (not_isSymplecticArthurBlock_one_one_or_three s₂ t₂).1
      (hL.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
/-- Coinciding $(2, 1, -1)$ or $(1, 2, +1)$ blocks fail discreteness (`¬ IsDiscreteSp4BlockList`).
-/
theorem not_isDiscreteSp4BlockList_coinciding_pairs (tag : ℕ) :
    ¬ IsDiscreteSp4BlockList [⟨2, 1, -1, tag⟩, ⟨2, 1, -1, tag⟩] ∧
      ¬ IsDiscreteSp4BlockList [⟨1, 2, 1, tag⟩, ⟨1, 2, 1, tag⟩] := by
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · have hnd := hL.2.1
    simp at hnd
  · have hnd := hL.2.1
    simp at hnd
end SixClassPartition

/-! ### 4. Temperedness vs CAP vs Finite Trichotomy and Standard Parabolic Associates -/

section SpectralTrichotomy
/-- Maximum Arthur $\mathrm{SL}_2(\mathbb{C})$ block dimension $\max_{b \in L} d_b$. -/
def maxArthurDim (L : List ArthurIsotypicBlock) : ℕ :=
  (L.map ArthurIsotypicBlock.arthurDim).foldr max 0
/-- `maxArthurDim` on the empty list and cons cells. -/
@[scoped simp]
theorem maxArthurDim_nil_and_cons (b : ArthurIsotypicBlock) (L : List ArthurIsotypicBlock) :
    maxArthurDim [] = 0 ∧ maxArthurDim (b :: L) = max b.arthurDim (maxArthurDim L) := ⟨rfl, rfl⟩
/-- Block-level temperedness predicate: `L` is nonempty and every block satisfies $d_b = 1$. -/
def IsTemperedBlockList (L : List ArthurIsotypicBlock) : Prop :=
  L ≠ [] ∧ ∀ b ∈ L, b.arthurDim = 1
/-- Block-level CAP predicate: $1 < \max_{b \in L} d_b < 4$. -/
def IsCAPBlockList (L : List ArthurIsotypicBlock) : Prop :=
  1 < maxArthurDim L ∧ maxArthurDim L < 4
/-- Block-level finite one-dimensional predicate: $\max_{b \in L} d_b = 4$. -/
def IsOneDimensionalBlockList (L : List ArthurIsotypicBlock) : Prop := maxArthurDim L = 4
/-- Class-level temperedness predicate (`generalG` or `yoshidaY`). -/
def IsTemperedClass (c : ArthurPacketClass) : Prop := c = .generalG ∨ c = .yoshidaY
/-- Class-level CAP predicate (`saitoKurokawaP`, `klingenQ`, or `borelB`). -/
def IsCAPClass (c : ArthurPacketClass) : Prop :=
  c = .saitoKurokawaP ∨ c = .klingenQ ∨ c = .borelB
/-- Class-level one-dimensional predicate (`finiteF`). -/
def IsOneDimensionalClass (c : ArthurPacketClass) : Prop := c = .finiteF
/-- Positive ground instances of `IsTemperedClass`, `IsCAPClass`, and `IsOneDimensionalClass`. -/
theorem classSpectralPredicates_ground :
    IsTemperedClass .generalG ∧ IsCAPClass .saitoKurokawaP ∧ IsOneDimensionalClass .finiteF := by
  simp [IsTemperedClass, IsCAPClass, IsOneDimensionalClass]
/-- Positive ground instances of block-list spectral predicates. -/
theorem blockListSpectralPredicates_ground :
    IsTemperedBlockList [generalCuspBlock] ∧
      IsCAPBlockList [klingenDihedralBlock] ∧ IsOneDimensionalBlockList [finiteTrivialBlock] := by
  refine ⟨⟨by simp, fun b hb => List.mem_singleton.mp hb ▸ rfl⟩, ?_, ?_⟩
  · simp [IsCAPBlockList, maxArthurDim, klingenDihedralBlock]
  · simp [IsOneDimensionalBlockList, maxArthurDim, finiteTrivialBlock]

/-- Proper standard parabolic associate label for CAP packets on $\mathrm{GSp}_4$. -/
inductive StandardParabolicClass : Type
  | nonCAP : StandardParabolicClass
  | siegelParabolicP : StandardParabolicClass
  | klingenParabolicQ : StandardParabolicClass
  | borelParabolicB : StandardParabolicClass
/-- Assignment of the associated standard parabolic subgroup to each `ArthurPacketClass`. -/
def associatedCAPParabolic (c : ArthurPacketClass) : StandardParabolicClass :=
  match c with
  | .generalG => .nonCAP
  | .yoshidaY => .nonCAP
  | .saitoKurokawaP => .siegelParabolicP
  | .klingenQ => .klingenParabolicQ
  | .borelB => .borelParabolicB
  | .finiteF => .nonCAP
/-- Explicit values and CAP bijection of `associatedCAPParabolic`. -/
theorem associatedCAPParabolic_cap_bijection (c₁ c₂ : ArthurPacketClass) :
    associatedCAPParabolic .saitoKurokawaP = .siegelParabolicP ∧
      (associatedCAPParabolic c₁ ≠ .nonCAP ↔ IsCAPClass c₁) ∧
      (IsCAPClass c₁ → IsCAPClass c₂ →
        associatedCAPParabolic c₁ = associatedCAPParabolic c₂ → c₁ = c₂) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases c₁
    all_goals simp [associatedCAPParabolic, IsCAPClass]
  · intro h₁ h₂ heq
    cases c₁
    all_goals cases c₂
    all_goals simp [IsCAPClass, associatedCAPParabolic] at h₁ h₂ heq ⊢
private theorem maxArthurDim_of_matchesClass {L : List ArthurIsotypicBlock}
    {c : ArthurPacketClass} (hc : MatchesPacketClassBlocks L c) :
    maxArthurDim L =
      match c with
      | .generalG => 1
      | .yoshidaY => 1
      | .saitoKurokawaP => 2
      | .klingenQ => 2
      | .borelB => 2
      | .finiteF => 4 := by
  cases c
  · rcases hc with ⟨b, rfl, _, hd, _⟩
    simp [maxArthurDim, hd]
  · rcases hc with ⟨b₁, b₂, rfl, _, _, hd₁, _, _, hd₂, _⟩
    simp [maxArthurDim, hd₁, hd₂]
  · rcases hc with ⟨b₁, b₂, rfl | rfl, _, hd₁, _, _, hd₂, _⟩
    all_goals simp [maxArthurDim, hd₁, hd₂]
  · rcases hc with ⟨b, rfl, _, hd, _⟩
    simp [maxArthurDim, hd]
  · rcases hc with ⟨b₁, b₂, rfl, _, _, hd₁, _, _, hd₂, _⟩
    simp [maxArthurDim, hd₁, hd₂]
  · rcases hc with ⟨b, rfl, _, hd, _⟩
    simp [maxArthurDim, hd]
/-- **Tempered, CAP, and One-Dimensional Class Equivalences** across all six Arthur classes. -/
theorem spectral_class_equivalences {L : List ArthurIsotypicBlock} {c : ArthurPacketClass}
    (hc : MatchesPacketClassBlocks L c) :
    (IsTemperedBlockList L ↔ IsTemperedClass c) ∧
      (IsCAPBlockList L ↔ IsCAPClass c) ∧
      (IsOneDimensionalBlockList L ↔ IsOneDimensionalClass c) := by
  have hm := maxArthurDim_of_matchesClass hc
  refine ⟨?_, ?_, ?_⟩
  · cases c
    · rcases hc with ⟨b, rfl, _, hd, _⟩
      simp [IsTemperedBlockList, IsTemperedClass, hd]
    · rcases hc with ⟨b₁, b₂, rfl, _, _, hd₁, _, _, hd₂, _⟩
      simp [IsTemperedBlockList, IsTemperedClass, hd₁, hd₂]
    · rcases hc with ⟨b₁, b₂, rfl | rfl, _, hd₁, _, _, hd₂, _⟩
      all_goals simp [IsTemperedBlockList, IsTemperedClass, hd₁, hd₂]
    · rcases hc with ⟨b, rfl, _, hd, _⟩
      simp [IsTemperedBlockList, IsTemperedClass, hd]
    · rcases hc with ⟨b₁, b₂, rfl, _, _, hd₁, _, _, hd₂, _⟩
      simp [IsTemperedBlockList, IsTemperedClass, hd₁, hd₂]
    · rcases hc with ⟨b, rfl, _, hd, _⟩
      simp [IsTemperedBlockList, IsTemperedClass, hd]
  · cases c
    all_goals simp [IsCAPBlockList, IsCAPClass, hm]
  · cases c
    all_goals simp [IsOneDimensionalBlockList, IsOneDimensionalClass, hm]
/-- Exhaustive spectral trichotomy across all discrete $\mathrm{Sp}_4$ block lists. -/
theorem discreteSp4BlockList_spectral_trichotomy {L : List ArthurIsotypicBlock}
    (hL : IsDiscreteSp4BlockList L) :
    IsTemperedBlockList L ∨ IsCAPBlockList L ∨ IsOneDimensionalBlockList L := by
  obtain ⟨c, hc, _⟩ := existsUnique_packetClass_of_discreteBlocks hL
  have heq := spectral_class_equivalences hc
  rw [heq.1, heq.2.1, heq.2.2]
  cases c
  all_goals simp [IsTemperedClass, IsCAPClass, IsOneDimensionalClass]
/-- Pairwise disjointness of tempered, CAP, and one-dimensional block lists. -/
theorem spectral_regimes_disjoint (L : List ArthurIsotypicBlock) :
    ¬ (IsTemperedBlockList L ∧ IsCAPBlockList L) ∧
      ¬ (IsTemperedBlockList L ∧ IsOneDimensionalBlockList L) ∧
      ¬ (IsCAPBlockList L ∧ IsOneDimensionalBlockList L) := by
  have hle : ∀ M : List ArthurIsotypicBlock, (∀ b ∈ M, b.arthurDim = 1) → maxArthurDim M ≤ 1 := by
    intro M hM
    induction M with
    | nil => simp [maxArthurDim]
    | cons x xs ih =>
        rw [(maxArthurDim_nil_and_cons x xs).2, hM x List.mem_cons_self]
        have ih' := ih (fun b hb => hM b (List.mem_cons_of_mem x hb))
        omega
  refine ⟨fun ⟨⟨_, ht⟩, hgt, _⟩ => ?_, fun ⟨⟨_, ht⟩, h4⟩ => ?_, fun ⟨⟨_, hlt4⟩, h4⟩ => ?_⟩
  · have hm := hle L ht
    omega
  · have hm := hle L ht
    unfold IsOneDimensionalBlockList at h4
    omega
  · unfold IsOneDimensionalBlockList at h4
    omega
end SpectralTrichotomy

/-! ### 5. Component-Group Pairing, Global Sign, and Gee–Taibi / Arthur Multiplicity Formula -/

section ArthurMultiplicityFormula

/-- Global Arthur parameter packaging `blocks`, centralizer $\mathbb{F}_2$-rank, and sign. -/
structure GlobalArthurParameter where
  /-- Formal discrete block decomposition $\boxplus_i (\mu_i \boxtimes [d_i])$. -/
  blocks : List ArthurIsotypicBlock
  /-- Rank $r \in \{0, 1\}$ of $\mathcal{S}_\psi \cong (\mathbb{Z}/2\mathbb{Z})^r$. -/
  centralizerRank : ℕ
  /-- Global Arthur sign $\varepsilon_\psi(\eta) \in \{+1, -1\}$ ($+1$ when $r = 0$). -/
  globalArthurSign : ℤ
/-- Order $|\mathcal{S}_\psi| = 2^r$ of the global Arthur component group. -/
def componentGroupOrder (p : GlobalArthurParameter) : ℕ := 2 ^ p.centralizerRank
/-- Arthur endoscopic root-number exponent between two blocks of dimensions $d_1, d_2$. -/
def arthurEndoscopicExponent (d₁ d₂ : ℕ) : ℕ :=
  if (d₁ + d₂) % 2 = 0 then 0 else min d₁ d₂
/-- Evaluation of `componentGroupOrder` and `arthurEndoscopicExponent` on `(Y)`, `(B)`, `(P)`. -/
@[scoped simp]
theorem componentGroupOrder_and_exponent_evals (L : List ArthurIsotypicBlock) (r : ℕ) (s : ℤ) :
    componentGroupOrder ⟨L, r, s⟩ = 2 ^ r ∧
      arthurEndoscopicExponent 1 1 = 0 ∧ arthurEndoscopicExponent 1 2 = 1 := by
  simp [componentGroupOrder, arthurEndoscopicExponent]
/-- Full global admissibility matching Schmidt Table 1 and Gee–Taibi §2.1 across all six classes. -/
def IsAdmissibleArthurParameter (p : GlobalArthurParameter) : Prop :=
  ∃ c : ArthurPacketClass,
    MatchesPacketClassBlocks p.blocks c ∧
      match c with
      | .generalG => p.centralizerRank = 0 ∧ p.globalArthurSign = 1
      | .yoshidaY => p.centralizerRank = 1 ∧ p.globalArthurSign = 1
      | .saitoKurokawaP => p.centralizerRank = 1 ∧ IsDualitySign p.globalArthurSign
      | .klingenQ =>
          (p.centralizerRank = 0 ∧ p.globalArthurSign = 1) ∨
            (p.centralizerRank = 1 ∧ IsDualitySign p.globalArthurSign)
      | .borelB => p.centralizerRank = 1 ∧ p.globalArthurSign = 1
      | .finiteF => p.centralizerRank = 0 ∧ p.globalArthurSign = 1
/-- Every admissible `GlobalArthurParameter` has component group order $|\mathcal{S}_\psi| \in
\{1, 2\}$. -/
theorem componentGroupOrder_eq_one_or_two {p : GlobalArthurParameter}
    (hp : IsAdmissibleArthurParameter p) :
    componentGroupOrder p = 1 ∨ componentGroupOrder p = 2 := by
  rcases hp with ⟨c, _, hmeta⟩
  unfold componentGroupOrder
  cases c
  · exact Or.inl (by simp [hmeta.1])
  · exact Or.inr (by simp [hmeta.1])
  · exact Or.inr (by simp [hmeta.1])
  · rcases hmeta with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact Or.inl (by simp [hr])
    · exact Or.inr (by simp [hr])
  · exact Or.inr (by simp [hmeta.1])
  · exact Or.inl (by simp [hmeta.1])
/-- Ground type `(G)` parameter with $|\mathcal{S}_\psi| = 1$ and $\varepsilon_\psi = +1$. -/
def generalArthurParam : GlobalArthurParameter := ⟨[generalCuspBlock], 0, 1⟩
/-- Ground type `(Y)` Yoshida parameter with $|\mathcal{S}_\psi| = 2$ and $\varepsilon_\psi = 1$. -/
def yoshidaArthurParam : GlobalArthurParameter := ⟨[yoshidaFirstBlock, yoshidaSecondBlock], 1, 1⟩
/-- Ground type `(P)` Saito–Kurokawa parameter with $\varepsilon(1/2, \mu \times \chi) = -1$. -/
def saitoKurokawaNegParam : GlobalArthurParameter :=
  ⟨[yoshidaFirstBlock, saitoKurokawaCharBlock], 1, -1⟩
/-- Ground type `(Q)` Klingen parameter with dihedral $|\mathcal{S}_\psi| = 2$. -/
def klingenArthurParam : GlobalArthurParameter := ⟨[klingenDihedralBlock], 1, 1⟩
/-- Ground type `(B)` Borel parameter with $|\mathcal{S}_\psi| = 2$ and $\varepsilon_\psi = +1$. -/
def borelArthurParam : GlobalArthurParameter :=
  ⟨[saitoKurokawaCharBlock, borelSecondCharBlock], 1, 1⟩
/-- Ground type `(F)` one-dimensional parameter with $|\mathcal{S}_\psi| = 1$. -/
def finiteArthurParam : GlobalArthurParameter := ⟨[finiteTrivialBlock], 0, 1⟩
/-- Explicit field evaluations on ground `GlobalArthurParameter` constants. -/
theorem groundArthurParams_field_values :
    GlobalArthurParameter.blocks generalArthurParam = [generalCuspBlock] ∧
      GlobalArthurParameter.centralizerRank yoshidaArthurParam = 1 ∧
      GlobalArthurParameter.globalArthurSign saitoKurokawaNegParam = -1 := ⟨rfl, rfl, rfl⟩
/-- Admissibility of `generalArthurParam`, `yoshidaArthurParam`, and `finiteArthurParam`. -/
theorem groundArthurParams_tempered_and_finite_admissible :
    IsAdmissibleArthurParameter generalArthurParam ∧
      IsAdmissibleArthurParameter yoshidaArthurParam ∧
      IsAdmissibleArthurParameter finiteArthurParam :=
  ⟨⟨.generalG, isDiscreteSp4BlockList_and_matches_ground.1, rfl, rfl⟩,
    ⟨.yoshidaY, isDiscreteSp4BlockList_and_matches_ground.2.2, rfl, rfl⟩,
    ⟨.finiteF, ⟨finiteTrivialBlock, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
/-- Admissibility of `saitoKurokawaNegParam`, `klingenArthurParam`, and `borelArthurParam`. -/
theorem groundArthurParams_cap_admissible :
    IsAdmissibleArthurParameter saitoKurokawaNegParam ∧
      IsAdmissibleArthurParameter klingenArthurParam ∧
      IsAdmissibleArthurParameter borelArthurParam := by
  refine ⟨⟨.saitoKurokawaP, ⟨yoshidaFirstBlock, saitoKurokawaCharBlock,
      Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Or.inr rfl⟩,
    ⟨.klingenQ, ⟨klingenDihedralBlock, rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩,
    ⟨.borelB, ⟨saitoKurokawaCharBlock, borelSecondCharBlock, rfl, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  intro heq
  have ht := congrArg ArthurIsotypicBlock.cuspTag heq
  simp [saitoKurokawaCharBlock, borelSecondCharBlock] at ht
private theorem sum_zmodTwo {R : Type*} [AddCommMonoid R] (f : ZMod 2 → R) :
    (∑ s : ZMod 2, f s) = f 0 + f 1 := Fin.sum_univ_two f
/-- Canonical bilinear sign pairing $\langle s, \eta \rangle = (-1)^{s \cdot \eta} \in R$. -/
def zmodTwoPairing (R : Type*) [CommRing R] (s η : ZMod 2) : R := (-1 : R) ^ (s.val * η.val)
/-- Boundary evaluations $\langle 0, \eta \rangle = 1$, $\langle s, 0 \rangle = 1$, and
$\langle 1, 1 \rangle = -1$ of `zmodTwoPairing`. -/
@[scoped simp]
theorem zmodTwoPairing_evals (R : Type*) [CommRing R] (s η : ZMod 2) :
    zmodTwoPairing R 0 η = 1 ∧ zmodTwoPairing R s 0 = 1 ∧ zmodTwoPairing R 1 1 = -1 :=
  ⟨by simp [zmodTwoPairing], by simp [zmodTwoPairing], by simp [zmodTwoPairing, ZMod.val_one]⟩
/-- Right multiplicativity $\langle s, \eta_1 + \eta_2 \rangle = \langle s, \eta_1 \rangle \langle
s, \eta_2 \rangle$ on `ZMod 2`. -/
theorem zmodTwoPairing_add_right (R : Type*) [CommRing R] (s η₁ η₂ : ZMod 2) :
    zmodTwoPairing R s (η₁ + η₂) = zmodTwoPairing R s η₁ * zmodTwoPairing R s η₂ := by
  have h00 : (0 : ZMod 2) + 0 = 0 := rfl
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  fin_cases s
  · change zmodTwoPairing R 0 (η₁ + η₂) = zmodTwoPairing R 0 η₁ * zmodTwoPairing R 0 η₂
    simp [zmodTwoPairing]
  · fin_cases η₁
    · fin_cases η₂
      · change zmodTwoPairing R 1 (0 + 0) = zmodTwoPairing R 1 0 * zmodTwoPairing R 1 0
        rw [h00, (zmodTwoPairing_evals R 1 0).2.1, mul_one]
      · change zmodTwoPairing R 1 (0 + 1) = zmodTwoPairing R 1 0 * zmodTwoPairing R 1 1
        rw [h01, (zmodTwoPairing_evals R 1 0).2.1, one_mul]
    · fin_cases η₂
      · change zmodTwoPairing R 1 (1 + 0) = zmodTwoPairing R 1 1 * zmodTwoPairing R 1 0
        rw [h10, (zmodTwoPairing_evals R 1 0).2.1, mul_one]
      · change zmodTwoPairing R 1 (1 + 1) = zmodTwoPairing R 1 1 * zmodTwoPairing R 1 1
        rw [h11, (zmodTwoPairing_evals R 1 0).2.1, (zmodTwoPairing_evals R 1 0).2.2]
        ring
/-- Character $s \mapsto \varepsilon^s$ on `ZMod 2` taking value $1$ at $0$ and `epsVal` at $1$. -/
def zmodTwoSignChar {R : Type*} [One R] (epsVal : R) (s : ZMod 2) : R :=
  if s = 0 then 1 else epsVal
/-- Evaluation of `zmodTwoSignChar` at $0$ and $1$. -/
@[scoped simp]
theorem zmodTwoSignChar_zero_and_one {R : Type*} [One R] (epsVal : R) :
    zmodTwoSignChar epsVal 0 = 1 ∧ zmodTwoSignChar epsVal 1 = epsVal := by
  refine ⟨rfl, ?_⟩
  have hne : (1 : ZMod 2) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h
    simp [ZMod.val_one] at hv
  simp [zmodTwoSignChar, hne]
/-- Exact Gee–Taibi / Arthur multiplicity formula for $\mathcal{S}_\psi = \mathbb{Z}/2\mathbb{Z}$.
-/
noncomputable def arthurMultiplicityZModTwo (K : Type*) [Field K] [CharZero K]
    (epsPsi localSwitching : K) : K :=
  (∑ s : ZMod 2, zmodTwoSignChar epsPsi s * zmodTwoSignChar localSwitching s) *
    (((Units.mk0 (Fintype.card (ZMod 2) : K)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))⁻¹ : Kˣ) : K)
/-- Unnormalized Arthur multiplicity identity $2 \cdot m(\pi) = 1 + \varepsilon_\psi(\eta)\langle
\eta, \pi \rangle$. -/
theorem twice_arthurMultiplicityZModTwo {K : Type*} [Field K] [CharZero K]
    (epsPsi localSwitching : K) :
    2 * arthurMultiplicityZModTwo K epsPsi localSwitching = 1 + epsPsi * localSwitching := by
  have hcard : (Fintype.card (ZMod 2) : K) = 2 := by
    rw [ZMod.card 2]
    norm_num
  unfold arthurMultiplicityZModTwo
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, hcard]
  calc 2 * ((∑ s : ZMod 2, zmodTwoSignChar epsPsi s * zmodTwoSignChar localSwitching s) * 2⁻¹)
      = (2 * 2⁻¹) * (∑ s : ZMod 2,
          zmodTwoSignChar epsPsi s * zmodTwoSignChar localSwitching s) := by ring
    _ = 1 + epsPsi * localSwitching := by
        rw [mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul, sum_zmodTwo,
          (zmodTwoSignChar_zero_and_one epsPsi).1, (zmodTwoSignChar_zero_and_one epsPsi).2,
          (zmodTwoSignChar_zero_and_one localSwitching).1,
          (zmodTwoSignChar_zero_and_one localSwitching).2]
        ring
/-- **Arthur Multiplicity-One and Obstruction Criteria** over any characteristic-zero field `K`. -/
theorem arthurMultiplicityZModTwo_one_and_zero_iff {K : Type*} [Field K] [CharZero K]
    {epsPsi localSwitching : K} (heps : epsPsi = 1 ∨ epsPsi = -1) :
    (arthurMultiplicityZModTwo K epsPsi localSwitching = 1 ↔ localSwitching = epsPsi) ∧
      (arthurMultiplicityZModTwo K epsPsi localSwitching = 0 ↔ localSwitching = -epsPsi) := by
  have htwice := twice_arthurMultiplicityZModTwo epsPsi localSwitching
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hsq : epsPsi * epsPsi = 1 := by
    rcases heps with rfl | rfl
    all_goals ring
  have hne : epsPsi ≠ 0 := fun h0 => by simp [h0] at hsq
  have hid₁ : 2 * (arthurMultiplicityZModTwo K epsPsi localSwitching - 1) =
      epsPsi * (localSwitching - epsPsi) := by
    calc 2 * (arthurMultiplicityZModTwo K epsPsi localSwitching - 1)
        = 1 + epsPsi * localSwitching - 2 := by rw [mul_sub, htwice, mul_one]
      _ = epsPsi * localSwitching - epsPsi * epsPsi := by
            rw [hsq]
            ring
      _ = epsPsi * (localSwitching - epsPsi) := by ring
  have hid₀ : 2 * arthurMultiplicityZModTwo K epsPsi localSwitching =
      epsPsi * (localSwitching + epsPsi) := by
    calc 2 * arthurMultiplicityZModTwo K epsPsi localSwitching
        = epsPsi * epsPsi + epsPsi * localSwitching := by rw [htwice, hsq]
      _ = epsPsi * (localSwitching + epsPsi) := by ring
  exact ⟨by rw [← sub_eq_zero, ← mul_eq_zero_iff_left htwo, hid₁, mul_eq_zero_iff_left hne,
              sub_eq_zero],
    by rw [← mul_eq_zero_iff_left htwo, hid₀, mul_eq_zero_iff_left hne, add_eq_zero_iff_eq_neg]⟩
/-- Sum of local component-group character bits $\sum_{v \in S} \eta_v \in \mathbb{Z}/2\mathbb{Z}$.
-/
def globalCharacterSum {Place : Type*} (S : Finset Place) (localBit : Place → ZMod 2) : ZMod 2 :=
  ∑ v ∈ S, localBit v
/-- Product-to-sum identity $\prod_{v \in S} \langle s, \eta_v \rangle = \langle s, \sum_{v \in S}
\eta_v \rangle$. -/
theorem prod_zmodTwoPairing_eq_globalCharacterSum {Place R : Type*}
    [CommRing R] (S : Finset Place) (s : ZMod 2) (localBit : Place → ZMod 2) :
    (∏ v ∈ S, zmodTwoPairing R s (localBit v)) =
      zmodTwoPairing R s (globalCharacterSum S localBit) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [globalCharacterSum, zmodTwoPairing]
  | @insert v T hv ih =>
      rw [Finset.prod_insert hv, ih]
      unfold globalCharacterSum
      rw [Finset.sum_insert hv, zmodTwoPairing_add_right]

/-- Concrete global adelic packet candidate $\pi = \bigotimes'_v \pi_v$ attached to `param`. -/
structure GlobalAdelicPacketMember where
  /-- Underlying global Arthur parameter $\psi$. -/
  param : GlobalArthurParameter
  /-- Finite set of places outside which $\langle \eta, \pi_v \rangle = +1$. -/
  activePlaces : Finset ℕ
  /-- Local packet character bit $\eta_v \in \mathbb{Z}/2\mathbb{Z}$ at place $v$. -/
  localBit : ℕ → ZMod 2
/-- Global product $\prod_{v \in S} \langle \eta, \pi_v \rangle \in K$ of local packet signs. -/
def globalProductSign (K : Type*) [CommRing K] (π : GlobalAdelicPacketMember) : K :=
  ∏ v ∈ π.activePlaces, zmodTwoPairing K 1 (π.localBit v)
/-- Unified global Arthur multiplicity $m(\pi) \in K$ across $|\mathcal{S}_\psi| \in \{1, 2\}$. -/
noncomputable def globalPacketMultiplicity (K : Type*) [Field K] [CharZero K]
    (π : GlobalAdelicPacketMember) : K :=
  if π.param.centralizerRank = 0 then 1
  else arthurMultiplicityZModTwo K (π.param.globalArthurSign : K) (globalProductSign K π)
/-- Global stability: whenever `centralizerRank = 0`, every local packet choice has $m(\pi) = 1$. -/
@[scoped simp]
theorem globalPacketMultiplicity_eq_one_of_rank_zero (K : Type*) [Field K] [CharZero K]
    {π : GlobalAdelicPacketMember} (hr : π.param.centralizerRank = 0) :
    globalPacketMultiplicity K π = 1 := by simp [globalPacketMultiplicity, hr]
/-- Ground everywhere-unramified packet member in a type `(G)` general parameter. -/
def generalSphericalMember : GlobalAdelicPacketMember := ⟨generalArthurParam, ∅, fun _ => 0⟩
/-- Ground Yoshida packet member switched at two places $\{2, 3\}$, preserving global parity. -/
def yoshidaBalancedMember : GlobalAdelicPacketMember :=
  ⟨yoshidaArthurParam, {2, 3}, fun v => if v = 2 ∨ v = 3 then 1 else 0⟩
/-- Ground Saito–Kurokawa packet member with $\varepsilon_\psi = -1$ and `activePlaces = ∅`. -/
def saitoKurokawaObstructedMember : GlobalAdelicPacketMember :=
  ⟨saitoKurokawaNegParam, ∅, fun _ => 0⟩
/-- Ground Saito–Kurokawa packet member twisted at $p = 2$, restoring multiplicity $1$. -/
def saitoKurokawaTwistedMember : GlobalAdelicPacketMember :=
  ⟨saitoKurokawaNegParam, {2}, fun v => if v = 2 then 1 else 0⟩
/-- Explicit field evaluations on `saitoKurokawaTwistedMember`. -/
theorem groundPacketMembers_field_values :
    GlobalAdelicPacketMember.param saitoKurokawaTwistedMember = saitoKurokawaNegParam ∧
      GlobalAdelicPacketMember.activePlaces saitoKurokawaTwistedMember = {2} ∧
      GlobalAdelicPacketMember.localBit saitoKurokawaTwistedMember 2 = 1 :=
  ⟨rfl, rfl, by simp [saitoKurokawaTwistedMember]⟩
/-- Evaluation of `globalProductSign` and `globalPacketMultiplicity` on `(G)` and `(Y)`. -/
theorem globalPacketMultiplicity_general_and_yoshida_rat :
    globalProductSign ℚ yoshidaBalancedMember = 1 ∧
      globalPacketMultiplicity ℚ generalSphericalMember = 1 ∧
      globalPacketMultiplicity ℚ yoshidaBalancedMember = 1 := by
  have hprod : globalProductSign ℚ yoshidaBalancedMember = 1 := by
    unfold globalProductSign yoshidaBalancedMember
    rw [Finset.prod_pair (by omega : (2 : ℕ) ≠ 3)]
    simp [zmodTwoPairing, ZMod.val_one]
  refine ⟨hprod, globalPacketMultiplicity_eq_one_of_rank_zero ℚ rfl, ?_⟩
  change arthurMultiplicityZModTwo ℚ 1 (globalProductSign ℚ yoshidaBalancedMember) = 1
  exact (arthurMultiplicityZModTwo_one_and_zero_iff (Or.inl rfl)).1.mpr hprod
/-- **Saito–Kurokawa Local-Global Parity Obstruction (Sharpness)** over $\mathbb{Q}$. -/
theorem saitoKurokawa_obstruction_and_restoration_rat :
    GlobalAdelicPacketMember.activePlaces saitoKurokawaObstructedMember = ∅ ∧
      globalPacketMultiplicity ℚ saitoKurokawaObstructedMember = 0 ∧
      globalPacketMultiplicity ℚ saitoKurokawaTwistedMember = 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · change arthurMultiplicityZModTwo ℚ (-1) (globalProductSign ℚ saitoKurokawaObstructedMember) = 0
    rw [(arthurMultiplicityZModTwo_one_and_zero_iff (Or.inr rfl)).2, neg_neg]
    simp [globalProductSign, saitoKurokawaObstructedMember]
  · change arthurMultiplicityZModTwo ℚ (-1) (globalProductSign ℚ saitoKurokawaTwistedMember) = 1
    rw [(arthurMultiplicityZModTwo_one_and_zero_iff (Or.inr rfl)).1]
    simp [globalProductSign, saitoKurokawaTwistedMember, zmodTwoPairing, ZMod.val_one]
end ArthurMultiplicityFormula

/-! ### 6. Dual $\mathrm{SO}_5 = \Lambda^2_0(\mathrm{Sp}_4)$ Standard Transfer and Ramanujan
Sharpness -/

section DualSO5StandardAndSatake

/-- Pure data record `(orthCuspDim, orthArthurDim)` for an $\mathrm{SO}_5$ standard summand. -/
structure DualStandardBlock where
  /-- Dimension of the cuspidal $\mathrm{GL}_m$ factor in the $\mathrm{SO}_5$ standard parameter. -/
  orthCuspDim : ℕ
  /-- Dimension of the Arthur $\mathrm{SL}_2(\mathbb{C})$ symmetric power in $\mathrm{SO}_5$. -/
  orthArthurDim : ℕ
/-- Rank contribution $m \cdot d$ of a `DualStandardBlock`. -/
def dualBlockRank (b : DualStandardBlock) : ℕ := b.orthCuspDim * b.orthArthurDim
/-- Total rank $\sum_{b \in L} m_b d_b$ of a list of `DualStandardBlock`s. -/
def dualBlockListRank (L : List DualStandardBlock) : ℕ := (L.map dualBlockRank).sum
/-- Maximum Arthur $\mathrm{SL}_2$ dimension $\max_{b \in L} d_b$ on the $\mathrm{SO}_5$ side. -/
def maxDualArthurDim (L : List DualStandardBlock) : ℕ :=
  (L.map DualStandardBlock.orthArthurDim).foldr max 0
/-- Ground generic $5$-dimensional tempered $\mathrm{SO}_5$ block $(5, 1)$ for class `(G)`. -/
def stdGenericFiveBlock : DualStandardBlock := ⟨5, 1⟩
/-- Ground Saito–Kurokawa $\mathrm{SO}_5$ CAP block $(2, 2)$ for $(\mu \otimes \chi) \boxtimes [2]$.
-/
def stdSaitoKurokawaMainBlock : DualStandardBlock := ⟨2, 2⟩
/-- Ground principal $\mathrm{SL}_2$ block $(1, 5)$ in $\mathrm{SO}_5$ for class `(F)`. -/
def stdFiniteFiveBlock : DualStandardBlock := ⟨1, 5⟩
/-- Concrete $5$-dimensional $\mathrm{SO}_5 = \Lambda^2_0(\mathrm{Sp}_4)$ standard block list for
all six global Arthur classes `(G, Y, P, Q, B, F)`. -/
def dualSO5StandardBlocks (c : ArthurPacketClass) : List DualStandardBlock :=
  match c with
  | .generalG => [stdGenericFiveBlock]
  | .yoshidaY => [⟨4, 1⟩, ⟨1, 1⟩]
  | .saitoKurokawaP => [stdSaitoKurokawaMainBlock, ⟨1, 1⟩]
  | .klingenQ => [⟨2, 1⟩, ⟨1, 3⟩]
  | .borelB => [⟨1, 3⟩, ⟨1, 1⟩, ⟨1, 1⟩]
  | .finiteF => [stdFiniteFiveBlock]
/-- Conservation of dual standard dimension $\dim \Lambda^2_0(\mathbb{C}^4) = 5$ across `(G..F)`. -/
@[scoped simp]
theorem dualBlockListRank_dualSO5StandardBlocks (c : ArthurPacketClass) :
    dualBlockListRank (dualSO5StandardBlocks c) = 5 := by
  cases c
  all_goals rfl
/-- Exact $\max d_{\mathrm{std}}$ separation across `(P)` ($2$), `(Q)` ($3$), and `(F)` ($5$). -/
theorem maxDualArthurDim_blocks_values :
    maxDualArthurDim (dualSO5StandardBlocks .saitoKurokawaP) = 2 ∧
      maxDualArthurDim (dualSO5StandardBlocks .klingenQ) = 3 ∧
      maxDualArthurDim (dualSO5StandardBlocks .finiteF) = 5 := ⟨rfl, rfl, rfl⟩
/-- Explicit field and rank evaluations on all ground `DualStandardBlock` constants. -/
theorem groundDualStandardBlocks_fields_and_ranks :
    DualStandardBlock.orthCuspDim stdGenericFiveBlock = 5 ∧
      DualStandardBlock.orthArthurDim stdFiniteFiveBlock = 5 ∧
      dualBlockRank stdSaitoKurokawaMainBlock = 4 := ⟨rfl, rfl, rfl⟩
/-- Local reciprocal Euler linear factor $1 - a X \in R[X]$. -/
noncomputable def eulerLinearFactor {R : Type*} [CommRing R] (a : R) : Polynomial R :=
  1 - Polynomial.C a * Polynomial.X
/-- Evaluation formula $(1 - a X)(x) = 1 - a x$. -/
@[scoped simp]
theorem eval_eulerLinearFactor {R : Type*} [CommRing R] (a x : R) :
    Polynomial.eval x (eulerLinearFactor a) = 1 - a * x := by simp [eulerLinearFactor]
/-- Degree-$4$ spinor Satake Euler polynomial for $\mathrm{Sp}_4$. -/
noncomputable def spinorEulerPoly (R : Type*) [CommRing R] (a b : Rˣ) : Polynomial R :=
  eulerLinearFactor (a : R) * eulerLinearFactor (b : R) *
    eulerLinearFactor ((a⁻¹ : Rˣ) : R) * eulerLinearFactor ((b⁻¹ : Rˣ) : R)
/-- Degree-$5$ $\mathrm{SO}_5 = \Lambda^2_0(\mathrm{Sp}_4)$ standard Satake Euler polynomial. -/
noncomputable def standardSO5EulerPoly (R : Type*) [CommRing R] (a b : Rˣ) : Polynomial R :=
  eulerLinearFactor (1 : R) * eulerLinearFactor ((a * b : Rˣ) : R) *
    eulerLinearFactor ((a * b⁻¹ : Rˣ) : R) * eulerLinearFactor ((a⁻¹ * b : Rˣ) : R) *
    eulerLinearFactor ((a⁻¹ * b⁻¹ : Rˣ) : R)
/-- Constant-term normalization at $X = 0$ for `spinorEulerPoly` and `standardSO5EulerPoly`. -/
@[scoped simp]
theorem eval_zero_spinor_and_standard_eulerPoly (R : Type*) [CommRing R] (a b : Rˣ) :
    Polynomial.eval 0 (spinorEulerPoly R a b) = 1 ∧
      Polynomial.eval 0 (standardSO5EulerPoly R a b) = 1 := by
  simp [spinorEulerPoly, standardSO5EulerPoly]
/-- **Saito–Kurokawa `(P)` Spinor-to-Standard Polynomial Transfer** ($\chi^2 = 1$). -/
theorem standardSO5EulerPoly_saitoKurokawa {R : Type*} [CommRing R]
    (α χ v : Rˣ) (hχ : χ * χ = 1) :
    standardSO5EulerPoly R α (χ * v) =
      eulerLinearFactor (1 : R) *
        (eulerLinearFactor ((α * χ * v : Rˣ) : R) *
          eulerLinearFactor ((α * χ * v⁻¹ : Rˣ) : R) *
          eulerLinearFactor ((α⁻¹ * χ * v : Rˣ) : R) *
          eulerLinearFactor ((α⁻¹ * χ * v⁻¹ : Rˣ) : R)) := by
  have hχinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right hχ
  have e₁ : ((α * (χ * v) : Rˣ) : R) = ((α * χ * v : Rˣ) : R) := by
    simp only [Units.val_mul]
    ring
  have e₂ : ((α * (χ * v)⁻¹ : Rˣ) : R) = ((α * χ * v⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, hχinv]
    simp only [Units.val_mul]
    ring
  have e₃ : ((α⁻¹ * (χ * v) : Rˣ) : R) = ((α⁻¹ * χ * v : Rˣ) : R) := by
    simp only [Units.val_mul]
    ring
  have e₄ : ((α⁻¹ * (χ * v)⁻¹ : Rˣ) : R) = ((α⁻¹ * χ * v⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, hχinv]
    simp only [Units.val_mul]
    ring
  unfold standardSO5EulerPoly
  rw [e₁, e₂, e₃, e₄]
  ring
/-- **Klingen `(Q)` Spinor-to-Standard Polynomial Transfer** ($\mu^{(2)} \boxtimes [1] \oplus
\mathbf{1} \boxtimes [3]$). -/
theorem standardSO5EulerPoly_klingen_split {R : Type*} [CommRing R] (γ v : Rˣ) :
    standardSO5EulerPoly R (γ * v) (γ⁻¹ * v) =
      (eulerLinearFactor ((γ ^ 2 : Rˣ) : R) * eulerLinearFactor (((γ ^ 2)⁻¹ : Rˣ) : R)) *
        (eulerLinearFactor ((v ^ 2 : Rˣ) : R) * eulerLinearFactor (1 : R) *
          eulerLinearFactor (((v ^ 2)⁻¹ : Rˣ) : R)) := by
  have h1 : (((γ * v) * (γ⁻¹ * v) : Rˣ) : R) = ((v ^ 2 : Rˣ) : R) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc (γ : R) * v * (↑γ⁻¹ * v) = ((γ : R) * ↑γ⁻¹) * (v : R) ^ 2 := by ring
      _ = (v : R) ^ 2 := by rw [γ.mul_inv, one_mul]
  have h2 : (((γ * v) * (γ⁻¹ * v)⁻¹ : Rˣ) : R) = ((γ ^ 2 : Rˣ) : R) := by
    rw [mul_inv_rev, inv_inv]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc (γ : R) * v * (↑v⁻¹ * γ) = ((v : R) * ↑v⁻¹) * (γ : R) ^ 2 := by ring
      _ = (γ : R) ^ 2 := by rw [v.mul_inv, one_mul]
  have h3 : (((γ * v)⁻¹ * (γ⁻¹ * v) : Rˣ) : R) = (((γ ^ 2)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, sq, mul_inv_rev]
    simp only [Units.val_mul]
    calc ((v⁻¹ : Rˣ) : R) * ↑γ⁻¹ * (↑γ⁻¹ * v) = ((v : R) * ↑v⁻¹) * (↑γ⁻¹ * ↑γ⁻¹) := by ring
      _ = ↑γ⁻¹ * ↑γ⁻¹ := by rw [v.mul_inv, one_mul]
  have h4 : (((γ * v)⁻¹ * (γ⁻¹ * v)⁻¹ : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, sq, mul_inv_rev]
    simp only [Units.val_mul]
    calc ((v⁻¹ : Rˣ) : R) * ↑γ⁻¹ * (↑v⁻¹ * γ) = ((γ : R) * ↑γ⁻¹) * (↑v⁻¹ * ↑v⁻¹) := by ring
      _ = ↑v⁻¹ * ↑v⁻¹ := by rw [γ.mul_inv, one_mul]
  unfold standardSO5EulerPoly
  rw [h1, h2, h3, h4]
  ring
/-- **Finite `(F)` Spinor-to-Standard Polynomial Transfer** ($\chi^2 = 1$). -/
theorem standardSO5EulerPoly_finite {R : Type*} [CommRing R] (χ v : Rˣ) (hχ : χ * χ = 1) :
    standardSO5EulerPoly R (χ * v ^ 3) (χ * v) =
      eulerLinearFactor ((v ^ 4 : Rˣ) : R) * eulerLinearFactor ((v ^ 2 : Rˣ) : R) *
        eulerLinearFactor (1 : R) * eulerLinearFactor (((v ^ 2)⁻¹ : Rˣ) : R) *
        eulerLinearFactor (((v ^ 4)⁻¹ : Rˣ) : R) := by
  have hχinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right hχ
  have hχR : (χ : R) * (χ : R) = 1 := by rw [← Units.val_mul, hχ, Units.val_one]
  have h1 : (((χ * v ^ 3) * (χ * v) : Rˣ) : R) = ((v ^ 4 : Rˣ) : R) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc (χ : R) * (v : R) ^ 3 * (χ * v) = ((χ : R) * χ) * (v : R) ^ 4 := by ring
      _ = (v : R) ^ 4 := by rw [hχR, one_mul]
  have h2 : (((χ * v ^ 3) * (χ * v)⁻¹ : Rˣ) : R) = ((v ^ 2 : Rˣ) : R) := by
    rw [mul_inv_rev, hχinv]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc (χ : R) * (v : R) ^ 3 * (↑v⁻¹ * χ)
        = ((χ : R) * χ) * ((v : R) * ↑v⁻¹) * (v : R) ^ 2 := by ring
      _ = (v : R) ^ 2 := by rw [hχR, v.mul_inv, one_mul, one_mul]
  have h3 : (((χ * v ^ 3)⁻¹ * (χ * v) : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, hχinv, ← inv_pow, ← inv_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc ((v⁻¹ : Rˣ) : R) ^ 3 * χ * (χ * v)
        = ((χ : R) * χ) * ((v : R) * ↑v⁻¹) * ((v⁻¹ : Rˣ) : R) ^ 2 := by ring
      _ = ((v⁻¹ : Rˣ) : R) ^ 2 := by rw [hχR, v.mul_inv, one_mul, one_mul]
  have h4 : (((χ * v ^ 3)⁻¹ * (χ * v)⁻¹ : Rˣ) : R) = (((v ^ 4)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, mul_inv_rev, hχinv, ← inv_pow, ← inv_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc ((v⁻¹ : Rˣ) : R) ^ 3 * χ * (↑v⁻¹ * χ)
        = ((χ : R) * χ) * ((v⁻¹ : Rˣ) : R) ^ 4 := by ring
      _ = ((v⁻¹ : Rˣ) : R) ^ 4 := by rw [hχR, one_mul]
  unfold standardSO5EulerPoly
  rw [h1, h2, h3, h4]
  ring
/-- Peak spinor Satake root magnitude $v^{\max d - 1}$ at half-Frobenius scale $v = q^{1/2}$. -/
def peakSatakeMagnitude (v : ℚ) (L : List ArthurIsotypicBlock) : ℚ := v ^ (maxArthurDim L - 1)
/-- On tempered classes `(G)` and `(Y)`, `peakSatakeMagnitude v L = 1` (Ramanujan bound holds). -/
theorem peakSatakeMagnitude_eq_one_of_tempered {L : List ArthurIsotypicBlock}
    {c : ArthurPacketClass} (hc : MatchesPacketClassBlocks L c)
    (htemp : IsTemperedClass c) (v : ℚ) :
    peakSatakeMagnitude v L = 1 := by
  have hm := maxArthurDim_of_matchesClass hc
  unfold peakSatakeMagnitude
  rcases htemp with rfl | rfl
  all_goals simp [hm]
/-- **Failure of the Ramanujan–Petersson Bound on All Non-Tempered Classes `(P, Q, B, F)`**. -/
theorem one_lt_peakSatakeMagnitude_of_nonTempered {L : List ArthurIsotypicBlock}
    {c : ArthurPacketClass} (hc : MatchesPacketClassBlocks L c)
    (hnon : ¬ IsTemperedClass c) {v : ℚ} (hv : 1 < v) :
    1 < peakSatakeMagnitude v L := by
  have hm := maxArthurDim_of_matchesClass hc
  unfold peakSatakeMagnitude
  cases c
  · exact absurd (Or.inl rfl) hnon
  · exact absurd (Or.inr rfl) hnon
  · simp only [hm, Nat.reduceSub, pow_one]
    exact hv
  · simp only [hm, Nat.reduceSub, pow_one]
    exact hv
  · simp only [hm, Nat.reduceSub, pow_one]
    exact hv
  · simp only [hm, Nat.reduceSub]
    exact one_lt_pow₀ hv (by omega)
/-- Concrete Satake pole inside the open unit disk $(0, 1)$ at $X = 1/2$ ($v = 2, q = 4$). -/
theorem spinorEulerPoly_pole_in_open_unit_disk_rat (α : ℚˣ) :
    let v : ℚˣ := Units.mk0 2 (by norm_num)
    (0 : ℚ) < (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) < 1 ∧
      Polynomial.eval (1 / 2 : ℚ) (spinorEulerPoly ℚ α v) = 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp [spinorEulerPoly, eulerLinearFactor]
end DualSO5StandardAndSatake

end NumberTheory.Automorphic.ArthurSixPackets

end
