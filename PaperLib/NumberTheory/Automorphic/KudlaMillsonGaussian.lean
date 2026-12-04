module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.LinearAlgebra.Determinant.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Kudla-Millson Schwartz Differential Forms on Hermitian Symmetric Domains

Fock-Howe construction and equivariant cohomology of the closed `U(p, q)`-equivariant Schwartz
differential form `φ_{KM, r}` on `D_{p, q} = U(p, q) / (U(p) × U(q))` across all signatures
`p ≥ 1, q ≥ 1` and genera `r ≥ 1` (S. S. Kudla and J. J. Millson, Math. Ann. 274 (1986), 353-378).
-/

@[expose] public section
open Matrix BigOperators MvPolynomial
namespace NumberTheory.Automorphic.KudlaMillsonGaussian

/-! ### Rank invariants, canonical Hodge `(r * q, r * q)` bigrading, and Koszul signs -/
/-- Ambient complex dimension `m = p + q` of a signature-`(p, q)` Hermitian space. -/
def ambientRank (p q : ℕ) : ℕ := p + q
/-- Real split rank `min(p, q)` of the indefinite unitary group `U(p, q)`. -/
def splitRank (p q : ℕ) : ℕ := min p q
/-- Complex dimension `p * q` of the Hermitian symmetric domain `D_{p, q}`. -/
def domainComplexDim (p q : ℕ) : ℕ := p * q
/-- Strict separation `splitRank p q < ambientRank p q` and rank identities for `1 ≤ p, 1 ≤ q`. -/
theorem splitRank_lt_ambientRank {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : 1 ≤ splitRank p q ∧ 2 ≤
    ambientRank p q ∧ splitRank p q < ambientRank p q ∧ domainComplexDim p q = p * q := ⟨le_min hp
    hq, Nat.add_le_add hp hq, lt_of_le_of_lt (min_le_left p q) (Nat.lt_add_of_pos_right hq), rfl⟩
/-- Bigraded Hodge degree `(holDeg, antiHolDeg)` for differential forms on `D_{p, q}`. -/
@[scoped ext] structure HodgeBidegree where
  /-- Holomorphic `(1, 0)` degree. -/
  holDeg : ℕ
  /-- Anti-holomorphic `(0, 1)` degree. -/
  antiHolDeg : ℕ
/-- Total real cohomological degree `holDeg + antiHolDeg` of a `HodgeBidegree`. -/
def HodgeBidegree.totalDeg (b : HodgeBidegree) : ℕ := b.holDeg + b.antiHolDeg
/-- Zero Hodge bidegree `(0, 0)`. -/
scoped instance instZeroHodgeBidegree : Zero HodgeBidegree := ⟨⟨0, 0⟩⟩
/-- Componentwise addition of Hodge bidegrees under exterior wedge multiplication. -/
scoped instance instAddHodgeBidegree : Add HodgeBidegree := ⟨fun b₁ b₂ => ⟨b₁.holDeg + b₂.holDeg,
    b₁.antiHolDeg + b₂.antiHolDeg⟩⟩
@[simp] private theorem hodgeBidegree_add_components (b₁ b₂ : HodgeBidegree) : (b₁ + b₂).holDeg =
    b₁.holDeg + b₂.holDeg ∧ (b₁ + b₂).antiHolDeg = b₁.antiHolDeg + b₂.antiHolDeg := ⟨rfl, rfl⟩
/-- Canonical Kudla-Millson Hodge bidegree `(r * q, r * q)`. -/
def kmBidegree (q r : ℕ) : HodgeBidegree := ⟨r * q, r * q⟩
/-- Predicate characterizing the balanced Kudla-Millson Hodge bidegree `(r * q, r * q)`. -/
def IsBalancedKMHodge (q r : ℕ) (b : HodgeBidegree) : Prop := b.holDeg = r * q ∧ b.antiHolDeg = r *
    q
/-- `kmBidegree q r` satisfies `IsBalancedKMHodge q r`. -/
theorem isBalancedKMHodge_kmBidegree (q r : ℕ) : IsBalancedKMHodge q r (kmBidegree q r) := ⟨rfl,
    rfl⟩
/-- Total degree `2 * (r * q)`, genus additivity, and codimension decomposition of `kmBidegree`. -/
theorem kmBidegree_add_genus (p q r₁ r₂ d : ℕ) (hp : p = r₁ + d) : (kmBidegree q r₁).totalDeg = 2 *
    (r₁ * q) ∧ kmBidegree q (r₁ + r₂) = kmBidegree q r₁ + kmBidegree q r₂ ∧ (kmBidegree q r₁).holDeg
    ≤ domainComplexDim p q ∧ domainComplexDim p q = (kmBidegree q r₁).holDeg + d * q := ⟨(two_mul
    (r₁ * q)).symm, HodgeBidegree.ext (add_mul r₁ r₂ q) (add_mul r₁ r₂ q), hp ▸ Nat.mul_le_mul_right
    q (Nat.le_add_right r₁ d), hp ▸ add_mul r₁ d q⟩
/-- Holomorphic `(1, 0)` cotangent slot index in `Fin (p * q + p * q)`. -/
def holCotangentSlot (p q : ℕ) (a : Fin p) (μ : Fin q) : Fin (p * q + p * q) := Fin.castAdd (p * q)
    (finProdFinEquiv (a, μ))
/-- Anti-holomorphic `(0, 1)` cotangent slot index in `Fin (p * q + p * q)`. -/
def antiHolCotangentSlot (p q : ℕ) (a : Fin p) (μ : Fin q) : Fin (p * q + p * q) := Fin.natAdd (p *
    q) (finProdFinEquiv (a, μ))
/-- Number of holomorphic `(1, 0)` cotangent slots in `I`. -/
def holSlotCount (p q : ℕ) (I : Finset (Fin (p * q + p * q))) : ℕ := (I.filter (fun s => s.val < p *
    q)).card
/-- Number of anti-holomorphic `(0, 1)` cotangent slots in `I`. -/
def antiHolSlotCount (p q : ℕ) (I : Finset (Fin (p * q + p * q))) : ℕ := (I.filter (fun s => p * q ≤
    s.val)).card
/-- Singleton `(1, 0)` and `(0, 1)` counts on `holCotangentSlot` and `antiHolCotangentSlot`. -/
theorem cotangentSlot_counts (p q : ℕ) (a : Fin p) (μ : Fin q) : holSlotCount p q
    {holCotangentSlot p q a μ} = 1 ∧ antiHolSlotCount p q {antiHolCotangentSlot p q a μ} = 1 :=
  have hlt : (holCotangentSlot p q a μ).val < p * q := (finProdFinEquiv (a, μ)).isLt
  ⟨(by simp [holSlotCount, Finset.filter_singleton, hlt]),
    (by simp [antiHolSlotCount, antiHolCotangentSlot, Finset.filter_singleton])⟩
/-- Partition of `I.card` into `(1, 0)` and `(0, 1)` counts and bound `holSlotCount ≤ p * q`. -/
theorem holSlotCount_add_antiHolSlotCount (p q : ℕ) (I : Finset (Fin (p * q + p * q))) :
    holSlotCount p q I + antiHolSlotCount p q I = I.card ∧ holSlotCount p q I ≤ p * q := by
  have hnot : I.filter (fun s => p * q ≤ s.val) = I.filter (fun s => ¬ s.val < p * q) :=
    Finset.filter_congr fun _ _ => not_lt.symm
  have hsub : I.filter (fun s => s.val < p * q) ⊆ Finset.univ.image (Fin.castAdd (p * q) : Fin (p *
    q) → Fin (p * q + p * q)) := fun s hs =>
    Finset.mem_image.mpr ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  exact ⟨(by rw [holSlotCount, antiHolSlotCount, hnot, Finset.card_filter_add_card_filter_not]),
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))⟩
/-- Koszul exterior sign `(-1) ^ #{(u, v) ∈ I × J | v < u}` in `ℂ`. -/
def koszulSign {N : ℕ} (I J : Finset (Fin N)) : ℂ := (-1 : ℂ) ^ ((I ×ˢ J).filter (fun uv => uv.2 <
    uv.1)).card
/-- Associativity cocycle identity and graded transposition law for `koszulSign`. -/
theorem koszulSign_laws {N : ℕ} {I J K : Finset (Fin N)} (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    koszulSign I J * koszulSign (I ∪ J) K = koszulSign I (J ∪ K) * koszulSign J K ∧ koszulSign I J =
    (-1 : ℂ) ^ (I.card * J.card) * koszulSign J I := by
  let inv (A B : Finset (Fin N)) : ℕ := ((A ×ˢ B).filter (fun uv => uv.2 < uv.1)).card
  have hl : inv (I ∪ J) K = inv I K + inv J K := by
    simpa only [inv, Finset.union_product, Finset.filter_union] using Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl hIJ)))
  have hr : inv I (J ∪ K) = inv I J + inv I K := by
    simpa only [inv, Finset.product_union, Finset.filter_union] using Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inr hJK)))
  have hbij : inv J I = ((I ×ˢ J).filter (fun uv => ¬ uv.2 < uv.1)).card := Finset.card_bij (fun vu
    _ => (vu.2, vu.1)) (fun vu hvu => by
        rw [Finset.mem_filter, Finset.mem_product] at hvu ⊢
        exact ⟨⟨hvu.1.2, hvu.1.1⟩, not_lt_of_gt hvu.2⟩)
      (fun _ _ _ _ hab => Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab))
      (fun uv huv => by
        rw [Finset.mem_filter, Finset.mem_product] at huv
        have hne : uv.1 ≠ uv.2 := fun heq => Finset.disjoint_left.mp hIJ huv.1.1 (heq ▸ huv.1.2)
        exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huv.1.2, huv.1.1⟩,
          lt_of_le_of_ne (not_lt.mp huv.2) hne⟩, rfl⟩)
  have hsum : inv I J + inv J I = I.card * J.card := by
    dsimp only [inv] at hbij ⊢
    rw [hbij, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have hsq : koszulSign J I * koszulSign J I = 1 := (pow_add (-1 : ℂ) (inv J I) (inv J
    I)).symm.trans (by norm_num [← two_mul, pow_mul])
  refine ⟨(pow_add (-1 : ℂ) (inv I J) (inv (I ∪ J) K)).symm.trans ((congrArg ((-1 : ℂ) ^ ·)
    (by omega : inv I J + inv (I ∪ J) K = inv I (J ∪ K) + inv J K)).trans (pow_add (-1 : ℂ) (inv I
    (J ∪ K)) (inv J K))), ?_⟩
  rw [show koszulSign I J = koszulSign I J * koszulSign J I * koszulSign J I
    by rw [mul_assoc, hsq, mul_one], show koszulSign I J * koszulSign J I = (-1 : ℂ) ^ (inv I J +
    inv J I) from (pow_add (-1 : ℂ) (inv I J) (inv J I)).symm, hsum]
/-- Complex-valued exterior cotangent form on `D_{p, q}` at a fixed basepoint. -/
def GrassmannForm (p q : ℕ) : Type := Finset (Fin (p * q + p * q)) → ℂ
/-- Exterior wedge product of two scalar cotangent forms on `D_{p, q}`. -/
def wedgeGrassmann {p q : ℕ} (ω₁ ω₂ : GrassmannForm p q) : GrassmannForm p q := fun K => ∑ I ∈
    K.powerset, koszulSign I (K \ I) * ω₁ I * ω₂ (K \ I)

/-! ### Signature-`(p, q)` Hermitian frames, `U(p, q)`, and Siegel majorants -/
/-- Diagonal signature matrix `diag(I_p, -I_q)` on `ℂ^{p + q}`. -/
def signatureDiag (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := Matrix.diagonal (fun i : Fin
    (p + q) => if i.val < p then (1 : ℂ) else (-1 : ℂ))
/-- `signatureDiag p q` is Hermitian and involutive. -/
@[scoped simp] theorem signatureDiag_conj_and_sq (p q : ℕ) : (signatureDiag p q)ᴴ = signatureDiag p
    q ∧ signatureDiag p q * signatureDiag p q = 1 := by
  refine ⟨Matrix.ext fun i j => ?_, (diagonal_mul_diagonal _ _).trans ((congrArg diagonal
    (funext fun i => if hi : i.val < p then by simp [hi] else by simp [hi])).trans diagonal_one)⟩
  simp only [signatureDiag, diagonal_conjTranspose, diagonal_apply]
  exact (eq_or_ne i j).elim (fun h => h ▸ if hi : i.val < p then by simp [hi] else by simp [hi])
    fun h => by simp [h]
/-- Membership predicate `gᴴ * I_{p, q} * g = I_{p, q}` for `U(p, q)`. -/
def IsUnitaryPQ (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop := gᴴ * signatureDiag p
    q * g = signatureDiag p q
/-- Identity matrix satisfies `IsUnitaryPQ p q 1`. -/
@[scoped simp] theorem isUnitaryPQ_one (p q : ℕ) : IsUnitaryPQ p q 1 := by simp [IsUnitaryPQ]
/-- Division-free adjoint inverse `I_{p, q} * gᴴ * I_{p, q}` for `g ∈ U(p, q)`. -/
def unitaryPQInv (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Matrix (Fin (p + q)) (Fin (p
    + q)) ℂ := signatureDiag p q * gᴴ * signatureDiag p q
private theorem unitaryPQInv_mul (p q : ℕ) (a b) : unitaryPQInv p q (a * b) = unitaryPQInv p q b *
    unitaryPQInv p q a := by
  simp only [unitaryPQInv, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signatureDiag p q) (signatureDiag p q), (signatureDiag_conj_and_sq p q).2,
    Matrix.one_mul]
/-- Inverse laws and multiplicative/inverse closure for `IsUnitaryPQ`. -/
theorem unitaryPQInv_mul_laws {p q : ℕ} {g h : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hg :
    IsUnitaryPQ p q g) (hh : IsUnitaryPQ p q h) : unitaryPQInv p q g * g = 1 ∧ g * unitaryPQInv p q
    g = 1 ∧ IsUnitaryPQ p q (g * h) ∧ IsUnitaryPQ p q (unitaryPQInv p q g) := by
  have hleft : unitaryPQInv p q g * g = 1 := by
    simp only [unitaryPQInv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ, hg, (signatureDiag_conj_and_sq p q).2]
  have hright : g * unitaryPQInv p q g = 1 := mul_eq_one_comm.mp hleft
  have hgJ : g * (signatureDiag p q * gᴴ) = signatureDiag p q := by
    simpa only [unitaryPQInv, Matrix.mul_assoc, (signatureDiag_conj_and_sq p q).2, Matrix.mul_one,
      Matrix.one_mul] using congrArg (· * signatureDiag p q) hright
  refine ⟨hleft, hright, ?_, ?_⟩
  · simp only [IsUnitaryPQ, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (signatureDiag p q) g h, ← Matrix.mul_assoc gᴴ, ← Matrix.mul_assoc gᴴ,
      hg, ← Matrix.mul_assoc hᴴ, hh]
  · simp only [IsUnitaryPQ, unitaryPQInv, conjTranspose_mul, conjTranspose_conjTranspose,
      (signatureDiag_conj_and_sq p q).1, Matrix.mul_assoc, (signatureDiag_conj_and_sq p q).2,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc (signatureDiag p q) gᴴ, ← Matrix.mul_assoc g, hgJ,
      (signatureDiag_conj_and_sq p q).2, Matrix.mul_one]
/-- Block-diagonal embedding of `U(p) × U(q)` into `M_{p + q}(ℂ)`. -/
def compactBlockMat (p q : ℕ) (kPos : Matrix (Fin p) (Fin p) ℂ) (kNeg : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℂ := (fromBlocks kPos 0 0 kNeg).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm
/-- Every `(kPos, kNeg) ∈ U(p) × U(q)` embeds into `U(p, q) ∩ U(p + q)` via `compactBlockMat`. -/
theorem isUnitaryPQ_compactBlockMat {p q : ℕ} (kPos : unitaryGroup (Fin p) ℂ) (kNeg : unitaryGroup
    (Fin q) ℂ) : IsUnitaryPQ p q (compactBlockMat p q kPos.1 kNeg.1) ∧ (compactBlockMat p q kPos.1
    kNeg.1)ᴴ * compactBlockMat p q kPos.1 kNeg.1 = 1 := by
  have hkP : kPos.1ᴴ * kPos.1 = 1 := star_eq_conjTranspose kPos.1 ▸ mem_unitaryGroup_iff'.mp kPos.2
  have hkN : kNeg.1ᴴ * kNeg.1 = 1 := star_eq_conjTranspose kNeg.1 ▸ mem_unitaryGroup_iff'.mp kNeg.2
  have hJ : signatureDiag p q = compactBlockMat p q 1 (-1) := by
    rw [compactBlockMat, show (-1 : Matrix (Fin q) (Fin q) ℂ) = diagonal (fun _ => -1)
      by rw [← diagonal_one, ← diagonal_neg], ← diagonal_one, fromBlocks_diagonal,
      submatrix_diagonal_equiv, signatureDiag]
    exact congrArg diagonal (funext (Fin.addCases (fun a => (by simp [a.isLt])) fun _ => (by simp)))
  have hm : ∀ A₁ A₂ B₁ B₂, compactBlockMat p q A₁ B₁ * compactBlockMat p q A₂ B₂ = compactBlockMat p
    q (A₁ * A₂) (B₁ * B₂) := fun _ _ _ _ => by simp [compactBlockMat, fromBlocks_multiply]
  have hc : ∀ A B, (compactBlockMat p q A B)ᴴ = compactBlockMat p q Aᴴ Bᴴ := fun _ _ => by
    simp [compactBlockMat, fromBlocks_conjTranspose]
  exact ⟨(by rw [IsUnitaryPQ, hc, hJ, hm, hm, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, hkP, hkN]), (by rw [hc, hm, hkP, hkN, show compactBlockMat p q 1 1 = 1 from
        by simp [compactBlockMat]])⟩
/-- Positive-definite slice `x_+ ∈ M_{p × r}(ℂ)` of `x ∈ M_{(p + q) × r}(ℂ)`. -/
def posSlice (p q r : ℕ) (x : Matrix (Fin (p + q)) (Fin r) ℂ) : Matrix (Fin p) (Fin r) ℂ := fun a j
    => x (Fin.castAdd q a) j
/-- Negative-definite slice `x_- ∈ M_{q × r}(ℂ)` of `x ∈ M_{(p + q) × r}(ℂ)`. -/
def negSlice (p q r : ℕ) (x : Matrix (Fin (p + q)) (Fin r) ℂ) : Matrix (Fin q) (Fin r) ℂ := fun μ j
    => x (Fin.natAdd p μ) j
/-- Indefinite Hermitian Gram matrix `H(x, y) = xᴴ * I_{p, q} * y ∈ M_r(ℂ)`. -/
def hermitianGram (p q r : ℕ) (x y : Matrix (Fin (p + q)) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
    xᴴ * signatureDiag p q * y
/-- Siegel majorant Gram matrix `R_g(x, y) = (g^♯ x)ᴴ * (g^♯ y) ∈ M_r(ℂ)` at `g ∈ U(p, q)`. -/
def majorantGram (p q r : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (x y : Matrix (Fin (p + q))
    (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := (unitaryPQInv p q g * x)ᴴ * (unitaryPQInv p q g * y)
private theorem trace_majorantGram_re (p q r : ℕ) (g) (x) : (majorantGram p q r g x x).trace.re = ∑
    j, ∑ i, Complex.normSq ((unitaryPQInv p q g * x) i j) := by
  simp only [majorantGram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
/-- Splitting identities `H(x, y) = x_+ᴴ y_+ - x_-ᴴ y_-` and `R_1(x, y) = x_+ᴴ y_+ + x_-ᴴ y_-`. -/
theorem gram_pos_neg_splittings (p q r : ℕ) (x y : Matrix (Fin (p + q)) (Fin r) ℂ) : hermitianGram p
    q r x y = (posSlice p q r x)ᴴ * posSlice p q r y - (negSlice p q r x)ᴴ * negSlice p q r y ∧
    majorantGram p q r 1 x y = (posSlice p q r x)ᴴ * posSlice p q r y + (negSlice p q r x)ᴴ *
    negSlice p q r y := by
  refine ⟨Matrix.ext fun j₁ j₂ => ?_, Matrix.ext fun _ _ =>
    (by simp [majorantGram, unitaryPQInv, Matrix.mul_apply, Fin.sum_univ_add, posSlice, negSlice])⟩
  rw [hermitianGram, show xᴴ * signatureDiag p q = Matrix.of (fun j i => star (x i j) * (if i.val <
    p then (1 : ℂ) else -1)) from Matrix.ext fun _ _ => by simp [signatureDiag, mul_diagonal]]
  simp only [Matrix.mul_apply, of_apply, Fin.sum_univ_add, Fin.val_castAdd, Fin.is_lt, ↓reduceIte,
    mul_one, Matrix.sub_apply, conjTranspose_apply, posSlice, negSlice, sub_eq_add_neg, ←
    Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun μ _ => by
    simp only [show ¬ (Fin.natAdd p μ).val < p by simp, ↓reduceIte]
    ring)
/-- `U(p, q)`-equivariance and right `K`-invariance of `hermitianGram` and `majorantGram`. -/
theorem majorant_and_hermitian_equivariance {p q r : ℕ} {h g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hh : IsUnitaryPQ p q h) (kPos : unitaryGroup (Fin p) ℂ) (kNeg : unitaryGroup (Fin q) ℂ) (x y :
    Matrix (Fin (p + q)) (Fin r) ℂ) : hermitianGram p q r (unitaryPQInv p q h * x) (unitaryPQInv p q
    h * y) = hermitianGram p q r x y ∧ majorantGram p q r (h * g) x y = majorantGram p q r g
    (unitaryPQInv p q h * x) (unitaryPQInv p q h * y) ∧ majorantGram p q r (g * compactBlockMat p q
    kPos.1 kNeg.1) x y = majorantGram p q r g x y := by
  have hk_both := isUnitaryPQ_compactBlockMat kPos kNeg
  refine ⟨by
      simp only [hermitianGram, conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (signatureDiag p q) (unitaryPQInv p q h) y, ← Matrix.mul_assoc
        (unitaryPQInv p q h)ᴴ, ← Matrix.mul_assoc (unitaryPQInv p q h)ᴴ, (unitaryPQInv_mul_laws hh
        hh).2.2.2],
    (by simp only [majorantGram, unitaryPQInv_mul p q h g, Matrix.mul_assoc]), ?_⟩
  set k := compactBlockMat p q kPos.1 kNeg.1
  have hkeq : unitaryPQInv p q k = kᴴ := by
    rw [← Matrix.mul_one (unitaryPQInv p q k), ← mul_eq_one_comm.mp hk_both.2, ← Matrix.mul_assoc,
      (unitaryPQInv_mul_laws hk_both.1 hk_both.1).1, Matrix.one_mul]
  rw [majorantGram, unitaryPQInv_mul p q g k, hkeq]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc k kᴴ, mul_eq_one_comm.mp hk_both.2, Matrix.one_mul, ← Matrix.mul_assoc, ←
    conjTranspose_mul, majorantGram]
/-- Positive-definiteness and majorant dominance `|(tr H(x, x)).re| ≤ (tr R_g(x, x)).re`. -/
theorem trace_majorantGram_posDef {p q r : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hg :
    IsUnitaryPQ p q g) (x : Matrix (Fin (p + q)) (Fin r) ℂ) : 0 ≤ (Matrix.trace (majorantGram p q r
    g x x)).re ∧ |(Matrix.trace (hermitianGram p q r x x)).re| ≤ (Matrix.trace (majorantGram p q r g
    x x)).re ∧ ((Matrix.trace (majorantGram p q r g x x)).re = 0 ↔ x = 0) := by
  set y := unitaryPQInv p q g * x
  have htr_nn : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin r) ℂ), 0 ≤ (Mᴴ * M).trace.re := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      simpa [Complex.star_def, mul_comm, Complex.mul_conj] using Complex.normSq_nonneg _
  have hsplit := gram_pos_neg_splittings p q r y y
  have hH : (hermitianGram p q r x x).trace.re = ((posSlice p q r y)ᴴ * posSlice p q r y).trace.re -
    ((negSlice p q r y)ᴴ * negSlice p q r y).trace.re := by
    rw [← (majorant_and_hermitian_equivariance (g := g) hg 1 1 x x).1, hsplit.1, trace_sub,
      Complex.sub_re]
  have hR : (majorantGram p q r g x x).trace.re = ((posSlice p q r y)ᴴ * posSlice p q r y).trace.re
    + ((negSlice p q r y)ᴴ * negSlice p q r y).trace.re := by
    rw [majorantGram, show yᴴ * y = majorantGram p q r 1 y y by simp [majorantGram, unitaryPQInv],
      hsplit.2, trace_add, Complex.add_re]
  refine ⟨by linarith [htr_nn (posSlice p q r y), htr_nn (negSlice p q r y)], hH ▸ hR ▸ abs_le.mpr
    ⟨by linarith [htr_nn (posSlice p q r y)], by linarith [htr_nn (negSlice p q r y)]⟩, ?_⟩
  rw [trace_majorantGram_re]
  refine ⟨fun hzero => ?_, fun hx => by simp [hx]⟩
  have hy0 : y = 0 := Matrix.ext fun i j => Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Complex.normSq_nonneg (y i' j)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ => Finset.sum_nonneg fun i' _ =>
        Complex.normSq_nonneg (y i' j')).mp hzero j (Finset.mem_univ j)) i (Finset.mem_univ i))
  rw [← Matrix.one_mul x, ← (unitaryPQInv_mul_laws hg hg).2.1, Matrix.mul_assoc, show unitaryPQInv p
    q g * x = 0 from hy0, Matrix.mul_zero]
/-- Standard Siegel Gaussian `φ₀(g, x) = exp(-π * Re(tr R_g(x, x)))` on `D_{p, q} × V^r`. -/
noncomputable def gaussianZero (p q r : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (x : Matrix
    (Fin (p + q)) (Fin r) ℂ) : ℝ := Real.exp (-Real.pi * (Matrix.trace (majorantGram p q r g x
    x)).re)
/-- Positivity, normalization, upper bound, and `U(p, q)` equivariance of `gaussianZero`. -/
theorem gaussianZero_properties {p q r : ℕ} {h g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hh :
    IsUnitaryPQ p q h) (hg : IsUnitaryPQ p q g) (x : Matrix (Fin (p + q)) (Fin r) ℂ) : 0 <
    gaussianZero p q r g x ∧ gaussianZero p q r g 0 = 1 ∧ gaussianZero p q r g x ≤ 1 ∧ gaussianZero
    p q r (h * g) x = gaussianZero p q r g (unitaryPQInv p q h * x) := ⟨Real.exp_pos _,
    (by simp [gaussianZero, majorantGram]), Real.exp_le_one_iff.mpr
    (by nlinarith [Real.pi_pos, (trace_majorantGram_posDef hg x).1]),
    (by simp only [gaussianZero, (majorant_and_hermitian_equivariance hh 1 1 x x).2.1])⟩
/-- Pure-parameter signature-`(p, q)` Hermitian frame on `D_{p, q}`. -/
structure HermitianSignatureFrame (p q : ℕ) where
  /-- Frame transition matrix `g ∈ M_{p + q}(ℂ)` parameterizing `z = g K ∈ D_{p, q}`. -/
  frameMat : Matrix (Fin (p + q)) (Fin (p + q)) ℂ
  /-- Non-isotropic reference vector in `ℂ^{p + q}`. -/
  baseVector : Fin (p + q) → ℂ
  /-- Strictly positive imaginary-part height lower bound `y₀ > 0`. -/
  siegelHeight : ℝ
/-- Admissibility laws for a `HermitianSignatureFrame p q`. -/
def IsAdmissibleSignatureFrame (p q : ℕ) (F : HermitianSignatureFrame p q) : Prop := 1 ≤ splitRank p
    q ∧ IsUnitaryPQ p q F.frameMat ∧ 0 < F.siegelHeight ∧ 0 < (∑ i : Fin (p + q), star (F.baseVector
    i) * (if i.val < p then (1 : ℂ) else -1) * F.baseVector i).re

/-! ### Bigraded Fock polynomial forms, exterior determinants, and Howe creation operator -/
/-- Polynomial-valued exterior cotangent form of signature `(p, q)` and genus `r`. -/
def FockForm (p q r : ℕ) : Type := Finset (Fin (p * q + p * q)) → MvPolynomial ((Fin (p + q) × Fin
    r) × Bool) ℂ
/-- Additive commutative group structure on `FockForm`. -/
noncomputable scoped instance instAddCommGroupFockForm (p q r : ℕ) : AddCommGroup (FockForm p q r)
    := Pi.addCommGroup
/-- `ℂ`-module structure on `FockForm`. -/
noncomputable scoped instance instModuleFockForm (p q r : ℕ) : Module ℂ (FockForm p q r) :=
    Pi.module _ _ _
@[simp] private theorem fockForm_zero_apply (p q r : ℕ) (I) : (0 : FockForm p q r) I = 0 := rfl
@[simp] private theorem fockForm_add_apply {p q r} (Φ Ψ : FockForm p q r) (I) : (Φ + Ψ) I = Φ I + Ψ
    I := rfl
@[simp] private theorem fockForm_smul_apply {p q r} (c : ℂ) (Φ : FockForm p q r) (I) : (c • Φ) I = c
    • Φ I := rfl
private theorem fockForm_sum_apply {p q r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FockForm p q r)
    (I) : (∑ a ∈ s, f a) I = ∑ a ∈ s, f a I := Finset.sum_apply I s f
/-- Coefficientwise application of a linear polynomial operator across all Grassmann slots. -/
noncomputable def mapFormPoly {p q r₁ r₂ : ℕ} (L : MvPolynomial ((Fin (p + q) × Fin r₁) × Bool) ℂ
    →ₗ[ℂ] MvPolynomial ((Fin (p + q) × Fin r₂) × Bool) ℂ) : FockForm p q r₁ →ₗ[ℂ] FockForm p q r₂ :=
  { toFun := fun Φ I => L (Φ I), map_add' := fun Φ Ψ => funext fun I => map_add L (Φ I) (Ψ I),
    map_smul' := fun c Φ => funext fun I => map_smul L c (Φ I) }
/-- Slotwise evaluation of `mapFormPoly`. -/
@[scoped simp] theorem mapFormPoly_apply {p q r₁ r₂ : ℕ} (L : MvPolynomial ((Fin (p + q) × Fin r₁) ×
    Bool) ℂ →ₗ[ℂ] MvPolynomial ((Fin (p + q) × Fin r₂) × Bool) ℂ) (Φ : FockForm p q r₁) (I : Finset
    (Fin (p * q + p * q))) : mapFormPoly L Φ I = L (Φ I) := rfl
/-- Scalar unit `(0, 0)`-form `1` in `FockForm p q r`, representing the pure Gaussian `φ₀`. -/
noncomputable def unitFockForm (p q r : ℕ) : FockForm p q r := fun I => if I = ∅ then 1 else 0
/-- Single-slot `1`-form `P • e_{slot}` in `FockForm p q r`. -/
noncomputable def singleSlotForm (p q r : ℕ) (s : Fin (p * q + p * q)) (P : MvPolynomial ((Fin (p +
    q) × Fin r) × Bool) ℂ) : FockForm p q r := fun I => if I = {s} then P else 0
/-- Exterior wedge product of two polynomial-valued forms in `FockForm p q r`. -/
noncomputable def wedgeFockForm {p q r : ℕ} (Φ Ψ : FockForm p q r) : FockForm p q r := fun K => ∑ I
    ∈ K.powerset, C (koszulSign I (K \ I)) * Φ I * Ψ (K \ I)
/-- Predicate asserting that `Φ : FockForm p q r` is supported in Hodge bidegree `b`. -/
def HasFormBidegree (p q r : ℕ) (b : HodgeBidegree) (Φ : FockForm p q r) : Prop := ∀ I : Finset (Fin
    (p * q + p * q)), Φ I ≠ 0 → holSlotCount p q I = b.holDeg ∧ antiHolSlotCount p q I =
    b.antiHolDeg
/-- Predicate asserting that `Φ : FockForm p q r` is supported in total exterior degree `d`. -/
def HasTotalFormDeg (p q r : ℕ) (d : ℕ) (Φ : FockForm p q r) : Prop := ∀ I : Finset (Fin (p * q + p
    * q)), Φ I ≠ 0 → I.card = d
/-- Every `singleSlotForm` has total exterior degree `1`. -/
theorem hasTotalFormDeg_singleSlotForm (p q r : ℕ) (s : Fin (p * q + p * q)) (P : MvPolynomial ((Fin
    (p + q) × Fin r) × Bool) ℂ) : HasTotalFormDeg p q r 1 (singleSlotForm p q r s P) := fun I hI =>
  (by_contra fun h : I ≠ {s} => hI (by simp [singleSlotForm, h])) ▸ Finset.card_singleton s
private theorem hasTotalFormDeg_of_bidegree {p q r : ℕ} {b : HodgeBidegree} {Φ : FockForm p q r} (hb
    : HasFormBidegree p q r b Φ) : HasTotalFormDeg p q r b.totalDeg Φ := fun I hI => by rw [←
    (holSlotCount_add_antiHolSlotCount p q I).1, (hb I hI).1, (hb I hI).2, HodgeBidegree.totalDeg]
private theorem hasTotalFormDeg_wedgeFockForm {p q r d₁ d₂ : ℕ} {Φ Ψ : FockForm p q r} (hΦ :
    HasTotalFormDeg p q r d₁ Φ) (hΨ : HasTotalFormDeg p q r d₂ Ψ) : HasTotalFormDeg p q r (d₁ + d₂)
    (wedgeFockForm Φ Ψ) := fun K hK => by
  obtain ⟨I, hI, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI), Finset.card_union_of_disjoint
    disjoint_sdiff_self_right, hΦ I (fun h0 => hterm (by simp [h0])), hΨ (K \ I) (fun h0 => hterm
    (by simp [h0]))]
private theorem wedgeFockForm_lin {p q r : ℕ} : (∀ Ψ : FockForm p q r, wedgeFockForm 0 Ψ = 0) ∧ (∀ Φ
    : FockForm p q r, wedgeFockForm Φ 0 = 0) ∧ (∀ (c₁ c₂ : ℂ) (Φ₁ Φ₂ Ψ : FockForm p q r),
    wedgeFockForm (c₁ • Φ₁ + c₂ • Φ₂) Ψ = c₁ • wedgeFockForm Φ₁ Ψ + c₂ • wedgeFockForm Φ₂ Ψ) ∧ ∀ (c₁
    c₂ : ℂ) (Φ Ψ₁ Ψ₂ : FockForm p q r), wedgeFockForm Φ (c₁ • Ψ₁ + c₂ • Ψ₂) = c₁ • wedgeFockForm Φ
    Ψ₁ + c₂ • wedgeFockForm Φ Ψ₂ := by
  refine ⟨fun _ => funext fun _ => (by simp [wedgeFockForm]), fun _ => funext fun _ =>
    (by simp [wedgeFockForm]), fun _ _ _ _ _ => funext fun _ => ?_, fun _ _ _ _ _ => funext fun _ =>
    ?_⟩
  all_goals
    simp only [wedgeFockForm, fockForm_add_apply, fockForm_smul_apply, Algebra.smul_def,
      C_eq_algebraMap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
private theorem wedgeFockForm_smul_left {p q r : ℕ} (c : ℂ) (Φ Ψ : FockForm p q r) : wedgeFockForm
    (c • Φ) Ψ = c • wedgeFockForm Φ Ψ := by simpa using wedgeFockForm_lin.2.2.1 c 0 Φ 0 Ψ
private theorem wedgeFockForm_smul_right {p q r : ℕ} (c : ℂ) (Φ Ψ : FockForm p q r) : wedgeFockForm
    Φ (c • Ψ) = c • wedgeFockForm Φ Ψ := by simpa using wedgeFockForm_lin.2.2.2 c 0 Φ Ψ 0
private theorem wedgeFockForm_unit_and_assoc {p q r : ℕ} (Φ Ψ Θ : FockForm p q r) : wedgeFockForm
    (unitFockForm p q r) Φ = Φ ∧ wedgeFockForm Φ (unitFockForm p q r) = Φ ∧ wedgeFockForm
    (wedgeFockForm Φ Ψ) Θ = wedgeFockForm Φ (wedgeFockForm Ψ Θ) := by
  refine ⟨funext fun K => (Finset.sum_eq_single ∅ (fun I _ h => by simp [unitFockForm, h]) (fun h =>
    absurd (Finset.empty_mem_powerset K) h)).trans (by simp [unitFockForm, koszulSign]), funext fun
    K => (Finset.sum_eq_single K (fun I hI h => by
        simp [unitFockForm, show K \ I ≠ ∅ from fun he => h (Finset.Subset.antisymm
          (Finset.mem_powerset.mp hI) (Finset.sdiff_eq_empty_iff_subset.mp he))])
      (fun h => absurd (Finset.mem_powerset_self K) h)).trans (by simp [unitFockForm, koszulSign]),
    funext fun M => ?_⟩
  simp only [wedgeFockForm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x hx => by
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hx ⊢
      exact ⟨hx.2.trans hx.1, sdiff_le_sdiff_right hx.1⟩)
    (fun x hx y hy hxy => by
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hx hy
      have h2 : x.2 = y.2 := congrArg Sigma.fst hxy
      have hdiff : x.1 \ x.2 = y.1 \ y.2 := congrArg Sigma.snd hxy
      exact Sigma.ext (by rw [← Finset.union_sdiff_of_subset hx.2, hdiff, h2,
        Finset.union_sdiff_of_subset hy.2]) (heq_of_eq h2))
    (fun y hy => by
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hy
      exact ⟨⟨y.1 ∪ y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        hy.1 (hy.2.trans sdiff_le)), Finset.mem_powerset.mpr Finset.subset_union_left⟩, Sigma.ext
        rfl (heq_of_eq (Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hy.2
        disjoint_sdiff_self_right)))⟩)
    (fun x hx => by
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hx
      have hMA : (M \ x.2) \ (x.1 \ x.2) = M \ x.1 := Finset.ext fun _ => by
        simp only [Finset.mem_sdiff]
        tauto
      have huBD : (x.1 \ x.2) ∪ (M \ x.1) = M \ x.2 := Finset.ext fun z => by
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun h1 => ⟨hx.1 h1.1, h1.2⟩) fun h2 => ⟨h2.1, fun hzA => h2.2 (hx.2
          hzA)⟩, fun h => if hz1 : z ∈ x.1 then Or.inl ⟨hz1, h.2⟩ else Or.inr ⟨h.1, hz1⟩⟩
      have hsign := (koszulSign_laws (I := x.2) (J := x.1 \ x.2) (K := M \ x.1)
        disjoint_sdiff_self_right (Finset.disjoint_of_subset_left sdiff_le
        disjoint_sdiff_self_right)).1
      rw [Finset.union_sdiff_of_subset hx.2, huBD] at hsign
      have hsC := congrArg (C : ℂ →+* MvPolynomial ((Fin (p + q) × Fin r) × Bool) ℂ) hsign
      simp only [map_mul] at hsC
      rw [hMA]
      linear_combination Φ x.2 * Ψ (x.1 \ x.2) * Θ (M \ x.1) * hsC)
/-- Identity laws, associativity, and Hodge bidegree additivity of `wedgeFockForm`. -/
theorem wedgeFockForm_algebra_laws {p q r : ℕ} (Φ Ψ Θ : FockForm p q r) {b₁ b₂ : HodgeBidegree} (h₁
    : HasFormBidegree p q r b₁ Φ) (h₂ : HasFormBidegree p q r b₂ Ψ) : wedgeFockForm (unitFockForm p
    q r) Φ = Φ ∧ wedgeFockForm Φ (unitFockForm p q r) = Φ ∧ wedgeFockForm (wedgeFockForm Φ Ψ) Θ =
    wedgeFockForm Φ (wedgeFockForm Ψ Θ) ∧ HasFormBidegree p q r (b₁ + b₂) (wedgeFockForm Φ Ψ) := by
  refine ⟨(wedgeFockForm_unit_and_assoc Φ Ψ Θ).1, (wedgeFockForm_unit_and_assoc Φ Ψ Θ).2.1,
    (wedgeFockForm_unit_and_assoc Φ Ψ Θ).2.2, fun K hK => ?_⟩
  obtain ⟨I, hI, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  have h1I := h₁ I fun h0 => hterm (by simp [h0])
  have h2K := h₂ (K \ I) fun h0 => hterm (by simp [h0])
  have hcnt : ∀ (P : Fin (p * q + p * q) → Prop) [DecidablePred P], (K.filter P).card = (I.filter
    P).card + ((K \ I).filter P).card := fun P _ => by
    conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI)]
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      disjoint_sdiff_self_right)]
  exact ⟨(hcnt _).trans (congrArg₂ (· + ·) h1I.1 h2K.1), (hcnt _).trans (congrArg₂ (· + ·) h1I.2
    h2K.2)⟩
/-- Graded anticommutativity of `wedgeFockForm` on fixed-degree forms. -/
theorem wedgeFockForm_graded_comm {p q r d₁ d₂ : ℕ} {Φ Ψ : FockForm p q r} (hΦ : HasTotalFormDeg p q
    r d₁ Φ) (hΨ : HasTotalFormDeg p q r d₂ Ψ) : wedgeFockForm Φ Ψ = ((-1 : ℂ) ^ (d₁ * d₂)) •
    wedgeFockForm Ψ Φ := funext fun K => by
  simp only [fockForm_smul_apply, wedgeFockForm, Algebra.smul_def, C_eq_algebraMap, Finset.mul_sum]
  exact Finset.sum_bij (fun I _ => K \ I) (fun _ _ => Finset.mem_powerset.mpr sdiff_le) (fun I₁ hI₁
    I₂ hI₂ heq => by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI₁), ← Finset.sdiff_sdiff_eq_self
        (Finset.mem_powerset.mp hI₂), heq])
    (fun J hJ => ⟨K \ J, Finset.mem_powerset.mpr sdiff_le, Finset.sdiff_sdiff_eq_self
      (Finset.mem_powerset.mp hJ)⟩)
    (fun I hI => by
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)]
      exact if hΦ0 : Φ I = 0 then by simp [hΦ0] else if hΨ0 : Ψ (K \ I) = 0 then by simp [hΨ0]
        else by
          rw [(koszulSign_laws (K := ∅) disjoint_sdiff_self_right (Finset.disjoint_empty_right (K \
            I))).2, hΦ I hΦ0, hΨ (K \ I) hΨ0, map_mul]
          ring)
/-- Ordered exterior wedge product of an `m`-tuple `Fin m → FockForm p q r`. -/
noncomputable def wedgeFin {p q r m : ℕ} (f : Fin m → FockForm p q r) : FockForm p q r := (List.ofFn
    f).foldr wedgeFockForm (unitFockForm p q r)
private theorem wedgeFin_succ {p q r m : ℕ} (f : Fin (m + 1) → FockForm p q r) : wedgeFin f =
    wedgeFockForm (f 0) (wedgeFin (fun i => f i.succ)) := by simp [wedgeFin, List.ofFn_succ]
private theorem wedgeFin_smul {p q r : ℕ} (c : ℂ) {m : ℕ} : ∀ f : Fin m → FockForm p q r, wedgeFin
    (fun i => c • f i) = (c ^ m) • wedgeFin f := Nat.rec (fun _ => by simp [wedgeFin])
    (fun _ ih f => by rw [wedgeFin_succ, ih (fun i => f i.succ), wedgeFockForm_smul_left,
      wedgeFockForm_smul_right, smul_smul, pow_succ', ← wedgeFin_succ]) m
private theorem mapFormAlg_wedge {p q r₁ r₂ : ℕ} (φ : MvPolynomial ((Fin (p + q) × Fin r₁) × Bool) ℂ
    →ₐ[ℂ] MvPolynomial ((Fin (p + q) × Fin r₂) × Bool) ℂ) : (∀ A B, mapFormPoly φ.toLinearMap
    (wedgeFockForm A B) = wedgeFockForm (mapFormPoly φ.toLinearMap A) (mapFormPoly φ.toLinearMap B))
    ∧ ∀ {m : ℕ} (f : Fin m → FockForm p q r₁), mapFormPoly φ.toLinearMap (wedgeFin f) = wedgeFin
    (fun i => mapFormPoly φ.toLinearMap (f i)) := by
  have hw : ∀ A B, mapFormPoly φ.toLinearMap (wedgeFockForm A B) = wedgeFockForm (mapFormPoly
    φ.toLinearMap A) (mapFormPoly φ.toLinearMap B) := fun A B =>
    funext fun _ => by simp [wedgeFockForm, map_sum, map_mul]
  exact ⟨hw, fun {m} => Nat.rec (fun _ => funext fun I => if hI : I = ∅
      then by simp [wedgeFin, unitFockForm, hI] else by simp [wedgeFin, unitFockForm, hI])
    (fun _ ih f => by simp [wedgeFin_succ, hw, ih]) m⟩
private theorem hasTotalFormDeg_wedgeFin {p q r d : ℕ} : ∀ {m : ℕ} {f : Fin m → FockForm p q r}, (∀
    i, HasTotalFormDeg p q r d (f i)) → HasTotalFormDeg p q r (m * d) (wedgeFin f)
  | 0, _, _ => fun I hI => if h : I = ∅ then by simp [h]
      else absurd (by simp [wedgeFin, unitFockForm, h]) hI
  | _ + 1, f, hf => fun K hK => by rw [hasTotalFormDeg_wedgeFockForm (hf 0)
      (hasTotalFormDeg_wedgeFin fun i => hf i.succ) K (wedgeFin_succ f ▸ hK), Nat.succ_mul,
      add_comm]
private theorem factor_wedgeFin_absorb {p q r d : ℕ} {ω : FockForm p q r} (hω : HasTotalFormDeg p q
    r
    1 ω) : ∀ {m : ℕ} (B : Fin m → FockForm p q r), (∀ j, HasTotalFormDeg p q r d (B j)) → ∀ j₀ : Fin
    m, wedgeFockForm ω (B j₀) = 0 → wedgeFockForm ω (wedgeFin B) = 0
  | 0, _, _, j₀, _ => nomatch j₀
  | _ + 1, B, hB, j₀, h0 => by
    rw [wedgeFin_succ]
    rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨j', rfl⟩
    · rw [← (wedgeFockForm_unit_and_assoc _ _ _).2.2, h0, wedgeFockForm_lin.1]
    · rw [← (wedgeFockForm_unit_and_assoc _ _ _).2.2, wedgeFockForm_graded_comm hω (hB 0),
        wedgeFockForm_smul_left, (wedgeFockForm_unit_and_assoc _ _ _).2.2, factor_wedgeFin_absorb hω
        (fun i => B i.succ) (fun i => hB i.succ) j' h0, wedgeFockForm_lin.2.1, smul_zero]
private theorem mem_wedgeFin_absorb {p q r m : ℕ} (α : Fin m → FockForm p q r) (hα : ∀ i,
    HasTotalFormDeg p q r 1 (α i)) (k : Fin m) : wedgeFockForm (α k) (wedgeFin α) = 0 :=
    factor_wedgeFin_absorb (hα k) α hα k (funext fun K =>
    have hc := wedgeFockForm_graded_comm (hα k) (hα k)
    (smul_eq_zero.mp (by simpa [two_smul, add_eq_zero_iff_eq_neg] using congrFun hc K)).resolve_left
      (by norm_num : (2 : ℂ) ≠ 0))
/-- Exterior determinant law: wedging `n` linear combinations `∑_l M_{l, j} • α_l` gives `det M`. -/
theorem wedgeFin_linComb_eq_det {p q r n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → FockForm p
    q r) (hα : ∀ l : Fin n, HasTotalFormDeg p q r 1 (α l)) : wedgeFin (fun j : Fin n => ∑ l : Fin n,
    M l j • α l) = M.det • wedgeFin α := by
  let linA (v : Fin n → ℂ) : FockForm p q r := ∑ l : Fin n, v l • α l
  have hdeg : ∀ v, HasTotalFormDeg p q r 1 (linA v) := fun v I hI => by
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simpa only [linA, fockForm_sum_apply] using hI)
    exact hα l I (fun h0 => hl (by simp [h0]))
  have hlin : ∀ {m : ℕ} [DecidableEq (Fin m)] (v : Fin m → Fin n → ℂ) (i : Fin m) (c₁ c₂ : ℂ) (x y :
    Fin n → ℂ), wedgeFin (fun j => linA (Function.update v i (c₁ • x + c₂ • y) j)) = c₁ • wedgeFin
    (fun j => linA (Function.update v i x j)) + c₂ • wedgeFin (fun j => linA (Function.update v i y
    j)) := fun {m} =>
    @Nat.rec (fun m => ∀ [DecidableEq (Fin m)] (v : Fin m → Fin n → ℂ) (i : Fin m) (c₁ c₂ : ℂ) (x y
      : Fin n → ℂ), wedgeFin (fun j => linA (Function.update v i (c₁ • x + c₂ • y) j)) = c₁ •
      wedgeFin (fun j => linA (Function.update v i x j)) + c₂ • wedgeFin (fun j => linA
      (Function.update v i y j))) (fun _ i _ _ _ _ => nomatch i) (fun m ih _ v i c₁ c₂ x y => by
      simp only [wedgeFin_succ]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have htail : ∀ z, (fun j : Fin m => linA (Function.update v 0 z j.succ)) = fun j => linA (v
          j.succ) := fun _ => funext fun j => by rw [Function.update_of_ne (Fin.succ_ne_zero j)]
        have hl : linA (c₁ • x + c₂ • y) = c₁ • linA x + c₂ • linA y := by
          simp only [linA, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc,
            Finset.sum_add_distrib, Finset.smul_sum]
        simp only [Function.update_self, htail, hl, wedgeFockForm_lin.2.2.1]
      · have htail : ∀ z, (fun j : Fin m => linA (Function.update v i'.succ z j.succ)) = fun j =>
          linA (Function.update (fun k => v k.succ) i' z j) := fun z =>
          funext fun j => congrArg linA (if hj : j = i' then by simp [hj]
            else by rw [Function.update_of_ne (mt Fin.succ_inj.mp hj), Function.update_of_ne hj])
        simp only [fun z => Function.update_of_ne (Fin.succ_ne_zero i').symm z v, htail, ih (fun k
          => v k.succ) i' c₁ c₂ x y, wedgeFockForm_lin.2.2.2]) m
  have heq0 : ∀ {m : ℕ} (v : Fin m → Fin n → ℂ) {x y : Fin m}, x < y → v x = v y → wedgeFin (fun j
    => linA (v j)) = 0 := fun {m} =>
    Nat.rec (fun _ {x _} _ _ => nomatch x) (fun _ ih v {x y} hxy hvxy => by
      rw [wedgeFin_succ]
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
      · exact absurd hxy (Nat.not_lt_zero _)
      · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
        · exact hvxy ▸ mem_wedgeFin_absorb (fun j => linA (v j.succ)) (fun _ => hdeg _) y'
        · rw [ih (fun j => v j.succ) (Fin.succ_lt_succ_iff.mp hxy) hvxy, wedgeFockForm_lin.2.1]) m
  let ω : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] FockForm p q r :=
    { toFun := fun v => wedgeFin (fun j => linA (v j)),
      map_update_add' := fun v i x y => by simpa using hlin v i 1 1 x y,
      map_update_smul' := fun v i c x => by simpa using hlin v i c 0 x 0,
      map_eq_zero_of_eq' := fun v x y hvxy hne =>
        (lt_or_gt_of_ne hne).elim (fun h => heq0 v h hvxy) (fun h => heq0 v h hvxy.symm) }
  have hdet := congrFun (congrArg DFunLike.coe (AlternatingMap.compLinearMap_eq_det_smul
    (Pi.basisFun ℂ (Fin n)) ω (toLin' M))) (fun j => Pi.single j 1)
  simp only [AlternatingMap.compLinearMap_apply, smul_apply, LinearMap.det_toLin', toLin'_apply,
    mulVec_single_one] at hdet
  have hbasis : (fun j : Fin n => linA (Pi.single j 1)) = α := funext fun j =>
    (Finset.sum_eq_single j (fun _ _ hl => by simp [Pi.single_eq_of_ne hl]) (fun h => absurd
      (Finset.mem_univ _) h)).trans (by simp)
  change wedgeFin (fun j => linA (M.col j)) = M.det • wedgeFin (fun j => linA (Pi.single j 1))
    at hdet
  rwa [hbasis] at hdet
private theorem wedgeFin_interleave {p q r d₁ d₂ : ℕ} : ∀ {m : ℕ} (A B : Fin m → FockForm p q r), (∀
    i, HasTotalFormDeg p q r d₁ (A i)) → (∀ i, HasTotalFormDeg p q r d₂ (B i)) → wedgeFin (fun i =>
    wedgeFockForm (A i) (B i)) = ((-1 : ℂ) ^ (d₂ * d₁ * (List.range m).sum)) • wedgeFockForm
    (wedgeFin A) (wedgeFin B)
  | 0, _, _, _, _ => by simp [wedgeFin, (wedgeFockForm_unit_and_assoc _ 0 0).1]
  | m + 1, A, B, hA, hB => by
    simp only [wedgeFin_succ, List.range_succ, List.sum_append, List.sum_singleton]
    rw [wedgeFin_interleave (fun i => A i.succ) (fun i => B i.succ) (fun i => hA i.succ) (fun i =>
      hB i.succ), wedgeFockForm_smul_right, (wedgeFockForm_unit_and_assoc (A 0) (B 0) _).2.2, ←
      (wedgeFockForm_unit_and_assoc (B 0) (wedgeFin (fun i => A i.succ)) _).2.2,
      wedgeFockForm_graded_comm (hB 0) (hasTotalFormDeg_wedgeFin fun i => hA i.succ),
      wedgeFockForm_smul_left, wedgeFockForm_smul_right, (wedgeFockForm_unit_and_assoc (wedgeFin
      (fun i => A i.succ)) _ _).2.2, ← (wedgeFockForm_unit_and_assoc (A 0) (wedgeFin (fun i => A
      i.succ)) _).2.2, smul_smul, ← pow_add]
    exact congrArg (· • _) (congrArg ((-1 : ℂ) ^ ·) (by ring))
private theorem wedgeFin_comm_grid {p q r : ℕ} : ∀ {m n : ℕ} (γ : Fin m → Fin n → FockForm p q r),
    (∀
    j μ, HasTotalFormDeg p q r 1 (γ j μ)) → wedgeFin (fun j => wedgeFin (fun μ => γ j μ)) = ((-1 :
    ℂ) ^ ((List.range m).sum * (List.range n).sum)) • wedgeFin (fun μ => wedgeFin (fun j => γ j μ))
  | 0, n, _, _ => by
    have hrep : ∀ k, List.foldr wedgeFockForm (unitFockForm p q r) (List.replicate k (unitFockForm p
      q r)) = unitFockForm p q r := Nat.rec rfl fun _ ih => by
        simp [List.replicate_succ, ih, (wedgeFockForm_unit_and_assoc _ 0 0).1]
    simp [wedgeFin, hrep]
  | m + 1, n, γ, hγ => by
    have hint : wedgeFin (fun μ => wedgeFockForm (γ 0 μ) (wedgeFin (fun j : Fin m => γ j.succ μ))) =
      ((-1 : ℂ) ^ (m * (List.range n).sum)) • wedgeFockForm (wedgeFin (fun μ => γ 0 μ)) (wedgeFin
      (fun μ => wedgeFin (fun j : Fin m => γ j.succ μ))) := by
      simpa only [mul_one] using wedgeFin_interleave (fun μ => γ 0 μ) (fun μ => wedgeFin (fun j :
        Fin m => γ j.succ μ)) (fun μ => hγ 0 μ) (fun μ => by
          simpa using hasTotalFormDeg_wedgeFin (d := 1) (fun j => hγ j.succ μ))
    set e := m * (List.range n).sum
    have he2 : ((-1 : ℂ) ^ e) * ((-1 : ℂ) ^ e) = 1 := (pow_add (-1 : ℂ) e e).symm.trans
      (by norm_num [← two_mul, pow_mul])
    have hrev : wedgeFockForm (wedgeFin (fun μ => γ 0 μ)) (wedgeFin (fun μ => wedgeFin (fun j : Fin
      m => γ j.succ μ))) = ((-1 : ℂ) ^ e) • wedgeFin (fun μ => wedgeFin (fun j => γ j μ)) := by
      rw [show (fun μ => wedgeFin (fun j => γ j μ)) = fun μ => wedgeFockForm (γ 0 μ) (wedgeFin (fun
        j => γ j.succ μ)) from funext fun μ => wedgeFin_succ (fun j => γ j μ), hint, smul_smul, he2,
        one_smul]
    rw [wedgeFin_succ, wedgeFin_comm_grid (fun j : Fin m => γ j.succ) (fun j μ => hγ j.succ μ),
      wedgeFockForm_smul_right, hrev, smul_smul, ← pow_add]
    simp only [List.range_succ, List.sum_append, List.sum_singleton, e]
    exact congrArg (· • wedgeFin fun μ => wedgeFin fun j => γ j μ) (congrArg ((-1 : ℂ) ^ ·)
      (by ring))
/-- Fock holomorphic `(1, 0)` creation generator `2π ∑_{a < p} x̄_{+, a, j} dZ_{a, μ}`. -/
noncomputable def fockHolGen (p q r : ℕ) (j : Fin r) (μ : Fin q) : FockForm p q r := ∑ a : Fin p,
    singleSlotForm p q r (holCotangentSlot p q a μ) (C (2 * Real.pi : ℂ) * X ((Fin.castAdd q a, j),
    true))
/-- Fock anti-holomorphic `(0, 1)` creation generator `2π ∑_{a < p} x_{+, a, j} dZ̄_{a, μ}`. -/
noncomputable def fockAntiHolGen (p q r : ℕ) (j : Fin r) (μ : Fin q) : FockForm p q r := ∑ a : Fin
    p, singleSlotForm p q r (antiHolCotangentSlot p q a μ) (C (2 * Real.pi : ℂ) * X ((Fin.castAdd q
    a, j), false))
private theorem fockGen_ite (p q r : ℕ) (b : Bool) (j : Fin r) (μ : Fin q) : (if b then fockHolGen p
    q r j μ else fockAntiHolGen p q r j μ) = ∑ a : Fin p, singleSlotForm p q r (if b then
    holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ) (C (2 * Real.pi : ℂ) * X
    ((Fin.castAdd q a, j), b)) := Bool.rec rfl rfl b
/-- Single-column Kudla-Millson `(q, q)` Fock block at column `j ∈ Fin r`. -/
noncomputable def kmColumnBlock (p q r : ℕ) (j : Fin r) : FockForm p q r := wedgeFockForm (wedgeFin
    (fockHolGen p q r j)) (wedgeFin (fockAntiHolGen p q r j))
/-- Genus-`r` Kudla-Millson Fock polynomial form `φ_{KM, r}` of bidegree `(r * q, r * q)`. -/
noncomputable def kmFockForm (p q r : ℕ) : FockForm p q r := wedgeFin (kmColumnBlock p q r)
/-- Iterated `2 * r * q`-fold Fock-Howe creation operator `D_{KM, r}` on `FockForm p q r`. -/
noncomputable def howeOperatorKM (p q r : ℕ) (Φ : FockForm p q r) : FockForm p q r := Fin.foldr r
    (fun j acc =>
    Fin.foldr q (fun μ ψ => wedgeFockForm (fockHolGen p q r j μ) ψ) (Fin.foldr q (fun μ ψ =>
      wedgeFockForm (fockAntiHolGen p q r j μ) ψ) acc)) Φ
/-- Applying `howeOperatorKM p q r` to `unitFockForm p q r` produces `kmFockForm`. -/
theorem howeOperatorKM_unit_eq (p q r : ℕ) : howeOperatorKM p q r (unitFockForm p q r) = kmFockForm
    p q r := by
  have hfold : ∀ (m : ℕ) (gen : Fin m → FockForm p q r) (Ψ : FockForm p q r), Fin.foldr m (fun i ψ
    => wedgeFockForm (gen i) ψ) Ψ = wedgeFockForm (wedgeFin gen) Ψ := fun m => Nat.rec (fun _ Ψ =>
    (wedgeFockForm_unit_and_assoc Ψ 0 0).1.symm)
      (fun _ ih gen Ψ => by rw [Fin.foldr_succ, ih (fun i => gen i.succ), wedgeFin_succ,
        (wedgeFockForm_unit_and_assoc _ _ _).2.2]) m
  simp only [howeOperatorKM, hfold, ← (wedgeFockForm_unit_and_assoc _ _ _).2.2,
    (wedgeFockForm_unit_and_assoc _ 0 0).2.1, kmFockForm]
  rfl
private theorem hasFormBidegree_fockGen_ite (p q r : ℕ) (b : Bool) (j : Fin r) (μ : Fin q) :
    HasFormBidegree p q r (if b then ⟨1, 0⟩ else ⟨0, 1⟩) (if b then fockHolGen p q r j μ else
    fockAntiHolGen p q r j μ) := fun I hI => by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by simpa [fockGen_ite, fockForm_sum_apply] using hI)
  have hIa : I = {if b then holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ} := by_contra
    fun hne => ha (by simp [singleSlotForm, hne])
  subst hIa
  exact Bool.rec (by simp [holSlotCount, antiHolSlotCount, antiHolCotangentSlot,
      Finset.filter_singleton])
    (by
      have hlt : (holCotangentSlot p q a μ).val < p * q := (finProdFinEquiv (a, μ)).isLt
      simp [holSlotCount, antiHolSlotCount, Finset.filter_singleton, hlt, not_le_of_gt hlt]) b
private theorem hasFormBidegree_wedgeFin {p q r : ℕ} {m : ℕ} {b : HodgeBidegree} : ∀ (f : Fin m →
    FockForm p q r), (∀ i, HasFormBidegree p q r b (f i)) → HasFormBidegree p q r ⟨m * b.holDeg, m *
    b.antiHolDeg⟩ (wedgeFin f) := Nat.rec (fun _ _ I hI => (by_contra fun hne : I ≠ ∅ => hI
    (by simp [wedgeFin, unitFockForm, hne])) ▸ by simp [holSlotCount, antiHolSlotCount]) (fun m ih f
    hf I hI => by
      have h12 := (wedgeFockForm_algebra_laws (f 0) (wedgeFin (fun i => f i.succ)) 0 (hf 0) (ih (fun
        i => f i.succ) fun i => hf i.succ)).2.2.2 I (wedgeFin_succ f ▸ hI)
      rw [(hodgeBidegree_add_components _ _).1, (hodgeBidegree_add_components _ _).2] at h12
      exact ⟨(by linarith [h12.1, Nat.succ_mul m b.holDeg]),
        (by linarith [h12.2, Nat.succ_mul m b.antiHolDeg])⟩) m
private theorem hasFormBidegree_kmColumnBlock (p q r : ℕ) (j : Fin r) : HasFormBidegree p q r ⟨q, q⟩
    (kmColumnBlock p q r j) := by
  rw [show (⟨q, q⟩ : HodgeBidegree) = ⟨q * 1, q * 0⟩ + ⟨q * 0, q * 1⟩ from HodgeBidegree.ext
    (by simp) (by simp)]
  exact (wedgeFockForm_algebra_laws _ _ 0 (hasFormBidegree_wedgeFin (b := ⟨1, 0⟩) _
    (hasFormBidegree_fockGen_ite p q r true j)) (hasFormBidegree_wedgeFin (b := ⟨0, 1⟩) _
    (hasFormBidegree_fockGen_ite p q r false j))).2.2.2
/-- Bidegrees `(1, 0)`, `(0, 1)`, `(q, q)` of `fockHolGen`, `fockAntiHolGen`, `kmColumnBlock`. -/
theorem hasFormBidegree_fockGenerators (p q r : ℕ) (j : Fin r) (μ : Fin q) : HasFormBidegree p q r
    ⟨1, 0⟩ (fockHolGen p q r j μ) ∧ HasFormBidegree p q r ⟨0, 1⟩ (fockAntiHolGen p q r j μ) ∧
    HasFormBidegree p q r ⟨q, q⟩ (kmColumnBlock p q r j) := ⟨hasFormBidegree_fockGen_ite p q r true
    j μ, hasFormBidegree_fockGen_ite p q r false j μ, hasFormBidegree_kmColumnBlock p q r j⟩
/-- `kmFockForm p q r` has canonical Hodge bidegree `kmBidegree q r = ⟨r * q, r * q⟩`. -/
theorem hasFormBidegree_kmFockForm (p q r : ℕ) : HasFormBidegree p q r (kmBidegree q r) (kmFockForm
    p q r) := hasFormBidegree_wedgeFin (b := ⟨q, q⟩) (kmColumnBlock p q r)
    (hasFormBidegree_kmColumnBlock p q r)
/-- Nonvanishing criterion: for `1 ≤ q`, `kmFockForm p q r ≠ 0 ↔ r ≤ p`. -/
theorem kmFockForm_ne_zero_iff {p q r : ℕ} (hq : 1 ≤ q) : kmFockForm p q r ≠ 0 ↔ r ≤ p := by
  refine ⟨fun hne => by_contra fun hgt => hne <| funext fun I => by_contra fun hI => ?_, fun hrle
    hzero => ?_⟩
  · exact absurd (show (kmBidegree q r).holDeg ≤ p * q from (hasFormBidegree_kmFockForm p q r I
      hI).1 ▸ (holSlotCount_add_antiHolSlotCount p q I).2) (not_le_of_gt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hgt) hq))
  · let assign : ((Fin (p + q) × Fin r) × Bool) → ℂ := fun v => if v.1.1.val = v.1.2.val then (2 *
      Real.pi : ℂ)⁻¹ else 0
    let ev (Φ : FockForm p q r) (I : Finset (Fin (p * q + p * q))) : ℂ := eval assign (Φ I)
    let suppIn (P : Fin (p * q + p * q) → Prop) (Φ : FockForm p q r) : Prop := ∃ U, ev Φ U ≠ 0 ∧ (∀
      I, ev Φ I ≠ 0 → I = U) ∧ ∀ s ∈ U, P s
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hwedge : ∀ {P₁ P₂ Φ Ψ}, (∀ s, P₁ s → P₂ s → False) → suppIn P₁ Φ → suppIn P₂ Ψ → suppIn
      (fun s => P₁ s ∨ P₂ s) (wedgeFockForm Φ Ψ) := by
      rintro P₁ P₂ Φ Ψ hdisj ⟨U, hU1, hU2, hUP⟩ ⟨V, hV1, hV2, hVP⟩
      have hUV := Finset.disjoint_left.mpr fun s hsU hsV => hdisj s (hUP s hsU) (hVP s hsV)
      have hev : ∀ K, ev (wedgeFockForm Φ Ψ) K = ∑ I ∈ K.powerset, koszulSign I (K \ I) * ev Φ I *
        ev Ψ (K \ I) := fun _ => by simp [ev, wedgeFockForm, map_sum, map_mul]
      refine ⟨U ∪ V, ?_, fun K hK => by
        obtain ⟨I, hI, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hev K ▸ hK)
        rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI), hV2 (K \ I) (fun h0 => ht
          (by simp [h0])), hU2 I (fun h0 => ht (by simp [h0]))],
        fun s hs => (Finset.mem_union.mp hs).imp (hUP s) (hVP s)⟩
      rw [hev, Finset.sum_eq_single U (fun I _ hIU
        => by simp [show ev Φ I = 0 from by_contra fun h => hIU (hU2 I h)]) (fun h => absurd
        (Finset.mem_powerset.mpr Finset.subset_union_left) h), Finset.union_sdiff_cancel_left hUV]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hU1) hV1
    have hfin : ∀ {m : ℕ} (P : Fin m → Fin (p * q + p * q) → Prop) (f : Fin m → FockForm p q r), (∀
      i₁ i₂ s, i₁ ≠ i₂ → P i₁ s → P i₂ s → False) → (∀ i, suppIn (P i) (f i)) → suppIn (fun s => ∃
      i, P i s) (wedgeFin f) := fun {m} =>
      Nat.rec (fun _ _ _ _ => ⟨∅, by simp [ev, wedgeFin, unitFockForm], fun I hI =>
          by_contra fun h => hI (by simp [ev, wedgeFin, unitFockForm, h]), fun _ hs => nomatch hs⟩)
        (fun _ ih P f hd hf =>
          let ⟨U, h1, h2, hU⟩ := hwedge (fun s h0 ⟨i, hi⟩ => hd 0 i.succ s (Fin.succ_ne_zero i).symm
            h0 hi) (hf 0) (ih (fun i => P i.succ) (fun i => f i.succ) (fun _ _ s hne => hd _ _ s (mt
            Fin.succ_inj.mp hne)) fun i => hf i.succ)
          ⟨U, wedgeFin_succ f ▸ h1, fun I hI => h2 I (wedgeFin_succ f ▸ hI), fun s hs => (hU s
            hs).elim (fun h0 => ⟨0, h0⟩) fun ⟨i, hi⟩ => ⟨i.succ, hi⟩⟩) m
    let slotB (b : Bool) (j : Fin r) (μ : Fin q) : Fin (p * q + p * q) := if b then holCotangentSlot
      p q (Fin.castLE hrle j) μ else antiHolCotangentSlot p q (Fin.castLE hrle j) μ
    have hinj : ∀ {b₁ b₂ j₁ j₂ μ₁ μ₂}, slotB b₁ j₁ μ₁ = slotB b₂ j₂ μ₂ → b₁ = b₂ ∧ j₁ = j₂ ∧ μ₁ = μ₂
      := fun {b₁ b₂ j₁ j₂ μ₁ μ₂} heq => by
      have hlt : ∀ b j μ, (slotB b j μ).val < p * q ↔ b = true := fun b j μ =>
        Bool.rec (by simp [slotB, antiHolCotangentSlot]) ⟨fun _ => rfl, fun _ => (finProdFinEquiv
          (Fin.castLE hrle j, μ)).isLt⟩ b
      have hb : b₁ = b₂ := Bool.eq_iff_iff.mpr ⟨fun h => (hlt _ _ _).mp (heq ▸ (hlt _ _ _).mpr h),
        fun h => (hlt _ _ _).mp (heq.symm ▸ (hlt _ _ _).mpr h)⟩
      subst hb
      exact Bool.rec (fun he =>
          have hp := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
          ⟨rfl, Fin.castLE_injective hrle (congrArg Prod.fst hp), congrArg Prod.snd hp⟩)
        (fun he =>
          have hp := finProdFinEquiv.injective (Fin.castAdd_inj.mp he)
          ⟨rfl, Fin.castLE_injective hrle (congrArg Prod.fst hp), congrArg Prod.snd hp⟩) b₁ heq
    have hone : ∀ (b : Bool) j μ, suppIn (· = slotB b j μ) (if b then fockHolGen p q r j μ else
      fockAntiHolGen p q r j μ) := fun b j μ => by
      have hev1 : ∀ I, ev (if b then fockHolGen p q r j μ else fockAntiHolGen p q r j μ) I = if I =
        {slotB b j μ} then 1 else 0 := fun I => by
        simp only [ev, fockGen_ite, fockForm_sum_apply, map_sum]
        rw [Finset.sum_eq_single (Fin.castLE hrle j) (fun a _ ha =>
            if hI : I = {if b then holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ}
            then by
              simp [singleSlotForm, hI, assign, show a.val ≠ j.val from fun h => ha (Fin.ext h)]
            else by simp [singleSlotForm, hI]) fun h => absurd (Finset.mem_univ _) h]
        exact if hI : I = {slotB b j μ} then by
          simp only [slotB] at hI ⊢
          simpa [singleSlotForm, hI, assign] using mul_inv_cancel₀ hpi
        else by simp [singleSlotForm, slotB, hI]
      exact ⟨{slotB b j μ}, (by simp [hev1]), fun I hI => by_contra fun h => hI (by simp [hev1, h]),
        fun _ hs => Finset.mem_singleton.mp hs⟩
    have hblk : ∀ j, suppIn (fun s => ∃ b μ, s = slotB b j μ) (kmColumnBlock p q r j) := fun j =>
      let ⟨U, h1, h2, hU⟩ := hwedge (fun _ ⟨_, e1⟩ ⟨_, e2⟩ => Bool.noConfusion (hinj (e1.symm.trans
        e2)).1) (hfin _ _ (fun _ _ _ hμ e1 e2 => hμ (hinj (e1.symm.trans e2)).2.2) (hone true j))
        (hfin _ _ (fun _ _ _ hμ e1 e2 => hμ (hinj (e1.symm.trans e2)).2.2) (hone false j))
      ⟨U, h1, h2, fun s hs => (hU s hs).elim (fun ⟨μ, e⟩ => ⟨true, μ, e⟩) fun ⟨μ, e⟩ => ⟨false, μ,
        e⟩⟩
    obtain ⟨U, hU, _, _⟩ := hfin _ (kmColumnBlock p q r) (fun _ _ _ hj ⟨_, _, e1⟩ ⟨_, _, e2⟩ => hj
      (hinj (e1.symm.trans e2)).2.1) hblk
    exact hU (by simp [ev, show wedgeFin (kmColumnBlock p q r) = kmFockForm p q r from rfl, hzero])

/-! ### Kudla-Millson Theorem 3.1: `U(r) × U(r)` Weil weight law -/
/-- Division-free adjoint inverse `star(det k)` of `det k` on `U(r)`. -/
noncomputable def unitaryDetInv {r : ℕ} (k : unitaryGroup (Fin r) ℂ) : ℂ := star k.1.det
/-- Multiplicative inverse laws `det k * unitaryDetInv k = 1` and `unitaryDetInv k * det k = 1`. -/
@[scoped simp] theorem unitaryDetInv_mul_laws {r : ℕ} (k : unitaryGroup (Fin r) ℂ) : k.1.det *
    unitaryDetInv k = 1 ∧ unitaryDetInv k * k.1.det = 1 := by
  have h1 : k.1.det * unitaryDetInv k = 1 := by
    rw [unitaryDetInv, ← det_conjTranspose, ← Matrix.det_mul, show k.1 * k.1ᴴ = 1
      by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp k.2, Matrix.det_one]
  exact ⟨h1, mul_comm (unitaryDetInv k) k.1.det ▸ h1⟩
/-- Oscillator / Weil representation `ω(k₁, k₂)` of `K' = U(r) × U(r) ⊂ U(r, r)` on `FockForm`. -/
noncomputable def weilCompactAction (p q r : ℕ) (k₁ k₂ : unitaryGroup (Fin r) ℂ) : FockForm p q r
    →ₗ[ℂ] FockForm p q r := ((k₁.1.det ^ p) * (k₂.1.det ^ q)) • mapFormPoly (aeval fun v =>
    ∑ l : Fin r, C ((if v.1.1.val < p then k₂.1.map (starRingEnd ℂ) else k₁.1) l v.1.2) * X ((v.1.1,
      l), v.2)).toLinearMap
/-- Group representation laws and pure Gaussian vacuum weight `(det k₁)^p (det k₂)^q`. -/
theorem weilCompactAction_group_and_vacuum (p q r : ℕ) (k₁ h₁ k₂ h₂ : unitaryGroup (Fin r) ℂ) :
    weilCompactAction p q r 1 1 = LinearMap.id ∧ weilCompactAction p q r (k₁ * h₁) (k₂ * h₂) =
    (weilCompactAction p q r k₁ k₂).comp (weilCompactAction p q r h₁ h₂) ∧ weilCompactAction p q r
    k₁ k₂ (unitFockForm p q r) = ((k₁.1.det ^ p) * (k₂.1.det ^ q)) • unitFockForm p q r := by
  let matOf (u₁ u₂ : unitaryGroup (Fin r) ℂ) (i : Fin (p + q)) : Matrix (Fin r) (Fin r) ℂ := if
    i.val < p then u₂.1.map (starRingEnd ℂ) else u₁.1
  let substOf (u₁ u₂ : unitaryGroup (Fin r) ℂ) (v : (Fin (p + q) × Fin r) × Bool) : MvPolynomial
    ((Fin (p + q) × Fin r) × Bool) ℂ := ∑ l : Fin r, C (matOf u₁ u₂ v.1.1 l v.1.2) * X ((v.1.1, l),
    v.2)
  have haeval_one : aeval (substOf 1 1) = AlgHom.id ℂ _ := algHom_ext fun v => by
      have hm1 : matOf 1 1 v.1.1 = 1 :=
        if hv : v.1.1.val < p then by simp [matOf, hv] else by simp [matOf, hv]
      rw [aeval_X, AlgHom.id_apply]
      dsimp only [substOf]
      exact (Finset.sum_eq_single v.1.2 (fun _ _ hl => by simp [hm1, hl]) (fun h => absurd
        (Finset.mem_univ _) h)).trans (by simp [hm1])
  have haeval_mul : (aeval (substOf k₁ k₂)).comp (aeval (substOf h₁ h₂)) = aeval (substOf (k₁ * h₁)
    (k₂ * h₂)) := algHom_ext fun v => by
      have hmm : matOf (k₁ * h₁) (k₂ * h₂) v.1.1 = matOf k₁ k₂ v.1.1 * matOf h₁ h₂ v.1.1 :=
        if hv : v.1.1.val < p then by simp [matOf, hv, Matrix.map_mul] else by simp [matOf, hv]
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      simp_rw [substOf, map_sum, map_mul, aeval_C, aeval_X, ← C_eq_algebraMap, Finset.mul_sum]
      rw [Finset.sum_comm, hmm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_left_comm, mul_assoc]
  refine ⟨LinearMap.ext fun Φ => funext fun I => by
      simpa only [weilCompactAction, Submonoid.coe_one, det_one, one_pow, mul_one, one_smul,
        mapFormPoly_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, AlgHom.id_apply, substOf,
        matOf] using AlgHom.congr_fun haeval_one (Φ I),
    LinearMap.ext fun Φ => funext fun I => ?_, funext fun I => if hI : I = ∅ then by
      simp [weilCompactAction, unitFockForm, hI] else by simp [weilCompactAction, unitFockForm, hI]⟩
  simp only [weilCompactAction, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    mapFormPoly_apply, fockForm_smul_apply, AlgHom.toLinearMap_apply]
  have hc := AlgHom.congr_fun haeval_mul (Φ I)
  simp only [AlgHom.comp_apply, substOf, matOf] at hc
  rw [hc, smul_smul, Submonoid.coe_mul, Submonoid.coe_mul, det_mul, det_mul, mul_pow, mul_pow]
  exact congrArg (· • _) (by ring)
/-- **Kudla-Millson Theorem 3.1**: `U(r) × U(r)` Weil eigenweight `(det k₁)^p (det k₂)^{-q}`. -/
theorem weilCompactAction_kmFockForm (p q r : ℕ) (k₁ k₂ k : unitaryGroup (Fin r) ℂ) :
    weilCompactAction p q r k₁ k₂ (kmFockForm p q r) = ((k₁.1.det ^ p) * (unitaryDetInv k₂ ^ q)) •
    kmFockForm p q r ∧ weilCompactAction p q r k (Matrix.UnitaryGroup.map_star k) (kmFockForm p q r)
    = (k.1.det ^ (p + q)) • kmFockForm p q r ∧ weilCompactAction p q r k (star k) (kmFockForm p q r)
    = (k.1.det ^ (p + q)) • kmFockForm p q r := by
  have hmain : ∀ u₁ u₂ : unitaryGroup (Fin r) ℂ, weilCompactAction p q r u₁ u₂ (kmFockForm p q r) =
    ((u₁.1.det ^ p) * (unitaryDetInv u₂ ^ q)) • kmFockForm p q r := fun u₁ u₂ => by
    let wSub : (Fin (p + q) × Fin r) × Bool → MvPolynomial ((Fin (p + q) × Fin r) × Bool) ℂ :=
      fun v => ∑ l : Fin r, C ((if v.1.1.val < p then u₂.1.map (starRingEnd ℂ) else u₁.1) l
        v.1.2) * X ((v.1.1, l), v.2)
    obtain ⟨hw, hS_fin⟩ := mapFormAlg_wedge (aeval wSub)
    set S := mapFormPoly (aeval wSub).toLinearMap
    set M := u₂.1.map (starRingEnd ℂ)
    let genB (b : Bool) (j) (μ) := if b then fockHolGen p q r j μ else fockAntiHolGen p q r j μ
    have hS_gen : ∀ b j μ, S (genB b j μ) = ∑ l : Fin r, M l j • genB b l μ := fun b j μ => funext
      fun I => by
        simp only [S, genB, fockGen_ite, mapFormPoly_apply, AlgHom.toLinearMap_apply,
          fockForm_sum_apply, fockForm_smul_apply, map_sum, singleSlotForm]
        simp_rw [apply_ite (aeval wSub), map_zero, map_mul, aeval_C, aeval_X, wSub,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fin.val_castAdd, a.isLt, ↓reduceIte]
        exact if hI : I = {if b then holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ}
          then by
          simp only [hI, ↓reduceIte, Algebra.smul_def, C_eq_algebraMap, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        else by simp [hI]
    have hdeg1 : ∀ b j μ, HasTotalFormDeg p q r 1 (genB b j μ) := fun b j μ =>
      Bool.rec (hasTotalFormDeg_of_bidegree (hasFormBidegree_fockGen_ite p q r false j μ))
        (hasTotalFormDeg_of_bidegree (hasFormBidegree_fockGen_ite p q r true j μ)) b
    have hcomb1 : ∀ b j μ, HasTotalFormDeg p q r 1 (∑ l : Fin r, M l j • genB b l μ) := fun b j μ I
      hI => by
        obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by simpa only [fockForm_sum_apply] using hI)
        exact hdeg1 b l μ I (fun h0 => hl (by simp [h0]))
    have hgrid : ∀ b, wedgeFin (fun j => wedgeFin (fun μ => ∑ l : Fin r, M l j • genB b l μ)) =
      (M.det ^ q) • wedgeFin (fun j => wedgeFin (genB b j)) := fun b => by
      rw [wedgeFin_comm_grid _ (hcomb1 b), show (fun μ : Fin q => wedgeFin (fun j => ∑ l : Fin r, M
        l j • genB b l μ)) = fun μ => M.det • wedgeFin (fun j => genB b j μ) from funext fun μ =>
        wedgeFin_linComb_eq_det M _ (fun l => hdeg1 b l μ), wedgeFin_smul M.det, wedgeFin_comm_grid
        _ (hdeg1 b), smul_smul, smul_smul]
      exact congrArg (· • _) (by ring)
    have hS_barg : S (kmFockForm p q r) = (M.det ^ (2 * q)) • kmFockForm p q r := by
      have h1 : S (kmFockForm p q r) = wedgeFin (fun j => wedgeFockForm (wedgeFin (fun μ => ∑ l :
        Fin r, M l j • genB true l μ)) (wedgeFin (fun μ => ∑ l : Fin r, M l j • genB false l μ)))
        := by
        simp only [kmFockForm, kmColumnBlock, hS_fin, hw]
        exact congrArg wedgeFin (funext fun j => congrArg₂ wedgeFockForm (congrArg wedgeFin (funext
          (hS_gen true j))) (congrArg wedgeFin (funext (hS_gen false j))))
      have hd_w : ∀ {f : Fin q → FockForm p q r}, (∀ μ, HasTotalFormDeg p q r 1 (f μ)) →
        HasTotalFormDeg p q r q (wedgeFin f) := fun hf => by
        simpa using hasTotalFormDeg_wedgeFin (d := 1) hf
      rw [h1, wedgeFin_interleave _ _ (fun j => hd_w (hcomb1 true j)) (fun j => hd_w (hcomb1 false
        j)), hgrid true, hgrid false, wedgeFockForm_smul_left, wedgeFockForm_smul_right, smul_smul,
        smul_smul]
      change _ = (M.det ^ (2 * q)) • wedgeFin (fun j => wedgeFockForm (wedgeFin (genB true j))
        (wedgeFin (genB false j)))
      rw [wedgeFin_interleave _ _ (fun j => hd_w (hdeg1 true j)) (fun j => hd_w (hdeg1 false j)),
        smul_smul, two_mul, pow_add]
      exact congrArg (· • _) (by ring)
    have hMdet : M.det = unitaryDetInv u₂ := by
      simpa [M, unitaryDetInv, RingHom.mapMatrix_apply] using ((starRingEnd ℂ).map_det u₂.1).symm
    change ((u₁.1.det ^ p) * (u₂.1.det ^ q)) • S (kmFockForm p q r) = _
    rw [hS_barg, smul_smul, hMdet]
    refine congrArg (· • _) ?_
    rw [two_mul, pow_add, mul_assoc (u₁.1.det ^ p), ← mul_assoc (u₂.1.det ^ q), ← mul_pow,
      (unitaryDetInv_mul_laws u₂).1, one_pow, one_mul]
  have hdiag : ∀ u, u.1.det = star k.1.det → weilCompactAction p q r k u (kmFockForm p q r) =
    (k.1.det ^ (p + q)) • kmFockForm p q r := fun u hu => by
      rw [hmain k u, unitaryDetInv, hu, star_star, ← pow_add]
  exact ⟨hmain k₁ k₂, hdiag _ (by
      change (k.1.map star).det = star k.1.det
      simpa [RingHom.mapMatrix_apply] using ((starRingEnd ℂ).map_det k.1).symm),
    hdiag _ (show (star k.1).det = star k.1.det by rw [star_eq_conjTranspose, det_conjTranspose])⟩

/-! ### Kudla-Millson Theorem 5.2: `d`-closedness, equivariance, wedge law, and rapid decay -/
/-- Basepoint `U(1) ⊂ U(q)` cotangent isotropy action `(I_p, u I_q)` on `FockForm p q r`. -/
noncomputable def isotropyTorusAction (p q r : ℕ) (u : unitary ℂ) : FockForm p q r →ₗ[ℂ] FockForm p
    q r :=
  { toFun := fun Φ I =>
      ((star (u : ℂ)) ^ holSlotCount p q I * (u : ℂ) ^ antiHolSlotCount p q I) • Φ I,
    map_add' := fun Φ Ψ => funext fun I => smul_add _ (Φ I) (Ψ I),
    map_smul' := fun c Φ => funext fun I =>
      smul_comm ((star (u : ℂ)) ^ holSlotCount p q I * (u : ℂ) ^ antiHolSlotCount p q I) c (Φ I) }
@[simp] private theorem isotropyTorusAction_apply (p q r : ℕ) (u : unitary ℂ) (Φ : FockForm p q r)
    (I : Finset (Fin (p * q + p * q))) : isotropyTorusAction p q r u Φ I = ((star (u : ℂ)) ^
    holSlotCount p q I * (u : ℂ) ^ antiHolSlotCount p q I) • Φ I := rfl
/-- Central `K`-isotropy invariance of `kmFockForm p q r` under `(I_p, u I_q) ∈ U(p) × U(q)`. -/
theorem isotropyTorusAction_kmFockForm (p q r : ℕ) (u : unitary ℂ) : isotropyTorusAction p q r u
    (kmFockForm p q r) = kmFockForm p q r := funext fun I => if h0 : kmFockForm p q r I = 0 then by
    simp [h0] else by
    rw [isotropyTorusAction_apply, (hasFormBidegree_kmFockForm p q r I h0).1,
      (hasFormBidegree_kmFockForm p q r I h0).2, show (kmBidegree q r).holDeg = r * q from rfl, show
      (kmBidegree q r).antiHolDeg = r * q from rfl, ← mul_pow, (Unitary.mem_iff.mp u.2).1, one_pow,
      one_smul]
/-- Polarized Koszul-Maurer-Cartan horizontal differential on `FockForm p q r`. -/
noncomputable def koszulDolbeaultPart (p q r : ℕ) (b : Bool) : FockForm p q r →ₗ[ℂ] FockForm p q r
    :=
  let mulL (P) : FockForm p q r →ₗ[ℂ] FockForm p q r :=
    { toFun := fun Φ I => P * Φ I, map_add' := fun Φ Ψ => funext fun I => mul_add P (Φ I) (Ψ I),
      map_smul' := fun c Φ => funext fun I => mul_smul_comm c P (Φ I) }
  let wedgeL (ω) : FockForm p q r →ₗ[ℂ] FockForm p q r :=
    { toFun := wedgeFockForm ω,
      map_add' := fun Φ Ψ => funext fun K => (Finset.sum_congr rfl fun I _ => mul_add (C (koszulSign
        I (K \ I)) * ω I) (Φ (K \ I)) (Ψ (K \ I))).trans Finset.sum_add_distrib,
      map_smul' := fun c Φ => funext fun K => (Finset.sum_congr rfl fun I _ => mul_smul_comm c (C
        (koszulSign I (K \ I)) * ω I) (Φ (K \ I))).trans Finset.smul_sum.symm }
  ∑ μ : Fin q, ∑ j : Fin r, ((mulL (X ((Fin.natAdd p μ, j), !b))).comp (wedgeL (if b then fockHolGen
    p q r j μ else fockAntiHolGen p q r j μ)) - ∑ a : Fin p, (wedgeL (singleSlotForm p q r (if b
    then holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ) 1)).comp ((mulL (X
    ((Fin.castAdd q a, j), b)) + (mulL (C (2 * Real.pi : ℂ)⁻¹)).comp (mapFormPoly (pderiv
    ((Fin.castAdd q a, j), !b)).toLinearMap)).comp (mapFormPoly (pderiv ((Fin.natAdd p μ, j),
    b)).toLinearMap)))
/-- Holomorphic `(1, 0)` Koszul-Maurer-Cartan horizontal differential `∂` on `FockForm p q r`. -/
noncomputable def koszulDolbeaultHol (p q r : ℕ) : FockForm p q r →ₗ[ℂ] FockForm p q r :=
    koszulDolbeaultPart p q r true
/-- Anti-holomorphic `(0, 1)` Koszul-Maurer-Cartan horizontal differential `∂̄` on `FockForm`. -/
noncomputable def koszulDolbeaultAntiHol (p q r : ℕ) : FockForm p q r →ₗ[ℂ] FockForm p q r :=
    koszulDolbeaultPart p q r false
/-- Total horizontal Koszul exterior derivative `d = ∂ + ∂̄` on `FockForm p q r`. -/
noncomputable def koszulExtDeriv (p q r : ℕ) : FockForm p q r →ₗ[ℂ] FockForm p q r :=
    koszulDolbeaultHol p q r + koszulDolbeaultAntiHol p q r
/-- **Kudla-Millson Theorem 5.2(a)**: `kmFockForm` is closed under `∂`, `∂̄`, and `d = ∂ + ∂̄`. -/
theorem koszulExtDeriv_kmFockForm (p q r : ℕ) (b : Bool) : koszulDolbeaultPart p q r b (kmFockForm p
    q r) = 0 ∧ koszulDolbeaultHol p q r (kmFockForm p q r) = 0 ∧ koszulDolbeaultAntiHol p q r
    (kmFockForm p q r) = 0 ∧ koszulExtDeriv p q r (kmFockForm p q r) = 0 := by
  have hpderiv_neg : ∀ (b' : Bool) (μ : Fin q) (j : Fin r), mapFormPoly (pderiv ((Fin.natAdd p μ,
    j), b')).toLinearMap (kmFockForm p q r) = 0 := fun b' μ j => funext <| by
    set v := ((Fin.natAdd p μ, j), b')
    have hwedge : ∀ {Φ Ψ : FockForm p q r}, (∀ I, pderiv v (Φ I) = 0) → (∀ I, pderiv v (Ψ I) = 0) →
      ∀ K, pderiv v (wedgeFockForm Φ Ψ K) = 0 := fun hΦ hΨ K => (map_sum (pderiv v) _ _).trans
      (Finset.sum_eq_zero fun I _ => by rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, hΦ
        I, hΨ (K \ I), mul_zero, zero_mul, mul_zero, add_zero])
    have hfin : ∀ {m : ℕ} (f : Fin m → FockForm p q r), (∀ i I, pderiv v (f i I) = 0) → ∀ K, pderiv
      v (wedgeFin f K) = 0 := fun {m} =>
      Nat.rec (fun _ _ K => if hK : K = ∅ then by simp [wedgeFin, unitFockForm, hK]
          else by simp [wedgeFin, unitFockForm, hK])
        (fun _ ih f hf K => (congrArg (pderiv v) (congrFun (wedgeFin_succ f) K)).trans (hwedge (hf
          0) (ih (fun i => f i.succ) fun i => hf i.succ) K)) m
    have hgen : ∀ (b₀ : Bool) j' μ' K, pderiv v ((if b₀ then fockHolGen p q r j' μ' else
      fockAntiHolGen p q r j' μ') K) = 0 := fun b₀ j' μ' K => by
        rw [fockGen_ite, fockForm_sum_apply, map_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : ((Fin.castAdd q a, j'), b₀) ≠ v := fun heq => by
          have hv := congrArg (Fin.val ∘ Prod.fst ∘ Prod.fst) heq
          simp only [v, Function.comp_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
          have ha := a.isLt
          omega
        exact if hK : K = {if b₀ then holCotangentSlot p q a μ' else antiHolCotangentSlot p q a μ'}
          then by simp [singleSlotForm, hK, pderiv_X_of_ne hne]
          else by simp [singleSlotForm, hK]
    exact hfin (kmColumnBlock p q r) fun j' => hwedge (hfin (fockHolGen p q r j') (hgen true j'))
      (hfin (fockAntiHolGen p q r j') (hgen false j'))
  have hdeg_hol : ∀ j μ, HasTotalFormDeg p q r 1 (fockHolGen p q r j μ) := fun j μ =>
    hasTotalFormDeg_of_bidegree (hasFormBidegree_fockGen_ite p q r true j μ)
  have hdeg_anti : ∀ j μ, HasTotalFormDeg p q r 1 (fockAntiHolGen p q r j μ) := fun j μ =>
    hasTotalFormDeg_of_bidegree (hasFormBidegree_fockGen_ite p q r false j μ)
  have hdeg_blk : ∀ j, HasTotalFormDeg p q r (q + q) (kmColumnBlock p q r j) := fun j =>
    hasTotalFormDeg_wedgeFockForm (by simpa using hasTotalFormDeg_wedgeFin (d := 1) (hdeg_hol j))
      (by simpa using hasTotalFormDeg_wedgeFin (d := 1) (hdeg_anti j))
  have habsorb : ∀ (b' : Bool) (j : Fin r) (μ : Fin q), wedgeFockForm (if b' then fockHolGen p q r j
    μ else fockAntiHolGen p q r j μ) (kmFockForm p q r) = 0 := fun b' j μ =>
    Bool.rec (factor_wedgeFin_absorb (hdeg_anti j μ) (kmColumnBlock p q r) hdeg_blk j <| by
        rw [kmColumnBlock, ← (wedgeFockForm_unit_and_assoc _ _ _).2.2, wedgeFockForm_graded_comm
          (hdeg_anti j μ) (by simpa using hasTotalFormDeg_wedgeFin (d := 1) (hdeg_hol j)),
          wedgeFockForm_smul_left, (wedgeFockForm_unit_and_assoc _ _ _).2.2, mem_wedgeFin_absorb
          (fockAntiHolGen p q r j) (hdeg_anti j) μ, wedgeFockForm_lin.2.1, smul_zero])
      (factor_wedgeFin_absorb (hdeg_hol j μ) (kmColumnBlock p q r) hdeg_blk j <| by
        rw [kmColumnBlock, ← (wedgeFockForm_unit_and_assoc _ _ _).2.2, mem_wedgeFin_absorb
          (fockHolGen p q r j) (hdeg_hol j) μ, wedgeFockForm_lin.1]) b'
  have hpart0 : ∀ b' : Bool, koszulDolbeaultPart p q r b' (kmFockForm p q r) = 0 := fun b' => by
    simp only [koszulDolbeaultPart, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      hpderiv_neg, map_zero, Finset.sum_const_zero, sub_zero]
    exact Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun j _ => funext fun I =>
      show X ((Fin.natAdd p μ, j), !b') * wedgeFockForm (if b' then fockHolGen p q r j μ else
        fockAntiHolGen p q r j μ) (kmFockForm p q r) I = 0 by rw [habsorb b' j μ,
          fockForm_zero_apply, mul_zero]
  exact ⟨hpart0 b, hpart0 true, hpart0 false, by
    rw [koszulExtDeriv, koszulDolbeaultHol, koszulDolbeaultAntiHol, LinearMap.add_apply, hpart0
      true, hpart0 false, add_zero]⟩
/-- Evaluated Kudla-Millson Schwartz differential form `φ_{KM, r}(g, x)` on `D_{p, q} × V^r`. -/
noncomputable def kmSchwartzForm (p q r : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (x : Matrix
    (Fin (p + q)) (Fin r) ℂ) : GrassmannForm p q := fun I => (gaussianZero p q r g x : ℂ) * eval
    (fun v => if v.2 then star ((unitaryPQInv p q g * x) v.1.1 v.1.2) else (unitaryPQInv p q g * x)
    v.1.1 v.1.2) (kmFockForm p q r I)
/-- **Kudla-Millson Theorem 5.2(b)**: `U(p, q)` left-pullback equivariance. -/
theorem kmSchwartzForm_equivariant {p q r : ℕ} {h g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hh :
    IsUnitaryPQ p q h) (hg : IsUnitaryPQ p q g) (x : Matrix (Fin (p + q)) (Fin r) ℂ) :
    (kmSchwartzForm p q r (h * g) x : GrassmannForm p q) = kmSchwartzForm p q r g (unitaryPQInv p q
    h * x) :=
  funext fun _ => by simp only [kmSchwartzForm, (gaussianZero_properties hh hg x).2.2.2,
    unitaryPQInv_mul p q h g, Matrix.mul_assoc]
/-- Genus-embedding variable inclusion `Fin r₀ → Fin r'` on `FockForm`. -/
noncomputable def pullbackGenus (p q : ℕ) {r₀ r' : ℕ} (emb : Fin r₀ → Fin r') : FockForm p q r₀
    →ₗ[ℂ] FockForm p q r' := mapFormPoly (rename (fun v => ((v.1.1, emb v.1.2), v.2))).toLinearMap
/-- Horizontal matrix concatenation `[x₁ | x₂] ∈ M_{(p + q) × (r₁ + r₂)}(ℂ)`. -/
def concatGenusCols {p q r₁ r₂ : ℕ} (x₁ : Matrix (Fin (p + q)) (Fin r₁) ℂ) (x₂ : Matrix (Fin (p +
    q)) (Fin r₂) ℂ) : Matrix (Fin (p + q)) (Fin (r₁ + r₂)) ℂ := fun i => Fin.append (x₁ i) (x₂ i)
/-- **Kudla-Millson Theorem 5.2(c)**: genus cup/wedge multiplicativity across `r₁ + r₂`. -/
theorem kmSchwartzForm_wedge_genus (p q r₁ r₂ : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (x₁ :
    Matrix (Fin (p + q)) (Fin r₁) ℂ) (x₂ : Matrix (Fin (p + q)) (Fin r₂) ℂ) : kmFockForm p q (r₁ +
    r₂) = wedgeFockForm (pullbackGenus p q (Fin.castAdd r₂) (kmFockForm p q r₁)) (pullbackGenus p q
    (Fin.natAdd r₁) (kmFockForm p q r₂)) ∧ kmSchwartzForm p q (r₁ + r₂) g (concatGenusCols x₁ x₂) =
    wedgeGrassmann (kmSchwartzForm p q r₁ g x₁) (kmSchwartzForm p q r₂ g x₂) := by
  have hren_blk : ∀ {r₀ : ℕ} (emb : Fin r₀ → Fin (r₁ + r₂)), pullbackGenus p q emb (kmFockForm p q
    r₀) = wedgeFin (fun j => kmColumnBlock p q (r₁ + r₂) (emb j)) := fun {r₀} emb => by
    obtain ⟨hw, hfin⟩ := mapFormAlg_wedge (rename (fun v : (Fin (p + q) × Fin r₀) × Bool => ((v.1.1,
      emb v.1.2), v.2)))
    have hone : ∀ (b : Bool) j μ, pullbackGenus p q emb (if b then fockHolGen p q r₀ j μ else
      fockAntiHolGen p q r₀ j μ) = if b then fockHolGen p q (r₁ + r₂) (emb j) μ else fockAntiHolGen
      p q (r₁ + r₂) (emb j) μ := fun b j μ => by
        rw [fockGen_ite, fockGen_ite, map_sum]
        exact Finset.sum_congr rfl fun a _ => funext fun I =>
          if hI : I = {if b then holCotangentSlot p q a μ else antiHolCotangentSlot p q a μ}
          then by simp [pullbackGenus, singleSlotForm, hI]
          else by simp [pullbackGenus, singleSlotForm, hI]
    simp only [pullbackGenus, kmFockForm, kmColumnBlock, hfin, hw]
    exact congrArg wedgeFin (funext fun j => congrArg₂ wedgeFockForm (congrArg wedgeFin (funext
      (hone true j))) (congrArg wedgeFin (funext (hone false j))))
  have hlist : ∀ L₁ L₂ : List (FockForm p q (r₁ + r₂)), (L₁ ++ L₂).foldr wedgeFockForm (unitFockForm
    p q (r₁ + r₂)) = wedgeFockForm (L₁.foldr wedgeFockForm (unitFockForm p q (r₁ + r₂))) (L₂.foldr
    wedgeFockForm (unitFockForm p q (r₁ + r₂))) := fun L₁ =>
    List.rec (fun _ => (wedgeFockForm_unit_and_assoc _ 0 0).1.symm) (fun _ _ ih _
      => by simp [ih, (wedgeFockForm_unit_and_assoc _ _ _).2.2]) L₁
  have hfock : kmFockForm p q (r₁ + r₂) = wedgeFockForm (pullbackGenus p q (Fin.castAdd r₂)
    (kmFockForm p q r₁)) (pullbackGenus p q (Fin.natAdd r₁) (kmFockForm p q r₂)) := by
    rw [hren_blk, hren_blk, wedgeFin, wedgeFin, ← hlist, ← List.ofFn_fin_append,
      Fin.append_castAdd_natAdd, kmFockForm, wedgeFin]
  set y₁ := unitaryPQInv p q g * x₁
  set y₂ := unitaryPQInv p q g * x₂
  set yc := concatGenusCols y₁ y₂
  have hmul_col : unitaryPQInv p q g * concatGenusCols x₁ x₂ = yc := Matrix.ext fun _ =>
    Fin.addCases (fun _ => (by simp [Matrix.mul_apply, concatGenusCols, yc, y₁])) fun _ =>
      (by simp [Matrix.mul_apply, concatGenusCols, yc, y₂])
  have hgauss : gaussianZero p q (r₁ + r₂) g (concatGenusCols x₁ x₂) = gaussianZero p q r₁ g x₁ *
    gaussianZero p q r₂ g x₂ := by simp only [gaussianZero, trace_majorantGram_re, hmul_col, yc, y₁,
    y₂, Fin.sum_univ_add, concatGenusCols, Fin.append_left, Fin.append_right, mul_add, Real.exp_add]
  have hev_emb : ∀ {r₀} (emb : Fin r₀ → Fin (r₁ + r₂)) (y₀ : Matrix (Fin (p + q)) (Fin r₀) ℂ), (∀ i
    j, yc i (emb j) = y₀ i j) → ∀ Φ I, eval (fun v => if v.2 then star (yc v.1.1 v.1.2) else yc
    v.1.1 v.1.2) (pullbackGenus p q emb Φ I) = eval (fun v => if v.2 then star (y₀ v.1.1 v.1.2) else
    y₀ v.1.1 v.1.2) (Φ I) := fun _ _ hy Φ I => (eval_rename _ _ (Φ I)).trans (congrArg (eval · (Φ
    I)) (funext fun v => by simp [Function.comp_apply, hy]))
  refine ⟨hfock, funext fun K => ?_⟩
  simp only [kmSchwartzForm, hfock, hgauss, Complex.ofReal_mul, wedgeFockForm, wedgeGrassmann,
    map_sum, map_mul, eval_C, Finset.mul_sum, hmul_col]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hev_emb (Fin.castAdd r₂) y₁ (fun _ _ => by simp [yc, concatGenusCols]), hev_emb (Fin.natAdd
    r₁) y₂ (fun _ _ => by simp [yc, concatGenusCols])]
  ring
/-- **Kudla-Millson Theorem 5.2(d)**: Gaussian decay and `Summable` lattice theta convergence. -/
theorem summable_kmSchwartzForm_lattice {p q r : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hg :
    IsUnitaryPQ p q g) {y₀ : ℝ} (hy₀ : 0 < y₀) (I : Finset (Fin (p * q + p * q))) : (∃ K : ℝ, 0 ≤ K
    ∧ ∀ x : Matrix (Fin (p + q)) (Fin r) ℂ, ‖kmSchwartzForm p q r g x I‖ ≤ K * Real.exp (-(Real.pi /
    2) * (Matrix.trace (majorantGram p q r g x x)).re)) ∧ Summable (fun n : Matrix (Fin (p + q))
    (Fin r) ℤ =>
        ‖kmSchwartzForm p q r g ((y₀ : ℂ) • n.map Int.cast) I‖) := by
  set P := kmFockForm p q r I
  set D := P.totalDegree
  let K : ℝ := (∑ m ∈ P.support, ‖P.coeff m‖) * ((D.factorial : ℝ) * Real.exp (Real.pi / 2))
  have hK_nn : 0 ≤ K := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hdecay : ∀ x, ‖kmSchwartzForm p q r g x I‖ ≤ K * Real.exp (-(Real.pi / 2) * (majorantGram p q
    r g x x).trace.re) := fun x => by
    set y := unitaryPQInv p q g * x
    set T := (majorantGram p q r g x x).trace.re
    have hT_nn : 0 ≤ T := (trace_majorantGram_posDef hg x).1
    let assignY (v : (Fin (p + q) × Fin r) × Bool) : ℂ := if v.2 then star (y v.1.1 v.1.2) else y
      v.1.1 v.1.2
    have hcoord_le : ∀ v, ‖assignY v‖ ≤ 1 + T := fun ⟨⟨i, j⟩, b⟩ => by
      have hsq_le : ‖y i j‖ ^ 2 ≤ T := by
        rw [← Complex.normSq_eq_norm_sq, show T = _ from trace_majorantGram_re p q r g x]
        exact (Finset.single_le_sum (fun i' _ => Complex.normSq_nonneg (y i' j)) (Finset.mem_univ
          i)).trans (Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun i' _ =>
          Complex.normSq_nonneg (y i' j')) (Finset.mem_univ j))
      rw [show ‖assignY ((i, j), b)‖ = ‖y i j‖ from Bool.rec rfl (norm_star (y i j)) b]
      nlinarith [norm_nonneg (y i j), sq_nonneg (‖y i j‖ - 1)]
    have heval_le : ‖eval assignY P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * (1 + T) ^ D := by
      rw [eval_eq', Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left ((norm_prod _ _).le.trans ?_) (norm_nonneg _)))
      simp_rw [norm_pow]
      have hp1 : ∀ s : Finset _, (∏ v ∈ s, ‖assignY v‖ ^ m v) ≤ ∏ v ∈ s, (1 + T) ^ m v := by
        classical
        exact fun s => Finset.induction_on s (by simp) fun v s hv ih => by
          rw [Finset.prod_insert hv, Finset.prod_insert hv]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hcoord_le v) _) ih (Finset.prod_nonneg
            fun _ _ => pow_nonneg (norm_nonneg _) _) (by positivity)
      refine (hp1 Finset.univ).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, (Finset.sum_subset (Finset.subset_univ _) fun _ _ hv
        => by simpa using hv : ∑ v ∈ m.support, m v = ∑ v, m v).symm]
      exact pow_le_pow_right₀ (by linarith) (le_totalDegree hm)
    have hexp_dom : (1 + T) ^ D ≤ (D.factorial : ℝ) * Real.exp ((Real.pi / 2) * (1 + T)) := by
      have hpow := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos D) : (0 : ℝ) < _)).mp
        (Real.pow_div_factorial_le_exp (x := (Real.pi / 2) * (1 + T)) (by positivity) D)
      exact (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith)
        (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi / 2)) D).trans (by linarith)
    rw [kmSchwartzForm, norm_mul, Complex.norm_real, gaussianZero, Real.norm_of_nonneg (Real.exp_pos
      _).le]
    refine (mul_le_mul_of_nonneg_left (heval_le.trans (mul_le_mul_of_nonneg_left hexp_dom
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [K]
    change Real.exp (-Real.pi * T) * _ = _ * Real.exp (-(Real.pi / 2) * T)
    rw [show (Real.pi / 2) * (1 + T) = Real.pi / 2 + (Real.pi / 2) * T by ring, Real.exp_add]
    have hc : Real.exp (-Real.pi * T) * Real.exp ((Real.pi / 2) * T) = Real.exp (-(Real.pi / 2) * T)
      := (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
    linear_combination ((∑ m ∈ P.support, ‖P.coeff m‖) * (↑D.factorial * Real.exp (Real.pi / 2))) *
      hc
  refine ⟨⟨K, hK_nn, hdecay⟩, ?_⟩
  let G : ℝ := 1 + ∑ i₀, ∑ k, ‖g i₀ k‖ ^ 2
  have hrayleigh : ∀ z : Matrix (Fin (p + q)) (Fin r) ℂ, ∑ i₀, ∑ j₀, ‖z i₀ j₀‖ ^ 2 ≤ G *
    (majorantGram p q r g z z).trace.re := fun z => by
    set w := unitaryPQInv p q g * z
    have hzw : g * w = z := by
      rw [← Matrix.mul_assoc, (unitaryPQInv_mul_laws hg hg).2.1, Matrix.one_mul]
    refine (Finset.sum_le_sum fun i₀ _ => Finset.sum_le_sum fun j₀ _ =>
      (pow_le_pow_left₀ (norm_nonneg _) ((show z i₀ j₀ = ∑ k, g i₀ k * w k j₀ from hzw ▸ rfl) ▸
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)).trans ?_
    rw [show (∑ i₀, ∑ j₀, ((∑ k, ‖g i₀ k‖ ^ 2) * ∑ k, ‖w k j₀‖ ^ 2)) = (∑ i₀, ∑ k, ‖g i₀ k‖ ^ 2) *
      (majorantGram p q r g z z).trace.re by
        rw [trace_majorantGram_re, Finset.sum_mul]
        simp_rw [Complex.normSq_eq_norm_sq]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm]
    exact mul_le_mul_of_nonneg_right (by simp only [G, le_add_iff_nonneg_left, zero_le_one])
      (trace_majorantGram_posDef hg z).1
  set c₀ : ℝ := y₀ ^ 2 / (2 * G)
  have h1d : Summable (fun m : ℤ => Real.exp (-Real.pi * (c₀ * (m : ℝ) ^ 2))) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 (by positivity : 0 < c₀) 0
  have hfin_prod : ∀ {α : Type} {f : α → ℝ}, (∀ a, 0 ≤ f a) → Summable f → ∀ M : ℕ, Summable (fun v
    : Fin M → α => ∏ idx : Fin M, f (v idx)) := fun {α f} hf0 hf =>
    Nat.rec ⟨_, hasSum_fintype _⟩ fun M ih => (Equiv.summable_iff
      (Fin.consEquiv (fun _ : Fin (M + 1) => α))).mp (by
        convert hf.mul_of_nonneg ih hf0 (fun _ => Finset.prod_nonneg fun _ _ => hf0 _) using 1
        exact funext fun _ => by simp [Fin.prod_univ_succ])
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hdecay _).trans
    (mul_le_mul_of_nonneg_left ?_ hK_nn)) ((hfin_prod (fun _ => Finset.prod_nonneg fun _ _ =>
      (Real.exp_pos _).le) (hfin_prod (fun _ => (Real.exp_pos _).le) h1d r) (p + q)).mul_left K)
  set zn : Matrix (Fin (p + q)) (Fin r) ℂ := (y₀ : ℂ) • n.map Int.cast
  have hterm : ∀ i₀ j₀, -Real.pi * (c₀ * (n i₀ j₀ : ℝ) ^ 2) = -(Real.pi / (2 * G)) * ‖zn i₀ j₀‖ ^ 2
    := fun i₀ j₀ => by
    rw [show ‖zn i₀ j₀‖ ^ 2 = y₀ ^ 2 * (n i₀ j₀ : ℝ) ^ 2 by
      simp only [zn, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hy₀.le, Complex.norm_intCast, mul_pow, sq_abs],
      show c₀ = y₀ ^ 2 / (2 * G) from rfl]
    ring
  simp_rw [← Real.exp_sum, hterm, ← Finset.mul_sum, neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (by
    simpa only [show (Real.pi / (2 * G)) * (G * (majorantGram p q r g zn zn).trace.re) = (Real.pi /
      2) * (majorantGram p q r g zn zn).trace.re by field_simp [(by positivity : 0 < G).ne']] using
      mul_le_mul_of_nonneg_left (hrayleigh zn) (by positivity : 0 ≤ Real.pi / (2 * G))))
/-- Submodule of `d`-closed cocycles in Hodge bidegree `b`. -/
noncomputable def cocycleSubmodule (p q r : ℕ) (b : HodgeBidegree) : Submodule ℂ (FockForm p q r) :=
  LinearMap.ker (LinearMap.pi fun J : {I : Finset (Fin (p * q + p * q)) //
      ¬ (holSlotCount p q I = b.holDeg ∧ antiHolSlotCount p q I = b.antiHolDeg)} =>
    LinearMap.proj (R := ℂ) J.1) ⊓ LinearMap.ker (koszulExtDeriv p q r)
/-- Bigraded Koszul equivariant cohomology space `H^{b}(D_{p, q}, S(V^r))`. -/
def EquivariantCohomology (p q r : ℕ) (b : HodgeBidegree) : Type := (cocycleSubmodule p q r b) ⧸
    (LinearMap.range (koszulExtDeriv p q r)).comap (cocycleSubmodule p q r b).subtype
/-- Additive commutative group structure on `EquivariantCohomology`. -/
noncomputable scoped instance instAddCommGroupEquivariantCohomology (p q r : ℕ) (b : HodgeBidegree)
    : AddCommGroup (EquivariantCohomology p q r b) := Submodule.Quotient.addCommGroup _
/-- `ℂ`-module structure on `EquivariantCohomology`. -/
noncomputable scoped instance instModuleEquivariantCohomology (p q r : ℕ) (b : HodgeBidegree) :
    Module ℂ (EquivariantCohomology p q r b) := Submodule.Quotient.module _
/-- Canonical Kudla-Millson cocycle element in `cocycleSubmodule p q r (kmBidegree q r)`. -/
noncomputable def kmCocycle (p q r : ℕ) : cocycleSubmodule p q r (kmBidegree q r) := ⟨kmFockForm p q
    r, ⟨LinearMap.mem_ker.mpr (funext fun ⟨I, hI⟩ =>
    by_contra fun hne => hI (hasFormBidegree_kmFockForm p q r I hne)),
    LinearMap.mem_ker.mpr (koszulExtDeriv_kmFockForm p q r true).2.2.2⟩⟩
/-- Cohomology class `[φ_{KM, r}] ∈ H^{r * q, r * q}`. -/
noncomputable def kmCohomologyClass (p q r : ℕ) : EquivariantCohomology p q r (kmBidegree q r) :=
    Submodule.Quotient.mk (kmCocycle p q r)
/-- **Kudla-Millson Theorem 5.2(e)**: `[φ_{KM, r}]` is invariant under `d`-exact coboundaries. -/
theorem kmCohomologyClass_add_coboundary (p q r : ℕ) (η : FockForm p q r) (hdb : koszulExtDeriv p q
    r η ∈ cocycleSubmodule p q r (kmBidegree q r)) : (Submodule.Quotient.mk (kmCocycle p q r +
    ⟨koszulExtDeriv p q r η, hdb⟩) : EquivariantCohomology p q r (kmBidegree q r)) =
    kmCohomologyClass p q r := by
  dsimp only [EquivariantCohomology, kmCohomologyClass]
  exact (Submodule.Quotient.eq _).mpr (by simp)

/-! ### Sharpness counterexamples -/
private theorem diagonal_mem_unitaryGroup {r : ℕ} {f : Fin r → ℂ} (hf : ∀ i, f i * star (f i) = 1) :
    Matrix.diagonal f ∈ unitaryGroup (Fin r) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  exact (congrArg diagonal (funext hf)).trans diagonal_one
private theorem exists_unitary_pow_ne {A B : ℕ} (hne : A ≠ B) : ∃ ζ : unitary ℂ, (ζ : ℂ) ^ A ≠ (ζ :
    ℂ) ^ B ∧ star (ζ : ℂ) * (ζ : ℂ) = 1 ∧ (ζ : ℂ) * star (ζ : ℂ) = 1 := by
  have hw : ∀ {X Y : ℕ}, Y < X → ∃ ζ : unitary ℂ, (ζ : ℂ) ^ X ≠ (ζ : ℂ) ^ Y := fun {X Y} hYX => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hYX
    set D : ℕ := k + 1
    set θ : ℝ := Real.pi / (2 * D)
    let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hst : star z = Complex.exp (-Complex.I * (θ : ℂ)) := by
      simpa [Complex.star_def, Complex.conj_ofReal] using (Complex.exp_conj (Complex.I * (θ :
        ℂ))).symm
    have hu1 : star z * z = 1 := by
      rw [hst, ← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * θ = 0 by ring,
        Complex.exp_zero]
    have hu2 : z * star z = 1 := mul_comm (star z) z ▸ hu1
    refine ⟨⟨z, Unitary.mem_iff.mpr ⟨hu1, hu2⟩⟩, fun heq => ?_⟩
    change z ^ (Y + D) = z ^ Y at heq
    have h1 : z ^ D = 1 := by rw [← mul_one (z ^ D), ← one_pow Y, ← hu2, mul_pow, ← mul_assoc, ←
      pow_add, add_comm D Y, heq, ← mul_pow, hu2, one_pow]
    have harg : (D : ℂ) * (Complex.I * (θ : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast [θ]
      field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : (D : ℂ) ≠ 0)]
    rw [← Complex.exp_nat_mul, harg, Complex.exp_pi_div_two_mul_I] at h1
    norm_num [Complex.ext_iff] at h1
  obtain ⟨ζ, hζ⟩ := (lt_or_gt_of_ne hne).elim (fun h => (hw h).elim fun ζ h1 => ⟨ζ, h1.symm⟩) hw
  exact ⟨ζ, hζ, Unitary.mem_iff.mp ζ.2⟩
/-- **Sharpness 1**: for `1 ≤ q` and `1 ≤ r`, `unitFockForm p q r` fails the KM weight. -/
theorem gaussianZero_fails_km_weight {p q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) : ∃ k₁ k₂ : unitaryGroup
    (Fin r) ℂ, weilCompactAction p q r k₁ k₂ (unitFockForm p q r) ≠ ((k₁.1.det ^ p) * (unitaryDetInv
    k₂ ^ q)) • unitFockForm p q r := by
  obtain ⟨ζ, hne, hu1, hu2⟩ := exists_unitary_pow_ne (by omega : 2 * q ≠ 0)
  let k₂Mat := Matrix.diagonal (fun i : Fin r => if i.val = 0 then (ζ : ℂ) else 1)
  have hk₂_mem : k₂Mat ∈ unitaryGroup (Fin r) ℂ := diagonal_mem_unitaryGroup fun i => if hi : i.val
    = 0
      then by simpa only [hi, ↓reduceIte] using hu2 else by simp [hi]
  refine ⟨1, ⟨k₂Mat, hk₂_mem⟩, fun heq => hne ?_⟩
  have hdet : k₂Mat.det = (ζ : ℂ) := by
    rw [det_diagonal, Finset.prod_eq_single ⟨0, hr⟩ (fun i _ hi
      => by simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]) fun h => absurd (Finset.mem_univ _)
      h]
    simp
  have hvac := (weilCompactAction_group_and_vacuum p q r 1 1 ⟨k₂Mat, hk₂_mem⟩ 1).2.2
  rw [heq] at hvac
  have h0 := congrArg (eval 0) (congrFun hvac ∅)
  simp only [fockForm_smul_apply, unitFockForm, ↓reduceIte, Submonoid.coe_one, det_one, one_pow,
    one_mul, unitaryDetInv, hdet, Algebra.smul_def, mul_one, ← C_eq_algebraMap, eval_C] at h0
  exact (by rw [two_mul, pow_add] : (ζ : ℂ) ^ (2 * q) = (ζ : ℂ) ^ q * (ζ : ℂ) ^ q).trans ((congrArg
    (· * (ζ : ℂ) ^ q) h0.symm).trans (by rw [← mul_pow, hu1, one_pow, pow_zero]))
/-- **Sharpness 2**: for `1 ≤ p, 1 ≤ q, 1 ≤ r`, `unitFockForm p q r` is NOT `d`-closed. -/
theorem gaussianZero_not_koszulClosed {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    koszulExtDeriv p q r (unitFockForm p q r) ≠ 0 := fun hzero => by
  let a₀ : Fin p := ⟨0, hp⟩
  let μ₀ : Fin q := ⟨0, hq⟩
  let s₀ := holCotangentSlot p q a₀ μ₀
  have hp0 : ∀ b μ j, mapFormPoly (pderiv ((Fin.natAdd p μ, j), b)).toLinearMap (unitFockForm p q r)
    = 0 := fun _ _ _ => funext fun K =>
    if hK : K = ∅ then by simp [unitFockForm, hK] else by simp [unitFockForm, hK]
  have hpart : ∀ (b : Bool) I, koszulDolbeaultPart p q r b (unitFockForm p q r) I = ∑ μ : Fin q, ∑ j
    : Fin r, X ((Fin.natAdd p μ, j), !b) * (if b then fockHolGen p q r j μ else fockAntiHolGen p q r
    j μ) I := fun b I => by
    simp only [koszulDolbeaultPart, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      hp0, map_zero, Finset.sum_const_zero, sub_zero, fockForm_sum_apply]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (congrFun (wedgeFockForm_unit_and_assoc _ 0 0).2.1 I)
  have hanti : koszulDolbeaultAntiHol p q r (unitFockForm p q r) {s₀} = 0 := by
    rw [koszulDolbeaultAntiHol, hpart]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, fockAntiHolGen, fockForm_sum_apply, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : {s₀} ≠ {antiHolCotangentSlot p q a μ} := fun heq => by
      have hv := congrArg Fin.val (Finset.singleton_injective heq)
      simp only [s₀, holCotangentSlot, antiHolCotangentSlot, Fin.val_castAdd, Fin.val_natAdd] at hv
      have hlt := (finProdFinEquiv (a₀, μ₀)).isLt
      omega
    simp [singleSlotForm, hne]
  have hinj_hol : ∀ {a μ}, ({s₀} : Finset _) = {holCotangentSlot p q a μ} → (a₀, μ₀) = (a, μ) := fun
    h => finProdFinEquiv.injective (Fin.castAdd_inj.mp (Finset.singleton_injective h))
  have hhol : eval (fun _ => (1 : ℂ)) (koszulDolbeaultHol p q r (unitFockForm p q r) {s₀}) = (r : ℂ)
    * (2 * Real.pi : ℂ) := by
    rw [koszulDolbeaultHol, hpart]
    simp only [Bool.not_true, ↓reduceIte, map_sum, map_mul, eval_X, one_mul]
    rw [Finset.sum_eq_single μ₀]
    · simp only [fockHolGen, fockForm_sum_apply, map_sum]
      have hinner : ∀ j : Fin r, (∑ a : Fin p, eval (fun _ => (1 : ℂ)) (singleSlotForm p q r
        (holCotangentSlot p q a μ₀) (C (2 * Real.pi : ℂ) * X ((Fin.castAdd q a, j), true)) {s₀})) =
        (2 * Real.pi : ℂ) := fun j => (Finset.sum_eq_single a₀
          (fun a _ ha => by simp [singleSlotForm, show {s₀} ≠ {holCotangentSlot p q a μ₀} from
            fun heq => ha (congrArg Prod.fst (hinj_hol heq)).symm])
          (fun h => absurd (Finset.mem_univ _) h)).trans (by simp [singleSlotForm, s₀])
      rw [Finset.sum_congr rfl fun j _ => hinner j]
      simp
    · refine fun μ _ hμ => Finset.sum_eq_zero fun j _ => ?_
      simp only [fockHolGen, fockForm_sum_apply, map_sum]
      exact Finset.sum_eq_zero fun a _ => by simp [singleSlotForm, show {s₀} ≠
        {holCotangentSlot p q a μ} from fun heq => hμ (congrArg Prod.snd (hinj_hol heq)).symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  have htot := congrArg (eval (fun _ => (1 : ℂ))) (congrFun hzero {s₀})
  rw [koszulExtDeriv, LinearMap.add_apply, fockForm_add_apply, hanti, add_zero, hhol,
    fockForm_zero_apply, map_zero] at htot
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') htot
/-- **Sharpness 3**: `K`-invariant positive-slice KM-weight forms vanish when `b ≠ kmBidegree`. -/
theorem mismatched_bidegree_thom_obstruction {p q r : ℕ} {b : HodgeBidegree} (hb_ne : b ≠ kmBidegree
    q r) (Φ : FockForm p q r) (hb : HasFormBidegree p q r b Φ) (hK : ∀ u : unitary ℂ,
    isotropyTorusAction p q r u Φ = Φ) (hpos : ∀ I m, (Φ I).coeff m ≠ 0 → (∀ v ∈ m.support,
    v.1.1.val < p) ∧ (m.sum fun _ e => e) = b.totalDeg) (hKM : ∀ k₁ k₂ : unitaryGroup (Fin r) ℂ,
    weilCompactAction p q r k₁ k₂ Φ = ((k₁.1.det ^ p) * (unitaryDetInv k₂ ^ q)) • Φ) : Φ = 0 := by
  refine funext fun I => by_contra fun hI => ?_
  by_cases hab : b.holDeg = b.antiHolDeg
  · obtain ⟨ζ, hne, hu1, hu2⟩ := exists_unitary_pow_ne (fun h : 2 * (r * q) = 2 * b.holDeg => hb_ne
      (HodgeBidegree.ext (show b.holDeg = r * q by omega) (show b.antiHolDeg = r * q by omega)))
    let k₂ : unitaryGroup (Fin r) ℂ := ⟨Matrix.diagonal (fun _ : Fin r => (ζ : ℂ)),
      diagonal_mem_unitaryGroup fun _ => hu2⟩
    set R := MvPolynomial ((Fin (p + q) × Fin r) × Bool) ℂ
    set substK : (Fin (p + q) × Fin r) × Bool → R := fun v => ∑ l : Fin r,
      C ((if v.1.1.val < p then k₂.1.map (starRingEnd ℂ) else 1) l v.1.2) * X ((v.1.1, l), v.2)
    have hhom : aeval substK (Φ I) = (star (ζ : ℂ) ^ b.totalDeg) • (Φ I) := by
      have hf : ∀ v, v.1.1.val < p → substK v = C (star (ζ : ℂ)) * X v := fun v hv => by
        simp only [substK, hv, ↓reduceIte]
        exact (Finset.sum_eq_single v.1.2 (fun _ _ hl => by simp [k₂, diagonal_apply_ne _ hl]) (fun
          h => absurd (Finset.mem_univ _) h)).trans (by simp [k₂])
      rw [as_sum (Φ I), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm_pos, hm_deg⟩ := hpos I m (mem_support_iff.mp hm)
      have hv_pow : ∀ v ∈ m.support, aeval substK ((X v : R) ^ m v) = (C (star (ζ : ℂ) ^ m v) : R) *
        (X v : R) ^ m v := fun v hv => by
        rw [map_pow, aeval_X, hf v (hm_pos v hv), mul_pow, ← (C : ℂ →+* R).map_pow]
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod, Finset.prod_congr rfl hv_pow,
        Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, show ∑ v ∈ m.support, m v =
        b.totalDeg from hm_deg]
      simp only [Algebra.smul_def, C_eq_algebraMap]
      ring
    have hact := congrFun (hKM 1 k₂) I
    simp only [weilCompactAction, LinearMap.smul_apply, fockForm_smul_apply, mapFormPoly_apply,
      AlgHom.toLinearMap_apply, Submonoid.coe_one, det_one, one_pow, one_mul, unitaryDetInv, show
      k₂.1.det = (ζ : ℂ) ^ r by simp [k₂], star_pow, ← pow_mul] at hact
    change ((ζ : ℂ) ^ (r * q)) • aeval substK (Φ I) = _ at hact
    rw [hhom, smul_smul] at hact
    have hscal_eq : (ζ : ℂ) ^ (r * q) * star (ζ : ℂ) ^ (2 * b.holDeg) = star (ζ : ℂ) ^ (r * q) := by
      rw [show b.totalDeg = 2 * b.holDeg by rw [HodgeBidegree.totalDeg, ← hab, two_mul]] at hact
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hact, sub_self] : (_ - _) • (Φ I) =
        0)).resolve_right hI)
    exact hne <| (by rw [mul_assoc ((ζ : ℂ) ^ (r * q)), ← mul_pow, hu1, one_pow, mul_one, two_mul,
      pow_add] : (ζ : ℂ) ^ (2 * (r * q)) = (((ζ : ℂ) ^ (r * q) * star (ζ : ℂ) ^ (2 * b.holDeg)) * (ζ
        : ℂ) ^ (2 * b.holDeg)) * (ζ : ℂ) ^ (r * q)).trans
      (by rw [hscal_eq, mul_right_comm, ← mul_pow, hu1, one_pow, one_mul])
  · obtain ⟨ζ, hne, _, hu2⟩ := exists_unitary_pow_ne hab
    have htor := congrFun (hK ζ) I
    rw [isotropyTorusAction_apply, (hb I hI).1, (hb I hI).2] at htor
    have hscal1 : star (ζ : ℂ) ^ b.holDeg * (ζ : ℂ) ^ b.antiHolDeg = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, htor, sub_self] : (star (ζ : ℂ) ^ b.holDeg * (ζ
      : ℂ) ^ b.antiHolDeg - 1) • Φ I = 0)).resolve_right hI)
    exact hne.symm (by rw [← one_mul ((ζ : ℂ) ^ b.antiHolDeg), ← one_pow b.holDeg, ← hu2,
      mul_pow, mul_assoc, hscal1, mul_one])

/-! ### Higher-rank Kudla-Millson frames and concrete ground realizations -/
/-- Pure-parameter Kudla-Millson signature-`(p, q)` genus-`r` realization frame. -/
structure KudlaMillsonFrame (p q r : ℕ) where
  /-- Underlying Hermitian signature-`(p, q)` domain frame. -/
  domainFrame : HermitianSignatureFrame p q
  /-- Block-diagonal compact pair matrix in `M_{2r}(ℂ)` encoding `(k₁, k₂) ∈ U(r) × U(r)`. -/
  compactPairMat : Matrix (Fin (r + r)) (Fin (r + r)) ℂ
  /-- Non-degenerate vector tuple in `ℂ^{(p + q) * r}`. -/
  sampleTuple : Fin ((p + q) * r) → ℂ
  /-- Assigned Hodge bidegree. -/
  bidegree : HodgeBidegree
/-- Admissibility predicate for `KudlaMillsonFrame p q r`. -/
def IsAdmissibleKMFrame (p q r : ℕ) (K : KudlaMillsonFrame p q r) : Prop :=
    IsAdmissibleSignatureFrame p q K.domainFrame ∧ K.bidegree = kmBidegree q r ∧ K.compactPairMatᴴ *
    K.compactPairMat = 1 ∧ 0 < ∑ idx : Fin ((p + q) * r), Complex.normSq (K.sampleTuple idx)
/-- Ground `HodgeBidegree` producer `(1, 1)` for `(p, q, r) = (2, 1, 1)`. -/
def bidegreeKM211 : HodgeBidegree := ⟨1, 1⟩
/-- Ground `HodgeBidegree` producer `(4, 4)` for `(p, q, r) = (3, 2, 2)`. -/
def bidegreeKM322 : HodgeBidegree := ⟨4, 4⟩
/-- Asymmetric ground `HodgeBidegree` producer `(3, 2)` witnessing bidegree sharpness. -/
def bidegreeSkew32 : HodgeBidegree := ⟨3, 2⟩
/-- Ground `HermitianSignatureFrame 2 1` realization on the Picard `2`-ball (`p = 2, q = 1`). -/
noncomputable def signatureFrame21 : HermitianSignatureFrame 2 1 := ⟨Matrix.of ![![(5 / 4 : ℂ), 0, 3
    / 4], ![0, Complex.I, 0], ![3 / 4, 0, 5 / 4]], ![(2 : ℂ), 1 + Complex.I, 1], 1 / 2⟩
/-- Ground `HermitianSignatureFrame 1 2` realization of signature `(1, 2)`. -/
noncomputable def signatureFrame12 : HermitianSignatureFrame 1 2 := ⟨Matrix.of ![![(5 / 3 : ℂ), 4 /
    3, 0], ![4 / 3, 5 / 3, 0], ![0, 0, 3 / 5 + 4 / 5 * Complex.I]], ![(3 : ℂ), 1, Complex.I], 3 / 2⟩
/-- Ground `HermitianSignatureFrame 3 2` realization of higher split-rank `2` (`p = 3, q = 2`). -/
noncomputable def signatureFrame32 : HermitianSignatureFrame 3 2 := ⟨Matrix.of ![![(13 / 12 : ℂ), 0,
    0, 5 / 12, 0], ![0, 5 / 4, 0, 0, 3 / 4], ![0, 0, Complex.I, 0, 0], ![5 / 12, 0, 0, 13 / 12, 0],
    ![0, 3 / 4, 0, 0, 5 / 4]], ![(3 : ℂ), 2, 2 * Complex.I, 1, Complex.I], 5 / 2⟩
/-- Ground `KudlaMillsonFrame 2 1 1` realization at signature `(2, 1)` and genus `1`. -/
noncomputable def kmFrame211 : KudlaMillsonFrame 2 1 1 := ⟨signatureFrame21, Matrix.of
    ![![Complex.I, 0], ![0, (3 / 5 : ℂ) + 4 / 5 * Complex.I]], ![(1 : ℂ), 2, Complex.I],
    bidegreeKM211⟩
/-- Ground `KudlaMillsonFrame 1 2 2` realization at signature `(1, 2)` and genus `2`. -/
noncomputable def kmFrame122 : KudlaMillsonFrame 1 2 2 := ⟨signatureFrame12, Matrix.of ![![(3 / 5 :
    ℂ), -4 / 5, 0, 0], ![4 / 5, 3 / 5, 0, 0], ![0, 0, 0, Complex.I], ![0, 0, Complex.I, 0]], ![(1 :
    ℂ), 2, 3, Complex.I, -1, 2 * Complex.I], bidegreeSkew32⟩
/-- Ground `KudlaMillsonFrame 3 2 2` realization at higher rank `(3, 2)` and genus `2`. -/
noncomputable def kmFrame322 : KudlaMillsonFrame 3 2 2 := ⟨signatureFrame32, Matrix.of ![![(4 / 5 :
    ℂ), -3 / 5, 0, 0], ![3 / 5, 4 / 5, 0, 0], ![0, 0, 5 / 13, 12 / 13 * Complex.I], ![0, 0, 12 / 13
    * Complex.I, 5 / 13]], ![(2 : ℂ), 1, -1, 3, Complex.I, 2 * Complex.I, -2, 4, 1 + Complex.I, 5],
    bidegreeKM322⟩
/-- Top-level producer witness for `IsAdmissibleSignatureFrame` on `signatureFrame21`. -/
theorem isAdmissibleSignatureFrame_21 : IsAdmissibleSignatureFrame 2 1 (signatureFrame21 :
    HermitianSignatureFrame 2 1) := ⟨by decide, by norm_num [IsUnitaryPQ, ← Matrix.ext_iff,
    Fin.forall_fin_succ, signatureFrame21, signatureDiag, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.ext_iff], by norm_num [signatureFrame21], by norm_num [signatureFrame21,
    Fin.sum_univ_succ, Fin.sum_univ_zero]⟩
/-- Closed ground verification of `bidegreeKM211`, `bidegreeKM322`, and `bidegreeSkew32`. -/
theorem ground_hodgeBidegree_producers : bidegreeKM211 = kmBidegree 1 1 ∧ bidegreeKM322 = kmBidegree
    2 2 ∧ HodgeBidegree.totalDeg bidegreeSkew32 = 5 ∧ bidegreeSkew32 ≠ kmBidegree 2 1 := ⟨rfl, rfl,
    rfl, fun h => absurd (congrArg HodgeBidegree.holDeg h) (by decide)⟩
/-- Closed ground admissibility of `signatureFrame21`, `signatureFrame12`, `signatureFrame32`. -/
theorem ground_signatureFrames_admissible : IsAdmissibleSignatureFrame 2 1 signatureFrame21 ∧
    IsAdmissibleSignatureFrame 1 2 signatureFrame12 ∧ IsAdmissibleSignatureFrame 3 2
    signatureFrame32 ∧ ambientRank 3 2 = 5 := ⟨isAdmissibleSignatureFrame_21, ⟨by decide,
    by norm_num [IsUnitaryPQ, ← Matrix.ext_iff, Fin.forall_fin_succ, signatureFrame12,
    signatureDiag, Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply, Complex.ext_iff],
    by norm_num [signatureFrame12], by norm_num [signatureFrame12, Fin.sum_univ_succ,
    Fin.sum_univ_zero]⟩, ⟨by decide, by norm_num [IsUnitaryPQ, ← Matrix.ext_iff,
    Fin.forall_fin_succ, signatureFrame32, signatureDiag, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.ext_iff], by norm_num [signatureFrame32], by norm_num [signatureFrame32,
    Fin.sum_univ_succ, Fin.sum_univ_zero]⟩, rfl⟩
/-- Top-level producer witness for `IsAdmissibleKMFrame` on `kmFrame322`. -/
theorem isAdmissibleKMFrame_322 : IsAdmissibleKMFrame 3 2 2 (kmFrame322 : KudlaMillsonFrame 3 2 2)
    := ⟨ground_signatureFrames_admissible.2.2.1, rfl, by norm_num [← Matrix.ext_iff,
    Fin.forall_fin_succ, kmFrame322, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
    Complex.ext_iff], by norm_num [kmFrame322, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Complex.normSq_apply]⟩
/-- Closed ground admissibility verification of `kmFrame211`, `kmFrame122`, and `kmFrame322`. -/
theorem ground_kudlaMillsonFrames_admissible : IsAdmissibleKMFrame 2 1 1 kmFrame211 ∧
    IsAdmissibleKMFrame 3 2 2 kmFrame322 ∧ (KudlaMillsonFrame.compactPairMat kmFrame122)ᴴ *
    KudlaMillsonFrame.compactPairMat kmFrame122 = 1 ∧ KudlaMillsonFrame.bidegree kmFrame122 ≠
    kmBidegree 2 2 := ⟨⟨isAdmissibleSignatureFrame_21, rfl, by norm_num [← Matrix.ext_iff,
    Fin.forall_fin_succ, kmFrame211, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
    Complex.ext_iff], by norm_num [kmFrame211, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Complex.normSq_apply]⟩, isAdmissibleKMFrame_322, by norm_num [← Matrix.ext_iff,
    Fin.forall_fin_succ, kmFrame122, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff], fun h =>
    absurd (congrArg HodgeBidegree.holDeg h) (by decide)⟩
/-- Closed ground cohomology and theta summability on `kmFrame211`, `kmFrame122`, `kmFrame322`. -/
theorem ground_kudlaMillsonFrames_cohomology : kmFockForm 2 1 1 ≠ 0 ∧ kmFockForm 3 2 2 ≠ 0 ∧
    kmFockForm 1 2 2 = 0 ∧ ∀ I, Summable (fun n : Matrix (Fin 5) (Fin 2) ℤ => ‖kmSchwartzForm 3 2 2
    kmFrame322.domainFrame.frameMat ((kmFrame322.domainFrame.siegelHeight : ℂ) • n.map Int.cast) I‖)
    := ⟨(kmFockForm_ne_zero_iff (by omega)).mpr (by omega), (kmFockForm_ne_zero_iff (by omega)).mpr
    (by omega), by_contra fun hne => (by decide : ¬ 2 ≤ 1) ((kmFockForm_ne_zero_iff (p := 1) (q :=
    2) (r := 2) (by omega)).mp hne), fun I => (summable_kmSchwartzForm_lattice
    isAdmissibleKMFrame_322.1.2.1 isAdmissibleKMFrame_322.1.2.2.1 I).2⟩

end NumberTheory.Automorphic.KudlaMillsonGaussian
