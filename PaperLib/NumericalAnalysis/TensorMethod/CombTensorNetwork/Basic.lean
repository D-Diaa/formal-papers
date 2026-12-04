/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

/-!
# Comb Tensor Networks, Binary Quantization, and seq(BF) Equivalence

Foundational mathematical theory of quantized tensor trains (QTT), 2D and 3D comb tensor networks
(CTNs), the constructive `seq(BF)` isomorphism between 2D CTNs and length-`2L` QTT chains, storage
complexity bounds, and nontrivial rank-1 separation witnesses inside
`namespace PaperLib.CombTensorNetwork`.

## Main declarations

* `PaperLib.CombTensorNetwork.binaryIndexEquiv`: MSB-to-LSB bijection
  `Fin (2 ^ L) ≃ (Fin L → Fin 2)`.
* `PaperLib.CombTensorNetwork.evalQtt1D`: evaluation of a length-`L` QTT decomposition on
  `Fin (2 ^ L)`.
* `PaperLib.CombTensorNetwork.CombTensor2D`, `PaperLib.CombTensorNetwork.CombTensor3D`: 2D and 3D
  comb tensor networks over a commutative semiring, with `eval`, `qttBranchVec`, and
  `factor₁`/`factor₂`/`factor₃`.
* `PaperLib.CombTensorNetwork.seqBFIndex`, `PaperLib.CombTensorNetwork.seqBFRank`,
  `PaperLib.CombTensorNetwork.CombTensor2D.toQttSeqBF`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_toQttSeqBF`,
  `PaperLib.CombTensorNetwork.CombTensor2D.ofQttSeqBF`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_ofQttSeqBF`: constructive two-way equivalence
  between 2D CTNs and `seq(BF)`-ordered length-`2L` QTT chains.
* `PaperLib.CombTensorNetwork.CombTensor2D.storageCount`,
  `PaperLib.CombTensorNetwork.CombTensor3D.storageCount`,
  `PaperLib.CombTensorNetwork.AdmitsCombRanks2D`,
  `PaperLib.CombTensorNetwork.AdmitsCombRanks3D`,
  `PaperLib.CombTensorNetwork.CombTensor2D.storageCount_le`,
  `PaperLib.CombTensorNetwork.CombTensor3D.storageCount_le`: exact scalar parameter counts and
  `O(d R_max^3 + d L R_max^2)` storage bounds.
* `PaperLib.CombTensorNetwork.CombTensor2D.const`,
  `PaperLib.CombTensorNetwork.CombTensor3D.const`,
  `PaperLib.CombTensorNetwork.exists_admitsCombRanks2D_one`,
  `PaperLib.CombTensorNetwork.exists_admitsCombRanks3D_one`,
  `PaperLib.CombTensorNetwork.not_admitsCombRanks2D_one_identity`,
  `PaperLib.CombTensorNetwork.not_admitsCombRanks3D_one_diag`: rank-1 and separation witnesses.

## References

* Wolfgang Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in
  Computational Mathematics, Vol. 42, Springer, Heidelberg, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* Natalia Chepiga and Steven R. White, *Comb tensor networks*, Physical Review B 99 (2019),
  235426, `doi:10.1103/physrevb.99.235426`.
* Boris N. Khoromskij, *O(d log N)-Quantics Approximation of N-d Tensors in High-Dimensional
  Numerical Modeling*, Constructive Approximation (2011), `doi:10.1007/s00365-011-9131-1`.
* I. V. Oseledets, *Tensor-Train Decomposition*, SIAM Journal on Scientific Computing (2011),
  `doi:10.1137/090752286`.
-/

public section

namespace PaperLib.CombTensorNetwork

open TensorTrain

/-! ### 1. Binary quantization (`binaryIndexEquiv`) and 1D QTT evaluation -/

section BinaryQuantization

/-- Converts an MSB-to-LSB binary tuple `Fin L → Fin 2` to its natural number in `[0, 2 ^ L)`. -/
@[expose] def bitTupleToNat : (L : ℕ) → (Fin L → Fin 2) → ℕ
  | 0, _ => 0
  | L + 1, b => (b 0).1 * 2 ^ L + bitTupleToNat L (Fin.tail b)

/-- Extracts the MSB-to-LSB `L`-bit tuple of a natural number `i`. -/
@[expose] def natToBitTuple : (L : ℕ) → ℕ → (Fin L → Fin 2)
  | 0, _ => finZeroElim
  | L + 1, i => Fin.cons ⟨(i / 2 ^ L) % 2, Nat.mod_lt _ (by decide)⟩
      (natToBitTuple L (i % 2 ^ L))

/-- Upper bound on the integer decoded from an `L`-bit tuple (`< 2 ^ L`). -/
lemma bitTupleToNat_lt (L : ℕ) (b : Fin L → Fin 2) : bitTupleToNat L b < 2 ^ L := by
  induction L with
  | zero => simp [bitTupleToNat]
  | succ L ih =>
    have hb0 : (b 0).1 ≤ 1 := Nat.lt_succ_iff.mp (b 0).2
    have htail := ih (Fin.tail b)
    simp only [bitTupleToNat, pow_succ']
    nlinarith

/-- Binary expansion of `bitTupleToNat L b` as `∑ ℓ : Fin L, 2 ^ (L - 1 - ℓ) * b ℓ`. -/
lemma bitTupleToNat_eq_sum (L : ℕ) (b : Fin L → Fin 2) :
    bitTupleToNat L b = ∑ ℓ : Fin L, 2 ^ (L - 1 - ℓ.1) * (b ℓ).1 := by
  induction L with
  | zero => simp [bitTupleToNat]
  | succ L ih =>
    rw [bitTupleToNat, Fin.sum_univ_succ, ih (Fin.tail b)]
    simp only [Fin.val_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_comm (b 0).1,
      Fin.val_succ, Fin.tail]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [show L - 1 - ℓ.1 = L - (ℓ.1 + 1) by omega]

/-- Left-inverse identity: `bitTupleToNat L (natToBitTuple L i) = i` whenever `i < 2 ^ L`. -/
lemma bitTupleToNat_natToBitTuple (L : ℕ) {i : ℕ} (hi : i < 2 ^ L) :
    bitTupleToNat L (natToBitTuple L i) = i := by
  induction L generalizing i with
  | zero => simp only [pow_zero] at hi; simp [bitTupleToNat]; omega
  | succ L ih =>
    have hq : i / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hi
    have hmod : (i / 2 ^ L) % 2 = i / 2 ^ L := Nat.mod_eq_of_lt hq
    simp only [bitTupleToNat, natToBitTuple, Fin.cons_zero, Fin.tail_cons]
    rw [ih (Nat.mod_lt i (by positivity)), hmod, mul_comm (i / 2 ^ L) (2 ^ L)]
    exact Nat.div_add_mod i (2 ^ L)

/-- Right-inverse identity: `natToBitTuple L (bitTupleToNat L b) = b` for any `L`-bit tuple `b`. -/
lemma natToBitTuple_bitTupleToNat (L : ℕ) (b : Fin L → Fin 2) :
    natToBitTuple L (bitTupleToNat L b) = b := by
  induction L with
  | zero => ext ⟨_, h⟩; exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    have htail := bitTupleToNat_lt L (Fin.tail b)
    have hpow : 0 < 2 ^ L := by positivity
    have hdiv : bitTupleToNat (L + 1) b / 2 ^ L = (b 0).1 := by
      rw [bitTupleToNat, mul_comm (b 0).1 (2 ^ L), Nat.mul_add_div hpow,
        Nat.div_eq_of_lt htail, add_zero]
    have hmod : bitTupleToNat (L + 1) b % 2 ^ L = bitTupleToNat L (Fin.tail b) := by
      rw [bitTupleToNat, mul_comm (b 0).1 (2 ^ L), Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt htail]
    have hb0 : (b 0).1 % 2 = (b 0).1 := Nat.mod_eq_of_lt (b 0).2
    ext ⟨k, hk⟩
    cases k with
    | zero => simp [natToBitTuple, hdiv, hb0]
    | succ k =>
      simp only [natToBitTuple]
      rw [hmod, ih (Fin.tail b)]
      rfl

/-- MSB-to-LSB binary quantization bijection `Fin (2 ^ L) ≃ (Fin L → Fin 2)`. -/
@[expose] def binaryIndexEquiv (L : ℕ) : Fin (2 ^ L) ≃ (Fin L → Fin 2) where
  toFun i := natToBitTuple L i.1
  invFun b := ⟨bitTupleToNat L b, bitTupleToNat_lt L b⟩
  left_inv i := Fin.ext (bitTupleToNat_natToBitTuple L i.2)
  right_inv b := natToBitTuple_bitTupleToNat L b

/-- Inverse evaluation: `(binaryIndexEquiv L).symm b` equals `∑ ℓ, 2 ^ (L - 1 - ℓ) * b ℓ`. -/
theorem binaryIndexEquiv_symm_apply_val (L : ℕ) (b : Fin L → Fin 2) :
    ((binaryIndexEquiv L).symm b).1 = ∑ ℓ : Fin L, 2 ^ (L - 1 - ℓ.1) * (b ℓ).1 :=
  bitTupleToNat_eq_sum L b

/-- Reconstruction identity: `i.1 = ∑ ℓ, 2 ^ (L - 1 - ℓ) * (binaryIndexEquiv L i ℓ).1`. -/
theorem binaryIndexEquiv_val {L : ℕ} (i : Fin (2 ^ L)) :
    i.1 = ∑ ℓ : Fin L, 2 ^ (L - 1 - ℓ.1) * (binaryIndexEquiv L i ℓ).1 := by
  have h := congr_arg Fin.val ((binaryIndexEquiv L).symm_apply_apply i)
  rw [binaryIndexEquiv_symm_apply_val] at h
  exact h.symm

@[simp, grind =]
theorem binaryIndexEquiv_zero (L : ℕ) :
    binaryIndexEquiv L 0 = fun _ ↦ 0 := by
  apply (binaryIndexEquiv L).symm.injective
  ext
  simp [binaryIndexEquiv_symm_apply_val]

@[simp, grind =]
theorem binaryIndexEquiv_symm_zero (L : ℕ) :
    ((binaryIndexEquiv L).symm (fun _ ↦ 0)).1 = 0 := by
  simp [binaryIndexEquiv_symm_apply_val]

@[simp, grind =]
theorem binaryIndexEquiv_last (L : ℕ) :
    binaryIndexEquiv L ⟨2 ^ L - 1, Nat.sub_lt (by positivity) Nat.zero_lt_one⟩ = fun _ ↦ 1 := by
  apply (binaryIndexEquiv L).symm.injective
  rw [Equiv.symm_apply_apply]
  ext
  rw [binaryIndexEquiv_symm_apply_val]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Fin.val_one, mul_one,
      Fin.val_succ, pow_succ']
    have hsum : ∑ i : Fin L, 2 ^ (L - (i.1 + 1)) = 2 ^ L - 1 := by
      have := ih.symm
      simpa only [Fin.val_one, mul_one, show ∀ i : Fin L, L - 1 - i.1 = L - (i.1 + 1) from
        fun i ↦ by omega] using this
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    change 2 * 2 ^ L - 1 = 2 ^ L + ∑ i : Fin L, 2 ^ (L - (i.1 + 1))
    rw [hsum]
    omega

/-- Bit-shift formula for `binaryIndexEquiv (L + 1)`: dividing by `2^L` yields bit `0`, and taking
`mod 2^L` yields the tail bits in `Fin (2^L)`. -/
theorem binaryIndexEquiv_succ {L : ℕ} (i : Fin (2 ^ (L + 1))) :
    binaryIndexEquiv (L + 1) i 0 = ⟨i.1 / 2 ^ L, by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using i.2⟩ ∧
    Fin.tail (binaryIndexEquiv (L + 1) i) =
      binaryIndexEquiv L ⟨i.1 % 2 ^ L, Nat.mod_lt _ (by positivity)⟩ := by
  have hq : i.1 / 2 ^ L < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ'] using i.2
  have hfst : binaryIndexEquiv (L + 1) i 0 = ⟨i.1 / 2 ^ L, hq⟩ := by
    apply Fin.ext
    simp only [binaryIndexEquiv, Equiv.coe_fn_mk, natToBitTuple, Fin.cons_zero]
    exact Nat.mod_eq_of_lt hq
  exact ⟨hfst, by simp [binaryIndexEquiv, natToBitTuple]⟩

/-- Evaluation of a 1D quantized tensor train `Q` of length `L` with nonzero boundary ranks
`[NeZero (r 0)]` and `[NeZero (r (Fin.last L))]` at grid point `i : Fin (2 ^ L)`. -/
@[expose] def evalQtt1D {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last L))]
    (Q : TTDecomposition L (fun _ ↦ 2) r R) (i : Fin (2 ^ L)) : R :=
  Q.eval (binaryIndexEquiv L i)

theorem evalQtt1D_def {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last L))]
    (Q : TTDecomposition L (fun _ ↦ 2) r R) (i : Fin (2 ^ L)) :
    evalQtt1D Q i = Q.eval (binaryIndexEquiv L i) := rfl

end BinaryQuantization

/-! ### 2. Comb tensor network structures (`CombTensor2D`, `CombTensor3D`) and contractions -/

section CombStructures

/-- A 2D comb tensor network on a `2 ^ L × 2 ^ L` grid with spine bond rank `R₁`, branch bond
rank profiles `r₁, r₂ : Fin (L + 1) → ℕ`, spine cores `h₁, h₂`, and length-`L` QTT branches
`branch₁, branch₂`. -/
@[ext]
structure CombTensor2D (L : ℕ) (R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) (R : Type*) where
  /-- First spine core `h^1` indexed by `(γ, τ₁)`. -/
  spine₁ : Fin R₁ → Fin (r₁ 0) → R
  /-- Second spine core `h^2` indexed by `(γ, τ₂)`. -/
  spine₂ : Fin R₁ → Fin (r₂ 0) → R
  /-- First spatial branch QTT decomposition of length `L`. -/
  branch₁ : TTDecomposition L (fun _ ↦ 2) r₁ R
  /-- Second spatial branch QTT decomposition of length `L`. -/
  branch₂ : TTDecomposition L (fun _ ↦ 2) r₂ R

/-- A 3D comb tensor network on a `2 ^ L × 2 ^ L × 2 ^ L` grid with spine bond ranks `(R₁, R₂)`,
branch bond rank profiles `r₁, r₂, r₃`, spine cores `h¹, h², h³`, and length-`L` QTT branches. -/
@[ext]
structure CombTensor3D (L : ℕ) (R₁ R₂ : ℕ) (r₁ r₂ r₃ : Fin (L + 1) → ℕ) (R : Type*) where
  /-- First spine core `h^1` indexed by `(γ₁, τ₁)`. -/
  spine₁ : Fin R₁ → Fin (r₁ 0) → R
  /-- Second spine core `h^2` indexed by `(γ₁, γ₂, τ₂)`. -/
  spine₂ : Fin R₁ → Fin R₂ → Fin (r₂ 0) → R
  /-- Third spine core `h^3` indexed by `(γ₂, τ₃)`. -/
  spine₃ : Fin R₂ → Fin (r₃ 0) → R
  /-- First spatial branch QTT decomposition of length `L`. -/
  branch₁ : TTDecomposition L (fun _ ↦ 2) r₁ R
  /-- Second spatial branch QTT decomposition of length `L`. -/
  branch₂ : TTDecomposition L (fun _ ↦ 2) r₂ R
  /-- Third spatial branch QTT decomposition of length `L`. -/
  branch₃ : TTDecomposition L (fun _ ↦ 2) r₃ R

/-- Contraction of a length-`L` QTT branch `g` along the binary bits of `x : Fin (2 ^ L)`, indexed
by the root branch bond `τ : Fin (r 0)` (`r L` assumed nonzero with dummy right bond index `0`). -/
@[expose] def qttBranchVec {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r (Fin.last L))] (g : TTDecomposition L (fun _ ↦ 2) r R)
    (x : Fin (2 ^ L)) (τ : Fin (r 0)) : R :=
  g.suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L x) τ ⟨0, NeZero.pos (r (Fin.last L))⟩

theorem qttBranchVec_def {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r (Fin.last L))] (g : TTDecomposition L (fun _ ↦ 2) r R)
    (x : Fin (2 ^ L)) (τ : Fin (r 0)) :
    qttBranchVec g x τ =
      g.suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L x) τ
        ⟨0, NeZero.pos (r (Fin.last L))⟩ := rfl

/-- When the root bond has size `1`, `qttBranchVec g x 0` coincides with `evalQtt1D g x`. -/
@[simp, grind =]
theorem qttBranchVec_zero_eq_evalQtt1D {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last L))] (g : TTDecomposition L (fun _ ↦ 2) r R)
    (x : Fin (2 ^ L)) :
    qttBranchVec g x 0 = evalQtt1D g x := by
  rw [qttBranchVec_def, evalQtt1D_def, TTDecomposition.eval_eq_prefixMat_mul_suffixMat g 0
    (Nat.zero_le L) (binaryIndexEquiv L x), TTDecomposition.prefixMat_zero, Matrix.one_mul]
  rfl

/-- Contracted mode-1 factor `s¹_{i, γ}` of a 2D comb tensor network. -/
@[expose] def CombTensor2D.factor₁ {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] (C : CombTensor2D L R₁ r₁ r₂ R)
    (i : Fin (2 ^ L)) (γ : Fin R₁) : R :=
  ∑ τ : Fin (r₁ 0), C.spine₁ γ τ * qttBranchVec C.branch₁ i τ

/-- Contracted mode-2 factor `s²_{j, γ}` of a 2D comb tensor network. -/
@[expose] def CombTensor2D.factor₂ {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₂ (Fin.last L))] (C : CombTensor2D L R₁ r₁ r₂ R)
    (j : Fin (2 ^ L)) (γ : Fin R₁) : R :=
  ∑ τ : Fin (r₂ 0), C.spine₂ γ τ * qttBranchVec C.branch₂ j τ

theorem CombTensor2D.factor₁_def {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] (C : CombTensor2D L R₁ r₁ r₂ R)
    (i : Fin (2 ^ L)) (γ : Fin R₁) :
    C.factor₁ i γ = ∑ τ : Fin (r₁ 0), C.spine₁ γ τ * qttBranchVec C.branch₁ i τ := rfl

theorem CombTensor2D.factor₂_def {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₂ (Fin.last L))] (C : CombTensor2D L R₁ r₁ r₂ R)
    (j : Fin (2 ^ L)) (γ : Fin R₁) :
    C.factor₂ j γ = ∑ τ : Fin (r₂ 0), C.spine₂ γ τ * qttBranchVec C.branch₂ j τ := rfl

/-- Evaluation `∑ γ, s¹_{i, γ} * s²_{j, γ}` of a 2D comb tensor network on `Fin (2 ^ L) ^ 2`. -/
@[expose] def CombTensor2D.eval {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) : R :=
  ∑ γ : Fin R₁, C.factor₁ i γ * C.factor₂ j γ

theorem CombTensor2D.eval_def {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) :
    C.eval i j = ∑ γ : Fin R₁, C.factor₁ i γ * C.factor₂ j γ := rfl

/-- Contracted mode-1 factor `s¹_{i, γ₁}` of a 3D comb tensor network. -/
@[expose]
def CombTensor3D.factor₁ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (i : Fin (2 ^ L)) (γ₁ : Fin R₁) : R :=
  ∑ τ : Fin (r₁ 0), C.spine₁ γ₁ τ * qttBranchVec C.branch₁ i τ

/-- Contracted mode-2 factor `s²_{j, γ₁, γ₂}` of a 3D comb tensor network. -/
@[expose]
def CombTensor3D.factor₂ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₂ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (j : Fin (2 ^ L)) (γ₁ : Fin R₁) (γ₂ : Fin R₂) : R :=
  ∑ τ : Fin (r₂ 0), C.spine₂ γ₁ γ₂ τ * qttBranchVec C.branch₂ j τ

/-- Contracted mode-3 factor `s³_{k, γ₂}` of a 3D comb tensor network. -/
@[expose]
def CombTensor3D.factor₃ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₃ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (k : Fin (2 ^ L)) (γ₂ : Fin R₂) : R :=
  ∑ τ : Fin (r₃ 0), C.spine₃ γ₂ τ * qttBranchVec C.branch₃ k τ

theorem CombTensor3D.factor₁_def {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₁ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (i : Fin (2 ^ L)) (γ₁ : Fin R₁) :
    C.factor₁ i γ₁ = ∑ τ : Fin (r₁ 0), C.spine₁ γ₁ τ * qttBranchVec C.branch₁ i τ := rfl

theorem CombTensor3D.factor₂_def {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₂ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (j : Fin (2 ^ L)) (γ₁ : Fin R₁) (γ₂ : Fin R₂) :
    C.factor₂ j γ₁ γ₂ = ∑ τ : Fin (r₂ 0), C.spine₂ γ₁ γ₂ τ * qttBranchVec C.branch₂ j τ := rfl

theorem CombTensor3D.factor₃_def {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₃ (Fin.last L))] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (k : Fin (2 ^ L)) (γ₂ : Fin R₂) :
    C.factor₃ k γ₂ = ∑ τ : Fin (r₃ 0), C.spine₃ γ₂ τ * qttBranchVec C.branch₃ k τ := rfl

/-- Evaluation `∑ γ₁, ∑ γ₂, s¹_{i, γ₁} * s²_{j, γ₁, γ₂} * s³_{k, γ₂}` of a 3D comb tensor network
on `Fin (2 ^ L) ^ 3`. -/
@[expose] def CombTensor3D.eval {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (i j k : Fin (2 ^ L)) : R :=
  ∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k γ₂

theorem CombTensor3D.eval_def {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (i j k : Fin (2 ^ L)) :
    C.eval i j k =
      ∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k γ₂ := rfl

end CombStructures

/-! ### 3. 2D CTN ↔ `seq(BF)` QTT equivalence -/

section SeqBF

/-- The `seq(BF)` multi-index bit tuple `(i_{L-1}, …, i_0, j_0, …, j_{L-1}) : Fin (2 * L) → Fin 2`
for `(i, j) : Fin (2 ^ L) × Fin (2 ^ L)`. -/
@[expose] def seqBFIndex (L : ℕ) (i j : Fin (2 ^ L)) (p : Fin (2 * L)) : Fin 2 :=
  if hp : p.1 < L then binaryIndexEquiv L i ⟨L - 1 - p.1, by omega⟩
  else binaryIndexEquiv L j ⟨p.1 - L, by omega⟩

@[simp, grind =]
theorem seqBFIndex_of_lt {L : ℕ} (i j : Fin (2 ^ L)) {k : ℕ} (hk : k < L) :
    seqBFIndex L i j ⟨k, by omega⟩ = (binaryIndexEquiv L i) (⟨k, hk⟩ : Fin L).rev := by
  simp only [seqBFIndex, hk, ↓reduceDIte]
  exact congrArg (binaryIndexEquiv L i) (Fin.ext (by simp [Fin.val_rev]; omega))

@[simp, grind =]
theorem seqBFIndex_of_ge {L : ℕ} (i j : Fin (2 ^ L)) {k : ℕ} (hk1 : L ≤ k) (hk2 : k < 2 * L) :
    seqBFIndex L i j ⟨k, hk2⟩ = binaryIndexEquiv L j ⟨k - L, by omega⟩ := by
  have hnot : ¬ k < L := by omega
  simp only [seqBFIndex, hnot, ↓reduceDIte]

/-- Bond-rank profile along the length-`2 * L` QTT chain obtained by unfolding a 2D CTN in
`seq(BF)` order: `1` at endpoints `0, 2 * L`, `R₁` at middle bond `L`, reversed `r₁` on the left,
and `r₂` on the right. -/
@[expose] def seqBFRank (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) (k : Fin (2 * L + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = 2 * L then 1
  else if k.1 < L then r₁ ⟨L - k.1, by omega⟩
  else if k.1 = L then R₁
  else r₂ ⟨k.1 - L, by omega⟩

@[simp, grind =]
theorem seqBFRank_zero (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    seqBFRank L R₁ r₁ r₂ 0 = 1 := by simp [seqBFRank]

@[simp, grind =]
theorem seqBFRank_last (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    seqBFRank L R₁ r₁ r₂ (Fin.last (2 * L)) = 1 := by simp [seqBFRank]

@[simp, grind =]
theorem seqBFRank_mid {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} (hL : 0 < L) :
    seqBFRank L R₁ r₁ r₂ ⟨L, by omega⟩ = R₁ := by
  simp only [seqBFRank]
  have h1 : ¬ ((⟨L, by omega⟩ : Fin (2 * L + 1)).1 = 0 ∨
      (⟨L, by omega⟩ : Fin (2 * L + 1)).1 = 2 * L) := by dsimp; omega
  have h2 : ¬ (⟨L, by omega⟩ : Fin (2 * L + 1)).1 < L := by dsimp; omega
  simp only [h1, ↓reduceIte, h2]

/-- Left-branch specialization of `seqBFRank`: for `0 < k < L`, `seqBFRank` reverses `r₁` to
`r₁ (L - k)`. -/
theorem seqBFRank_lt {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {k : Fin (2 * L + 1)}
    (hk0 : k.1 ≠ 0) (hkL : k.1 < L) :
    seqBFRank L R₁ r₁ r₂ k = r₁ ⟨L - k.1, by omega⟩ := by
  have hk2L : k.1 ≠ 2 * L := by omega
  simp [seqBFRank, hk0, hk2L, hkL]

/-- Right-branch specialization of `seqBFRank`: for `L < k < 2 * L`, `seqBFRank` equals
`r₂ (k - L)`. -/
theorem seqBFRank_gt {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {k : Fin (2 * L + 1)}
    (hkL : L < k.1) (hk2L : k.1 ≠ 2 * L) :
    seqBFRank L R₁ r₁ r₂ k = r₂ ⟨k.1 - L, by omega⟩ := by
  have hk0 : k.1 ≠ 0 := by omega
  have hnotlt : ¬ k.1 < L := by omega
  have hneL : k.1 ≠ L := by omega
  simp [seqBFRank, hk0, hk2L, hnotlt, hneL]

/-- Left boundary bond rank of `seqBFRank` is nonzero (`1`). -/
@[expose] instance instNeZeroSeqBFRankZero (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    NeZero (seqBFRank L R₁ r₁ r₂ 0) := ⟨by simp⟩

/-- Right boundary bond rank of `seqBFRank` is nonzero (`1`). -/
@[expose] instance instNeZeroSeqBFRankLast (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    NeZero (seqBFRank L R₁ r₁ r₂ (Fin.last (2 * L))) := ⟨by simp⟩

/-- Left-branch QTT core at `seq(BF)` site `p < L`, reversing mode 1 and contracting `spine₁`. -/
@[expose] def toQttLeftCore {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R)
    (p : Fin (2 * L)) (hp : p.1 < L)
    (α : Fin (seqBFRank L R₁ r₁ r₂ p.castSucc)) (s : Fin 2)
    (β : Fin (seqBFRank L R₁ r₁ r₂ p.succ)) : R :=
  let q : Fin L := ⟨L - 1 - p.1, by omega⟩
  have hα : α.1 < r₁ q.succ := by
    by_cases hp0 : p.1 = 0
    · have hα0 : α.1 = 0 := by
        have := α.2; have h1 : seqBFRank L R₁ r₁ r₂ p.castSucc = 1 := by simp [seqBFRank, hp0]
        omega
      have hql : q.succ = Fin.last L := Fin.ext (by simp [q, hp0]; omega)
      rw [hα0, hql]; exact NeZero.pos (r₁ (Fin.last L))
    · have h1 := seqBFRank_lt (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := p.castSucc)
        (by simp [hp0]) (by simp [hp])
      have h2 : (⟨L - p.castSucc.1, by omega⟩ : Fin (L + 1)) = q.succ := by
        ext; simp [q]; omega
      rw [← h2, ← h1]; exact α.2
  if hpL : p.1 + 1 = L then
    let γ : Fin R₁ := finCongr (by
      have heq : p.succ = ⟨L, by omega⟩ := Fin.ext (by simp [hpL])
      rw [heq, seqBFRank_mid (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) hL]) β
    have hq0 : q.1 = 0 := by simp [q, hpL]
    ∑ τ₀ : Fin (r₁ 0),
      C.spine₁ γ τ₀ *
        C.branch₁.cores ⟨0, hL⟩ τ₀ s
          ⟨α.1, by
            have hqs : q.succ = (⟨0, hL⟩ : Fin L).succ := Fin.ext (by simp [hq0])
            rw [← hqs]; exact hα⟩
  else
    have hβ : β.1 < r₁ q.castSucc := by
      have h1 := seqBFRank_lt (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := p.succ)
        (by simp) (by simp; omega)
      have h2 : (⟨L - p.succ.1, by omega⟩ : Fin (L + 1)) = q.castSucc := by
        ext; simp [q]; omega
      rw [← h2, ← h1]; exact β.2
    C.branch₁.cores q ⟨β.1, hβ⟩ s ⟨α.1, hα⟩

/-- Right-branch QTT core at `seq(BF)` site `L ≤ p`, contracting `spine₂` into mode 2. -/
@[expose] def toQttRightCore {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₂ (Fin.last L))] (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R)
    (p : Fin (2 * L)) (hp : L ≤ p.1)
    (α : Fin (seqBFRank L R₁ r₁ r₂ p.castSucc)) (s : Fin 2)
    (β : Fin (seqBFRank L R₁ r₁ r₂ p.succ)) : R :=
  let q : Fin L := ⟨p.1 - L, by omega⟩
  have hβ : β.1 < r₂ q.succ := by
    by_cases hp2L : p.1 + 1 = 2 * L
    · have hβ0 : β.1 = 0 := by
        have := β.2; have h1 : seqBFRank L R₁ r₁ r₂ p.succ = 1 := by simp [seqBFRank, hp2L]
        omega
      have hql : q.succ = Fin.last L := Fin.ext (by simp [q]; omega)
      rw [hβ0, hql]; exact NeZero.pos (r₂ (Fin.last L))
    · have h1 := seqBFRank_gt (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := p.succ)
        (by simp; omega) (by simp [hp2L])
      have h2 : (⟨p.succ.1 - L, by omega⟩ : Fin (L + 1)) = q.succ := by
        ext; simp [q]; omega
      rw [← h2, ← h1]; exact β.2
  if hpL0 : p.1 = L then
    let γ : Fin R₁ := finCongr (by
      have heq : p.castSucc = ⟨L, by omega⟩ := Fin.ext (by simp [hpL0])
      rw [heq, seqBFRank_mid (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) hL]) α
    have hq0 : q.1 = 0 := by simp [q, hpL0]
    ∑ τ₀ : Fin (r₂ 0),
      C.spine₂ γ τ₀ *
        C.branch₂.cores ⟨0, hL⟩ τ₀ s
          ⟨β.1, by
            have hqs : q.succ = (⟨0, hL⟩ : Fin L).succ := Fin.ext (by simp [hq0])
            rw [← hqs]; exact hβ⟩
  else
    have hα : α.1 < r₂ q.castSucc := by
      have h1 := seqBFRank_gt (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := p.castSucc)
        (by simp; omega) (by simp; omega)
      have h2 : (⟨p.castSucc.1 - L, by omega⟩ : Fin (L + 1)) = q.castSucc := by
        ext; simp [q]
      rw [← h2, ← h1]; exact α.2
    C.branch₂.cores q ⟨α.1, hα⟩ s ⟨β.1, hβ⟩

/-- Converts a 2D comb tensor network `C` (`L ≥ 1`) into a length-`2 * L` QTT decomposition in
`seq(BF)` index ordering with middle bond rank `R₁`. -/
@[expose] def CombTensor2D.toQttSeqBF {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) :
    TTDecomposition (2 * L) (fun _ ↦ 2) (seqBFRank L R₁ r₁ r₂) R where
  cores p α s β :=
    if hp : p.1 < L then toQttLeftCore hL C p hp α s β
    else toQttRightCore hL C p (Nat.le_of_not_lt hp) α s β

private lemma ttCores_congr {d : ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    (g : TTDecomposition d (fun _ ↦ 2) r R) {p₁ p₂ : Fin d} (hp : p₁.1 = p₂.1)
    {a₁ : Fin (r p₁.castSucc)} {a₂ : Fin (r p₂.castSucc)} (ha : a₁.1 = a₂.1)
    {s₁ s₂ : Fin 2} (hs : s₁ = s₂)
    {b₁ : Fin (r p₁.succ)} {b₂ : Fin (r p₂.succ)} (hb : b₁.1 = b₂.1) :
    g.cores p₁ a₁ s₁ b₁ = g.cores p₂ a₂ s₂ b₂ := by
  have hp' : p₁ = p₂ := Fin.ext hp
  subst hp'; subst hs; rw [Fin.ext ha, Fin.ext hb]

private lemma suffixMat_congr_idx {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    (g : TTDecomposition L (fun _ ↦ 2) r R) (x : Fin L → Fin 2)
    {a b : ℕ} {ha : a ≤ L} {hb : b ≤ L} (hab : a = b)
    {u : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {v : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
    (huv : u.1 = v.1) {z₁ z₂ : Fin (r ⟨L, Nat.lt_succ_self L⟩)} (hz : z₁.1 = z₂.1) :
    g.suffixMat a ha x u z₁ = g.suffixMat b hb x v z₂ := by
  subst hab; rw [Fin.ext huv, Fin.ext hz]

private lemma prefixMat_congr_idx {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    (g : TTDecomposition L (fun _ ↦ 2) r R) (x : Fin L → Fin 2)
    {a b : ℕ} {ha : a ≤ L} {hb : b ≤ L} (hab : a = b)
    {z₁ z₂ : Fin (r ⟨0, Nat.zero_lt_succ L⟩)} (hz : z₁.1 = z₂.1)
    {u : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {v : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
    (huv : u.1 = v.1) :
    g.prefixMat a ha x z₁ u = g.prefixMat b hb x z₂ v := by
  subst hab; rw [Fin.ext hz, Fin.ext huv]

private lemma suffixMat_last_entry {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    (g : TTDecomposition L (fun _ ↦ 2) r R) (x : Fin L → Fin 2)
    {a : ℕ} (ha : a ≤ L) (haL : a = L)
    (u : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)) (z : Fin (r ⟨L, Nat.lt_succ_self L⟩)) :
    g.suffixMat a ha x u z = if u.1 = z.1 then 1 else 0 := by
  subst haL; rw [g.suffixMat_last x, Matrix.one_apply]
  exact if_congr Fin.ext_iff rfl rfl

private lemma seqBFIndex_left_bit {L : ℕ} (i j : Fin (2 ^ L)) {k : ℕ} (hk : k < L) :
    seqBFIndex L i j ⟨k, by omega⟩ = binaryIndexEquiv L i ⟨L - (k + 1), by omega⟩ := by
  rw [seqBFIndex_of_lt _ _ hk]
  exact congrArg (binaryIndexEquiv L i) (Fin.ext (by rw [Fin.val_rev]))

private lemma seqBFIndex_right_bit {L : ℕ} (i j : Fin (2 ^ L)) {m : ℕ} (hm : m < L) :
    seqBFIndex L i j ⟨L + m, by omega⟩ = binaryIndexEquiv L j ⟨m, hm⟩ := by
  rw [seqBFIndex_of_ge _ _ (Nat.le_add_right L m)]
  exact congrArg (binaryIndexEquiv L j) (Fin.ext (by dsimp; omega))

private lemma seqBFRank_lt_bound {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ}
    [NeZero (r₁ (Fin.last L))] {k : ℕ} (hk : k < L)
    (α : Fin (seqBFRank L R₁ r₁ r₂ ⟨k, by omega⟩)) :
    α.1 < r₁ ⟨L - k, by omega⟩ := by
  by_cases hk0 : k = 0
  · subst hk0
    have hα0 : α.1 = 0 := by
      have := α.2; have h1 : seqBFRank L R₁ r₁ r₂ ⟨0, by omega⟩ = 1 := by simp [seqBFRank]
      omega
    have hfl : (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
    rw [hα0, hfl]; exact NeZero.pos _
  · have h1 := seqBFRank_lt (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := ⟨k, by omega⟩) hk0 hk
    dsimp at h1; rw [← h1]; exact α.2

private lemma toQttSeqBF_cores_lt {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] (hL : 0 < L)
    (C : CombTensor2D L R₁ r₁ r₂ R) {k : ℕ} (hk : k + 1 < L)
    (α : Fin (seqBFRank L R₁ r₁ r₂ ⟨k, by omega⟩)) (s : Fin 2)
    (β : Fin (seqBFRank L R₁ r₁ r₂ ⟨k + 1, by omega⟩)) (hβ : β.1 < r₁ ⟨L - (k + 1), by omega⟩) :
    (C.toQttSeqBF hL).cores ⟨k, by omega⟩ α s β =
      C.branch₁.cores ⟨L - (k + 1), by omega⟩ ⟨β.1, hβ⟩ s
        ⟨α.1, by
          have h := seqBFRank_lt_bound (L := L) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (by omega) α
          have heq : (⟨L - (k + 1), by omega⟩ : Fin L).succ = ⟨L - k, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq]; exact h⟩ := by
  simp only [CombTensor2D.toQttSeqBF]
  rw [dite_eq_left_of_eq_true (eq_true (show (⟨k, by omega⟩ : Fin (2 * L)).1 < L by simp; omega))]
  simp only [toQttLeftCore]
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ ((⟨k, by omega⟩ : Fin (2 * L)).1 + 1 = L) by
    simp; omega))]
  exact ttCores_congr C.branch₁ (by dsimp; omega) (by dsimp) rfl (by dsimp)

private lemma toQttSeqBF_cores_mid {R₁ k : ℕ} {r₁ r₂ : Fin (k + 1 + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last (k + 1)))] [NeZero (r₂ (Fin.last (k + 1)))]
    (C : CombTensor2D (k + 1) R₁ r₁ r₂ R)
    (α : Fin (seqBFRank (k + 1) R₁ r₁ r₂ ⟨k, by omega⟩)) (s : Fin 2)
    (γ : Fin (seqBFRank (k + 1) R₁ r₁ r₂ ⟨k + 1, by omega⟩)) :
    (C.toQttSeqBF (Nat.succ_pos k)).cores ⟨k, by omega⟩ α s γ =
      ∑ τ₀ : Fin (r₁ 0),
        C.spine₁ (finCongr (seqBFRank_mid (Nat.succ_pos k)) γ) τ₀ *
          C.branch₁.cores ⟨0, Nat.succ_pos k⟩ τ₀ s
            ⟨α.1, by
              have h := seqBFRank_lt_bound (L := k + 1) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂)
                (by omega) α
              have heq : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).succ = ⟨k + 1 - k, by omega⟩ :=
                Fin.ext (by simp)
              rw [heq]; exact h⟩ := by
  simp only [CombTensor2D.toQttSeqBF, toQttLeftCore, Nat.lt_succ_self, ↓reduceDIte]

private lemma toQttSeqBF_cores_right_first {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] (hL : 0 < L)
    (C : CombTensor2D L R₁ r₁ r₂ R) (γ : Fin (seqBFRank L R₁ r₁ r₂ ⟨L, by omega⟩)) (s : Fin 2)
    (β : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + 1, by omega⟩)) (hβ : β.1 < r₂ ⟨1, by omega⟩) :
    (C.toQttSeqBF hL).cores ⟨L, by omega⟩ γ s β =
      ∑ τ₀ : Fin (r₂ 0),
        C.spine₂ (finCongr (seqBFRank_mid hL) γ) τ₀ *
          C.branch₂.cores ⟨0, hL⟩ τ₀ s ⟨β.1, hβ⟩ := by
  simp only [CombTensor2D.toQttSeqBF]
  rw [dite_eq_right_of_eq_false (eq_false (by simp))]
  simp only [toQttRightCore]
  rw [dite_eq_left_of_eq_true (eq_true (by simp))]

private lemma toQttSeqBF_cores_gt {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] (hL : 0 < L)
    (C : CombTensor2D L R₁ r₁ r₂ R) {m : ℕ} (hm0 : m ≠ 0) (hm : m + 1 ≤ L)
    (α : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩))
    (hα : α.1 < r₂ ⟨m, by omega⟩) (s : Fin 2)
    (β : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m + 1, by omega⟩))
    (hβ : β.1 < r₂ ⟨m + 1, by omega⟩) :
    (C.toQttSeqBF hL).cores ⟨L + m, by omega⟩ α s β =
      C.branch₂.cores ⟨m, by omega⟩ ⟨α.1, hα⟩ s ⟨β.1, hβ⟩ := by
  simp only [CombTensor2D.toQttSeqBF]
  rw [dite_eq_right_of_eq_false (eq_false (by simp))]
  simp only [toQttRightCore]
  rw [dite_eq_right_of_eq_false (eq_false (by simp [hm0]))]
  exact ttCores_congr C.branch₂ (by dsimp; omega) (by dsimp) rfl (by dsimp)

private lemma qttBranchVec_eq_sum {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r (Fin.last L))] (hL : 0 < L) (g : TTDecomposition L (fun _ ↦ 2) r R)
    (x : Fin (2 ^ L)) (τ : Fin (r 0)) :
    qttBranchVec g x τ =
      ∑ γ : Fin (r ⟨1, by omega⟩),
        g.cores ⟨0, hL⟩ τ (binaryIndexEquiv L x ⟨0, hL⟩) γ *
          g.suffixMat 1 hL (binaryIndexEquiv L x) γ ⟨0, NeZero.pos (r (Fin.last L))⟩ := by
  have hstep := g.suffixMat_eq_slice_mul 0 hL (binaryIndexEquiv L x)
  have hmat := congrArg (fun M : Matrix _ _ R ↦
    M ⟨τ.1, τ.2⟩ ⟨0, NeZero.pos (r (Fin.last L))⟩) hstep
  rw [Matrix.mul_apply] at hmat
  rw [qttBranchVec_def]
  change g.suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L x) ⟨τ.1, τ.2⟩
      ⟨0, NeZero.pos (r (Fin.last L))⟩ = _
  rw [hmat]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [TTDecomposition.slice_apply]
  rfl

private lemma prefixMat_left_lt_toQttSeqBF {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) :
    ∀ (k : ℕ) (hk : k < L)
      (β : Fin (seqBFRank L R₁ r₁ r₂ ⟨k, by omega⟩))
      (hβ : β.1 < r₁ ⟨L - k, by omega⟩),
      ((C.toQttSeqBF hL).prefixMat k (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ β =
        C.branch₁.suffixMat (L - k) (by omega) (binaryIndexEquiv L i) ⟨β.1, hβ⟩
          ⟨0, NeZero.pos (r₁ (Fin.last L))⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk β hβ
    have hβ0 : β.1 = 0 := by
      have := β.2; have h1 : seqBFRank L R₁ r₁ r₂ ⟨0, by omega⟩ = 1 := by simp [seqBFRank]
      omega
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply,
      suffixMat_last_entry C.branch₁ (binaryIndexEquiv L i) (by omega) (Nat.sub_zero L)]
    have hfin : (⟨0, by simp⟩ : Fin (seqBFRank L R₁ r₁ r₂ ⟨0, by omega⟩)) = β :=
      Fin.ext hβ0.symm
    simp only [hfin, hβ0, ↓reduceIte]
  | succ k ih =>
    intro hk β hβ
    have hk_lt : k < L := by omega
    have hstep := C.branch₁.suffixMat_eq_slice_mul (L - (k + 1)) (by omega) (binaryIndexEquiv L i)
    have hmat := congrArg (fun M : Matrix _ _ R ↦
      M ⟨β.1, hβ⟩ ⟨0, NeZero.pos (r₁ (Fin.last L))⟩) hstep
    rw [Matrix.mul_apply] at hmat
    simp_rw [TTDecomposition.slice_apply] at hmat
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, hmat]
    simp_rw [TTDecomposition.slice_apply]
    have hcore : ∀ α : Fin (seqBFRank L R₁ r₁ r₂ ⟨k, by omega⟩),
        (C.toQttSeqBF hL).cores ⟨k, by omega⟩ α (seqBFIndex L i j ⟨k, by omega⟩) β =
          C.branch₁.cores ⟨L - (k + 1), by omega⟩ ⟨β.1, hβ⟩
            (binaryIndexEquiv L i ⟨L - (k + 1), by omega⟩)
            ⟨α.1, by
              have h := seqBFRank_lt_bound (L := L) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) hk_lt α
              have heq : (⟨L - (k + 1), by omega⟩ : Fin L).succ = ⟨L - k, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [heq]; exact h⟩ := fun α ↦ by
      rw [toQttSeqBF_cores_lt hL C hk α _ β hβ, seqBFIndex_left_bit i j hk_lt]
    simp_rw [hcore]
    by_cases hk0 : k = 0
    · subst hk0
      have hsub1 : (Finset.univ : Finset (Fin (seqBFRank L R₁ r₁ r₂ ⟨0, by omega⟩))) =
          {⟨0, by simp⟩} := by
        ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have := α.2; have h1 : seqBFRank L R₁ r₁ r₂ ⟨0, by omega⟩ = 1 := by simp [seqBFRank]
        omega
      rw [hsub1, Finset.sum_singleton]
      have h0L : (0 : ℕ) < r₁ ⟨L - 0, by omega⟩ := by
        simpa [Fin.last] using NeZero.pos (r₁ (Fin.last L))
      rw [ih hk_lt ⟨0, by simp⟩ h0L]
      have hz0 : (0 : ℕ) < r₁ (⟨L - (0 + 1), by omega⟩ : Fin L).succ := by
        have hql : (⟨L - (0 + 1), by omega⟩ : Fin L).succ = Fin.last L :=
          Fin.ext (by simp; omega)
        rw [hql]; exact NeZero.pos _
      rw [Finset.sum_eq_single ⟨0, hz0⟩]
      · rw [mul_comm]; exact congrArg₂ (· * ·) (ttCores_congr C.branch₁ rfl rfl rfl rfl)
          (suffixMat_congr_idx C.branch₁ (binaryIndexEquiv L i) (a := L - 0)
            (b := L - (0 + 1) + 1) (by omega) rfl rfl)
      · intro γ _ hγ
        rw [suffixMat_last_entry C.branch₁ (binaryIndexEquiv L i) (by omega) (by simp; omega)]
        have hne : γ.1 ≠ 0 := fun h ↦ hγ (Fin.ext h)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hcard : seqBFRank L R₁ r₁ r₂ ⟨k, by omega⟩ =
          r₁ (⟨L - (k + 1), by omega⟩ : Fin L).succ := by
        rw [seqBFRank_lt (k := ⟨k, by omega⟩) hk0 hk_lt]
        exact congrArg r₁ (Fin.ext (by simp; omega))
      refine Fintype.sum_equiv (finCongr hcard) _ _ fun α ↦ ?_
      have hα_lt : α.1 < r₁ ⟨L - k, by omega⟩ := by
        have : (⟨L - (k + 1), by omega⟩ : Fin L).succ = ⟨L - k, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [← this]; exact (finCongr hcard α).2
      rw [ih hk_lt α hα_lt, mul_comm]
      exact congrArg₂ (· * ·) (ttCores_congr C.branch₁ rfl rfl rfl rfl)
        (suffixMat_congr_idx C.branch₁ (binaryIndexEquiv L i) (a := L - k)
          (b := L - (k + 1) + 1) (by omega) rfl rfl)

private lemma prefixMat_mid_toQttSeqBF {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L))
    (γ : Fin (seqBFRank L R₁ r₁ r₂ ⟨L, by omega⟩)) :
    ((C.toQttSeqBF hL).prefixMat L (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ γ =
      C.factor₁ i (finCongr (seqBFRank_mid hL) γ) := by
  obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  subst hk
  rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
  simp_rw [TTDecomposition.slice_apply]
  have hcore : ∀ α : Fin (seqBFRank (k + 1) R₁ r₁ r₂ ⟨k, by omega⟩),
      (C.toQttSeqBF hL).cores ⟨k, by omega⟩ α (seqBFIndex (k + 1) i j ⟨k, by omega⟩) γ =
      ∑ τ₀ : Fin (r₁ 0),
        C.spine₁ (finCongr (seqBFRank_mid hL) γ) τ₀ *
          C.branch₁.cores ⟨0, hL⟩ τ₀ (binaryIndexEquiv (k + 1) i ⟨0, hL⟩)
            ⟨α.1, by
              have h := seqBFRank_lt_bound (L := k + 1) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂)
                (Nat.lt_succ_self k) α
              have heq : (⟨0, hL⟩ : Fin (k + 1)).succ = ⟨k + 1 - k, by omega⟩ := Fin.ext (by simp)
              rw [heq]; exact h⟩ := fun α ↦ by
    rw [toQttSeqBF_cores_mid C α _ γ, seqBFIndex_left_bit i j (Nat.lt_succ_self k)]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ congr_arg₂ (· * ·) rfl
      (ttCores_congr C.branch₁ rfl rfl (congrArg (binaryIndexEquiv (k + 1) i)
        (Fin.ext (by dsimp; omega))) rfl)
  simp_rw [hcore, Finset.mul_sum]
  rw [Finset.sum_comm, CombTensor2D.factor₁_def]
  refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
  have hmul : ∑ α : Fin (seqBFRank (k + 1) R₁ r₁ r₂ ⟨k, by omega⟩),
      ((C.toQttSeqBF hL).prefixMat k (by omega) (seqBFIndex (k + 1) i j)) ⟨0, by simp⟩ α *
        (C.spine₁ (finCongr (seqBFRank_mid hL) γ) τ₀ *
          C.branch₁.cores ⟨0, hL⟩ τ₀ (binaryIndexEquiv (k + 1) i ⟨0, hL⟩)
            ⟨α.1, by
              have h := seqBFRank_lt_bound (L := k + 1) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂)
                (Nat.lt_succ_self k) α
              have heq : (⟨0, hL⟩ : Fin (k + 1)).succ = ⟨k + 1 - k, by omega⟩ := Fin.ext (by simp)
              rw [heq]; exact h⟩) =
      C.spine₁ (finCongr (seqBFRank_mid hL) γ) τ₀ *
        ∑ α : Fin (seqBFRank (k + 1) R₁ r₁ r₂ ⟨k, by omega⟩),
          ((C.toQttSeqBF hL).prefixMat k (by omega) (seqBFIndex (k + 1) i j)) ⟨0, by simp⟩ α *
            C.branch₁.cores ⟨0, hL⟩ τ₀ (binaryIndexEquiv (k + 1) i ⟨0, hL⟩)
              ⟨α.1, by
                have h := seqBFRank_lt_bound (L := k + 1) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂)
                  (Nat.lt_succ_self k) α
                have heq : (⟨0, hL⟩ : Fin (k + 1)).succ = ⟨k + 1 - k, by omega⟩ :=
                  Fin.ext (by simp)
                rw [heq]; exact h⟩ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hmul, qttBranchVec_eq_sum hL C.branch₁ i τ₀]; congr 1
  by_cases hk0 : k = 0
  · subst hk0
    have hsub1 : (Finset.univ : Finset (Fin (seqBFRank 1 R₁ r₁ r₂ ⟨0, by omega⟩))) =
        {⟨0, by simp⟩} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have := α.2; have h1' : seqBFRank 1 R₁ r₁ r₂ ⟨0, by omega⟩ = 1 := by simp [seqBFRank]
      omega
    rw [hsub1, Finset.sum_singleton]
    have hp0 : ((C.toQttSeqBF hL).prefixMat 0 (by omega) (seqBFIndex 1 i j)) ⟨0, by simp⟩
        ⟨0, by simp⟩ = 1 := by
      rw [TTDecomposition.prefixMat_zero, Matrix.one_apply, ite_eq_left rfl]
    rw [hp0, one_mul]
    have h1_last : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    have hz1 : 0 < r₁ ⟨1, by omega⟩ := by rw [h1_last]; exact NeZero.pos _
    rw [Finset.sum_eq_single ⟨0, hz1⟩]
    · rw [suffixMat_last_entry C.branch₁ (binaryIndexEquiv 1 i) (by omega) rfl]
      simp
    · intro x _ hx
      rw [suffixMat_last_entry C.branch₁ (binaryIndexEquiv 1 i) (by omega) rfl]
      have hne : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hcard : seqBFRank (k + 1) R₁ r₁ r₂ ⟨k, by omega⟩ = r₁ ⟨1, by omega⟩ := by
      rw [seqBFRank_lt (k := ⟨k, by omega⟩) hk0 (Nat.lt_succ_self k)]
      exact congrArg r₁ (Fin.ext (by simp))
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun α ↦ ?_
    have hα_lt : α.1 < r₁ ⟨k + 1 - k, by omega⟩ := by
      have : (⟨1, by omega⟩ : Fin (k + 2)) = ⟨k + 1 - k, by omega⟩ := Fin.ext (by simp)
      rw [← this]; exact (finCongr hcard α).2
    rw [prefixMat_left_lt_toQttSeqBF hL C i j k (Nat.lt_succ_self k) α hα_lt, mul_comm]
    exact congrArg₂ (· * ·) (ttCores_congr C.branch₁ rfl rfl rfl rfl)
      (suffixMat_congr_idx C.branch₁ (binaryIndexEquiv (k + 1) i) (a := k + 1 - k) (b := 0 + 1)
        (by omega) rfl rfl)

private lemma prefixMat_right_toQttSeqBF {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ L)
      (β : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩))
      (hβ : β.1 < r₂ ⟨m, by omega⟩),
      ((C.toQttSeqBF hL).prefixMat (L + m) (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ β =
        ∑ γ : Fin R₁, C.factor₁ i γ *
          ∑ τ₀ : Fin (r₂ 0), C.spine₂ γ τ₀ *
            (C.branch₂.prefixMat m (by omega) (binaryIndexEquiv L j)) τ₀ ⟨β.1, hβ⟩ := by
  intro m hm1 hm
  induction m with
  | zero => exact absurd hm1 (by decide)
  | succ m ih =>
    intro β hβ
    have hfinL : (⟨L + (m + 1), by omega⟩ : Fin (2 * L + 1)) = ⟨L + m + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    let β' : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m + 1, by omega⟩) :=
      finCongr (congr_arg (seqBFRank L R₁ r₁ r₂) hfinL) β
    have hp_step : ((C.toQttSeqBF hL).prefixMat (L + m + 1) (by omega) (seqBFIndex L i j))
          ⟨0, by simp⟩ β' =
        ∑ α : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩),
          ((C.toQttSeqBF hL).prefixMat (L + m) (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ α *
            (C.toQttSeqBF hL).cores ⟨L + m, by omega⟩ α (seqBFIndex L i j ⟨L + m, by omega⟩)
              β' := by
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]; simp_rw [TTDecomposition.slice_apply]
    rw [prefixMat_congr_idx (C.toQttSeqBF hL) (seqBFIndex L i j) (a := L + (m + 1))
      (b := L + m + 1) (hb := by omega) (by omega) rfl (u := β) (v := β') rfl, hp_step,
      seqBFIndex_right_bit i j hm]
    by_cases hm0 : m = 0
    · subst hm0
      have hcard0 : seqBFRank L R₁ r₁ r₂ ⟨L, by omega⟩ = R₁ := seqBFRank_mid hL
      have hsum_conv := Fintype.sum_equiv (finCongr hcard0)
        (fun γ ↦ ((C.toQttSeqBF hL).prefixMat L (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ γ *
          (C.toQttSeqBF hL).cores ⟨L, by omega⟩ γ (binaryIndexEquiv L j ⟨0, hm⟩) β')
        (fun γ ↦ C.factor₁ i γ *
          ∑ τ₀ : Fin (r₂ 0), C.spine₂ γ τ₀ *
            C.branch₂.cores ⟨0, hL⟩ τ₀ (binaryIndexEquiv L j ⟨0, hm⟩) ⟨β.1, hβ⟩)
        (fun γ ↦ by
          rw [prefixMat_mid_toQttSeqBF hL C i j γ,
            toQttSeqBF_cores_right_first hL C γ _ β' hβ]; rfl)
      simp only [Nat.add_zero] at hsum_conv ⊢
      rw [hsum_conv]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      refine congr_arg₂ (· * ·) rfl (congr_arg₂ (· * ·) rfl ?_)
      symm
      rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul]
      exact C.branch₂.slice_apply ⟨0, hm⟩ (binaryIndexEquiv L j ⟨0, hm⟩) τ₀ ⟨β.1, hβ⟩
    · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hcard : seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩ = r₂ ⟨m, by omega⟩ := by
        rw [seqBFRank_gt (L := L) (R₁ := R₁) (r₁ := r₁) (r₂ := r₂) (k := ⟨L + m, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)]
        exact congrArg r₂ (Fin.ext (by dsimp; omega))
      have hα_lt : ∀ α : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩), α.1 < r₂ ⟨m, by omega⟩ :=
        fun α ↦ by rw [← hcard]; exact α.2
      have hcore : ∀ α : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩),
          (C.toQttSeqBF hL).cores ⟨L + m, by omega⟩ α (binaryIndexEquiv L j ⟨m, hm⟩) β' =
          C.branch₂.cores ⟨m, hm⟩ ⟨α.1, hα_lt α⟩
            (binaryIndexEquiv L j ⟨m, hm⟩) ⟨β.1, hβ⟩ := fun α ↦ by
        rw [toQttSeqBF_cores_gt hL C hm0 hm α (hα_lt α) _ β' hβ]
        exact ttCores_congr C.branch₂ rfl rfl rfl rfl
      have hih_eq : ∀ α : Fin (seqBFRank L R₁ r₁ r₂ ⟨L + m, by omega⟩),
          ((C.toQttSeqBF hL).prefixMat (L + m) (by omega) (seqBFIndex L i j)) ⟨0, by simp⟩ α =
            ∑ γ : Fin R₁, C.factor₁ i γ *
              ∑ τ₀ : Fin (r₂ 0), C.spine₂ γ τ₀ *
                (C.branch₂.prefixMat m (by omega) (binaryIndexEquiv L j)) τ₀
                  ⟨α.1, hα_lt α⟩ :=
        fun α ↦ ih hmpos (by omega) α (hα_lt α)
      simp_rw [hih_eq, hcore, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      have hbr_entry : C.branch₂.prefixMat (m + 1) hm (binaryIndexEquiv L j) τ₀ ⟨β.1, hβ⟩ =
          ∑ x : Fin (r₂ ⟨m, by omega⟩),
            C.branch₂.prefixMat m (by omega) (binaryIndexEquiv L j) τ₀ x *
              C.branch₂.cores ⟨m, hm⟩ x (binaryIndexEquiv L j ⟨m, hm⟩) ⟨β.1, hβ⟩ := by
        have hstep := C.branch₂.prefixMat_succ m hm (binaryIndexEquiv L j)
        have hmat := congrArg (fun M : Matrix _ _ R ↦ M ⟨τ₀.1, τ₀.2⟩ ⟨β.1, hβ⟩) hstep
        rw [Matrix.mul_apply] at hmat
        change C.branch₂.prefixMat (m + 1) hm (binaryIndexEquiv L j) ⟨τ₀.1, τ₀.2⟩ ⟨β.1, hβ⟩ = _
        rw [hmat]
        refine Finset.sum_congr rfl fun x _ ↦ congr_arg₂ (· * ·)
          (prefixMat_congr_idx C.branch₂ (binaryIndexEquiv L j) rfl rfl rfl)
          (C.branch₂.slice_apply ⟨m, hm⟩ (binaryIndexEquiv L j ⟨m, hm⟩) x ⟨β.1, hβ⟩)
      rw [hbr_entry, Finset.mul_sum, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr hcard) _ _ fun α ↦ ?_
      have hcast : (⟨α.1, hα_lt α⟩ : Fin (r₂ ⟨m, by omega⟩)) = finCongr hcard α := Fin.ext rfl
      rw [hcast]; ring

/-- Evaluating the `seq(BF)` QTT conversion of a 2D CTN recovers `C.eval i j`. -/
theorem CombTensor2D.eval_toQttSeqBF {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) :
    (C.toQttSeqBF hL).eval (seqBFIndex L i j) = C.eval i j := by
  rw [TTDecomposition.eval_def]
  have h2L : L + L = 2 * L := by omega
  have hlast_eq : (⟨L + L, by omega⟩ : Fin (2 * L + 1)) = Fin.last (2 * L) := Fin.ext h2L
  have h0_last : (0 : ℕ) < seqBFRank L R₁ r₁ r₂ ⟨L + L, by omega⟩ := by
    rw [hlast_eq, seqBFRank_last]; exact Nat.one_pos
  have h0_lt : (0 : ℕ) < r₂ (Fin.last L) := NeZero.pos _
  have h := prefixMat_right_toQttSeqBF hL C i j L hL le_rfl ⟨0, h0_last⟩
    (by simpa [Fin.last] using h0_lt)
  have hlhs : ((C.toQttSeqBF hL).prefixMat (2 * L) le_rfl (seqBFIndex L i j))
        ⟨0, NeZero.pos (seqBFRank L R₁ r₁ r₂ 0)⟩
        ⟨0, NeZero.pos (seqBFRank L R₁ r₁ r₂ (Fin.last (2 * L)))⟩ =
      ((C.toQttSeqBF hL).prefixMat (L + L) (by omega) (seqBFIndex L i j))
        ⟨0, by simp⟩ ⟨0, h0_last⟩ :=
    prefixMat_congr_idx (C.toQttSeqBF hL) (seqBFIndex L i j) h2L.symm rfl rfl
  rw [hlhs, h, CombTensor2D.eval_def]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [CombTensor2D.factor₂_def]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₀ _ ↦ congr_arg₂ (· * ·) rfl ?_
  rw [qttBranchVec_def]
  have hps := C.branch₂.prefixMat_mul_suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L j)
  rw [TTDecomposition.prefixMat_zero, Matrix.one_mul] at hps
  have hps_entry := congrArg (fun M : Matrix _ _ R ↦ M τ₀ ⟨0, h0_lt⟩) hps
  rw [← hps_entry]

/-- Left-branch bond-rank profile induced by splitting a length-`2 * L` QTT at middle bond `L`. -/
@[expose] def seqBFLeftRank (L : ℕ) (r : Fin (2 * L + 1) → ℕ) (q : Fin (L + 1)) : ℕ :=
  r ⟨L - q.1, by omega⟩

/-- Right-branch bond-rank profile induced by splitting a length-`2 * L` QTT at middle bond `L`. -/
@[expose] def seqBFRightRank (L : ℕ) (r : Fin (2 * L + 1) → ℕ) (q : Fin (L + 1)) : ℕ :=
  r ⟨L + q.1, by omega⟩

/-- Terminal bond rank of `seqBFLeftRank` inherits `NeZero` from the left boundary bond `r 0`. -/
@[expose] instance instNeZeroSeqBFLeftRankLast (L : ℕ) (r : Fin (2 * L + 1) → ℕ) [NeZero (r 0)] :
    NeZero (seqBFLeftRank L r (Fin.last L)) := by
  have h : seqBFLeftRank L r (Fin.last L) = r 0 := by simp [seqBFLeftRank]
  rw [h]; infer_instance

/-- Terminal bond rank of `seqBFRightRank` inherits `NeZero` from the right boundary bond
`r (Fin.last (2 * L))`. -/
@[expose] instance instNeZeroSeqBFRightRankLast (L : ℕ) (r : Fin (2 * L + 1) → ℕ)
    [NeZero (r (Fin.last (2 * L)))] :
    NeZero (seqBFRightRank L r (Fin.last L)) := by
  have h : seqBFRightRank L r (Fin.last L) = r (Fin.last (2 * L)) := by
    simp only [seqBFRightRank, Fin.last]
    exact congrArg r (Fin.ext (by simp; omega))
  rw [h]; infer_instance

/-- Converts an arbitrary length-`2 * L` QTT decomposition `Q` into a 2D comb tensor network with
spine rank `r ⟨L, _⟩` and identity spine cores. -/
@[expose] def CombTensor2D.ofQttSeqBF {L : ℕ} {r : Fin (2 * L + 1) → ℕ} {R : Type*} [Semiring R]
    (Q : TTDecomposition (2 * L) (fun _ ↦ 2) r R) :
    CombTensor2D L (r ⟨L, by omega⟩) (seqBFLeftRank L r) (seqBFRightRank L r) R where
  spine₁ γ τ := if γ.1 = τ.1 then 1 else 0
  spine₂ γ τ := if γ.1 = τ.1 then 1 else 0
  branch₁ :=
    { cores q α s β :=
        Q.cores ⟨L - 1 - q.1, by omega⟩ ⟨β.1, by
          have h : (⟨L - 1 - q.1, by omega⟩ : Fin (2 * L)).castSucc = ⟨L - q.succ.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h]; exact β.2⟩ s ⟨α.1, by
          have h : (⟨L - 1 - q.1, by omega⟩ : Fin (2 * L)).succ = ⟨L - q.castSucc.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h]; exact α.2⟩ }
  branch₂ :=
    { cores q α s β :=
        Q.cores ⟨L + q.1, by omega⟩ ⟨α.1, by
          have h : (⟨L + q.1, by omega⟩ : Fin (2 * L)).castSucc = ⟨L + q.castSucc.1, by omega⟩ :=
            Fin.ext (by simp)
          rw [h]; exact α.2⟩ s ⟨β.1, by
          have h : (⟨L + q.1, by omega⟩ : Fin (2 * L)).succ = ⟨L + q.succ.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h]; exact β.2⟩ }

private lemma branch₁_suffix_ofQttSeqBF {L : ℕ} {r : Fin (2 * L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] (Q : TTDecomposition (2 * L) (fun _ ↦ 2) r R)
    (i j : Fin (2 ^ L)) :
    ∀ (k : ℕ) (hk : k ≤ L) (β : Fin (r ⟨k, by omega⟩))
      (hβ : β.1 < seqBFLeftRank L r ⟨L - k, by omega⟩),
      (CombTensor2D.ofQttSeqBF Q).branch₁.suffixMat (L - k) (by omega) (binaryIndexEquiv L i)
        ⟨β.1, hβ⟩ ⟨0, NeZero.pos (seqBFLeftRank L r (Fin.last L))⟩ =
      (Q.prefixMat k (by omega) (seqBFIndex L i j)) ⟨0, NeZero.pos (r 0)⟩ β := by
  intro k hk
  induction k with
  | zero =>
    intro β hβ
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply,
      suffixMat_last_entry (CombTensor2D.ofQttSeqBF Q).branch₁ (binaryIndexEquiv L i) (by omega)
        (Nat.sub_zero L)]
    exact if_congr ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩ rfl rfl
  | succ k ih =>
    intro β hβ
    have hstep := (CombTensor2D.ofQttSeqBF Q).branch₁.suffixMat_eq_slice_mul (L - (k + 1))
      (by omega) (binaryIndexEquiv L i)
    have h0b : 0 < seqBFLeftRank L r (Fin.last L) := NeZero.pos _
    have hsuf := congrArg (fun M : Matrix _ _ R ↦
      M ⟨β.1, by simpa using hβ⟩ ⟨0, h0b⟩) hstep
    rw [Matrix.mul_apply] at hsuf
    simp_rw [TTDecomposition.slice_apply] at hsuf
    have hp_step := Q.prefixMat_succ k (by omega) (seqBFIndex L i j)
    have hpref := congrArg (fun M : Matrix _ _ R ↦ M ⟨0, NeZero.pos (r 0)⟩ β) hp_step
    rw [Matrix.mul_apply] at hpref
    simp_rw [TTDecomposition.slice_apply] at hpref
    rw [suffixMat_congr_idx (CombTensor2D.ofQttSeqBF Q).branch₁ (binaryIndexEquiv L i)
      (a := L - (k + 1)) (b := L - (k + 1)) (hb := by omega) rfl rfl rfl, hsuf, hpref,
      seqBFIndex_left_bit i j hk]
    have hrk : seqBFLeftRank L r ⟨L - (k + 1) + 1, by omega⟩ = r ⟨k, by omega⟩ := by
      simp only [seqBFLeftRank]; exact congrArg r (Fin.ext (by simp; omega))
    refine Fintype.sum_equiv (finCongr hrk) _ _ fun α ↦ ?_
    have hα_l : α.1 < seqBFLeftRank L r ⟨L - k, by omega⟩ := by
      have : (⟨L - k, by omega⟩ : Fin (L + 1)) = ⟨L - (k + 1) + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this]; exact α.2
    have hih := ih (Nat.le_of_lt hk) (finCongr hrk α) hα_l
    rw [suffixMat_congr_idx (CombTensor2D.ofQttSeqBF Q).branch₁ (binaryIndexEquiv L i)
      (a := L - (k + 1) + 1) (b := L - k) (hb := Nat.sub_le L k) (by omega) (u := α)
      (v := ⟨(finCongr hrk α).1, hα_l⟩) rfl rfl, hih, mul_comm]
    refine congrArg₂ (· * ·) (prefixMat_congr_idx Q (seqBFIndex L i j) rfl rfl (by simp))
      (ttCores_congr Q (by dsimp; omega) (by dsimp) rfl (by dsimp))

private lemma branch₂_suffix_ofQttSeqBF {L : ℕ} {r : Fin (2 * L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r (Fin.last (2 * L)))] (Q : TTDecomposition (2 * L) (fun _ ↦ 2) r R)
    (i j : Fin (2 ^ L)) :
    ∀ (m : ℕ) (hm : m ≤ L) (α : Fin (seqBFRightRank L r ⟨m, by omega⟩)),
      (CombTensor2D.ofQttSeqBF Q).branch₂.suffixMat m hm (binaryIndexEquiv L j) α
        ⟨0, NeZero.pos (seqBFRightRank L r (Fin.last L))⟩ =
      (Q.suffixMat (L + m) (by omega) (seqBFIndex L i j))
        ⟨α.1, by simpa [seqBFRightRank] using α.2⟩ ⟨0, NeZero.pos (r (Fin.last (2 * L)))⟩ := by
  intro m hm
  have hsub : ∀ d : ℕ, ∀ (m : ℕ) (hm : m ≤ L), L - m = d →
      ∀ (α : Fin (seqBFRightRank L r ⟨m, by omega⟩)),
        (CombTensor2D.ofQttSeqBF Q).branch₂.suffixMat m hm (binaryIndexEquiv L j) α
          ⟨0, NeZero.pos (seqBFRightRank L r (Fin.last L))⟩ =
        (Q.suffixMat (L + m) (by omega) (seqBFIndex L i j))
          ⟨α.1, by simpa [seqBFRightRank] using α.2⟩
          ⟨0, NeZero.pos (r (Fin.last (2 * L)))⟩ := by
    intro d
    induction d with
    | zero =>
      intro m hm hmd α
      have hmL : m = L := by omega
      rw [suffixMat_last_entry (CombTensor2D.ofQttSeqBF Q).branch₂ (binaryIndexEquiv L j)
        hm hmL, suffixMat_last_entry Q (seqBFIndex L i j) (by omega) (by omega)]
    | succ d ih =>
      intro m hm hmd α
      have hm_lt : m < L := by omega
      have hb := (CombTensor2D.ofQttSeqBF Q).branch₂.suffixMat_eq_slice_mul m hm_lt
        (binaryIndexEquiv L j)
      have hq := Q.suffixMat_eq_slice_mul (L + m) (by omega) (seqBFIndex L i j)
      have h0b : 0 < seqBFRightRank L r (Fin.last L) := NeZero.pos _
      have hb_e := congrArg (fun M : Matrix _ _ R ↦ M α ⟨0, h0b⟩) hb
      have hq_e := congrArg (fun M : Matrix _ _ R ↦
        M ⟨α.1, by simpa [seqBFRightRank] using α.2⟩
          ⟨0, NeZero.pos (r (Fin.last (2 * L)))⟩) hq
      rw [Matrix.mul_apply] at hb_e hq_e
      simp_rw [TTDecomposition.slice_apply] at hb_e hq_e
      rw [hb_e, hq_e, seqBFIndex_right_bit i j hm_lt]
      have hrk : seqBFRightRank L r ⟨m + 1, by omega⟩ = r ⟨L + m + 1, by omega⟩ := by
        simp only [seqBFRightRank]; exact congrArg r (Fin.ext (by simp; omega))
      refine Fintype.sum_equiv (finCongr hrk) _ _ fun γ ↦ ?_
      have hih := ih (m + 1) hm_lt (by omega) γ
      rw [hih]
      exact congrArg₂ (· * ·) (ttCores_congr Q rfl rfl rfl (by simp))
        (suffixMat_congr_idx Q (seqBFIndex L i j) (a := L + (m + 1)) (b := L + m + 1)
          (by omega) rfl rfl)
  exact hsub (L - m) m hm rfl

/-- Evaluating `CombTensor2D.ofQttSeqBF Q` at `(i, j)` recovers `Q.eval (seqBFIndex L i j)`. -/
theorem CombTensor2D.eval_ofQttSeqBF {L : ℕ} {r : Fin (2 * L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last (2 * L)))]
    (Q : TTDecomposition (2 * L) (fun _ ↦ 2) r R) (i j : Fin (2 ^ L)) :
    (CombTensor2D.ofQttSeqBF Q).eval i j = Q.eval (seqBFIndex L i j) := by
  rw [Q.eval_eq_prefixMat_mul_suffixMat L (by omega) (seqBFIndex L i j), Matrix.mul_apply,
    CombTensor2D.eval_def]
  refine Finset.sum_congr rfl fun γ _ ↦ congr_arg₂ (· * ·) ?_ ?_
  · have hlt0 : γ.1 < seqBFLeftRank L r 0 := by
      unfold seqBFLeftRank; simp only [Fin.val_zero, Nat.sub_zero]; exact γ.2
    rw [CombTensor2D.factor₁_def, Finset.sum_eq_single ⟨γ.1, hlt0⟩]
    · have hsp : (CombTensor2D.ofQttSeqBF Q).spine₁ γ ⟨γ.1, hlt0⟩ = 1 :=
        ite_eq_left rfl
      rw [hsp, one_mul, qttBranchVec_def]
      have hlt : γ.1 < seqBFLeftRank L r ⟨L - L, by omega⟩ := by
        have heq : (⟨L - (⟨L - L, by omega⟩ : Fin (L + 1)).1, by omega⟩ : Fin (2 * L + 1)) =
            ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
        change γ.1 < r _
        rw [heq]; exact γ.2
      have h0b : 0 < seqBFLeftRank L r (Fin.last L) := NeZero.pos _
      have hsuf_eq : (CombTensor2D.ofQttSeqBF Q).branch₁.suffixMat 0 (Nat.zero_le L)
            (binaryIndexEquiv L i) ⟨γ.1, hlt0⟩ ⟨0, h0b⟩ =
          (CombTensor2D.ofQttSeqBF Q).branch₁.suffixMat (L - L) (by omega)
            (binaryIndexEquiv L i) ⟨γ.1, hlt⟩ ⟨0, h0b⟩ :=
        suffixMat_congr_idx (CombTensor2D.ofQttSeqBF Q).branch₁ (binaryIndexEquiv L i)
          (a := 0) (b := L - L) (hb := by omega) (by omega)
          (u := ⟨γ.1, hlt0⟩) (v := ⟨γ.1, hlt⟩) rfl rfl
      exact hsuf_eq.trans (branch₁_suffix_ofQttSeqBF Q i j L le_rfl γ hlt)
    · intro τ _ hτ
      have hne : γ.1 ≠ τ.1 := fun h ↦ hτ (Fin.ext h.symm)
      simp [CombTensor2D.ofQttSeqBF, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [CombTensor2D.factor₂_def, Finset.sum_eq_single ⟨γ.1, by simp [seqBFRightRank]⟩]
    · have hsp : (CombTensor2D.ofQttSeqBF Q).spine₂ γ ⟨γ.1, by simp [seqBFRightRank]⟩ = 1 :=
        ite_eq_left rfl
      rw [hsp, one_mul, qttBranchVec_def]
      exact branch₂_suffix_ofQttSeqBF Q i j 0 (Nat.zero_le L) _
    · intro τ _ hτ
      have hne : γ.1 ≠ τ.1 := fun h ↦ hτ (Fin.ext h.symm)
      simp [CombTensor2D.ofQttSeqBF, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end SeqBF

/-! ### 4. Storage counts and bounded-rank predicates -/

section Storage

/-- Scalar parameter count of a 2D comb tensor network with spine rank `R₁` and branch rank
profiles `r₁, r₂ : Fin (L + 1) → ℕ`. -/
@[expose] def CombTensor2D.storageCount (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) : ℕ :=
  R₁ * r₁ 0 + R₁ * r₂ 0 +
    ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
    ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ

theorem CombTensor2D.storageCount_def (L R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    CombTensor2D.storageCount L R₁ r₁ r₂ =
      R₁ * r₁ 0 + R₁ * r₂ 0 +
        ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ := rfl

/-- Scalar parameter count of a 3D comb tensor network with spine ranks `(R₁, R₂)` and branch
rank profiles `r₁, r₂, r₃ : Fin (L + 1) → ℕ`. -/
@[expose] def CombTensor3D.storageCount (L R₁ R₂ : ℕ) (r₁ r₂ r₃ : Fin (L + 1) → ℕ) : ℕ :=
  R₁ * r₁ 0 + R₁ * R₂ * r₂ 0 + R₂ * r₃ 0 +
    ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
    ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ +
    ∑ ℓ : Fin L, 2 * r₃ ℓ.castSucc * r₃ ℓ.succ

theorem CombTensor3D.storageCount_def (L R₁ R₂ : ℕ) (r₁ r₂ r₃ : Fin (L + 1) → ℕ) :
    CombTensor3D.storageCount L R₁ R₂ r₁ r₂ r₃ =
      R₁ * r₁ 0 + R₁ * R₂ * r₂ 0 + R₂ * r₃ 0 +
        ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₃ ℓ.castSucc * r₃ ℓ.succ := rfl

/-- Predicate asserting that `A : Fin (2 ^ L) → Fin (2 ^ L) → R` admits an exact 2D CTN
representation with spine rank `R₁ ≥ 1` and branch ranks `r₁, r₂` (`r_p(L) = 1`). -/
@[expose]
def AdmitsCombRanks2D {L : ℕ} {R : Type*} [Semiring R] (R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ)
    (A : Fin (2 ^ L) → Fin (2 ^ L) → R) : Prop :=
  0 < R₁ ∧ r₁ (Fin.last L) = 1 ∧ r₂ (Fin.last L) = 1 ∧
    ∃ (_ : NeZero (r₁ (Fin.last L))) (_ : NeZero (r₂ (Fin.last L)))
      (C : CombTensor2D L R₁ r₁ r₂ R), ∀ i j, C.eval i j = A i j

theorem admitsCombRanks2D_def {L : ℕ} {R : Type*} [Semiring R] (R₁ : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ)
    (A : Fin (2 ^ L) → Fin (2 ^ L) → R) :
    AdmitsCombRanks2D R₁ r₁ r₂ A ↔
      0 < R₁ ∧ r₁ (Fin.last L) = 1 ∧ r₂ (Fin.last L) = 1 ∧
        ∃ (_ : NeZero (r₁ (Fin.last L))) (_ : NeZero (r₂ (Fin.last L)))
          (C : CombTensor2D L R₁ r₁ r₂ R), ∀ i j, C.eval i j = A i j := Iff.rfl

/-- Predicate asserting that `A : Fin (2 ^ L) → Fin (2 ^ L) → Fin (2 ^ L) → R` admits an exact 3D
CTN representation with spine ranks `R₁, R₂ ≥ 1` and branch ranks `r₁, r₂, r₃` (`r_p(L) = 1`). -/
@[expose] def AdmitsCombRanks3D {L : ℕ} {R : Type*} [Semiring R] (R₁ R₂ : ℕ)
    (r₁ r₂ r₃ : Fin (L + 1) → ℕ) (A : Fin (2 ^ L) → Fin (2 ^ L) → Fin (2 ^ L) → R) : Prop :=
  0 < R₁ ∧ 0 < R₂ ∧ r₁ (Fin.last L) = 1 ∧ r₂ (Fin.last L) = 1 ∧ r₃ (Fin.last L) = 1 ∧
    ∃ (_ : NeZero (r₁ (Fin.last L))) (_ : NeZero (r₂ (Fin.last L)))
      (_ : NeZero (r₃ (Fin.last L))) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R),
      ∀ i j k, C.eval i j k = A i j k

theorem admitsCombRanks3D_def {L : ℕ} {R : Type*} [Semiring R] (R₁ R₂ : ℕ)
    (r₁ r₂ r₃ : Fin (L + 1) → ℕ) (A : Fin (2 ^ L) → Fin (2 ^ L) → Fin (2 ^ L) → R) :
    AdmitsCombRanks3D R₁ R₂ r₁ r₂ r₃ A ↔
      0 < R₁ ∧ 0 < R₂ ∧ r₁ (Fin.last L) = 1 ∧ r₂ (Fin.last L) = 1 ∧ r₃ (Fin.last L) = 1 ∧
        ∃ (_ : NeZero (r₁ (Fin.last L))) (_ : NeZero (r₂ (Fin.last L)))
          (_ : NeZero (r₃ (Fin.last L))) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R),
          ∀ i j k, C.eval i j k = A i j k := Iff.rfl

private lemma branch_storage_le {L Rmax : ℕ} {r : Fin (L + 1) → ℕ} (hr : ∀ k, r k ≤ Rmax) :
    ∑ ℓ : Fin L, 2 * r ℓ.castSucc * r ℓ.succ ≤ 2 * L * Rmax ^ 2 := by
  calc ∑ ℓ : Fin L, 2 * r ℓ.castSucc * r ℓ.succ
      ≤ ∑ _ℓ : Fin L, 2 * Rmax * Rmax := Finset.sum_le_sum fun ℓ _ ↦
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hr ℓ.castSucc)) (hr ℓ.succ)
    _ = 2 * L * Rmax ^ 2 := by simp; ring

/-- `O(L * Rmax ^ 2)` storage upper bound for 2D comb tensor networks. -/
theorem CombTensor2D.storageCount_le {L R₁ Rmax : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ}
    (hR₁ : R₁ ≤ Rmax) (hr₁ : ∀ k, r₁ k ≤ Rmax) (hr₂ : ∀ k, r₂ k ≤ Rmax) :
    CombTensor2D.storageCount L R₁ r₁ r₂ ≤ 2 * Rmax ^ 2 + 4 * L * Rmax ^ 2 := by
  have hb₁ := branch_storage_le hr₁
  have hb₂ := branch_storage_le hr₂
  have hs₁ : R₁ * r₁ 0 ≤ Rmax ^ 2 := by
    calc R₁ * r₁ 0 ≤ Rmax * Rmax := Nat.mul_le_mul hR₁ (hr₁ 0)
      _ = Rmax ^ 2 := by ring
  have hs₂ : R₁ * r₂ 0 ≤ Rmax ^ 2 := by
    calc R₁ * r₂ 0 ≤ Rmax * Rmax := Nat.mul_le_mul hR₁ (hr₂ 0)
      _ = Rmax ^ 2 := by ring
  rw [CombTensor2D.storageCount_def]
  calc R₁ * r₁ 0 + R₁ * r₂ 0 + ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ
      ≤ Rmax ^ 2 + Rmax ^ 2 + 2 * L * Rmax ^ 2 + 2 * L * Rmax ^ 2 := by omega
    _ = 2 * Rmax ^ 2 + 4 * L * Rmax ^ 2 := by ring

/-- `O(Rmax ^ 3 + L * Rmax ^ 2)` storage upper bound for 3D comb tensor networks. -/
theorem CombTensor3D.storageCount_le {L R₁ R₂ Rmax : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ}
    (hR₁ : R₁ ≤ Rmax) (hR₂ : R₂ ≤ Rmax)
    (hr₁ : ∀ k, r₁ k ≤ Rmax) (hr₂ : ∀ k, r₂ k ≤ Rmax) (hr₃ : ∀ k, r₃ k ≤ Rmax) :
    CombTensor3D.storageCount L R₁ R₂ r₁ r₂ r₃ ≤ Rmax ^ 3 + 2 * Rmax ^ 2 + 6 * L * Rmax ^ 2 := by
  have h1 := branch_storage_le hr₁
  have h2 := branch_storage_le hr₂
  have h3 := branch_storage_le hr₃
  have hs₁ : R₁ * r₁ 0 ≤ Rmax ^ 2 := by
    calc R₁ * r₁ 0 ≤ Rmax * Rmax := Nat.mul_le_mul hR₁ (hr₁ 0)
      _ = Rmax ^ 2 := by ring
  have hs₂ : R₁ * R₂ * r₂ 0 ≤ Rmax ^ 3 := by
    calc R₁ * R₂ * r₂ 0 ≤ Rmax * Rmax * Rmax := Nat.mul_le_mul (Nat.mul_le_mul hR₁ hR₂) (hr₂ 0)
      _ = Rmax ^ 3 := by ring
  have hs₃ : R₂ * r₃ 0 ≤ Rmax ^ 2 := by
    calc R₂ * r₃ 0 ≤ Rmax * Rmax := Nat.mul_le_mul hR₂ (hr₃ 0)
      _ = Rmax ^ 2 := by ring
  rw [CombTensor3D.storageCount_def]
  calc R₁ * r₁ 0 + R₁ * R₂ * r₂ 0 + R₂ * r₃ 0 +
        ∑ ℓ : Fin L, 2 * r₁ ℓ.castSucc * r₁ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₂ ℓ.castSucc * r₂ ℓ.succ +
        ∑ ℓ : Fin L, 2 * r₃ ℓ.castSucc * r₃ ℓ.succ
      ≤ Rmax ^ 2 + Rmax ^ 3 + Rmax ^ 2 +
          2 * L * Rmax ^ 2 + 2 * L * Rmax ^ 2 + 2 * L * Rmax ^ 2 := by omega
    _ = Rmax ^ 3 + 2 * Rmax ^ 2 + 6 * L * Rmax ^ 2 := by ring

end Storage

/-! ### 5. Constant rank-1 CTNs and separation witnesses -/

section Witnesses

/-- Constant rank-1 2D comb tensor network evaluating everywhere to `c`. -/
@[expose] def CombTensor2D.const (L : ℕ) {R : Type*} [Semiring R] (c : R) :
    CombTensor2D L 1 (fun _ ↦ 1) (fun _ ↦ 1) R where
  spine₁ _ _ := c
  spine₂ _ _ := 1
  branch₁ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)
  branch₂ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)

/-- Pointwise evaluation of `CombTensor2D.const L c` returns `c` at every grid coordinate. -/
theorem CombTensor2D.eval_const {L : ℕ} {R : Type*} [CommSemiring R] (c : R)
    (i j : Fin (2 ^ L)) : (CombTensor2D.const L c).eval i j = c := by
  rw [CombTensor2D.eval_def, Fin.sum_univ_one, CombTensor2D.factor₁_def,
    CombTensor2D.factor₂_def, Fin.sum_univ_one, Fin.sum_univ_one]
  change c * qttBranchVec (CombTensor2D.const L c).branch₁ i 0 *
      (1 * qttBranchVec (CombTensor2D.const L c).branch₂ j 0) = c
  rw [qttBranchVec_zero_eq_evalQtt1D, qttBranchVec_zero_eq_evalQtt1D, evalQtt1D_def, evalQtt1D_def]
  change c * (TTDecomposition.ofOuterProd (fun (_ : Fin L) (_ : Fin 2) ↦ (1 : R))).eval _ *
      (1 * (TTDecomposition.ofOuterProd (fun (_ : Fin L) (_ : Fin 2) ↦ (1 : R))).eval _) = c
  simp [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]

/-- Constant rank-1 3D comb tensor network evaluating everywhere to `c`. -/
@[expose] def CombTensor3D.const (L : ℕ) {R : Type*} [Semiring R] (c : R) :
    CombTensor3D L 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) R where
  spine₁ _ _ := c
  spine₂ _ _ _ := 1
  spine₃ _ _ := 1
  branch₁ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)
  branch₂ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)
  branch₃ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)

/-- Pointwise evaluation of `CombTensor3D.const L c` returns `c` at every grid coordinate. -/
theorem CombTensor3D.eval_const {L : ℕ} {R : Type*} [CommSemiring R] (c : R)
    (i j k : Fin (2 ^ L)) : (CombTensor3D.const L c).eval i j k = c := by
  rw [CombTensor3D.eval_def, Fin.sum_univ_one, Fin.sum_univ_one,
    CombTensor3D.factor₁_def, CombTensor3D.factor₂_def, CombTensor3D.factor₃_def,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  change c * qttBranchVec (CombTensor3D.const L c).branch₁ i 0 *
      (1 * qttBranchVec (CombTensor3D.const L c).branch₂ j 0) *
      (1 * qttBranchVec (CombTensor3D.const L c).branch₃ k 0) = c
  rw [qttBranchVec_zero_eq_evalQtt1D, qttBranchVec_zero_eq_evalQtt1D,
    qttBranchVec_zero_eq_evalQtt1D, evalQtt1D_def, evalQtt1D_def, evalQtt1D_def]
  change c * (TTDecomposition.ofOuterProd (fun (_ : Fin L) (_ : Fin 2) ↦ (1 : R))).eval _ *
      (1 * (TTDecomposition.ofOuterProd (fun (_ : Fin L) (_ : Fin 2) ↦ (1 : R))).eval _) *
      (1 * (TTDecomposition.ofOuterProd (fun (_ : Fin L) (_ : Fin 2) ↦ (1 : R))).eval _) = c
  simp [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]

/-- Positive non-vacuity witness: over any nontrivial commutative semiring, the all-ones 2D array
is nonzero and admits all-rank-1 2D CTN representation. -/
theorem exists_admitsCombRanks2D_one (L : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ A : Fin (2 ^ L) → Fin (2 ^ L) → R,
      A ≠ 0 ∧ AdmitsCombRanks2D 1 (fun _ ↦ 1) (fun _ ↦ 1) A := by
  refine ⟨fun _ _ ↦ 1, ?_, Nat.one_pos, rfl, rfl, inferInstance, inferInstance,
    CombTensor2D.const L 1, fun i j ↦ CombTensor2D.eval_const 1 i j⟩
  intro h
  have h0 := congr_fun (congr_fun h ⟨0, by positivity⟩) ⟨0, by positivity⟩
  exact one_ne_zero h0

/-- Positive non-vacuity witness: over any nontrivial commutative semiring, the all-ones 3D array
is nonzero and admits all-rank-1 3D CTN representation. -/
theorem exists_admitsCombRanks3D_one (L : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ A : Fin (2 ^ L) → Fin (2 ^ L) → Fin (2 ^ L) → R,
      A ≠ 0 ∧ AdmitsCombRanks3D 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) A := by
  refine ⟨fun _ _ _ ↦ 1, ?_, Nat.one_pos, Nat.one_pos, rfl, rfl, rfl,
    inferInstance, inferInstance, inferInstance,
    CombTensor3D.const L 1, fun i j k ↦ CombTensor3D.eval_const 1 i j k⟩
  intro h
  have h0 := congr_fun (congr_fun (congr_fun h ⟨0, by positivity⟩) ⟨0, by positivity⟩)
    ⟨0, by positivity⟩
  exact one_ne_zero h0

/-- Negative rank-separation witness: for `L ≥ 1` over any nontrivial commutative semiring `R`,
the `2 ^ L × 2 ^ L` identity array admits no 2D CTN representation with spine rank `1`. -/
theorem not_admitsCombRanks2D_one_identity {L : ℕ} (hL : 0 < L) (R : Type*) [CommSemiring R]
    [Nontrivial R] (r₁ r₂ : Fin (L + 1) → ℕ) :
    ¬ AdmitsCombRanks2D 1 r₁ r₂ (fun i j : Fin (2 ^ L) ↦ if i = j then (1 : R) else 0) := by
  rintro ⟨_, _, _, hr₁, hr₂, C, hC⟩
  have h2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  let i₀ : Fin (2 ^ L) := ⟨0, by omega⟩
  let i₁ : Fin (2 ^ L) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Fin.val h; simp [i₀, i₁] at this
  have hne' : i₁ ≠ i₀ := hne.symm
  have h00 := hC i₀ i₀
  have h11 := hC i₁ i₁
  have h01 := hC i₀ i₁
  have h10 := hC i₁ i₀
  simp only [CombTensor2D.eval_def, Fin.sum_univ_one, ↓reduceIte, hne, hne'] at h00 h11 h01 h10
  have hcontra : (1 : R) = 0 := by
    calc (1 : R) = (C.factor₁ i₀ 0 * C.factor₂ i₀ 0) * (C.factor₁ i₁ 0 * C.factor₂ i₁ 0) := by
          rw [h00, h11, mul_one]
      _ = (C.factor₁ i₀ 0 * C.factor₂ i₁ 0) * (C.factor₁ i₁ 0 * C.factor₂ i₀ 0) := by ring
      _ = 0 := by rw [h01, h10, mul_zero]
  exact one_ne_zero hcontra

/-- Negative rank-separation witness: for `L ≥ 1` over any nontrivial commutative semiring `R`,
the `2 ^ L × 2 ^ L × 2 ^ L` Kronecker diagonal array admits no 3D CTN representation with spine
ranks `(1, 1)`. -/
theorem not_admitsCombRanks3D_one_diag {L : ℕ} (hL : 0 < L) (R : Type*) [CommSemiring R]
    [Nontrivial R] (r₁ r₂ r₃ : Fin (L + 1) → ℕ) :
    ¬ AdmitsCombRanks3D 1 1 r₁ r₂ r₃
      (fun i j k : Fin (2 ^ L) ↦ if i = j ∧ j = k then (1 : R) else 0) := by
  rintro ⟨_, _, _, _, _, hr₁, hr₂, hr₃, C, hC⟩
  have h2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  let i₀ : Fin (2 ^ L) := ⟨0, by omega⟩
  let i₁ : Fin (2 ^ L) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Fin.val h; simp [i₀, i₁] at this
  have h00 := hC i₀ i₀ i₀
  have h11 := hC i₁ i₁ i₁
  have h01 := hC i₀ i₁ i₀
  have h10 := hC i₁ i₀ i₁
  have hne' : i₁ ≠ i₀ := hne.symm
  simp only [CombTensor3D.eval_def, Fin.sum_univ_one, hne, hne', and_self, ↓reduceIte]
    at h00 h11 h01 h10
  have hcontra : (1 : R) = 0 := by
    calc (1 : R) =
          (C.factor₁ i₀ 0 * C.factor₂ i₀ 0 0 * C.factor₃ i₀ 0) *
            (C.factor₁ i₁ 0 * C.factor₂ i₁ 0 0 * C.factor₃ i₁ 0) := by
          rw [h00, h11, mul_one]
      _ = (C.factor₁ i₀ 0 * C.factor₂ i₁ 0 0 * C.factor₃ i₀ 0) *
            (C.factor₁ i₁ 0 * C.factor₂ i₀ 0 0 * C.factor₃ i₁ 0) := by ring
      _ = 0 := by rw [h01, h10, mul_zero]
  exact one_ne_zero hcontra

end Witnesses

end PaperLib.CombTensorNetwork
