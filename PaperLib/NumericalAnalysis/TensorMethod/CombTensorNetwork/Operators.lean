/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Basic
public import PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Fourier

/-!
# Comb Tensor Network Algebraic Operations, Kronecker Products, and Quantization Bridges

Algebraic operations for comb tensor networks (CTNs) and quantized tensor trains (QTTs) over
binary-quantized grids `Fin (2 ^ L)` inside `namespace PaperLib.CombTensorNetwork`:

1. **Binary quantization bridges**:
   `binaryIndexEquiv_val_eq_dyadicBit`, `dyadicNat_binaryIndexEquiv`, `bitRevEquiv`, and
   `finTwoPowEquivZMod`, linking `PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Basic`
   (`binaryIndexEquiv`) and `PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Fourier`
   (`dyadicBit`, `dyadicNat`, `ZMod.piDFT`).
2. **Elementwise Hadamard product, scalar scaling, and direct-sum addition**:
   `branchHadamard`, `CombTensor2D.hadamard`, `CombTensor3D.hadamard`, `CombTensor2D.smul`,
   `CombTensor3D.smul`, `branchSumRank`, `branchAdd`, `CombTensor2D.add`, `CombTensor3D.add`,
   `CombTensor2D.sub`, `CombTensor3D.sub`, with exact evaluation identities.
3. **Kronecker products of 1D QTTs and single-branch filter multiplication**:
   `CombTensor2D.ofQttProd`, `CombTensor3D.ofQttProd`, and `CombTensor3D.hadamardBranch₁`/₂/₃.

## Main definitions

* `PaperLib.CombTensorNetwork.bitRevEquiv`,
  `PaperLib.CombTensorNetwork.finTwoPowEquivZMod`.
* `PaperLib.CombTensorNetwork.branchHadamard`,
  `PaperLib.CombTensorNetwork.CombTensor2D.hadamard`,
  `PaperLib.CombTensorNetwork.CombTensor3D.hadamard`,
  `PaperLib.CombTensorNetwork.CombTensor2D.smul`,
  `PaperLib.CombTensorNetwork.CombTensor3D.smul`.
* `PaperLib.CombTensorNetwork.branchSumRank`,
  `PaperLib.CombTensorNetwork.branchIdxEquiv`,
  `PaperLib.CombTensorNetwork.branchSumCore`,
  `PaperLib.CombTensorNetwork.branchAdd`,
  `PaperLib.CombTensorNetwork.CombTensor2D.add`,
  `PaperLib.CombTensorNetwork.CombTensor2D.sub`,
  `PaperLib.CombTensorNetwork.CombTensor3D.add`,
  `PaperLib.CombTensorNetwork.CombTensor3D.sub`.
* `PaperLib.CombTensorNetwork.CombTensor2D.ofQttProd`,
  `PaperLib.CombTensorNetwork.CombTensor3D.ofQttProd`,
  `PaperLib.CombTensorNetwork.CombTensor3D.hadamardBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor3D.hadamardBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor3D.hadamardBranch₃`.

## Main results

* `PaperLib.CombTensorNetwork.binaryIndexEquiv_val_eq_dyadicBit`,
  `PaperLib.CombTensorNetwork.dyadicNat_binaryIndexEquiv`,
  `PaperLib.CombTensorNetwork.binaryIndexEquiv_bitRevEquiv`,
  `PaperLib.CombTensorNetwork.bitRevEquiv_bitRevEquiv`,
  `PaperLib.CombTensorNetwork.finTwoPowEquivZMod_val`,
  `PaperLib.CombTensorNetwork.finTwoPowEquivZMod_symm_val`.
* `PaperLib.CombTensorNetwork.suffixMat_branchHadamard`,
  `PaperLib.CombTensorNetwork.qttBranchVec_branchHadamard`,
  `PaperLib.CombTensorNetwork.evalQtt1D_branchHadamard`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_hadamard`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_hadamard`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_smul`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_smul`.
* `PaperLib.CombTensorNetwork.branchSumRank_last`,
  `PaperLib.CombTensorNetwork.branchSumRank_lt`,
  `PaperLib.CombTensorNetwork.qttBranchVec_branchAdd`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_add`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_sub`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_add`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_sub`.
* `PaperLib.CombTensorNetwork.CombTensor2D.eval_ofQttProd`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_ofQttProd`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_hadamardBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_hadamardBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_hadamardBranch₃`.

## References

* Wolfgang Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in
  Computational Mathematics, Vol. 42, Springer, Heidelberg, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* Natalia Chepiga and Steven R. White, *Comb tensor networks*, Phys. Rev. B 99 (2019),
  `doi:10.1103/physrevb.99.235426`.
* Zhendong Li, *Expressibility of comb tensor network states (CTNS) for the P-cluster and the
  FeMo-cofactor of nitrogenase*, Electronic Structure (2021),
  `doi:10.1088/2516-1075/abe192`.
* I. V. Oseledets, *Tensor-Train Decomposition*, SIAM J. Sci. Comput. (2011),
  `doi:10.1137/090752286`.
* Boris N. Khoromskij, *$O(d\log N)$-Quantics Approximation of $N$-$d$ Tensors in
  High-Dimensional Numerical Modeling*, Constructive Approximation (2011),
  `doi:10.1007/s00365-011-9131-1`.
-/

public section

namespace PaperLib.CombTensorNetwork

open TensorTrain

/-! ### 1. Binary Quantization Bridges (`Fourier` ↔ `Basic`) -/

section Bridges

private lemma dyadicNat_eq_bitTuple {L : ℕ} (b : Fin L → Fin 2) :
    dyadicNat (fun ℓ ↦ (b ℓ).1) = ((binaryIndexEquiv L).symm b).1 := by
  rw [dyadicNat_def, binaryIndexEquiv_symm_apply_val]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- For every `i : Fin (2 ^ L)`, `(binaryIndexEquiv L i ℓ).1` agrees with `dyadicBit L i.1 ℓ`. -/
theorem binaryIndexEquiv_val_eq_dyadicBit {L : ℕ} (i : Fin (2 ^ L)) (ℓ : Fin L) :
    (binaryIndexEquiv L i ℓ).1 = dyadicBit L i.1 ℓ := by
  let b : Fin L → Fin 2 := fun k ↦ ⟨dyadicBit L i.1 k, dyadicBit_lt_two L i.1 k⟩
  have hnat : ((binaryIndexEquiv L).symm b).1 = i.1 := by
    rw [← dyadicNat_eq_bitTuple]
    exact dyadicNat_dyadicBit i.2
  have hb : b = binaryIndexEquiv L i := by
    apply (binaryIndexEquiv L).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext hnat
  exact congrArg (fun f : Fin L → Fin 2 ↦ (f ℓ).1) hb.symm

/-- Reversing `dyadicNat` via `binaryIndexEquiv`: `dyadicNat (fun ℓ ↦ (b ℓ).1)` equals
`((binaryIndexEquiv L).symm b).1`. -/
theorem dyadicNat_binaryIndexEquiv {L : ℕ} (b : Fin L → Fin 2) :
    dyadicNat (fun ℓ ↦ (b ℓ).1) = ((binaryIndexEquiv L).symm b).1 :=
  dyadicNat_eq_bitTuple b

/-- Bit-reversal involution equivalence on `Fin (2 ^ L)`. -/
@[expose] def bitRevEquiv (L : ℕ) : Fin (2 ^ L) ≃ Fin (2 ^ L) :=
  (binaryIndexEquiv L).trans
    (({ toFun := fun b ℓ ↦ b ℓ.rev
        invFun := fun b ℓ ↦ b ℓ.rev
        left_inv := fun b ↦ by ext ℓ; simp
        right_inv := fun b ↦ by ext ℓ; simp } : (Fin L → Fin 2) ≃ (Fin L → Fin 2)).trans
      (binaryIndexEquiv L).symm)

/-- Applying `bitRevEquiv` reverses bit positions under `binaryIndexEquiv`. -/
@[simp, grind =]
theorem binaryIndexEquiv_bitRevEquiv {L : ℕ} (i : Fin (2 ^ L)) (ℓ : Fin L) :
    binaryIndexEquiv L (bitRevEquiv L i) ℓ = binaryIndexEquiv L i ℓ.rev := by
  dsimp [bitRevEquiv]
  rw [Equiv.apply_symm_apply]

/-- `bitRevEquiv` is an involution on `Fin (2 ^ L)`. -/
@[simp, grind =]
theorem bitRevEquiv_bitRevEquiv {L : ℕ} (i : Fin (2 ^ L)) :
    bitRevEquiv L (bitRevEquiv L i) = i := by
  apply (binaryIndexEquiv L).injective
  ext ℓ
  simp [binaryIndexEquiv_bitRevEquiv]

/-- Equivalence between `Fin (2 ^ L)` and `ZMod (2 ^ L)`. -/
@[expose] def finTwoPowEquivZMod (L : ℕ) : Fin (2 ^ L) ≃ ZMod (2 ^ L) :=
  let _inst : NeZero (2 ^ L) := ⟨by positivity⟩
  { toFun := fun i ↦ (i.1 : ZMod (2 ^ L))
    invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
    left_inv := fun i ↦ by ext; exact ZMod.val_natCast_of_lt i.2
    right_inv := fun x ↦ by simp }

/-- Value preservation for `finTwoPowEquivZMod`. -/
@[simp, grind =]
theorem finTwoPowEquivZMod_val {L : ℕ} (i : Fin (2 ^ L)) :
    (finTwoPowEquivZMod L i).val = i.1 := by
  let _inst : NeZero (2 ^ L) := ⟨by positivity⟩
  change ((i.1 : ZMod (2 ^ L))).val = i.1
  exact ZMod.val_natCast_of_lt i.2

/-- Value preservation for `(finTwoPowEquivZMod L).symm`. -/
@[simp, grind =]
theorem finTwoPowEquivZMod_symm_val {L : ℕ} (x : ZMod (2 ^ L)) :
    ((finTwoPowEquivZMod L).symm x).1 = x.val := rfl

end Bridges

/-! ### 2. Elementwise Hadamard Product, Scaling, and Direct-Sum Addition -/

section HadamardAndSum

private lemma suffixMat_congr_idx_op {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    (g : TTDecomposition L (fun _ ↦ 2) r R) (x : Fin L → Fin 2)
    {a b : ℕ} {ha : a ≤ L} {hb : b ≤ L} (hab : a = b)
    {u : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {v : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
    (huv : u.1 = v.1) {z₁ z₂ : Fin (r ⟨L, Nat.lt_succ_self L⟩)} (hz : z₁.1 = z₂.1) :
    g.suffixMat a ha x u z₁ = g.suffixMat b hb x v z₂ := by
  subst hab
  rw [Fin.ext huv, Fin.ext hz]

private lemma suffixMat_last_entry_op {L : ℕ} {r : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    (g : TTDecomposition L (fun _ ↦ 2) r R) (x : Fin L → Fin 2)
    (u z : Fin (r ⟨L, Nat.lt_succ_self L⟩)) :
    g.suffixMat L le_rfl x u z = if u.1 = z.1 then 1 else 0 := by
  rw [g.suffixMat_last x, Matrix.one_apply]
  exact if_congr Fin.ext_iff rfl rfl

/-- Elementwise Kronecker-core Hadamard product of two length-`L` QTT decompositions. -/
@[expose] def branchHadamard {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Mul R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R) :
    TTDecomposition L (fun _ ↦ 2) (fun k ↦ r₁ k * r₂ k) R where
  cores ℓ α s β :=
    g₁.cores ℓ (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
      g₂.cores ℓ (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2

/-- Suffix matrix of `branchHadamard g₁ g₂` factors entrywise on `finProdFinEquiv` pairs. -/
theorem suffixMat_branchHadamard {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R) (x : Fin L → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ L) (u₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk⟩))
      (u₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk⟩))
      (v₁ : Fin (r₁ ⟨L, Nat.lt_succ_self L⟩)) (v₂ : Fin (r₂ ⟨L, Nat.lt_succ_self L⟩)),
      (branchHadamard g₁ g₂).suffixMat k hk x (finProdFinEquiv (u₁, u₂))
          (finProdFinEquiv (v₁, v₂)) =
        g₁.suffixMat k hk x u₁ v₁ * g₂.suffixMat k hk x u₂ v₂ := by
  intro k hk
  have hsub : ∀ d k (hk : k ≤ L), L - k = d →
      ∀ u₁ u₂ v₁ v₂,
        (branchHadamard g₁ g₂).suffixMat k hk x (finProdFinEquiv (u₁, u₂))
            (finProdFinEquiv (v₁, v₂)) =
          g₁.suffixMat k hk x u₁ v₁ * g₂.suffixMat k hk x u₂ v₂ := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd u₁ u₂ v₁ v₂
      have hkL : k = L := by omega
      subst hkL
      rw [suffixMat_last_entry_op, suffixMat_last_entry_op, suffixMat_last_entry_op]
      by_cases h1 : u₁.1 = v₁.1 <;> by_cases h2 : u₂.1 = v₂.1
      · have heq : (finProdFinEquiv (u₁, u₂)).1 = (finProdFinEquiv (v₁, v₂)).1 := by
          rw [Fin.ext h1, Fin.ext h2]
        simp only [heq, h1, h2, ↓reduceIte, mul_one]
      · have hne : (finProdFinEquiv (u₁, u₂)).1 ≠ (finProdFinEquiv (v₁, v₂)).1 := fun h ↦
          h2 (congrArg (Fin.val ∘ Prod.snd) (finProdFinEquiv.injective (Fin.ext h)))
        simp only [hne, h1, h2, ↓reduceIte, mul_zero]
      · have hne : (finProdFinEquiv (u₁, u₂)).1 ≠ (finProdFinEquiv (v₁, v₂)).1 := fun h ↦
          h1 (congrArg (Fin.val ∘ Prod.fst) (finProdFinEquiv.injective (Fin.ext h)))
        simp only [hne, h1, h2, ↓reduceIte, zero_mul]
      · have hne : (finProdFinEquiv (u₁, u₂)).1 ≠ (finProdFinEquiv (v₁, v₂)).1 := fun h ↦
          h1 (congrArg (Fin.val ∘ Prod.fst) (finProdFinEquiv.injective (Fin.ext h)))
        simp only [hne, h1, h2, ↓reduceIte, zero_mul]
    | succ d ih =>
      intro k hk hkd u₁ u₂ v₁ v₂
      have hk_lt : k < L := by omega
      rw [(branchHadamard g₁ g₂).suffixMat_eq_slice_mul k hk_lt x,
        g₁.suffixMat_eq_slice_mul k hk_lt x, g₂.suffixMat_eq_slice_mul k hk_lt x,
        Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp_rw [ih (k + 1) hk_lt (by omega) _ _ v₁ v₂,
        TTDecomposition.slice_apply, branchHadamard, Equiv.symm_apply_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
      ring
  exact hsub (L - k) k hk rfl

/-- Branch evaluation of `branchHadamard g₁ g₂` multiplies `qttBranchVec` pointwise. -/
theorem qttBranchVec_branchHadamard {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (i : Fin (2 ^ L)) (τ₁ : Fin (r₁ 0)) (τ₂ : Fin (r₂ 0)) :
    qttBranchVec (branchHadamard g₁ g₂) i (finProdFinEquiv (τ₁, τ₂)) =
      qttBranchVec g₁ i τ₁ * qttBranchVec g₂ i τ₂ := by
  rw [qttBranchVec_def, qttBranchVec_def, qttBranchVec_def]
  have hzlast : (⟨0, NeZero.pos (r₁ (Fin.last L) * r₂ (Fin.last L))⟩ :
      Fin (r₁ (Fin.last L) * r₂ (Fin.last L))) =
      finProdFinEquiv (⟨0, NeZero.pos (r₁ (Fin.last L))⟩,
        ⟨0, NeZero.pos (r₂ (Fin.last L))⟩) := by
    ext; simp [finProdFinEquiv]
  rw [hzlast]
  exact suffixMat_branchHadamard g₁ g₂ (binaryIndexEquiv L i) 0 (Nat.zero_le L) τ₁ τ₂ _ _

/-- Pointwise evaluation of `branchHadamard` on nonzero-boundary 1D QTTs multiplies `evalQtt1D`. -/
theorem evalQtt1D_branchHadamard {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₂ 0)]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (i : Fin (2 ^ L)) :
    evalQtt1D (branchHadamard g₁ g₂) i = evalQtt1D g₁ i * evalQtt1D g₂ i := by
  have h0prod : (finProdFinEquiv
      (⟨0, NeZero.pos (r₁ 0)⟩, ⟨0, NeZero.pos (r₂ 0)⟩) : Fin (r₁ 0 * r₂ 0)) = 0 := by
    ext; simp [finProdFinEquiv]
  rw [← qttBranchVec_zero_eq_evalQtt1D, ← h0prod,
    qttBranchVec_branchHadamard g₁ g₂ i,
    show (⟨0, NeZero.pos (r₁ 0)⟩ : Fin (r₁ 0)) = 0 from rfl,
    show (⟨0, NeZero.pos (r₂ 0)⟩ : Fin (r₂ 0)) = 0 from rfl,
    qttBranchVec_zero_eq_evalQtt1D, qttBranchVec_zero_eq_evalQtt1D]

/-- Elementwise Hadamard product of two 2D comb tensor networks. -/
@[expose] def CombTensor2D.hadamard {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ} {R : Type*}
    [Mul R] (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R) :
    CombTensor2D L (R₁ * R₁') (fun k ↦ r₁ k * r₁' k) (fun k ↦ r₂ k * r₂' k) R where
  spine₁ γ τ :=
    C₁.spine₁ (finProdFinEquiv.symm γ).1 (finProdFinEquiv.symm τ).1 *
      C₂.spine₁ (finProdFinEquiv.symm γ).2 (finProdFinEquiv.symm τ).2
  spine₂ γ τ :=
    C₁.spine₂ (finProdFinEquiv.symm γ).1 (finProdFinEquiv.symm τ).1 *
      C₂.spine₂ (finProdFinEquiv.symm γ).2 (finProdFinEquiv.symm τ).2
  branch₁ := branchHadamard C₁.branch₁ C₂.branch₁
  branch₂ := branchHadamard C₁.branch₂ C₂.branch₂

/-- Evaluation of `C₁.hadamard C₂` equals the pointwise product `C₁.eval i j * C₂.eval i j`. -/
theorem CombTensor2D.eval_hadamard {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))]
    (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R)
    (i j : Fin (2 ^ L)) :
    (C₁.hadamard C₂).eval i j = C₁.eval i j * C₂.eval i j := by
  have hf₁ : ∀ γ₁ γ₂,
      (C₁.hadamard C₂).factor₁ i (finProdFinEquiv (γ₁, γ₂)) =
        C₁.factor₁ i γ₁ * C₂.factor₁ i γ₂ := by
    intro γ₁ γ₂
    rw [CombTensor2D.factor₁_def, CombTensor2D.factor₁_def, CombTensor2D.factor₁_def,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [CombTensor2D.hadamard, Equiv.symm_apply_apply, qttBranchVec_branchHadamard]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ by ring
  have hf₂ : ∀ γ₁ γ₂,
      (C₁.hadamard C₂).factor₂ j (finProdFinEquiv (γ₁, γ₂)) =
        C₁.factor₂ j γ₁ * C₂.factor₂ j γ₂ := by
    intro γ₁ γ₂
    rw [CombTensor2D.factor₂_def, CombTensor2D.factor₂_def, CombTensor2D.factor₂_def,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [CombTensor2D.hadamard, Equiv.symm_apply_apply, qttBranchVec_branchHadamard]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ by ring
  rw [CombTensor2D.eval_def, CombTensor2D.eval_def, CombTensor2D.eval_def,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [hf₁, hf₂]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ₂ _ ↦ by ring

/-- Elementwise Hadamard product of two 3D comb tensor networks. -/
@[expose] def CombTensor3D.hadamard {L R₁ R₂ R₁' R₂' : ℕ} {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ}
    {R : Type*} [Mul R]
    (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R) :
    CombTensor3D L (R₁ * R₁') (R₂ * R₂') (fun k ↦ r₁ k * r₁' k) (fun k ↦ r₂ k * r₂' k)
      (fun k ↦ r₃ k * r₃' k) R where
  spine₁ γ₁ τ₁ :=
    C₁.spine₁ (finProdFinEquiv.symm γ₁).1 (finProdFinEquiv.symm τ₁).1 *
      C₂.spine₁ (finProdFinEquiv.symm γ₁).2 (finProdFinEquiv.symm τ₁).2
  spine₂ γ₁ γ₂ τ₂ :=
    C₁.spine₂ (finProdFinEquiv.symm γ₁).1 (finProdFinEquiv.symm γ₂).1
        (finProdFinEquiv.symm τ₂).1 *
      C₂.spine₂ (finProdFinEquiv.symm γ₁).2 (finProdFinEquiv.symm γ₂).2
        (finProdFinEquiv.symm τ₂).2
  spine₃ γ₂ τ₃ :=
    C₁.spine₃ (finProdFinEquiv.symm γ₂).1 (finProdFinEquiv.symm τ₃).1 *
      C₂.spine₃ (finProdFinEquiv.symm γ₂).2 (finProdFinEquiv.symm τ₃).2
  branch₁ := branchHadamard C₁.branch₁ C₂.branch₁
  branch₂ := branchHadamard C₁.branch₂ C₂.branch₂
  branch₃ := branchHadamard C₁.branch₃ C₂.branch₃

/-- Evaluation of `C₁.hadamard C₂` equals the pointwise product `C₁.eval i j k * C₂.eval i j k`. -/
theorem CombTensor3D.eval_hadamard {L R₁ R₂ R₁' R₂' : ℕ}
    {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))] [NeZero (r₃' (Fin.last L))]
    (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R)
    (i j k : Fin (2 ^ L)) :
    (C₁.hadamard C₂).eval i j k = C₁.eval i j k * C₂.eval i j k := by
  have hf₁ : ∀ γ₁ γ₁',
      (C₁.hadamard C₂).factor₁ i (finProdFinEquiv (γ₁, γ₁')) =
        C₁.factor₁ i γ₁ * C₂.factor₁ i γ₁' := by
    intro γ₁ γ₁'
    rw [CombTensor3D.factor₁_def, CombTensor3D.factor₁_def, CombTensor3D.factor₁_def,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [CombTensor3D.hadamard, Equiv.symm_apply_apply, qttBranchVec_branchHadamard]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ by ring
  have hf₂ : ∀ γ₁ γ₁' γ₂ γ₂',
      (C₁.hadamard C₂).factor₂ j (finProdFinEquiv (γ₁, γ₁')) (finProdFinEquiv (γ₂, γ₂')) =
        C₁.factor₂ j γ₁ γ₂ * C₂.factor₂ j γ₁' γ₂' := by
    intro γ₁ γ₁' γ₂ γ₂'
    rw [CombTensor3D.factor₂_def, CombTensor3D.factor₂_def, CombTensor3D.factor₂_def,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [CombTensor3D.hadamard, Equiv.symm_apply_apply, qttBranchVec_branchHadamard]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ by ring
  have hf₃ : ∀ γ₂ γ₂',
      (C₁.hadamard C₂).factor₃ k (finProdFinEquiv (γ₂, γ₂')) =
        C₁.factor₃ k γ₂ * C₂.factor₃ k γ₂' := by
    intro γ₂ γ₂'
    rw [CombTensor3D.factor₃_def, CombTensor3D.factor₃_def, CombTensor3D.factor₃_def,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [CombTensor3D.hadamard, Equiv.symm_apply_apply, qttBranchVec_branchHadamard]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ by ring
  rw [CombTensor3D.eval_def, CombTensor3D.eval_def, CombTensor3D.eval_def,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, hf₁, hf₂, hf₃]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₁' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ₂' _ ↦ by ring

/-- Scalar multiplication of a 2D comb tensor network by scaling `spine₁`. -/
@[expose] def CombTensor2D.smul {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Mul R]
    (c : R) (C : CombTensor2D L R₁ r₁ r₂ R) : CombTensor2D L R₁ r₁ r₂ R where
  spine₁ γ τ := c * C.spine₁ γ τ
  spine₂ := C.spine₂
  branch₁ := C.branch₁
  branch₂ := C.branch₂

/-- Scaling `spine₁` by `c` scales `CombTensor2D.eval` by `c`. -/
theorem CombTensor2D.eval_smul {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (c : R) (C : CombTensor2D L R₁ r₁ r₂ R) (i j : Fin (2 ^ L)) :
    (C.smul c).eval i j = c * C.eval i j := by
  rw [CombTensor2D.eval_def, CombTensor2D.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [CombTensor2D.factor₁_def, CombTensor2D.factor₁_def, CombTensor2D.factor₂_def,
    CombTensor2D.factor₂_def]
  simp only [CombTensor2D.smul, mul_assoc, ← Finset.mul_sum]

/-- Scalar multiplication of a 3D comb tensor network by scaling `spine₁`. -/
@[expose] def CombTensor3D.smul {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Mul R]
    (c : R) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R where
  spine₁ γ τ := c * C.spine₁ γ τ
  spine₂ := C.spine₂
  spine₃ := C.spine₃
  branch₁ := C.branch₁
  branch₂ := C.branch₂
  branch₃ := C.branch₃

/-- Scaling `spine₁` by `c` scales `CombTensor3D.eval` by `c`. -/
theorem CombTensor3D.eval_smul {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))]
    (c : R) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (i j k : Fin (2 ^ L)) :
    (C.smul c).eval i j k = c * C.eval i j k := by
  rw [CombTensor3D.eval_def, CombTensor3D.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  rw [CombTensor3D.factor₁_def, CombTensor3D.factor₁_def, CombTensor3D.factor₂_def,
    CombTensor3D.factor₂_def, CombTensor3D.factor₃_def, CombTensor3D.factor₃_def]
  simp only [CombTensor3D.smul, mul_assoc, ← Finset.mul_sum]

/-- Direct-sum bond rank profile for CTN branches: `r₁ k + r₂ k` at `k < L` (including root `k = 0`)
and `1` at leaf dummy bond `k = L`. -/
@[expose] def branchSumRank (L : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) (k : Fin (L + 1)) : ℕ :=
  if k.1 = L then 1 else r₁ k + r₂ k

/-- At the leaf boundary `Fin.last L`, `branchSumRank` equals `1`. -/
@[simp, grind =]
theorem branchSumRank_last (L : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    branchSumRank L r₁ r₂ (Fin.last L) = 1 := by
  simp [branchSumRank]

/-- At interior bonds `k < L`, `branchSumRank` equals `r₁ k + r₂ k`. -/
theorem branchSumRank_lt {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {k : Fin (L + 1)} (hk : k.1 < L) :
    branchSumRank L r₁ r₂ k = r₁ k + r₂ k := by
  simp [branchSumRank, Nat.ne_of_lt hk]

/-- Terminal bond rank of `branchSumRank` is nonzero (`1`). -/
@[expose] instance instNeZeroBranchSumRankLast (L : ℕ) (r₁ r₂ : Fin (L + 1) → ℕ) :
    NeZero (branchSumRank L r₁ r₂ (Fin.last L)) := ⟨by simp⟩

/-- Equivalence between `Fin (r₁ k) ⊕ Fin (r₂ k)` and `Fin (branchSumRank L r₁ r₂ k)` for
`k < L`. -/
@[expose] def branchIdxEquiv {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {k : Fin (L + 1)} (hk : k.1 < L) :
    Fin (r₁ k) ⊕ Fin (r₂ k) ≃ Fin (branchSumRank L r₁ r₂ k) :=
  finSumFinEquiv.trans (finCongr (branchSumRank_lt hk).symm)

/-- Core tensor for the direct sum `branchAdd g₁ g₂` of two length-`L` CTN branches. -/
@[expose] def branchSumCore {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (ℓ : Fin L) (α : Fin (branchSumRank L r₁ r₂ ℓ.castSucc)) (s : Fin 2)
    (β : Fin (branchSumRank L r₁ r₂ ℓ.succ)) : R :=
  if h : ℓ.1 + 1 < L then
    match (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) ℓ.2).symm α,
        (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) h).symm β with
    | .inl α₁, .inl β₁ => g₁.cores ℓ α₁ s β₁
    | .inr α₂, .inr β₂ => g₂.cores ℓ α₂ s β₂
    | _, _ => 0
  else
    have hlast : Fin.last L = ℓ.succ :=
      Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; have := ℓ.2; omega)
    match (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) ℓ.2).symm α with
    | .inl α₁ =>
      g₁.cores ℓ α₁ s (finCongr (congrArg r₁ hlast) ⟨0, NeZero.pos (r₁ (Fin.last L))⟩)
    | .inr α₂ =>
      g₂.cores ℓ α₂ s (finCongr (congrArg r₂ hlast) ⟨0, NeZero.pos (r₂ (Fin.last L))⟩)

private lemma branchSumCore_lt_inl_inl {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hk1 : k + 1 < L) (u₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (v₁ : Fin (r₁ ⟨k + 1, Nat.lt_succ_of_le hk1.le⟩)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inl u₁)) s
      (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inl v₁)) = g₁.cores ⟨k, hk⟩ u₁ s v₁ := by
  dsimp only [branchSumCore]
  rw [dite_eq_left hk1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma branchSumCore_lt_inl_inr {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hk1 : k + 1 < L) (u₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (v₂ : Fin (r₂ ⟨k + 1, Nat.lt_succ_of_le hk1.le⟩)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inl u₁)) s
      (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inr v₂)) = 0 := by
  dsimp only [branchSumCore]
  rw [dite_eq_left hk1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma branchSumCore_lt_inr_inl {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hk1 : k + 1 < L) (u₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (v₁ : Fin (r₁ ⟨k + 1, Nat.lt_succ_of_le hk1.le⟩)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inr u₂)) s
      (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inl v₁)) = 0 := by
  dsimp only [branchSumCore]
  rw [dite_eq_left hk1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma branchSumCore_lt_inr_inr {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hk1 : k + 1 < L) (u₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (v₂ : Fin (r₂ ⟨k + 1, Nat.lt_succ_of_le hk1.le⟩)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inr u₂)) s
      (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inr v₂)) = g₂.cores ⟨k, hk⟩ u₂ s v₂ := by
  dsimp only [branchSumCore]
  rw [dite_eq_left hk1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma branchSumCore_last_inl {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hnot : ¬ k + 1 < L) (u₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (β : Fin (branchSumRank L r₁ r₂ (⟨k, hk⟩ : Fin L).succ)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inl u₁)) s β =
      g₁.cores ⟨k, hk⟩ u₁ s (finCongr
        (congrArg r₁ (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)))
        ⟨0, NeZero.pos (r₁ (Fin.last L))⟩) := by
  dsimp only [branchSumCore]
  rw [dite_eq_right hnot, Equiv.symm_apply_apply]

private lemma branchSumCore_last_inr {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    {k : ℕ} (hk : k < L) (hnot : ¬ k + 1 < L) (u₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (s : Fin 2) (β : Fin (branchSumRank L r₁ r₂ (⟨k, hk⟩ : Fin L).succ)) :
    branchSumCore g₁ g₂ ⟨k, hk⟩ (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inr u₂)) s β =
      g₂.cores ⟨k, hk⟩ u₂ s (finCongr
        (congrArg r₂ (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)))
        ⟨0, NeZero.pos (r₂ (Fin.last L))⟩) := by
  dsimp only [branchSumCore]
  rw [dite_eq_right hnot, Equiv.symm_apply_apply]

/-- Direct sum of two length-`L` CTN branches, block-diagonal on `ℓ < L - 1` and concatenated at the
leaf core `ℓ = L - 1`. -/
@[expose] def branchAdd {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R) :
    TTDecomposition L (fun _ ↦ 2) (branchSumRank L r₁ r₂) R where
  cores := branchSumCore g₁ g₂

private lemma suffixMat_branchAdd {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1) (x : Fin L → Fin 2) :
    ∀ (k : ℕ) (hk : k < L) (u : Fin (branchSumRank L r₁ r₂ ⟨k, by omega⟩)),
      (branchAdd g₁ g₂).suffixMat k hk.le x u ⟨0, by simp [branchSumRank]⟩ =
        match (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).symm u with
        | .inl u₁ => g₁.suffixMat k hk.le x u₁
            ⟨0, by change 0 < r₁ (Fin.last L); exact NeZero.pos _⟩
        | .inr u₂ => g₂.suffixMat k hk.le x u₂
            ⟨0, by change 0 < r₂ (Fin.last L); exact NeZero.pos _⟩ := by
  intro k hk
  obtain ⟨d, hkd⟩ : ∃ d, L - 1 - k = d := ⟨L - 1 - k, rfl⟩
  induction d generalizing k with
  | zero =>
    intro u
    have hnot : ¬ (k + 1 < L) := by omega
    have hkL : k + 1 = L := by omega
    have hlast_g : ∀ {r : Fin (L + 1) → ℕ} [NeZero (r (Fin.last L))]
        (g : TTDecomposition L (fun _ ↦ 2) r R), r (Fin.last L) = 1 →
        ∀ (z : Fin (r (Fin.castSucc ⟨k, hk⟩))),
        g.suffixMat k hk.le x z ⟨0, by change 0 < r (Fin.last L); exact NeZero.pos _⟩ =
          g.cores ⟨k, hk⟩ z (x ⟨k, hk⟩) (finCongr
            (congrArg r (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)))
            ⟨0, NeZero.pos (r (Fin.last L))⟩) := by
      intro r _ g hrL z
      rw [g.suffixMat_eq_slice_mul k hk x, Matrix.mul_apply]
      have hlast_r : r ⟨k + 1, by omega⟩ = r (Fin.last L) := congrArg r (Fin.ext hkL)
      have hz0 : 0 < r ⟨k + 1, by omega⟩ := hlast_r ▸ NeZero.pos _
      have hzL : 0 < r (Fin.last L) := NeZero.pos _
      have hsub1 : (Finset.univ : Finset (Fin (r ⟨k + 1, by omega⟩))) = {⟨0, hz0⟩} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have : r ⟨k + 1, by omega⟩ = 1 := hlast_r.trans hrL
        have := α.2
        omega
      rw [hsub1, Finset.sum_singleton]
      have hcongr := suffixMat_congr_idx_op g x hkL (ha := hk) (hb := le_rfl)
        (u := ⟨0, hz0⟩) (v := ⟨0, hzL⟩) rfl (z₁ := ⟨0, hzL⟩) (z₂ := ⟨0, hzL⟩) rfl
      rw [hcongr, suffixMat_last_entry_op]
      simp only [↓reduceIte, mul_one, TTDecomposition.slice_apply]
      exact congrArg (g.cores ⟨k, hk⟩ z (x ⟨k, hk⟩)) (Fin.ext rfl)
    have hsub1 : (Finset.univ : Finset (Fin (branchSumRank L r₁ r₂ ⟨k + 1, by omega⟩))) =
        {⟨0, by simp [branchSumRank, hkL]⟩} := by
      ext α
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have : branchSumRank L r₁ r₂ ⟨k + 1, by omega⟩ = 1 := by
        simp [branchSumRank, hkL]
      have := α.2
      omega
    rw [(branchAdd g₁ g₂).suffixMat_eq_slice_mul k hk x, Matrix.mul_apply, hsub1,
      Finset.sum_singleton]
    have hcongr := suffixMat_congr_idx_op (branchAdd g₁ g₂) x hkL (ha := hk) (hb := le_rfl)
      (u := ⟨0, by simp [branchSumRank, hkL]⟩) (v := ⟨0, by simp [branchSumRank]⟩) rfl
      (z₁ := ⟨0, by simp [branchSumRank]⟩) (z₂ := ⟨0, by simp [branchSumRank]⟩) rfl
    rw [hcongr, suffixMat_last_entry_op]
    simp only [↓reduceIte, mul_one, TTDecomposition.slice_apply]
    have hback : u = branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk
        ((branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).symm u) :=
      ((branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).apply_symm_apply u).symm
    rw [hback]
    cases hcase : (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).symm u with
    | inl u₁ =>
      rw [Equiv.symm_apply_apply]
      dsimp only
      change branchSumCore g₁ g₂ _ _ _ _ = _
      rw [branchSumCore_last_inl g₁ g₂ hk hnot, hlast_g g₁ h₁L u₁]
    | inr u₂ =>
      rw [Equiv.symm_apply_apply]
      dsimp only
      change branchSumCore g₁ g₂ _ _ _ _ = _
      rw [branchSumCore_last_inr g₁ g₂ hk hnot, hlast_g g₂ h₂L u₂]
  | succ d ih =>
    intro u
    have hk1 : k + 1 < L := by omega
    rw [(branchAdd g₁ g₂).suffixMat_eq_slice_mul k hk x, Matrix.mul_apply,
      ← (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1).sum_comp, Fintype.sum_sum_type]
    simp_rw [TTDecomposition.slice_apply]
    have hback : u = branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk
        ((branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).symm u) :=
      ((branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).apply_symm_apply u).symm
    rw [hback]
    cases hcase : (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk).symm u with
    | inl u₁ =>
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [g₁.suffixMat_eq_slice_mul k hk x, Matrix.mul_apply]
      have hsum2 : ∑ x_2 : Fin (r₂ ⟨k + 1, by omega⟩),
          (branchAdd g₁ g₂).cores ⟨k, hk⟩
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inl u₁)) (x ⟨k, hk⟩)
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inr x_2)) *
          (branchAdd g₁ g₂).suffixMat (k + 1) hk1.le x
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inr x_2))
            ⟨0, by simp [branchSumRank]⟩ = 0 := by
        refine Finset.sum_eq_zero fun x_2 _ ↦ ?_
        change branchSumCore g₁ g₂ _ _ _ _ * _ = 0
        rw [branchSumCore_lt_inl_inr, zero_mul]
      rw [hsum2, add_zero]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      have hih := ih (k + 1) hk1 (by omega)
        (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inl v₁))
      rw [Equiv.symm_apply_apply] at hih
      rw [hih, TTDecomposition.slice_apply]
      change branchSumCore g₁ g₂ _ _ _ _ * _ = _
      rw [branchSumCore_lt_inl_inl]
    | inr u₂ =>
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [g₂.suffixMat_eq_slice_mul k hk x, Matrix.mul_apply]
      have hsum1 : ∑ x_1 : Fin (r₁ ⟨k + 1, by omega⟩),
          (branchAdd g₁ g₂).cores ⟨k, hk⟩
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk (Sum.inr u₂)) (x ⟨k, hk⟩)
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inl x_1)) *
          (branchAdd g₁ g₂).suffixMat (k + 1) hk1.le x
            (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inl x_1))
            ⟨0, by simp [branchSumRank]⟩ = 0 := by
        refine Finset.sum_eq_zero fun x_1 _ ↦ ?_
        change branchSumCore g₁ g₂ _ _ _ _ * _ = 0
        rw [branchSumCore_lt_inr_inl, zero_mul]
      rw [hsum1, zero_add]
      refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      have hih := ih (k + 1) hk1 (by omega)
        (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hk1 (Sum.inr v₂))
      rw [Equiv.symm_apply_apply] at hih
      rw [hih, TTDecomposition.slice_apply]
      change branchSumCore g₁ g₂ _ _ _ _ * _ = _
      rw [branchSumCore_lt_inr_inr]

/-- Branch vector of `branchAdd g₁ g₂` evaluates on `Sum.inl` / `Sum.inr` to `g₁` / `g₂`. -/
theorem qttBranchVec_branchAdd {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (g₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (g₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1)
    (i : Fin (2 ^ L)) (τ : Fin (r₁ 0) ⊕ Fin (r₂ 0)) :
    qttBranchVec (branchAdd g₁ g₂) i (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hL τ) =
      Sum.elim (qttBranchVec g₁ i) (qttBranchVec g₂ i) τ := by
  rw [qttBranchVec_def]
  have hz : (⟨0, NeZero.pos (branchSumRank L r₁ r₂ (Fin.last L))⟩ :
      Fin (branchSumRank L r₁ r₂ (Fin.last L))) =
      ⟨0, by simp [branchSumRank]⟩ := Fin.ext rfl
  have hsm := suffixMat_branchAdd g₁ g₂ h₁L h₂L (binaryIndexEquiv L i) 0 hL
    (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hL τ)
  rw [hz]
  refine hsm.trans ?_
  have hinv : (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) (k := ⟨0, Nat.lt_succ_of_le hL.le⟩) hL).symm
      (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hL τ) = τ :=
    Equiv.symm_apply_apply (branchIdxEquiv (r₁ := r₁) (r₂ := r₂) hL) τ
  rw [hinv]
  cases τ <;> rfl

/-- Direct sum of two 2D comb tensor networks (`L ≥ 1`). -/
@[expose] noncomputable def CombTensor2D.add {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ}
    {R : Type*} [Zero R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R) :
    CombTensor2D L (R₁ + R₁') (branchSumRank L r₁ r₁') (branchSumRank L r₂ r₂') R where
  spine₁ γ τ :=
    match finSumFinEquiv.symm γ, (branchIdxEquiv (r₁ := r₁) (r₂ := r₁') hL).symm τ with
    | .inl γ₁, .inl τ₁ => C₁.spine₁ γ₁ τ₁
    | .inr γ₂, .inr τ₂ => C₂.spine₁ γ₂ τ₂
    | _, _ => 0
  spine₂ γ τ :=
    match finSumFinEquiv.symm γ, (branchIdxEquiv (r₁ := r₂) (r₂ := r₂') hL).symm τ with
    | .inl γ₁, .inl τ₁ => C₁.spine₂ γ₁ τ₁
    | .inr γ₂, .inr τ₂ => C₂.spine₂ γ₂ τ₂
    | _, _ => 0
  branch₁ := branchAdd C₁.branch₁ C₂.branch₁
  branch₂ := branchAdd C₁.branch₂ C₂.branch₂

/-- Evaluation of `C₁.add hL C₂` equals `C₁.eval i j + C₂.eval i j`. -/
theorem CombTensor2D.eval_add {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1)
    (h₁L' : r₁' (Fin.last L) = 1) (h₂L' : r₂' (Fin.last L) = 1)
    (i j : Fin (2 ^ L)) :
    (C₁.add hL C₂).eval i j = C₁.eval i j + C₂.eval i j := by
  have hf₁ : ∀ γ : Fin R₁ ⊕ Fin R₁',
      (C₁.add hL C₂).factor₁ i (finSumFinEquiv γ) =
        Sum.elim (C₁.factor₁ i) (C₂.factor₁ i) γ := by
    intro γ
    rw [CombTensor2D.factor₁_def,
      ← (branchIdxEquiv (r₁ := r₁) (r₂ := r₁') hL).sum_comp, Fintype.sum_sum_type]
    simp_rw [CombTensor2D.add, Equiv.symm_apply_apply,
      qttBranchVec_branchAdd hL C₁.branch₁ C₂.branch₁ h₁L h₁L']
    cases γ with
    | inl γ₁ => simp [CombTensor2D.factor₁_def]
    | inr γ₂ => simp [CombTensor2D.factor₁_def]
  have hf₂ : ∀ γ : Fin R₁ ⊕ Fin R₁',
      (C₁.add hL C₂).factor₂ j (finSumFinEquiv γ) =
        Sum.elim (C₁.factor₂ j) (C₂.factor₂ j) γ := by
    intro γ
    rw [CombTensor2D.factor₂_def,
      ← (branchIdxEquiv (r₁ := r₂) (r₂ := r₂') hL).sum_comp, Fintype.sum_sum_type]
    simp_rw [CombTensor2D.add, Equiv.symm_apply_apply,
      qttBranchVec_branchAdd hL C₁.branch₂ C₂.branch₂ h₂L h₂L']
    cases γ with
    | inl γ₁ => simp [CombTensor2D.factor₂_def]
    | inr γ₂ => simp [CombTensor2D.factor₂_def]
  rw [CombTensor2D.eval_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp_rw [hf₁, hf₂]
  rfl

/-- Difference `C₁ - C₂` of two 2D comb tensor networks over a ring. -/
@[expose] noncomputable def CombTensor2D.sub {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ}
    {R : Type*} [Ring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R) :
    CombTensor2D L (R₁ + R₁') (branchSumRank L r₁ r₁') (branchSumRank L r₂ r₂') R :=
  C₁.add hL (C₂.smul (-1))

/-- Evaluation of `C₁.sub hL C₂` equals `C₁.eval i j - C₂.eval i j`. -/
theorem CombTensor2D.eval_sub {L R₁ R₁' : ℕ} {r₁ r₂ r₁' r₂' : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor2D L R₁ r₁ r₂ R) (C₂ : CombTensor2D L R₁' r₁' r₂' R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1)
    (h₁L' : r₁' (Fin.last L) = 1) (h₂L' : r₂' (Fin.last L) = 1)
    (i j : Fin (2 ^ L)) :
    (C₁.sub hL C₂).eval i j = C₁.eval i j - C₂.eval i j := by
  rw [CombTensor2D.sub, CombTensor2D.eval_add hL C₁ (C₂.smul (-1)) h₁L h₂L h₁L' h₂L',
    CombTensor2D.eval_smul]
  ring

/-- Direct sum of two 3D comb tensor networks (`L ≥ 1`). -/
@[expose] noncomputable def CombTensor3D.add {L R₁ R₂ R₁' R₂' : ℕ}
    {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ} {R : Type*} [Zero R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))] [NeZero (r₃' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R) :
    CombTensor3D L (R₁ + R₁') (R₂ + R₂') (branchSumRank L r₁ r₁')
      (branchSumRank L r₂ r₂') (branchSumRank L r₃ r₃') R where
  spine₁ γ₁ τ₁ :=
    match finSumFinEquiv.symm γ₁, (branchIdxEquiv (r₁ := r₁) (r₂ := r₁') hL).symm τ₁ with
    | .inl γ, .inl τ => C₁.spine₁ γ τ
    | .inr γ, .inr τ => C₂.spine₁ γ τ
    | _, _ => 0
  spine₂ γ₁ γ₂ τ₂ :=
    match finSumFinEquiv.symm γ₁, finSumFinEquiv.symm γ₂,
        (branchIdxEquiv (r₁ := r₂) (r₂ := r₂') hL).symm τ₂ with
    | .inl γa, .inl γb, .inl τ => C₁.spine₂ γa γb τ
    | .inr γa, .inr γb, .inr τ => C₂.spine₂ γa γb τ
    | _, _, _ => 0
  spine₃ γ₂ τ₃ :=
    match finSumFinEquiv.symm γ₂, (branchIdxEquiv (r₁ := r₃) (r₂ := r₃') hL).symm τ₃ with
    | .inl γ, .inl τ => C₁.spine₃ γ τ
    | .inr γ, .inr τ => C₂.spine₃ γ τ
    | _, _ => 0
  branch₁ := branchAdd C₁.branch₁ C₂.branch₁
  branch₂ := branchAdd C₁.branch₂ C₂.branch₂
  branch₃ := branchAdd C₁.branch₃ C₂.branch₃

/-- Evaluation of `C₁.add hL C₂` equals `C₁.eval i j k + C₂.eval i j k`. -/
theorem CombTensor3D.eval_add {L R₁ R₂ R₁' R₂' : ℕ} {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ}
    {R : Type*} [Semiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))] [NeZero (r₃' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1) (h₃L : r₃ (Fin.last L) = 1)
    (h₁L' : r₁' (Fin.last L) = 1) (h₂L' : r₂' (Fin.last L) = 1) (h₃L' : r₃' (Fin.last L) = 1)
    (i j k : Fin (2 ^ L)) :
    (C₁.add hL C₂).eval i j k = C₁.eval i j k + C₂.eval i j k := by
  have hf₁ : ∀ γ : Fin R₁ ⊕ Fin R₁',
      (C₁.add hL C₂).factor₁ i (finSumFinEquiv γ) =
        Sum.elim (C₁.factor₁ i) (C₂.factor₁ i) γ := by
    intro γ
    rw [CombTensor3D.factor₁_def,
      ← (branchIdxEquiv (r₁ := r₁) (r₂ := r₁') hL).sum_comp, Fintype.sum_sum_type]
    simp_rw [CombTensor3D.add, Equiv.symm_apply_apply,
      qttBranchVec_branchAdd hL C₁.branch₁ C₂.branch₁ h₁L h₁L']
    cases γ <;> simp [CombTensor3D.factor₁_def]
  have hf₂ : ∀ (γ₁ : Fin R₁ ⊕ Fin R₁') (γ₂ : Fin R₂ ⊕ Fin R₂'),
      (C₁.add hL C₂).factor₂ j (finSumFinEquiv γ₁) (finSumFinEquiv γ₂) =
        match γ₁, γ₂ with
        | .inl a, .inl b => C₁.factor₂ j a b
        | .inr a, .inr b => C₂.factor₂ j a b
        | _, _ => 0 := by
    intro γ₁ γ₂
    rw [CombTensor3D.factor₂_def,
      ← (branchIdxEquiv (r₁ := r₂) (r₂ := r₂') hL).sum_comp, Fintype.sum_sum_type]
    simp_rw [CombTensor3D.add, Equiv.symm_apply_apply,
      qttBranchVec_branchAdd hL C₁.branch₂ C₂.branch₂ h₂L h₂L']
    cases γ₁ <;> cases γ₂ <;> simp [CombTensor3D.factor₂_def]
  have hf₃ : ∀ γ : Fin R₂ ⊕ Fin R₂',
      (C₁.add hL C₂).factor₃ k (finSumFinEquiv γ) =
        Sum.elim (C₁.factor₃ k) (C₂.factor₃ k) γ := by
    intro γ
    rw [CombTensor3D.factor₃_def,
      ← (branchIdxEquiv (r₁ := r₃) (r₂ := r₃') hL).sum_comp, Fintype.sum_sum_type]
    simp_rw [CombTensor3D.add, Equiv.symm_apply_apply,
      qttBranchVec_branchAdd hL C₁.branch₃ C₂.branch₃ h₃L h₃L']
    cases γ <;> simp [CombTensor3D.factor₃_def]
  rw [CombTensor3D.eval_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp_rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, hf₁, hf₂, hf₃]
  simp [CombTensor3D.eval_def]

/-- Difference `C₁ - C₂` of two 3D comb tensor networks over a ring. -/
@[expose] noncomputable def CombTensor3D.sub {L R₁ R₂ R₁' R₂' : ℕ}
    {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ} {R : Type*} [Ring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))] [NeZero (r₃' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R) :
    CombTensor3D L (R₁ + R₁') (R₂ + R₂') (branchSumRank L r₁ r₁')
      (branchSumRank L r₂ r₂') (branchSumRank L r₃ r₃') R :=
  C₁.add hL (C₂.smul (-1))

/-- Evaluation of `C₁.sub hL C₂` equals `C₁.eval i j k - C₂.eval i j k`. -/
theorem CombTensor3D.eval_sub {L R₁ R₂ R₁' R₂' : ℕ} {r₁ r₂ r₃ r₁' r₂' r₃' : Fin (L + 1) → ℕ}
    {R : Type*} [CommRing R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (r₁' (Fin.last L))] [NeZero (r₂' (Fin.last L))] [NeZero (r₃' (Fin.last L))]
    (hL : 0 < L) (C₁ : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (C₂ : CombTensor3D L R₁' R₂' r₁' r₂' r₃' R)
    (h₁L : r₁ (Fin.last L) = 1) (h₂L : r₂ (Fin.last L) = 1) (h₃L : r₃ (Fin.last L) = 1)
    (h₁L' : r₁' (Fin.last L) = 1) (h₂L' : r₂' (Fin.last L) = 1) (h₃L' : r₃' (Fin.last L) = 1)
    (i j k : Fin (2 ^ L)) :
    (C₁.sub hL C₂).eval i j k = C₁.eval i j k - C₂.eval i j k := by
  rw [CombTensor3D.sub, CombTensor3D.eval_add hL C₁ (C₂.smul (-1)) h₁L h₂L h₃L h₁L' h₂L' h₃L',
    CombTensor3D.eval_smul]
  ring

end HadamardAndSum

/-! ### 3. Kronecker Products of 1D QTTs and Branchwise Filter Multiplication -/

section KroneckerProducts

private lemma sum_fin_eq_one_eval {n : ℕ} {R : Type*} [AddCommMonoid R] [NeZero n]
    (hn : n = 1) (f : Fin n → R) :
    ∑ τ : Fin n, f τ = f ⟨0, NeZero.pos n⟩ := by
  have hsub : (Finset.univ : Finset (Fin n)) = {⟨0, NeZero.pos n⟩} := by
    ext τ
    have hτ := τ.2
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    change τ.1 = 0
    omega
  rw [hsub, Finset.sum_singleton]

/-- 2D comb tensor network representing the separable outer product `T₁ ⊗ T₂` of two 1D QTTs with
spine rank `1`. -/
@[expose] def CombTensor2D.ofQttProd {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [One R]
    (T₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (T₂ : TTDecomposition L (fun _ ↦ 2) r₂ R) :
    CombTensor2D L 1 r₁ r₂ R where
  spine₁ _ _ := 1
  spine₂ _ _ := 1
  branch₁ := T₁
  branch₂ := T₂

/-- Evaluation of `CombTensor2D.ofQttProd T₁ T₂` factors as `evalQtt1D T₁ i * evalQtt1D T₂ j`. -/
theorem CombTensor2D.eval_ofQttProd {L : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last L))]
    (hr₁0 : r₁ 0 = 1) (hr₂0 : r₂ 0 = 1)
    (T₁ : TTDecomposition L (fun _ ↦ 2) r₁ R) (T₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (i j : Fin (2 ^ L)) :
    (CombTensor2D.ofQttProd T₁ T₂).eval i j = evalQtt1D T₁ i * evalQtt1D T₂ j := by
  have h1 : (CombTensor2D.ofQttProd T₁ T₂).factor₁ i 0 = evalQtt1D T₁ i := by
    rw [CombTensor2D.factor₁_def, sum_fin_eq_one_eval hr₁0]
    simp [CombTensor2D.ofQttProd]
  have h2 : (CombTensor2D.ofQttProd T₁ T₂).factor₂ j 0 = evalQtt1D T₂ j := by
    rw [CombTensor2D.factor₂_def, sum_fin_eq_one_eval hr₂0]
    simp [CombTensor2D.ofQttProd]
  rw [CombTensor2D.eval_def, Fin.sum_univ_one, h1, h2]

/-- 3D comb tensor network representing the separable outer product `T₁ ⊗ T₂ ⊗ T₃` of three 1D QTTs
with spine ranks `(1, 1)`. -/
@[expose] def CombTensor3D.ofQttProd {L : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [One R]
    (T₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (T₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (T₃ : TTDecomposition L (fun _ ↦ 2) r₃ R) :
    CombTensor3D L 1 1 r₁ r₂ r₃ R where
  spine₁ _ _ := 1
  spine₂ _ _ _ := 1
  spine₃ _ _ := 1
  branch₁ := T₁
  branch₂ := T₂
  branch₃ := T₃

/-- Evaluation of `CombTensor3D.ofQttProd T₁ T₂ T₃` factors as
`evalQtt1D T₁ i * evalQtt1D T₂ j * evalQtt1D T₃ k`. -/
theorem CombTensor3D.eval_ofQttProd {L : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last L))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ 0)] [NeZero (r₃ (Fin.last L))]
    (hr₁0 : r₁ 0 = 1) (hr₂0 : r₂ 0 = 1) (hr₃0 : r₃ 0 = 1)
    (T₁ : TTDecomposition L (fun _ ↦ 2) r₁ R)
    (T₂ : TTDecomposition L (fun _ ↦ 2) r₂ R)
    (T₃ : TTDecomposition L (fun _ ↦ 2) r₃ R) (i j k : Fin (2 ^ L)) :
    (CombTensor3D.ofQttProd T₁ T₂ T₃).eval i j k =
      evalQtt1D T₁ i * evalQtt1D T₂ j * evalQtt1D T₃ k := by
  have h1 : (CombTensor3D.ofQttProd T₁ T₂ T₃).factor₁ i 0 = evalQtt1D T₁ i := by
    rw [CombTensor3D.factor₁_def, sum_fin_eq_one_eval hr₁0]
    simp [CombTensor3D.ofQttProd]
  have h2 : (CombTensor3D.ofQttProd T₁ T₂ T₃).factor₂ j 0 0 = evalQtt1D T₂ j := by
    rw [CombTensor3D.factor₂_def, sum_fin_eq_one_eval hr₂0]
    simp [CombTensor3D.ofQttProd]
  have h3 : (CombTensor3D.ofQttProd T₁ T₂ T₃).factor₃ k 0 = evalQtt1D T₃ k := by
    rw [CombTensor3D.factor₃_def, sum_fin_eq_one_eval hr₃0]
    simp [CombTensor3D.ofQttProd]
  rw [CombTensor3D.eval_def, Fin.sum_univ_one, Fin.sum_univ_one, h1, h2, h3]

/-- Multiplies branch 1 of `C` pointwise by a 1D QTT `G` without modifying spine cores. -/
@[expose] def CombTensor3D.hadamardBranch₁ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [Mul R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (G : TTDecomposition L (fun _ ↦ 2) rG R) (hrG0 : rG 0 = 1) :
    CombTensor3D L R₁ R₂ (fun k ↦ rG k * r₁ k) r₂ r₃ R where
  spine₁ γ τ := C.spine₁ γ (finCongr (by rw [hrG0, one_mul]) τ)
  spine₂ := C.spine₂
  spine₃ := C.spine₃
  branch₁ := branchHadamard G C.branch₁
  branch₂ := C.branch₂
  branch₃ := C.branch₃

/-- Multiplies branch 2 of `C` pointwise by a 1D QTT `G` without modifying spine cores. -/
@[expose] def CombTensor3D.hadamardBranch₂ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [Mul R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (G : TTDecomposition L (fun _ ↦ 2) rG R) (hrG0 : rG 0 = 1) :
    CombTensor3D L R₁ R₂ r₁ (fun k ↦ rG k * r₂ k) r₃ R where
  spine₁ := C.spine₁
  spine₂ γ₁ γ₂ τ := C.spine₂ γ₁ γ₂ (finCongr (by rw [hrG0, one_mul]) τ)
  spine₃ := C.spine₃
  branch₁ := C.branch₁
  branch₂ := branchHadamard G C.branch₂
  branch₃ := C.branch₃

/-- Multiplies branch 3 of `C` pointwise by a 1D QTT `G` without modifying spine cores. -/
@[expose] def CombTensor3D.hadamardBranch₃ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [Mul R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (G : TTDecomposition L (fun _ ↦ 2) rG R) (hrG0 : rG 0 = 1) :
    CombTensor3D L R₁ R₂ r₁ r₂ (fun k ↦ rG k * r₃ k) R where
  spine₁ := C.spine₁
  spine₂ := C.spine₂
  spine₃ γ₂ τ := C.spine₃ γ₂ (finCongr (by rw [hrG0, one_mul]) τ)
  branch₁ := C.branch₁
  branch₂ := C.branch₂
  branch₃ := branchHadamard G C.branch₃

private lemma factor_hadamard_helper {L : ℕ} {r rG : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r (Fin.last L))] [NeZero (rG 0)] [NeZero (rG (Fin.last L))]
    (G : TTDecomposition L (fun _ ↦ 2) rG R) (g : TTDecomposition L (fun _ ↦ 2) r R)
    (hrG0 : rG 0 = 1) (x : Fin (2 ^ L)) (τ : Fin (rG 0 * r 0)) :
    qttBranchVec (branchHadamard G g) x τ =
      evalQtt1D G x * qttBranchVec g x (finCongr (by rw [hrG0, one_mul]) τ) := by
  have hprod : τ = finProdFinEquiv (⟨0, NeZero.pos _⟩, finCongr (by rw [hrG0, one_mul]) τ) := by
    ext; simp [finProdFinEquiv, hrG0]
  conv_lhs => rw [hprod]
  rw [qttBranchVec_branchHadamard G g,
    show (⟨0, NeZero.pos (rG 0)⟩ : Fin (rG 0)) = 0 from rfl, qttBranchVec_zero_eq_evalQtt1D]

/-- Evaluating `C.hadamardBranch₁ G hrG0` multiplies `C.eval i j k` by `evalQtt1D G i`. -/
theorem CombTensor3D.eval_hadamardBranch₁ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (rG 0)] [NeZero (rG (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (G : TTDecomposition L (fun _ ↦ 2) rG R)
    (hrG0 : rG 0 = 1) (i j k : Fin (2 ^ L)) :
    (C.hadamardBranch₁ G hrG0).eval i j k = evalQtt1D G i * C.eval i j k := by
  have h1 : ∀ γ₁, (C.hadamardBranch₁ G hrG0).factor₁ i γ₁ = evalQtt1D G i * C.factor₁ i γ₁ := by
    intro γ₁
    rw [CombTensor3D.factor₁_def, CombTensor3D.factor₁_def,
      ← (finCongr (by rw [hrG0, one_mul] : rG 0 * r₁ 0 = r₁ 0)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change C.spine₁ γ₁ (finCongr (by rw [hrG0, one_mul]) τ) *
        qttBranchVec (branchHadamard G C.branch₁) i τ = _
    rw [factor_hadamard_helper G C.branch₁ hrG0]
    ring
  rw [CombTensor3D.eval_def, CombTensor3D.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  rw [h1 γ₁]
  change evalQtt1D G i * C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k γ₂ = _
  ring

/-- Evaluating `C.hadamardBranch₂ G hrG0` multiplies `C.eval i j k` by `evalQtt1D G j`. -/
theorem CombTensor3D.eval_hadamardBranch₂ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (rG 0)] [NeZero (rG (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (G : TTDecomposition L (fun _ ↦ 2) rG R)
    (hrG0 : rG 0 = 1) (i j k : Fin (2 ^ L)) :
    (C.hadamardBranch₂ G hrG0).eval i j k = evalQtt1D G j * C.eval i j k := by
  have h2 : ∀ γ₁ γ₂,
      (C.hadamardBranch₂ G hrG0).factor₂ j γ₁ γ₂ = evalQtt1D G j * C.factor₂ j γ₁ γ₂ := by
    intro γ₁ γ₂
    rw [CombTensor3D.factor₂_def, CombTensor3D.factor₂_def,
      ← (finCongr (by rw [hrG0, one_mul] : rG 0 * r₂ 0 = r₂ 0)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change C.spine₂ γ₁ γ₂ (finCongr (by rw [hrG0, one_mul]) τ) *
        qttBranchVec (branchHadamard G C.branch₂) j τ = _
    rw [factor_hadamard_helper G C.branch₂ hrG0]
    ring
  rw [CombTensor3D.eval_def, CombTensor3D.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  rw [h2 γ₁ γ₂]
  change C.factor₁ i γ₁ * (evalQtt1D G j * C.factor₂ j γ₁ γ₂) * C.factor₃ k γ₂ = _
  ring

/-- Evaluating `C.hadamardBranch₃ G hrG0` multiplies `C.eval i j k` by `evalQtt1D G k`. -/
theorem CombTensor3D.eval_hadamardBranch₃ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ rG : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))] [NeZero (r₃ (Fin.last L))]
    [NeZero (rG 0)] [NeZero (rG (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (G : TTDecomposition L (fun _ ↦ 2) rG R)
    (hrG0 : rG 0 = 1) (i j k : Fin (2 ^ L)) :
    (C.hadamardBranch₃ G hrG0).eval i j k = evalQtt1D G k * C.eval i j k := by
  have h3 : ∀ γ₂, (C.hadamardBranch₃ G hrG0).factor₃ k γ₂ = evalQtt1D G k * C.factor₃ k γ₂ := by
    intro γ₂
    rw [CombTensor3D.factor₃_def, CombTensor3D.factor₃_def,
      ← (finCongr (by rw [hrG0, one_mul] : rG 0 * r₃ 0 = r₃ 0)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change C.spine₃ γ₂ (finCongr (by rw [hrG0, one_mul]) τ) *
        qttBranchVec (branchHadamard G C.branch₃) k τ = _
    rw [factor_hadamard_helper G C.branch₃ hrG0]
    ring
  rw [CombTensor3D.eval_def, CombTensor3D.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  rw [h3 γ₂]
  change C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * (evalQtt1D G k * C.factor₃ k γ₂) = _
  ring

private theorem combTensor2D_hadamard_add_witness :
    ((CombTensor2D.const 1 (2 : ℝ)).hadamard (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 = 6 ∧
      ((CombTensor2D.const 1 (2 : ℝ)).add Nat.one_pos
        (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 = 5 ∧
      ((CombTensor2D.const 1 (2 : ℝ)).hadamard (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 ≠
        ((CombTensor2D.const 1 (2 : ℝ)).add Nat.one_pos
          (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 := by
  have hh :
      ((CombTensor2D.const 1 (2 : ℝ)).hadamard (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 = 6 := by
    rw [CombTensor2D.eval_hadamard, CombTensor2D.eval_const, CombTensor2D.eval_const]
    norm_num
  have ha :
      ((CombTensor2D.const 1 (2 : ℝ)).add Nat.one_pos
        (CombTensor2D.const 1 (3 : ℝ))).eval 0 0 = 5 := by
    rw [CombTensor2D.eval_add Nat.one_pos _ _ rfl rfl rfl rfl,
      CombTensor2D.eval_const, CombTensor2D.eval_const]
    norm_num
  refine ⟨hh, ha, ?_⟩
  rw [hh, ha]
  norm_num

end KroneckerProducts

end PaperLib.CombTensorNetwork
