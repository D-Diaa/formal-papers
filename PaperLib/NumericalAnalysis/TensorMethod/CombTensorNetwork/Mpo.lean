/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Operators

/-!
# QTT Matrix-Product Operators, Exact Shift MPO, Branchwise MPO Action, and QTT-DFT MPO

Theory of QTT matrix-product operators (`QttMpo`), branchwise MPO contraction
(`QttMpo.applyBranch`, `CombTensor2D.applyMpoBranch₁`/`₂`,
`CombTensor3D.applyMpoBranch₁`/`₂`/`₃`), Kazeev–Khoromskij rank-2 forward shift MPO (`shiftMpo`)
and directional CTN shift/finite-difference operators, and degree-`M` QTT-DFT MPO (`qttDftMpo`)
inside `namespace PaperLib.CombTensorNetwork`.

## Main declarations

* `PaperLib.CombTensorNetwork.QttMpo`, `PaperLib.CombTensorNetwork.QttMpo.slice`,
  `PaperLib.CombTensorNetwork.QttMpo.suffixMat`, `PaperLib.CombTensorNetwork.QttMpo.eval`,
  `PaperLib.CombTensorNetwork.QttMpo.applyBranch`,
  `PaperLib.CombTensorNetwork.QttMpo.qttBranchVec_applyBranch`.
* `PaperLib.CombTensorNetwork.CombTensor2D.applyMpoBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor2D.applyMpoBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_applyMpoBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_applyMpoBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor3D.applyMpoBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor3D.applyMpoBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor3D.applyMpoBranch₃`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_applyMpoBranch₁`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_applyMpoBranch₂`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_applyMpoBranch₃`.
* `PaperLib.CombTensorNetwork.shiftMpoRank`, `PaperLib.CombTensorNetwork.shiftMpo`,
  `PaperLib.CombTensorNetwork.shiftMpo_eval`,
  `PaperLib.CombTensorNetwork.CombTensor2D.shiftX`,
  `PaperLib.CombTensorNetwork.CombTensor2D.shiftY`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_shiftX`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_shiftY`,
  `PaperLib.CombTensorNetwork.CombTensor2D.deltaX`,
  `PaperLib.CombTensorNetwork.CombTensor2D.deltaY`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_deltaX`,
  `PaperLib.CombTensorNetwork.CombTensor2D.eval_deltaY`,
  `PaperLib.CombTensorNetwork.CombTensor3D.shiftX`,
  `PaperLib.CombTensorNetwork.CombTensor3D.shiftY`,
  `PaperLib.CombTensorNetwork.CombTensor3D.shiftZ`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_shiftX`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_shiftY`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_shiftZ`,
  `PaperLib.CombTensorNetwork.CombTensor3D.deltaX`,
  `PaperLib.CombTensorNetwork.CombTensor3D.deltaY`,
  `PaperLib.CombTensorNetwork.CombTensor3D.deltaZ`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_deltaX`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_deltaY`,
  `PaperLib.CombTensorNetwork.CombTensor3D.eval_deltaZ`.
* `PaperLib.CombTensorNetwork.qttDftMpoRank`, `PaperLib.CombTensorNetwork.qttDftMpo`,
  `PaperLib.CombTensorNetwork.eval_qttDftMpo_bitRev`.

## References

* Wolfgang Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in
  Computational Mathematics, Vol. 42, Springer, Heidelberg, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* Vladimir A. Kazeev and Boris N. Khoromskij, *Low-Rank Explicit QTT Representation of the
  Laplace Operator and Its Inverse*, SIAM J. Matrix Anal. Appl. (2012),
  `doi:10.1137/100820479`.
* Sergey Dolgov, Boris Khoromskij, and Dmitry Savostyanov, *Superfast Fourier Transform Using
  QTT Approximation*, J. Fourier Anal. Appl. (2012), `doi:10.1007/s00041-012-9227-4`.
* I. V. Oseledets, *Tensor-Train Decomposition*, SIAM J. Sci. Comput. (2011),
  `doi:10.1137/090752286`.
* Garnet Kin-Lic Chan, Anna Keselman, Naoki Nakatani, Zhendong Li, and Steven R. White,
  *Matrix product operators, matrix product states, and ab initio density matrix renormalization
  group algorithms*, J. Chem. Phys. (2016), `doi:10.1063/1.4955108`.
* Natalia Chepiga and Steven R. White, *Comb tensor networks*, Phys. Rev. B 99 (2019),
  `doi:10.1103/physrevb.99.235426`.
-/

public section

namespace PaperLib.CombTensorNetwork

open TensorTrain

/-! ### 1. QTT Matrix-Product Operators (`QttMpo`) and Branchwise Action -/

section MpoAndShift

/-- A length-`L` quantized tensor-train matrix-product operator (QTT-MPO) with physical
input/output dimensions `(2, 2)` and bond-rank profile `m : Fin (L + 1) → ℕ`. -/
@[ext]
structure QttMpo (L : ℕ) (m : Fin (L + 1) → ℕ) (R : Type*) where
  /-- The `L` four-way MPO cores `W_ℓ[α, s_out, t_in, β]`. -/
  cores : (ℓ : Fin L) → Fin (m ℓ.castSucc) → Fin 2 → Fin 2 → Fin (m ℓ.succ) → R

namespace QttMpo

section Contractions
variable {L : ℕ} {m : Fin (L + 1) → ℕ} {R : Type*}

/-- Lateral matrix slice `W_ℓ[:, s, t, :]` of MPO core `ℓ`. -/
@[expose] def slice (M : QttMpo L m R) (ℓ : Fin L) (s t : Fin 2) :
    Matrix (Fin (m ⟨ℓ.1, Nat.lt_succ_of_le ℓ.2.le⟩))
      (Fin (m ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩)) R :=
  Matrix.of fun α β ↦ M.cores ℓ α s t β

/-- Entrywise evaluation of an MPO lateral slice `M.slice ℓ s t`. -/
@[simp, grind =]
theorem slice_apply (M : QttMpo L m R) (ℓ : Fin L) (s t : Fin 2)
    (α : Fin (m ⟨ℓ.1, Nat.lt_succ_of_le ℓ.2.le⟩))
    (β : Fin (m ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩)) :
    M.slice ℓ s t α β = M.cores ℓ α s t β := rfl

section SemiringOps
variable [Semiring R]

/-- Right-suffix matrix chain `W_k[:, s_k, t_k, :] * ⋯ * W_{L-1}[:, s_{L-1}, t_{L-1}, :]`. -/
@[expose] def suffixMat (M : QttMpo L m R) (k : ℕ) (hk : k ≤ L) (s t : Fin L → Fin 2) :
    Matrix (Fin (m ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (m ⟨L, Nat.lt_succ_self L⟩)) R :=
  if hlt : k < L then
    M.slice ⟨k, hlt⟩ (s ⟨k, hlt⟩) (t ⟨k, hlt⟩) * M.suffixMat (k + 1) hlt s t
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by L - k
decreasing_by omega

/-- Base case `k = L` of `QttMpo.suffixMat`. -/
@[simp, grind =]
theorem suffixMat_last (M : QttMpo L m R) (s t : Fin L → Fin 2) :
    M.suffixMat L le_rfl s t = 1 := by
  rw [suffixMat]
  simp only [lt_self_iff_false, ↓reduceDIte]
  ext α β
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Step equation of `QttMpo.suffixMat` for `k < L`. -/
theorem suffixMat_eq_slice_mul (M : QttMpo L m R) (k : ℕ) (hk : k < L) (s t : Fin L → Fin 2) :
    M.suffixMat k hk.le s t =
      M.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (t ⟨k, hk⟩) * M.suffixMat (k + 1) hk s t := by
  rw [suffixMat]
  simp [hk]

/-- The `k`-th suffix matrix chain depends only on coordinates `q ≥ k`. -/
theorem suffixMat_eq_of_eq_ge (M : QttMpo L m R) (k : ℕ) (hk : k ≤ L)
    {s₁ s₂ t₁ t₂ : Fin L → Fin 2}
    (hs : ∀ q : Fin L, k ≤ q.1 → s₁ q = s₂ q) (ht : ∀ q : Fin L, k ≤ q.1 → t₁ q = t₂ q) :
    M.suffixMat k hk s₁ t₁ = M.suffixMat k hk s₂ t₂ := by
  have hsub : ∀ d k (hk : k ≤ L), L - k = d →
      (∀ q : Fin L, k ≤ q.1 → s₁ q = s₂ q) → (∀ q : Fin L, k ≤ q.1 → t₁ q = t₂ q) →
      M.suffixMat k hk s₁ t₁ = M.suffixMat k hk s₂ t₂ := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd _ _
      have hkL : k = L := by omega
      subst k
      simp [suffixMat_last]
    | succ d ih =>
      intro k hk hkd hs' ht'
      have hk_lt : k < L := by omega
      rw [M.suffixMat_eq_slice_mul k hk_lt s₁ t₁, M.suffixMat_eq_slice_mul k hk_lt s₂ t₂,
        hs' ⟨k, hk_lt⟩ le_rfl, ht' ⟨k, hk_lt⟩ le_rfl,
        ih (k + 1) hk_lt (by omega) (fun q hq ↦ hs' q (by omega)) (fun q hq ↦ ht' q (by omega))]
  exact hsub (L - k) k hk rfl hs ht

private lemma suffixMat_last_apply (M : QttMpo L m R) {k : ℕ} (hk : k ≤ L) (hkL : k = L)
    (s t : Fin L → Fin 2) (α : Fin (m ⟨k, Nat.lt_succ_of_le hk⟩))
    (β : Fin (m ⟨L, Nat.lt_succ_self L⟩)) (hαβ : α.1 = β.1) :
    M.suffixMat k hk s t α β = 1 := by
  subst k
  simp [Fin.ext hαβ]

/-- Evaluates the `(i, j) : Fin (2 ^ L) × Fin (2 ^ L)` matrix entry represented by a `QttMpo`. -/
@[expose] def eval [NeZero (m 0)] [NeZero (m (Fin.last L))] (M : QttMpo L m R)
    (i j : Fin (2 ^ L)) : R :=
  M.suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L i) (binaryIndexEquiv L j)
    ⟨0, NeZero.pos (m 0)⟩ ⟨0, NeZero.pos (m (Fin.last L))⟩

/-- Definitional formula for `QttMpo.eval`. -/
theorem eval_def [NeZero (m 0)] [NeZero (m (Fin.last L))] (M : QttMpo L m R)
    (i j : Fin (2 ^ L)) :
    M.eval i j =
      M.suffixMat 0 (Nat.zero_le L) (binaryIndexEquiv L i) (binaryIndexEquiv L j)
        ⟨0, NeZero.pos (m 0)⟩ ⟨0, NeZero.pos (m (Fin.last L))⟩ := rfl

end SemiringOps

end Contractions

/-- Contracts a `QttMpo` `M` onto a length-`L` QTT branch `g`, multiplying bond ranks pointwise to
`fun k ↦ m k * r k` (which preserves `r 0` and `r (Fin.last L)` whenever `m 0 = 1` and
`m (Fin.last L) = 1`). -/
@[expose] def applyBranch {L : ℕ} {m r : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    (M : QttMpo L m R) (g : TTDecomposition L (fun _ ↦ 2) r R) :
    TTDecomposition L (fun _ ↦ 2) (fun k ↦ m k * r k) R where
  cores ℓ α s β :=
    ∑ t : Fin 2,
      M.cores ℓ (finProdFinEquiv.symm α).1 s t (finProdFinEquiv.symm β).1 *
        g.cores ℓ (finProdFinEquiv.symm α).2 t (finProdFinEquiv.symm β).2

/-- Core entries of `M.applyBranch g`. -/
@[simp, grind =]
theorem applyBranch_cores {L : ℕ} {m r : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    (M : QttMpo L m R) (g : TTDecomposition L (fun _ ↦ 2) r R) (ℓ : Fin L)
    (α : Fin (m ℓ.castSucc * r ℓ.castSucc)) (s : Fin 2) (β : Fin (m ℓ.succ * r ℓ.succ)) :
    (M.applyBranch g).cores ℓ α s β =
      ∑ t : Fin 2,
        M.cores ℓ (finProdFinEquiv.symm α).1 s t (finProdFinEquiv.symm β).1 *
          g.cores ℓ (finProdFinEquiv.symm α).2 t (finProdFinEquiv.symm β).2 := rfl

/-- Suffix-matrix contraction law for `M.applyBranch g`. -/
theorem suffixMat_applyBranch {L : ℕ} {m r : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    (M : QttMpo L m R) (g : TTDecomposition L (fun _ ↦ 2) r R) (s : Fin L → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ L)
      (u₁ : Fin (m ⟨k, Nat.lt_succ_of_le hk⟩)) (u₂ : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
      (v₁ : Fin (m ⟨L, Nat.lt_succ_self L⟩)) (v₂ : Fin (r ⟨L, Nat.lt_succ_self L⟩)),
      (M.applyBranch g).suffixMat k hk s (finProdFinEquiv (u₁, u₂)) (finProdFinEquiv (v₁, v₂)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < k → t q = 0),
          M.suffixMat k hk s t u₁ v₁ * g.suffixMat k hk t u₂ v₂ := by
  intro k hk
  have hsub : ∀ d k (hk : k ≤ L), L - k = d →
      ∀ u₁ u₂ v₁ v₂,
        (M.applyBranch g).suffixMat k hk s (finProdFinEquiv (u₁, u₂))
            (finProdFinEquiv (v₁, v₂)) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < k → t q = 0),
            M.suffixMat k hk s t u₁ v₁ * g.suffixMat k hk t u₂ v₂ := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd u₁ u₂ v₁ v₂
      have hkL : k = L := by omega
      subst k
      have huniq : Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < L → t q = 0) =
          {fun _ ↦ 0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun q ↦ h q q.2, fun h q _ ↦ by simp [h]⟩
      rw [huniq, Finset.sum_singleton, TTDecomposition.suffixMat_last, M.suffixMat_last,
        g.suffixMat_last, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [h1, h2]
    | succ d ih =>
      intro k hk hkd u₁ u₂ v₁ v₂
      have hk_lt : k < L := by omega
      rw [(M.applyBranch g).suffixMat_eq_slice_mul k hk_lt s, Matrix.mul_apply,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have hih : ∀ γ₁ γ₂,
          (M.applyBranch g).suffixMat (k + 1) hk_lt s (finProdFinEquiv (γ₁, γ₂))
              (finProdFinEquiv (v₁, v₂)) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦
                ∀ q : Fin L, q.1 < k + 1 → t q = 0),
              M.suffixMat (k + 1) hk_lt s t γ₁ v₁ * g.suffixMat (k + 1) hk_lt t γ₂ v₂ :=
        fun γ₁ γ₂ ↦ ih (k + 1) hk_lt (by omega) γ₁ γ₂ v₁ v₂
      simp_rw [TTDecomposition.slice_apply, applyBranch_cores, Equiv.symm_apply_apply, hih,
        Finset.sum_mul, Finset.mul_sum]
      let hsplit : Finset.univ.filter
            (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < k → t q = 0) ≃
          Fin 2 × Finset.univ.filter (fun t : Fin L → Fin 2 ↦
            ∀ q : Fin L, q.1 < k + 1 → t q = 0) :=
        { toFun := fun ⟨t, ht⟩ ↦
            (t ⟨k, hk_lt⟩,
              ⟨Function.update t ⟨k, hk_lt⟩ 0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦ by
                  by_cases hqk : q = ⟨k, hk_lt⟩
                  · subst hqk; simp
                  · have hql : q.1 < k := by
                      have hne : q.1 ≠ k := fun h ↦ hqk (Fin.ext h)
                      omega
                    simp [Function.update, hqk, (Finset.mem_filter.mp ht).2 q hql]⟩⟩)
          invFun := fun ⟨b, ⟨t, ht⟩⟩ ↦
            ⟨Function.update t ⟨k, hk_lt⟩ b,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦ by
                have hne : q ≠ ⟨k, hk_lt⟩ := fun h ↦ by
                  have hval : q.1 = k := congrArg Fin.val h
                  omega
                simp [Function.update, hne, (Finset.mem_filter.mp ht).2 q (by omega)]⟩⟩
          left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (Function.update_idem _ _ _ |>.trans (by
            ext q; by_cases h : q = ⟨k, hk_lt⟩ <;> simp [Function.update, h]))
          right_inv := fun ⟨b, ⟨t, ht⟩⟩ ↦ by
            ext1
            · simp
            · apply Subtype.ext; ext q
              by_cases h : q = ⟨k, hk_lt⟩
              · subst h; simp [(Finset.mem_filter.mp ht).2 ⟨k, hk_lt⟩ (Nat.lt_succ_self k)]
              · simp [Function.update, h] }
      have hrhs : ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦
              ∀ q : Fin L, q.1 < k → t q = 0),
            M.suffixMat k hk s t u₁ v₁ * g.suffixMat k hk t u₂ v₂ =
          ∑ b : Fin 2, ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦
              ∀ q : Fin L, q.1 < k + 1 → t q = 0),
            M.suffixMat k hk s (Function.update t ⟨k, hk_lt⟩ b) u₁ v₁ *
              g.suffixMat k hk (Function.update t ⟨k, hk_lt⟩ b) u₂ v₂ := by
        rw [← Finset.sum_coe_sort, ← hsplit.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        exact Finset.sum_coe_sort
          (Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < k + 1 → t q = 0))
          (fun t ↦ M.suffixMat k hk s (Function.update t ⟨k, hk_lt⟩ b) u₁ v₁ *
            g.suffixMat k hk (Function.update t ⟨k, hk_lt⟩ b) u₂ v₂)
      rw [hrhs]
      have hrhs_expand :
          ∑ b : Fin 2, ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦
              ∀ q : Fin L, q.1 < k + 1 → t q = 0),
            M.suffixMat k hk s (Function.update t ⟨k, hk_lt⟩ b) u₁ v₁ *
              g.suffixMat k hk (Function.update t ⟨k, hk_lt⟩ b) u₂ v₂ =
          ∑ b : Fin 2, ∑ t ∈ Finset.univ.filter (fun t : Fin L → Fin 2 ↦
              ∀ q : Fin L, q.1 < k + 1 → t q = 0),
            ∑ γ₁ : Fin (m ⟨k + 1, Nat.lt_succ_of_le hk_lt⟩),
              ∑ γ₂ : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk_lt⟩),
                (M.cores ⟨k, hk_lt⟩ u₁ (s ⟨k, hk_lt⟩) b γ₁ *
                  g.cores ⟨k, hk_lt⟩ u₂ b γ₂) *
                (M.suffixMat (k + 1) hk_lt s t γ₁ v₁ *
                  g.suffixMat (k + 1) hk_lt t γ₂ v₂) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [M.suffixMat_eq_slice_mul k hk_lt s (Function.update t ⟨k, hk_lt⟩ b),
          g.suffixMat_eq_slice_mul k hk_lt (Function.update t ⟨k, hk_lt⟩ b),
          Matrix.mul_apply, Matrix.mul_apply,
          M.suffixMat_eq_of_eq_ge (k + 1) hk_lt (t₂ := t) (fun q _ ↦ rfl) (fun q hq ↦ by
            have hne : q ≠ ⟨k, hk_lt⟩ := fun h ↦ by
              have hval : q.1 = k := congrArg Fin.val h
              omega
            simp [Function.update, hne]),
          g.suffixMat_update_of_lt (k + 1) hk_lt (Nat.lt_succ_self k) t b,
          Function.update_self, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
        simp only [slice_apply, TTDecomposition.slice_apply]
        ring
      rw [hrhs_expand]
      let F := fun (γ₁ : Fin (m ⟨k + 1, Nat.lt_succ_of_le hk_lt⟩))
          (γ₂ : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk_lt⟩)) (b : Fin 2) (t : Fin L → Fin 2) ↦
        (M.cores ⟨k, hk_lt⟩ u₁ (s ⟨k, hk_lt⟩) b γ₁ * g.cores ⟨k, hk_lt⟩ u₂ b γ₂) *
          (M.suffixMat (k + 1) hk_lt s t γ₁ v₁ * g.suffixMat (k + 1) hk_lt t γ₂ v₂)
      let S := Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < k + 1 → t q = 0)
      change ∑ γ₁, ∑ γ₂, ∑ b, ∑ t ∈ S, F γ₁ γ₂ b t = ∑ b, ∑ t ∈ S, ∑ γ₁, ∑ γ₂, F γ₁ γ₂ b t
      calc
        ∑ γ₁, ∑ γ₂, ∑ b, ∑ t ∈ S, F γ₁ γ₂ b t
          = ∑ γ₁, ∑ b, ∑ γ₂, ∑ t ∈ S, F γ₁ γ₂ b t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ γ₁, ∑ γ₂, ∑ t ∈ S, F γ₁ γ₂ b t := Finset.sum_comm
        _ = ∑ b, ∑ γ₁, ∑ t ∈ S, ∑ γ₂, F γ₁ γ₂ b t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ t ∈ S, ∑ γ₁, ∑ γ₂, F γ₁ γ₂ b t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact hsub (L - k) k hk rfl

/-- Contracting a `QttMpo` `M` onto branch `g` realizes matrix-vector multiplication by `M.eval`
on `qttBranchVec g`. -/
theorem qttBranchVec_applyBranch {L : ℕ} {m r : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (m 0)] [NeZero (m (Fin.last L))] [NeZero (r (Fin.last L))]
    (M : QttMpo L m R) (g : TTDecomposition L (fun _ ↦ 2) r R)
    (hm0 : m 0 = 1) (hmL : m (Fin.last L) = 1) (hrL : r (Fin.last L) = 1)
    (i : Fin (2 ^ L)) (τ : Fin (r 0)) :
    qttBranchVec (M.applyBranch g) i (finCongr (by rw [hm0, one_mul]) τ) =
      ∑ j : Fin (2 ^ L), M.eval i j * qttBranchVec g j τ := by
  have hτ : (finCongr (by rw [hm0, one_mul]) τ : Fin (m 0 * r 0)) =
      finProdFinEquiv (⟨0, NeZero.pos _⟩, τ) := by
    ext; simp [finProdFinEquiv, hm0]
  have hz : (⟨0, NeZero.pos (m (Fin.last L) * r (Fin.last L))⟩ :
      Fin (m (Fin.last L) * r (Fin.last L))) =
      finProdFinEquiv (⟨0, NeZero.pos (m (Fin.last L))⟩,
        ⟨0, NeZero.pos (r (Fin.last L))⟩) := by
    ext; simp [finProdFinEquiv, hmL, hrL]
  rw [qttBranchVec_def, hτ, hz]
  have hmain := suffixMat_applyBranch M g (binaryIndexEquiv L i) 0 (Nat.zero_le L)
    ⟨0, NeZero.pos (m 0)⟩ τ ⟨0, NeZero.pos (m (Fin.last L))⟩ ⟨0, NeZero.pos (r (Fin.last L))⟩
  have hfilt : Finset.univ.filter (fun t : Fin L → Fin 2 ↦ ∀ q : Fin L, q.1 < 0 → t q = 0) =
      Finset.univ := by
    ext t; simp
  refine hmain.trans ?_
  rw [hfilt, ← (binaryIndexEquiv L).sum_comp]
  rfl

end QttMpo

/-! ### 2. Branchwise MPO Action on 2D and 3D Comb Tensor Networks -/

/-- Applies a `QttMpo` `M` with `m 0 = 1` to branch 1 of a 2D CTN without modifying spine cores
or spine rank `R₁`. -/
@[expose] def CombTensor2D.applyMpoBranch₁ {L R₁ : ℕ} {r₁ r₂ m : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : CombTensor2D L R₁ r₁ r₂ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) :
    CombTensor2D L R₁ (fun k ↦ m k * r₁ k) r₂ R where
  spine₁ γ τ := C.spine₁ γ (finCongr (by rw [hm0, one_mul]) τ)
  spine₂ := C.spine₂
  branch₁ := M.applyBranch C.branch₁
  branch₂ := C.branch₂

/-- Applies a `QttMpo` `M` with `m 0 = 1` to branch 2 of a 2D CTN without modifying spine cores
or spine rank `R₁`. -/
@[expose] def CombTensor2D.applyMpoBranch₂ {L R₁ : ℕ} {r₁ r₂ m : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : CombTensor2D L R₁ r₁ r₂ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) :
    CombTensor2D L R₁ r₁ (fun k ↦ m k * r₂ k) R where
  spine₁ := C.spine₁
  spine₂ γ τ := C.spine₂ γ (finCongr (by rw [hm0, one_mul]) τ)
  branch₁ := C.branch₁
  branch₂ := M.applyBranch C.branch₂

/-- Applies a `QttMpo` `M` with `m 0 = 1` to branch 1 of a 3D CTN without modifying spine cores
or spine ranks `R₁, R₂`. -/
@[expose] def CombTensor3D.applyMpoBranch₁ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) :
    CombTensor3D L R₁ R₂ (fun k ↦ m k * r₁ k) r₂ r₃ R where
  spine₁ γ τ := C.spine₁ γ (finCongr (by rw [hm0, one_mul]) τ)
  spine₂ := C.spine₂
  spine₃ := C.spine₃
  branch₁ := M.applyBranch C.branch₁
  branch₂ := C.branch₂
  branch₃ := C.branch₃

/-- Applies a `QttMpo` `M` with `m 0 = 1` to branch 2 of a 3D CTN without modifying spine cores
or spine ranks `R₁, R₂`. -/
@[expose] def CombTensor3D.applyMpoBranch₂ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) :
    CombTensor3D L R₁ R₂ r₁ (fun k ↦ m k * r₂ k) r₃ R where
  spine₁ := C.spine₁
  spine₂ γ₁ γ₂ τ := C.spine₂ γ₁ γ₂ (finCongr (by rw [hm0, one_mul]) τ)
  spine₃ := C.spine₃
  branch₁ := C.branch₁
  branch₂ := M.applyBranch C.branch₂
  branch₃ := C.branch₃

/-- Applies a `QttMpo` `M` with `m 0 = 1` to branch 3 of a 3D CTN without modifying spine cores
or spine ranks `R₁, R₂`. -/
@[expose] def CombTensor3D.applyMpoBranch₃ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) :
    CombTensor3D L R₁ R₂ r₁ r₂ (fun k ↦ m k * r₃ k) R where
  spine₁ := C.spine₁
  spine₂ := C.spine₂
  spine₃ γ₂ τ := C.spine₃ γ₂ (finCongr (by rw [hm0, one_mul]) τ)
  branch₁ := C.branch₁
  branch₂ := C.branch₂
  branch₃ := M.applyBranch C.branch₃

private lemma sum_spine_applyBranch {L : ℕ} {r m : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r (Fin.last L))] [NeZero (m 0)] [NeZero (m (Fin.last L))]
    (s : Fin (r 0) → R) (g : TTDecomposition L (fun _ ↦ 2) r R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) (hmL : m (Fin.last L) = 1) (hrL : r (Fin.last L) = 1) (i : Fin (2 ^ L)) :
    ∑ τ : Fin (m 0 * r 0),
        s (finCongr (by rw [hm0, one_mul]) τ) * qttBranchVec (M.applyBranch g) i τ =
      ∑ i' : Fin (2 ^ L), M.eval i i' * ∑ τ : Fin (r 0), s τ * qttBranchVec g i' τ := by
  have heq : r 0 = m 0 * r 0 := by rw [hm0, one_mul]
  rw [← (finCongr heq).sum_comp]
  have hterm : ∀ τ : Fin (r 0),
      s (finCongr heq.symm (finCongr heq τ)) *
          qttBranchVec (M.applyBranch g) i (finCongr heq τ) =
        ∑ i' : Fin (2 ^ L), M.eval i i' * (s τ * qttBranchVec g i' τ) := by
    intro τ
    have hτ : finCongr heq.symm (finCongr heq τ) = τ := Fin.ext rfl
    rw [hτ, QttMpo.qttBranchVec_applyBranch M g hm0 hmL hrL i τ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ by rw [← Finset.mul_sum]

private lemma sum_comb3_swap {R₁ R₂ N : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin N → R) (f : Fin N → Fin R₁ → Fin R₂ → R) :
    (∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, ∑ p : Fin N, w p * f p γ₁ γ₂) =
      ∑ p : Fin N, w p * ∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, f p γ₁ γ₂ := by
  calc
    (∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, ∑ p : Fin N, w p * f p γ₁ γ₂)
      = ∑ γ₁ : Fin R₁, ∑ p : Fin N, ∑ γ₂ : Fin R₂, w p * f p γ₁ γ₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p : Fin N, ∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, w p * f p γ₁ γ₂ := Finset.sum_comm
    _ = ∑ p : Fin N, w p * ∑ γ₁ : Fin R₁, ∑ γ₂ : Fin R₂, f p γ₁ γ₂ :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- Evaluating `C.applyMpoBranch₁ M hm0` applies the matrix `M.eval` along mode 1 of `C`. -/
theorem CombTensor3D.eval_applyMpoBranch₁ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] [NeZero (m 0)] [NeZero (m (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) (hmL : m (Fin.last L) = 1) (hr₁L : r₁ (Fin.last L) = 1)
    (i j k : Fin (2 ^ L)) :
    (C.applyMpoBranch₁ M hm0).eval i j k =
      ∑ i' : Fin (2 ^ L), M.eval i i' * C.eval i' j k := by
  have hf₁ : ∀ γ₁, (C.applyMpoBranch₁ M hm0).factor₁ i γ₁ =
      ∑ i' : Fin (2 ^ L), M.eval i i' * C.factor₁ i' γ₁ := fun γ₁ ↦
    sum_spine_applyBranch (C.spine₁ γ₁) C.branch₁ M hm0 hmL hr₁L i
  rw [CombTensor3D.eval_def]
  simp_rw [hf₁, Finset.sum_mul, CombTensor3D.eval_def]
  rw [← sum_comb3_swap (fun i' ↦ M.eval i i')
    (fun i' γ₁ γ₂ ↦ C.factor₁ i' γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k γ₂)]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦
    Finset.sum_congr rfl fun i' _ ↦ ?_
  change M.eval i i' * C.factor₁ i' γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k γ₂ = _
  ring

/-- Evaluating `C.applyMpoBranch₂ M hm0` applies the matrix `M.eval` along mode 2 of `C`. -/
theorem CombTensor3D.eval_applyMpoBranch₂ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] [NeZero (m 0)] [NeZero (m (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) (hmL : m (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1)
    (i j k : Fin (2 ^ L)) :
    (C.applyMpoBranch₂ M hm0).eval i j k =
      ∑ j' : Fin (2 ^ L), M.eval j j' * C.eval i j' k := by
  have hf₂ : ∀ γ₁ γ₂, (C.applyMpoBranch₂ M hm0).factor₂ j γ₁ γ₂ =
      ∑ j' : Fin (2 ^ L), M.eval j j' * C.factor₂ j' γ₁ γ₂ := fun γ₁ γ₂ ↦
    sum_spine_applyBranch (C.spine₂ γ₁ γ₂) C.branch₂ M hm0 hmL hr₂L j
  rw [CombTensor3D.eval_def]
  simp_rw [hf₂, Finset.mul_sum, Finset.sum_mul, CombTensor3D.eval_def]
  rw [← sum_comb3_swap (fun j' ↦ M.eval j j')
    (fun j' γ₁ γ₂ ↦ C.factor₁ i γ₁ * C.factor₂ j' γ₁ γ₂ * C.factor₃ k γ₂)]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦
    Finset.sum_congr rfl fun j' _ ↦ ?_
  change C.factor₁ i γ₁ * (M.eval j j' * C.factor₂ j' γ₁ γ₂) * C.factor₃ k γ₂ = _
  ring

/-- Evaluating `C.applyMpoBranch₃ M hm0` applies the matrix `M.eval` along mode 3 of `C`. -/
theorem CombTensor3D.eval_applyMpoBranch₃ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ m : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] [NeZero (m 0)] [NeZero (m (Fin.last L))]
    (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (M : QttMpo L m R)
    (hm0 : m 0 = 1) (hmL : m (Fin.last L) = 1) (hr₃L : r₃ (Fin.last L) = 1)
    (i j k : Fin (2 ^ L)) :
    (C.applyMpoBranch₃ M hm0).eval i j k =
      ∑ k' : Fin (2 ^ L), M.eval k k' * C.eval i j k' := by
  have hf₃ : ∀ γ₂, (C.applyMpoBranch₃ M hm0).factor₃ k γ₂ =
      ∑ k' : Fin (2 ^ L), M.eval k k' * C.factor₃ k' γ₂ := fun γ₂ ↦
    sum_spine_applyBranch (C.spine₃ γ₂) C.branch₃ M hm0 hmL hr₃L k
  rw [CombTensor3D.eval_def]
  simp_rw [hf₃, Finset.mul_sum, CombTensor3D.eval_def]
  rw [← sum_comb3_swap (fun k' ↦ M.eval k k')
    (fun k' γ₁ γ₂ ↦ C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * C.factor₃ k' γ₂)]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦
    Finset.sum_congr rfl fun k' _ ↦ ?_
  change C.factor₁ i γ₁ * C.factor₂ j γ₁ γ₂ * (M.eval k k' * C.factor₃ k' γ₂) = _
  ring

/-! ### 3. Kazeev–Khoromskij Rank-2 Forward Shift MPO and Directional Differences -/

/-- Bond-rank profile for the explicit Kazeev–Khoromskij bond-2 shift MPO `S⁺`. -/
@[expose] def shiftMpoRank (L : ℕ) (k : Fin (L + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = L then 1 else 2

/-- Left boundary bond rank of `shiftMpoRank`. -/
@[simp, grind =]
theorem shiftMpoRank_zero (L : ℕ) : shiftMpoRank L 0 = 1 := by simp [shiftMpoRank]

/-- Right boundary bond rank of `shiftMpoRank`. -/
@[simp, grind =]
theorem shiftMpoRank_last (L : ℕ) : shiftMpoRank L (Fin.last L) = 1 := by simp [shiftMpoRank]

/-- Interior bond rank of `shiftMpoRank` equals `2`. -/
theorem shiftMpoRank_interior {L : ℕ} {k : Fin (L + 1)} (hk0 : k.1 ≠ 0) (hkL : k.1 ≠ L) :
    shiftMpoRank L k = 2 := by simp [shiftMpoRank, hk0, hkL]

/-- Every bond rank of the forward-shift QTT-MPO is nonzero (`1` or `2`). -/
@[expose] instance instNeZeroShiftMpoRank (L : ℕ) (k : Fin (L + 1)) :
    NeZero (shiftMpoRank L k) :=
  ⟨by unfold shiftMpoRank; split_ifs <;> omega⟩

/-- Explicit bond-2 QTT matrix-product operator for the forward shift `(S⁺ f)_i = f_{i + 1}` (with
zero boundary at `i = 2 ^ L - 1`) in MSB-to-LSB bit order. -/
@[expose] def shiftMpo (L : ℕ) (R : Type*) [Zero R] [One R] : QttMpo L (shiftMpoRank L) R where
  cores ℓ α s t β :=
    if s.1 + (if ℓ.1 + 1 = L then 1 else β.1) = 2 * α.1 + t.1 then 1 else 0

private lemma ite_mul_ite_add_ite_mul_ite {R : Type*} [Semiring R]
    {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (hAC : ¬ (A ∧ C)) :
    (if A then (1 : R) else 0) * (if B then 1 else 0) +
      (if C then (1 : R) else 0) * (if D then 1 else 0) =
      if (A ∧ B) ∨ (C ∧ D) then 1 else 0 := by
  by_cases hA : A
  · have hC : ¬ C := fun h ↦ hAC ⟨hA, h⟩
    by_cases hB : B <;> simp [hA, hB, hC]
  · by_cases hC : C <;> by_cases hD : D <;> simp [hA, hC, hD]

private lemma shiftMpo_carry_iff {P sk tk α Sk_t Sk_s : ℕ}
    (hSk_t : Sk_t < P) (hSk_s : Sk_s < P) :
    (tk * P + Sk_t + α * (2 * P) = sk * P + Sk_s + 1) ↔
      ((sk = 2 * α + tk ∧ Sk_t = Sk_s + 1) ∨
        (sk + 1 = 2 * α + tk ∧ Sk_t + P = Sk_s + 1)) := by
  have hlin : tk * P + Sk_t + α * (2 * P) = (2 * α + tk) * P + Sk_t := by ring
  have hdiv : ∀ a b c d : ℕ, c < P → d < P → a * P + c = b * P + d → a = b ∧ c = d := by
    intro a b c d hc hd heq
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hm; omega
      · have hm := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at hm; omega
    subst hab; exact ⟨rfl, by omega⟩
  rw [hlin]
  constructor
  · intro heq
    by_cases hfull : Sk_s + 1 = P
    · right
      have h1 : (2 * α + tk) * P + Sk_t = (sk + 1) * P + 0 := by
        rw [heq, add_assoc, hfull, Nat.succ_mul, add_zero]
      obtain ⟨hq, hr⟩ := hdiv _ _ _ _ hSk_t (by omega) h1
      exact ⟨hq.symm, by omega⟩
    · left
      have h1 : (2 * α + tk) * P + Sk_t = sk * P + (Sk_s + 1) := by rw [heq, add_assoc]
      obtain ⟨hq, hr⟩ := hdiv _ _ _ _ hSk_t (by omega) h1
      exact ⟨hq.symm, hr⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [← h1, h2, add_assoc]
    · rw [← h1, Nat.succ_mul]; omega

private lemma shiftMpo_suffixMat_spec {L : ℕ} {R : Type*} [Semiring R]
    (s t : Fin L → Fin 2) :
    ∀ (k : ℕ) (hk : k < L) (α : Fin (shiftMpoRank L ⟨k, by omega⟩)),
      (shiftMpo L R).suffixMat k hk.le s t α ⟨0, NeZero.pos _⟩ =
        if (∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1), (t q).1 * 2 ^ (L - 1 - q.1)) +
            α.1 * 2 ^ (L - k) =
          (∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1), (s q).1 * 2 ^ (L - 1 - q.1)) + 1
        then 1 else 0 := by
  intro k hk
  have hsub : ∀ d k (hk : k < L), L - 1 - k = d →
      ∀ α : Fin (shiftMpoRank L ⟨k, by omega⟩),
        (shiftMpo L R).suffixMat k hk.le s t α ⟨0, NeZero.pos _⟩ =
          if (∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1), (t q).1 * 2 ^ (L - 1 - q.1)) +
              α.1 * 2 ^ (L - k) =
            (∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1), (s q).1 * 2 ^ (L - 1 - q.1)) + 1
          then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd α
      have hkL : k + 1 = L := by omega
      have huniq_filt : Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1) = {⟨k, hk⟩} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have huniq_next : (Finset.univ : Finset (Fin (shiftMpoRank L ⟨k + 1, by omega⟩))) =
          {⟨0, NeZero.pos _⟩} := by
        ext β; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have h1 : shiftMpoRank L ⟨k + 1, by omega⟩ = 1 := by simp [shiftMpoRank, hkL]
        have := β.2; omega
      rw [(shiftMpo L R).suffixMat_eq_slice_mul k hk s t, Matrix.mul_apply, huniq_next,
        Finset.sum_singleton, huniq_filt, Finset.sum_singleton, Finset.sum_singleton,
        (shiftMpo L R).suffixMat_last_apply hk hkL s t ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ rfl,
        mul_one]
      simp only [QttMpo.slice_apply, shiftMpo, hkL, ↓reduceIte,
        show L - 1 - k = 0 by omega, show L - k = 1 by omega, pow_zero, pow_one, mul_one]
      exact if_congr (by omega) rfl rfl
    | succ d ih =>
      intro k hk hkd α
      have hk1 : k + 1 < L := by omega
      have hnot : k + 1 ≠ L := by omega
      have hr2 : shiftMpoRank L ⟨k + 1, by omega⟩ = 2 :=
        shiftMpoRank_interior (by simp) hnot
      rw [(shiftMpo L R).suffixMat_eq_slice_mul k hk s t, Matrix.mul_apply,
        ← (finCongr hr2).symm.sum_comp, Fin.sum_univ_two]
      have hfilt : Finset.univ.filter (fun q : Fin L ↦ k ≤ q.1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨k, hk⟩ : Fin L) ∉ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      set Sk_t := ∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1),
        (t q).1 * 2 ^ (L - 1 - q.1)
      set Sk_s := ∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1),
        (s q).1 * 2 ^ (L - 1 - q.1)
      have hpow : 2 ^ (L - k) = 2 * 2 ^ (L - 1 - k) := by
        rw [show L - k = (L - 1 - k) + 1 by omega, pow_succ']
      have hpow1 : 2 ^ (L - (k + 1)) = 2 ^ (L - 1 - k) := by
        rw [show L - (k + 1) = L - 1 - k by omega]
      have hbound : ∀ u : Fin L → Fin 2,
          (∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1),
            (u q).1 * 2 ^ (L - 1 - q.1)) < 2 ^ (L - 1 - k) := by
        intro u
        have hb : ∀ q ∈ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1),
            (u q).1 * 2 ^ (L - 1 - q.1) ≤ 1 * 2 ^ (L - 1 - q.1) := fun q _ ↦
          Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (u q).2)
        have hsum_geo :
            ∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1), 1 * 2 ^ (L - 1 - q.1) =
              2 ^ (L - 1 - k) - 1 := by
          let heq : Finset.univ.filter (fun q : Fin L ↦ k + 1 ≤ q.1) ≃ Fin (L - 1 - k) :=
            { toFun := fun ⟨q, hq⟩ ↦ ⟨L - 1 - q.1, by
                have := (Finset.mem_filter.mp hq).2; omega⟩
              invFun := fun m ↦ ⟨⟨L - 1 - m.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
              left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Fin.ext (by
                have := (Finset.mem_filter.mp hq).2; dsimp; omega))
              right_inv := fun m ↦ Fin.ext (by dsimp; omega) }
          rw [← Finset.sum_coe_sort, ← heq.symm.sum_comp]
          simp only [one_mul]
          have hpow_sum : ∀ n : ℕ, ∑ m : Fin n, 2 ^ m.1 = 2 ^ n - 1 := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ]
              simp_rw [Fin.val_castSucc]; rw [ihn]
              have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
              omega
          have hsub_fin : (∑ x : Fin (L - 1 - k), 2 ^ (L - 1 - (heq.symm x).1.1)) =
              ∑ x : Fin (L - 1 - k), 2 ^ x.1 :=
            Finset.sum_congr rfl fun x _ ↦ congrArg (2 ^ ·) (by dsimp [heq]; omega)
          exact hsub_fin.trans (hpow_sum (L - 1 - k))
        have hle := (Finset.sum_le_sum hb).trans hsum_geo.le
        have hpos : 1 ≤ 2 ^ (L - 1 - k) := Nat.one_le_pow _ 2 (by decide)
        omega
      have hSk_t : Sk_t < 2 ^ (L - 1 - k) := hbound t
      have hSk_s : Sk_s < 2 ^ (L - 1 - k) := hbound s
      have hih0 : (shiftMpo L R).suffixMat (k + 1) hk s t ((finCongr hr2).symm 0)
          ⟨0, NeZero.pos _⟩ = if Sk_t = Sk_s + 1 then 1 else 0 := by
        simpa [Sk_t, Sk_s, hpow1] using ih (k + 1) hk1 (by omega) ((finCongr hr2).symm 0)
      have hih1 : (shiftMpo L R).suffixMat (k + 1) hk s t ((finCongr hr2).symm 1)
          ⟨0, NeZero.pos _⟩ = if Sk_t + 2 ^ (L - 1 - k) = Sk_s + 1 then 1 else 0 := by
        simpa [Sk_t, Sk_s, hpow1] using ih (k + 1) hk1 (by omega) ((finCongr hr2).symm 1)
      have hs0 : (shiftMpo L R).slice ⟨k, hk⟩ (s ⟨k, hk⟩) (t ⟨k, hk⟩) α ((finCongr hr2).symm 0) =
          if (s ⟨k, hk⟩).1 = 2 * α.1 + (t ⟨k, hk⟩).1 then 1 else 0 := by
        simp [QttMpo.slice_apply, shiftMpo, hnot]
      have hs1 : (shiftMpo L R).slice ⟨k, hk⟩ (s ⟨k, hk⟩) (t ⟨k, hk⟩) α ((finCongr hr2).symm 1) =
          if (s ⟨k, hk⟩).1 + 1 = 2 * α.1 + (t ⟨k, hk⟩).1 then 1 else 0 := by
        simp [QttMpo.slice_apply, shiftMpo, hnot]
      rw [hs0, hs1, hih0, hih1, hpow,
        if_congr (shiftMpo_carry_iff hSk_t hSk_s) rfl rfl]
      exact ite_mul_ite_add_ite_mul_ite (by omega)
  intro α
  exact hsub (L - 1 - k) k hk rfl α

/-- Exactness of the bond-2 `shiftMpo`: `(shiftMpo L R).eval i j = 1` iff `i.1 + 1 = j.1`
(for `0 < L`). -/
theorem shiftMpo_eval {L : ℕ} (hL : 0 < L) (R : Type*) [Semiring R] (i j : Fin (2 ^ L)) :
    (shiftMpo L R).eval i j = if i.1 + 1 = j.1 then 1 else 0 := by
  rw [QttMpo.eval_def, shiftMpo_suffixMat_spec (binaryIndexEquiv L i) (binaryIndexEquiv L j) 0 hL]
  have hα0 : (⟨0, NeZero.pos (shiftMpoRank L ⟨0, Nat.zero_lt_succ L⟩)⟩ :
      Fin (shiftMpoRank L ⟨0, Nat.zero_lt_succ L⟩)).1 = 0 := rfl
  have hfilt : Finset.univ.filter (fun q : Fin L ↦ 0 ≤ q.1) = Finset.univ := by
    ext q; simp
  rw [hα0, zero_mul, add_zero, hfilt]
  have hi_val : ∑ q : Fin L, (binaryIndexEquiv L i q).1 * 2 ^ (L - 1 - q.1) = i.1 := by
    rw [binaryIndexEquiv_val i]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have hj_val : ∑ q : Fin L, (binaryIndexEquiv L j q).1 * 2 ^ (L - 1 - q.1) = j.1 := by
    rw [binaryIndexEquiv_val j]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  rw [hi_val, hj_val]
  exact if_congr eq_comm rfl rfl

private lemma sum_shift_indicator {L : ℕ} {R : Type*} [Semiring R] (x : Fin (2 ^ L))
    (f : Fin (2 ^ L) → R) :
    ∑ b : Fin (2 ^ L), (if x.1 + 1 = b.1 then (1 : R) else 0) * f b =
      if h : x.1 + 1 < 2 ^ L then f ⟨x.1 + 1, h⟩ else 0 := by
  by_cases hx : x.1 + 1 < 2 ^ L
  · rw [Finset.sum_eq_single ⟨x.1 + 1, hx⟩]
    · simp [hx]
    · intro b _ hb
      have hne : x.1 + 1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [dite_eq_right hx]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : x.1 + 1 ≠ b.1 := fun h ↦ hx (h ▸ b.2)
    simp [hne]

/-- Forward spatial shift along mode `x` of a 2D CTN (`S⁺ ⊗ I`), acting solely on `branch₁`. -/
@[expose] def CombTensor2D.shiftX {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (C : CombTensor2D L R₁ r₁ r₂ R) :
    CombTensor2D L R₁ (fun k ↦ shiftMpoRank L k * r₁ k) r₂ R where
  spine₁ γ τ := C.spine₁ γ (finCongr (by rw [shiftMpoRank_zero, one_mul]) τ)
  spine₂ := C.spine₂
  branch₁ := (shiftMpo L R).applyBranch C.branch₁
  branch₂ := C.branch₂

/-- Forward spatial shift along mode `y` of a 2D CTN (`I ⊗ S⁺`), acting solely on `branch₂`. -/
@[expose] def CombTensor2D.shiftY {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (C : CombTensor2D L R₁ r₁ r₂ R) :
    CombTensor2D L R₁ r₁ (fun k ↦ shiftMpoRank L k * r₂ k) R where
  spine₁ := C.spine₁
  spine₂ γ τ := C.spine₂ γ (finCongr (by rw [shiftMpoRank_zero, one_mul]) τ)
  branch₁ := C.branch₁
  branch₂ := (shiftMpo L R).applyBranch C.branch₂

/-- Evaluation of `C.shiftX` shifts mode `x` forward by `1` with zero upper boundary. -/
theorem CombTensor2D.eval_shiftX {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (hr₁L : r₁ (Fin.last L) = 1)
    (i j : Fin (2 ^ L)) :
    C.shiftX.eval i j = if h : i.1 + 1 < 2 ^ L then C.eval ⟨i.1 + 1, h⟩ j else 0 := by
  have hf₁ : ∀ γ, C.shiftX.factor₁ i γ =
      if h : i.1 + 1 < 2 ^ L then C.factor₁ ⟨i.1 + 1, h⟩ γ else 0 := by
    intro γ
    change ∑ τ : Fin (shiftMpoRank L 0 * r₁ 0),
        C.spine₁ γ (finCongr (by rw [shiftMpoRank_zero, one_mul]) τ) *
          qttBranchVec ((shiftMpo L R).applyBranch C.branch₁) i τ = _
    rw [sum_spine_applyBranch (C.spine₁ γ) C.branch₁ (shiftMpo L R)
      (shiftMpoRank_zero L) (shiftMpoRank_last L) hr₁L i]
    simp_rw [shiftMpo_eval hL R i]
    exact sum_shift_indicator i (fun i' ↦ C.factor₁ i' γ)
  rw [CombTensor2D.eval_def]
  simp_rw [hf₁]
  by_cases hi : i.1 + 1 < 2 ^ L <;> simp [hi, CombTensor2D.eval_def, CombTensor2D.factor₂_def,
    CombTensor2D.shiftX]

/-- Evaluation of `C.shiftY` shifts mode `y` forward by `1` with zero upper boundary. -/
theorem CombTensor2D.eval_shiftY {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (hr₂L : r₂ (Fin.last L) = 1)
    (i j : Fin (2 ^ L)) :
    C.shiftY.eval i j = if h : j.1 + 1 < 2 ^ L then C.eval i ⟨j.1 + 1, h⟩ else 0 := by
  have hf₂ : ∀ γ, C.shiftY.factor₂ j γ =
      if h : j.1 + 1 < 2 ^ L then C.factor₂ ⟨j.1 + 1, h⟩ γ else 0 := by
    intro γ
    change ∑ τ : Fin (shiftMpoRank L 0 * r₂ 0),
        C.spine₂ γ (finCongr (by rw [shiftMpoRank_zero, one_mul]) τ) *
          qttBranchVec ((shiftMpo L R).applyBranch C.branch₂) j τ = _
    rw [sum_spine_applyBranch (C.spine₂ γ) C.branch₂ (shiftMpo L R)
      (shiftMpoRank_zero L) (shiftMpoRank_last L) hr₂L j]
    simp_rw [shiftMpo_eval hL R j]
    exact sum_shift_indicator j (fun j' ↦ C.factor₂ j' γ)
  rw [CombTensor2D.eval_def]
  simp_rw [hf₂]
  by_cases hj : j.1 + 1 < 2 ^ L <;> simp [hj, CombTensor2D.eval_def, CombTensor2D.factor₁_def,
    CombTensor2D.shiftY]

/-- Forward finite difference along mode `x` of a 2D CTN (`ds⁻¹ • (shiftX C - C)`). -/
@[expose] noncomputable def CombTensor2D.deltaX {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (invDs : R) :
    CombTensor2D L (R₁ + R₁) (branchSumRank L (fun k ↦ shiftMpoRank L k * r₁ k) r₁)
      (branchSumRank L r₂ r₂) R :=
  (C.shiftX.sub hL C).smul invDs

/-- Forward finite difference along mode `y` of a 2D CTN (`ds⁻¹ • (shiftY C - C)`). -/
@[expose] noncomputable def CombTensor2D.deltaY {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R) (invDs : R) :
    CombTensor2D L (R₁ + R₁) (branchSumRank L r₁ r₁)
      (branchSumRank L (fun k ↦ shiftMpoRank L k * r₂ k) r₂) R :=
  (C.shiftY.sub hL C).smul invDs

/-- Evaluation of `C.deltaX hL invDs` computes the forward finite difference in `x`. -/
theorem CombTensor2D.eval_deltaX {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R)
    (hr₁L : r₁ (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1) (invDs : R) (i j : Fin (2 ^ L)) :
    (C.deltaX hL invDs).eval i j =
      invDs * ((if h : i.1 + 1 < 2 ^ L then C.eval ⟨i.1 + 1, h⟩ j else 0) - C.eval i j) := by
  rw [CombTensor2D.deltaX, CombTensor2D.eval_smul,
    CombTensor2D.eval_sub hL C.shiftX C (by simp [shiftMpoRank_last, hr₁L]) hr₂L hr₁L hr₂L,
    C.eval_shiftX hL hr₁L]

/-- Evaluation of `C.deltaY hL invDs` computes the forward finite difference in `y`. -/
theorem CombTensor2D.eval_deltaY {L R₁ : ℕ} {r₁ r₂ : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    (hL : 0 < L) (C : CombTensor2D L R₁ r₁ r₂ R)
    (hr₁L : r₁ (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1) (invDs : R) (i j : Fin (2 ^ L)) :
    (C.deltaY hL invDs).eval i j =
      invDs * ((if h : j.1 + 1 < 2 ^ L then C.eval i ⟨j.1 + 1, h⟩ else 0) - C.eval i j) := by
  rw [CombTensor2D.deltaY, CombTensor2D.eval_smul,
    CombTensor2D.eval_sub hL C.shiftY C hr₁L (by simp [shiftMpoRank_last, hr₂L]) hr₁L hr₂L,
    C.eval_shiftY hL hr₂L]

/-- Forward spatial shift along mode `x` of a 3D CTN (`S⁺ ⊗ I ⊗ I`), acting solely on `branch₁`. -/
@[expose] def CombTensor3D.shiftX {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) :
    CombTensor3D L R₁ R₂ (fun k ↦ shiftMpoRank L k * r₁ k) r₂ r₃ R :=
  C.applyMpoBranch₁ (shiftMpo L R) (shiftMpoRank_zero L)

/-- Forward spatial shift along mode `y` of a 3D CTN (`I ⊗ S⁺ ⊗ I`), acting solely on `branch₂`. -/
@[expose] def CombTensor3D.shiftY {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) :
    CombTensor3D L R₁ R₂ r₁ (fun k ↦ shiftMpoRank L k * r₂ k) r₃ R :=
  C.applyMpoBranch₂ (shiftMpo L R) (shiftMpoRank_zero L)

/-- Forward spatial shift along mode `z` of a 3D CTN (`I ⊗ I ⊗ S⁺`), acting solely on `branch₃`. -/
@[expose] def CombTensor3D.shiftZ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) :
    CombTensor3D L R₁ R₂ r₁ r₂ (fun k ↦ shiftMpoRank L k * r₃ k) R :=
  C.applyMpoBranch₃ (shiftMpo L R) (shiftMpoRank_zero L)

/-- Evaluation of `C.shiftX` shifts mode `x` forward by `1` with zero upper boundary. -/
theorem CombTensor3D.eval_shiftX {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₁L : r₁ (Fin.last L) = 1) (i j k : Fin (2 ^ L)) :
    C.shiftX.eval i j k = if h : i.1 + 1 < 2 ^ L then C.eval ⟨i.1 + 1, h⟩ j k else 0 := by
  rw [CombTensor3D.shiftX,
    C.eval_applyMpoBranch₁ (shiftMpo L R) (shiftMpoRank_zero L) (shiftMpoRank_last L) hr₁L]
  simp_rw [shiftMpo_eval hL R i]
  exact sum_shift_indicator i (fun i' ↦ C.eval i' j k)

/-- Evaluation of `C.shiftY` shifts mode `y` forward by `1` with zero upper boundary. -/
theorem CombTensor3D.eval_shiftY {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₂L : r₂ (Fin.last L) = 1) (i j k : Fin (2 ^ L)) :
    C.shiftY.eval i j k = if h : j.1 + 1 < 2 ^ L then C.eval i ⟨j.1 + 1, h⟩ k else 0 := by
  rw [CombTensor3D.shiftY,
    C.eval_applyMpoBranch₂ (shiftMpo L R) (shiftMpoRank_zero L) (shiftMpoRank_last L) hr₂L]
  simp_rw [shiftMpo_eval hL R j]
  exact sum_shift_indicator j (fun j' ↦ C.eval i j' k)

/-- Evaluation of `C.shiftZ` shifts mode `z` forward by `1` with zero upper boundary. -/
theorem CombTensor3D.eval_shiftZ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₃L : r₃ (Fin.last L) = 1) (i j k : Fin (2 ^ L)) :
    C.shiftZ.eval i j k = if h : k.1 + 1 < 2 ^ L then C.eval i j ⟨k.1 + 1, h⟩ else 0 := by
  rw [CombTensor3D.shiftZ,
    C.eval_applyMpoBranch₃ (shiftMpo L R) (shiftMpoRank_zero L) (shiftMpoRank_last L) hr₃L]
  simp_rw [shiftMpo_eval hL R k]
  exact sum_shift_indicator k (fun k' ↦ C.eval i j k')

/-- Forward finite difference along mode `x` of a 3D CTN (`ds⁻¹ • (shiftX C - C)`). -/
@[expose] noncomputable def CombTensor3D.deltaX {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ}
    {R : Type*} [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (invDs : R) :
    CombTensor3D L (R₁ + R₁) (R₂ + R₂)
      (branchSumRank L (fun k ↦ shiftMpoRank L k * r₁ k) r₁)
      (branchSumRank L r₂ r₂) (branchSumRank L r₃ r₃) R :=
  (C.shiftX.sub hL C).smul invDs

/-- Forward finite difference along mode `y` of a 3D CTN (`ds⁻¹ • (shiftY C - C)`). -/
@[expose] noncomputable def CombTensor3D.deltaY {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ}
    {R : Type*} [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (invDs : R) :
    CombTensor3D L (R₁ + R₁) (R₂ + R₂)
      (branchSumRank L r₁ r₁)
      (branchSumRank L (fun k ↦ shiftMpoRank L k * r₂ k) r₂)
      (branchSumRank L r₃ r₃) R :=
  (C.shiftY.sub hL C).smul invDs

/-- Forward finite difference along mode `z` of a 3D CTN (`ds⁻¹ • (shiftZ C - C)`). -/
@[expose] noncomputable def CombTensor3D.deltaZ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ}
    {R : Type*} [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R) (invDs : R) :
    CombTensor3D L (R₁ + R₁) (R₂ + R₂)
      (branchSumRank L r₁ r₁) (branchSumRank L r₂ r₂)
      (branchSumRank L (fun k ↦ shiftMpoRank L k * r₃ k) r₃) R :=
  (C.shiftZ.sub hL C).smul invDs

/-- Evaluation of `C.deltaX hL invDs` computes the forward finite difference in `x`. -/
theorem CombTensor3D.eval_deltaX {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₁L : r₁ (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1) (hr₃L : r₃ (Fin.last L) = 1)
    (invDs : R) (i j k : Fin (2 ^ L)) :
    (C.deltaX hL invDs).eval i j k =
      invDs * ((if h : i.1 + 1 < 2 ^ L then C.eval ⟨i.1 + 1, h⟩ j k else 0) - C.eval i j k) := by
  rw [CombTensor3D.deltaX, CombTensor3D.eval_smul,
    CombTensor3D.eval_sub hL C.shiftX C (by simp [shiftMpoRank_last, hr₁L]) hr₂L hr₃L
      hr₁L hr₂L hr₃L, C.eval_shiftX hL hr₁L]

/-- Evaluation of `C.deltaY hL invDs` computes the forward finite difference in `y`. -/
theorem CombTensor3D.eval_deltaY {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₁L : r₁ (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1) (hr₃L : r₃ (Fin.last L) = 1)
    (invDs : R) (i j k : Fin (2 ^ L)) :
    (C.deltaY hL invDs).eval i j k =
      invDs * ((if h : j.1 + 1 < 2 ^ L then C.eval i ⟨j.1 + 1, h⟩ k else 0) - C.eval i j k) := by
  rw [CombTensor3D.deltaY, CombTensor3D.eval_smul,
    CombTensor3D.eval_sub hL C.shiftY C hr₁L (by simp [shiftMpoRank_last, hr₂L]) hr₃L
      hr₁L hr₂L hr₃L, C.eval_shiftY hL hr₂L]

/-- Evaluation of `C.deltaZ hL invDs` computes the forward finite difference in `z`. -/
theorem CombTensor3D.eval_deltaZ {L R₁ R₂ : ℕ} {r₁ r₂ r₃ : Fin (L + 1) → ℕ} {R : Type*}
    [CommRing R] [NeZero (r₁ (Fin.last L))] [NeZero (r₂ (Fin.last L))]
    [NeZero (r₃ (Fin.last L))] (hL : 0 < L) (C : CombTensor3D L R₁ R₂ r₁ r₂ r₃ R)
    (hr₁L : r₁ (Fin.last L) = 1) (hr₂L : r₂ (Fin.last L) = 1) (hr₃L : r₃ (Fin.last L) = 1)
    (invDs : R) (i j k : Fin (2 ^ L)) :
    (C.deltaZ hL invDs).eval i j k =
      invDs * ((if h : k.1 + 1 < 2 ^ L then C.eval i j ⟨k.1 + 1, h⟩ else 0) - C.eval i j k) := by
  rw [CombTensor3D.deltaZ, CombTensor3D.eval_smul,
    CombTensor3D.eval_sub hL C.shiftZ C hr₁L hr₂L (by simp [shiftMpoRank_last, hr₃L])
      hr₁L hr₂L hr₃L, C.eval_shiftZ hL hr₃L]

/-! ### 4. Degree-`M` QTT-DFT Matrix-Product Operator -/

/-- Bond-rank profile `1, M + 1, ..., M + 1, 1` for the degree-`M` QTT-DFT MPO. -/
@[expose] def qttDftMpoRank (L M : ℕ) (k : Fin (L + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = L then 1 else M + 1

/-- Left boundary bond rank of `qttDftMpoRank`. -/
@[simp, grind =]
theorem qttDftMpoRank_zero (L M : ℕ) : qttDftMpoRank L M 0 = 1 := by simp [qttDftMpoRank]

/-- Right boundary bond rank of `qttDftMpoRank`. -/
@[simp, grind =]
theorem qttDftMpoRank_last (L M : ℕ) : qttDftMpoRank L M (Fin.last L) = 1 := by
  simp [qttDftMpoRank]

/-- Every bond rank of the degree-`M` QTT-DFT MPO is nonzero (`1` or `M + 1`). -/
@[expose] instance instNeZeroQttDftMpoRank (L M : ℕ) (k : Fin (L + 1)) :
    NeZero (qttDftMpoRank L M k) :=
  ⟨by unfold qttDftMpoRank; split_ifs <;> omega⟩

/-- Degree-`M` QTT-DFT matrix-product operator `F_c` from `Fourier.lean`, acting on bit-reversed
output indices `bitRevEquiv L iHat`. -/
@[expose] noncomputable def qttDftMpo (L M : ℕ) : QttMpo L (qttDftMpoRank L M) ℂ where
  cores ℓ α s t β :=
    let bRight : Fin (M + 1) :=
      if h : ℓ.1 + 1 < L then
        finCongr (by simp [qttDftMpoRank, Nat.ne_of_lt h]) β
      else 0
    if h0 : ℓ.1 = 0 then qttDftLeftCore M t.1 s.1 bRight
    else
      qttDftKernel M t.1 s.1
        (finCongr (by simp [qttDftMpoRank, h0, Nat.ne_of_lt ℓ.2]) α) bRight

private def finConsEquiv {d : ℕ} (α : Type*) : α × (Fin d → α) ≃ (Fin (d + 1) → α) where
  toFun p := @Fin.cons d (fun _ ↦ α) p.1 p.2
  invFun τ := (τ 0, fun j ↦ τ j.succ)
  left_inv := fun ⟨a, τ⟩ ↦ by ext <;> simp
  right_inv τ := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp

private lemma finConsEquiv_zero {d : ℕ} {α : Type*} (a : α) (τ : Fin d → α) :
    finConsEquiv α (a, τ) 0 = a := rfl

private lemma finConsEquiv_succ {d : ℕ} {α : Type*} (a : α) (τ : Fin d → α) (j : Fin d) :
    finConsEquiv α (a, τ) j.succ = τ j := by
  simp [finConsEquiv]

private lemma qttDftMpo_suffixMat_eq (m M : ℕ) (iHat i : Fin (2 ^ (m + 1))) :
    ∀ (d k : ℕ) (hk : k + 1 + d = m) (α : Fin (M + 1)),
      (qttDftMpo (m + 1) M).suffixMat (k + 1) (by omega)
          (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat)) (binaryIndexEquiv (m + 1) i)
          (finCongr (by simp [qttDftMpoRank, show k ≠ m by omega]) α) ⟨0, NeZero.pos _⟩ =
        ∑ τ : Fin d → Fin (M + 1),
          ∏ r : Fin (d + 1),
            qttDftKernel M (dyadicBit (m + 1) i.1 ⟨k + 1 + r.1, by omega⟩)
              (dyadicBit (m + 1) iHat.1 (⟨k + 1 + r.1, by omega⟩ : Fin (m + 1)).rev)
              (finConsEquiv (Fin (M + 1)) (α, τ) r)
              (if hr : r.1 < d then τ ⟨r.1, hr⟩ else 0) := by
  intro d
  induction d with
  | zero =>
    intro k hk α
    have hkm : k + 1 = m := by omega
    have hk1_lt : k + 1 < m + 1 := by omega
    rw [(qttDftMpo (m + 1) M).suffixMat_eq_slice_mul (k + 1) hk1_lt, Matrix.mul_apply]
    have hrank1 : qttDftMpoRank (m + 1) M ⟨k + 1 + 1, by omega⟩ = 1 := by
      simp [qttDftMpoRank, hkm]
    have huniv1 : (Finset.univ : Finset (Fin (qttDftMpoRank (m + 1) M ⟨k + 1 + 1, by omega⟩))) =
        {⟨0, NeZero.pos _⟩} := by
      ext β; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have := β.2; omega
    rw [huniv1, Finset.sum_singleton,
      (qttDftMpo (m + 1) M).suffixMat_last_apply hk1_lt (by omega) _ _
        ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ rfl,
      mul_one, Fintype.sum_unique, Fin.prod_univ_one]
    have hbit_i := binaryIndexEquiv_val_eq_dyadicBit i ⟨k + 1, hk1_lt⟩
    have hbit_iHat :
        (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat) ⟨k + 1, hk1_lt⟩).1 =
          dyadicBit (m + 1) iHat.1 (⟨k + 1, hk1_lt⟩ : Fin (m + 1)).rev := by
      rw [binaryIndexEquiv_bitRevEquiv, binaryIndexEquiv_val_eq_dyadicBit]
    simp only [QttMpo.slice_apply, qttDftMpo, show k + 1 ≠ 0 by omega,
      show ¬ (k + 1 + 1 < m + 1) by omega, ↓reduceDIte, Fin.val_zero, Nat.add_zero,
      finConsEquiv_zero, Nat.not_lt_zero]
    rw [hbit_i, hbit_iHat]
    congr 1
  | succ d ih =>
    intro k hk α
    have hk1_lt : k + 1 < m + 1 := by omega
    have hrank_next : M + 1 = qttDftMpoRank (m + 1) M ⟨k + 1 + 1, by omega⟩ := by
      simp [qttDftMpoRank, show k + 1 ≠ m by omega]
    rw [(qttDftMpo (m + 1) M).suffixMat_eq_slice_mul (k + 1) hk1_lt, Matrix.mul_apply,
      ← (finCongr hrank_next).sum_comp]
    have hih : ∀ β : Fin (M + 1),
        (qttDftMpo (m + 1) M).suffixMat (k + 1 + 1) hk1_lt
            (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat)) (binaryIndexEquiv (m + 1) i)
            (finCongr hrank_next β) ⟨0, NeZero.pos _⟩ =
          ∑ τ' : Fin d → Fin (M + 1),
            ∏ r : Fin (d + 1),
              qttDftKernel M (dyadicBit (m + 1) i.1 ⟨(k + 1) + 1 + r.1, by omega⟩)
                (dyadicBit (m + 1) iHat.1 (⟨(k + 1) + 1 + r.1, by omega⟩ : Fin (m + 1)).rev)
                (finConsEquiv (Fin (M + 1)) (β, τ') r)
                (if hr : r.1 < d then τ' ⟨r.1, hr⟩ else 0) :=
      fun β ↦ ih (k + 1) (by omega) β
    simp_rw [QttMpo.slice_apply, hih, Finset.mul_sum]
    rw [← (finConsEquiv (Fin (M + 1))).sum_comp, Fintype.sum_prod_type]
    have hbit_i := binaryIndexEquiv_val_eq_dyadicBit i ⟨k + 1, hk1_lt⟩
    have hbit_iHat :
        (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat) ⟨k + 1, hk1_lt⟩).1 =
          dyadicBit (m + 1) iHat.1 (⟨k + 1, hk1_lt⟩ : Fin (m + 1)).rev := by
      rw [binaryIndexEquiv_bitRevEquiv, binaryIndexEquiv_val_eq_dyadicBit]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    have hhead :
        (qttDftMpo (m + 1) M).cores ⟨k + 1, hk1_lt⟩
            (finCongr (by simp [qttDftMpoRank, show k ≠ m by omega]) α)
            (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat) ⟨k + 1, hk1_lt⟩)
            (binaryIndexEquiv (m + 1) i ⟨k + 1, hk1_lt⟩) (finCongr hrank_next β) =
          qttDftKernel M (dyadicBit (m + 1) i.1 ⟨k + 1 + 0, by omega⟩)
            (dyadicBit (m + 1) iHat.1 (⟨k + 1 + 0, by omega⟩ : Fin (m + 1)).rev)
            (finConsEquiv (Fin (M + 1)) (α, finConsEquiv (Fin (M + 1)) (β, τ')) 0)
            (if hr : 0 < d + 1 then finConsEquiv (Fin (M + 1)) (β, τ') ⟨0, hr⟩ else 0) := by
      simp only [qttDftMpo, show k + 1 ≠ 0 by omega, show k + 1 + 1 < m + 1 by omega,
        ↓reduceDIte, Nat.add_zero, finConsEquiv_zero, Nat.zero_lt_succ]
      rw [hbit_i, hbit_iHat]
      have hR0 : finConsEquiv (Fin (M + 1)) (β, τ') ⟨0, Nat.zero_lt_succ d⟩ = β := rfl
      rw [hR0]
      exact congrArg₂ (qttDftKernel M _ _) (Fin.ext rfl) (Fin.ext rfl)
    rw [hhead]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hidx : (⟨k + 1 + r.succ.1, by omega⟩ : Fin (m + 1)) = ⟨(k + 1) + 1 + r.1, by omega⟩ := by
      ext; simp; omega
    have hleft : finConsEquiv (Fin (M + 1)) (α, finConsEquiv (Fin (M + 1)) (β, τ')) r.succ =
        finConsEquiv (Fin (M + 1)) (β, τ') r :=
      finConsEquiv_succ _ _ _
    have hright :
        (if hr : r.succ.1 < d + 1 then finConsEquiv (Fin (M + 1)) (β, τ') ⟨r.succ.1, hr⟩ else 0) =
          if hr : r.1 < d then τ' ⟨r.1, hr⟩ else 0 := by
      by_cases hr : r.1 < d
      · have hr' : r.succ.1 < d + 1 := Nat.succ_lt_succ hr
        simp only [hr, hr', ↓reduceDIte]
        exact finConsEquiv_succ β τ' ⟨r.1, hr⟩
      · simp [hr]
    rw [hidx, hleft, hright]

/-- Contracting `qttDftMpo (m + 1) M` at `(bitRevEquiv (m + 1) iHat, i)` recovers
`qttDftApprox (m + 1) M iHat i`. -/
theorem eval_qttDftMpo_bitRev (m M : ℕ) (iHat i : Fin (2 ^ (m + 1))) :
    (qttDftMpo (m + 1) M).eval (bitRevEquiv (m + 1) iHat) i = qttDftApprox (m + 1) M iHat i := by
  have hbit_i0 := binaryIndexEquiv_val_eq_dyadicBit i ⟨0, Nat.zero_lt_succ m⟩
  have hbit_iHat0 :
      (binaryIndexEquiv (m + 1) (bitRevEquiv (m + 1) iHat) ⟨0, Nat.zero_lt_succ m⟩).1 =
        dyadicBit (m + 1) iHat.1 (Fin.last m) := by
    rw [binaryIndexEquiv_bitRevEquiv, binaryIndexEquiv_val_eq_dyadicBit]
    rfl
  cases m with
  | zero =>
    rw [QttMpo.eval_def, (qttDftMpo 1 M).suffixMat_eq_slice_mul 0 Nat.one_pos, Matrix.mul_apply,
      qttDftApprox_def]
    have huniv1 : (Finset.univ : Finset (Fin (qttDftMpoRank 1 M ⟨1, by omega⟩))) =
        {⟨0, NeZero.pos _⟩} := by
      ext β; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have hrank1 : qttDftMpoRank 1 M ⟨1, by omega⟩ = 1 := by simp [qttDftMpoRank]
      have := β.2; omega
    rw [huniv1, Finset.sum_singleton,
      (qttDftMpo 1 M).suffixMat_last_apply Nat.one_pos rfl _ _
        ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ rfl,
      mul_one, Fintype.sum_unique]
    simp only [QttMpo.slice_apply, qttDftMpo, Nat.zero_add, lt_self_iff_false, ↓reduceDIte,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [hbit_i0, hbit_iHat0]
    rfl
  | succ d =>
    rw [QttMpo.eval_def, (qttDftMpo (d + 2) M).suffixMat_eq_slice_mul 0 (Nat.zero_lt_succ _),
      Matrix.mul_apply, qttDftApprox_def]
    have hrank1 : M + 1 = qttDftMpoRank (d + 2) M ⟨1, by omega⟩ := by simp [qttDftMpoRank]
    rw [← (finCongr hrank1).sum_comp]
    simp_rw [QttMpo.slice_apply]
    have hsuf := fun β ↦ qttDftMpo_suffixMat_eq (d + 1) M iHat i d 0 (by omega) β
    simp_rw [hsuf, Finset.mul_sum]
    rw [← (finConsEquiv (Fin (M + 1))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
    have hhead :
        (qttDftMpo (d + 2) M).cores ⟨0, Nat.zero_lt_succ _⟩ ⟨0, NeZero.pos _⟩
            (binaryIndexEquiv (d + 2) (bitRevEquiv (d + 2) iHat) ⟨0, Nat.zero_lt_succ _⟩)
            (binaryIndexEquiv (d + 2) i ⟨0, Nat.zero_lt_succ _⟩) (finCongr hrank1 β) =
          qttDftLeftCore M (dyadicBit (d + 2) i.1 0) (dyadicBit (d + 2) iHat.1 (Fin.last (d + 1)))
            (if h : 0 < d + 1 then finConsEquiv (Fin (M + 1)) (β, τ') ⟨0, h⟩ else 0) := by
      simp only [qttDftMpo, Nat.zero_add, show 1 < d + 2 by omega, ↓reduceDIte, Nat.zero_lt_succ]
      rw [hbit_i0, hbit_iHat0]
      have hR0 : finConsEquiv (Fin (M + 1)) (β, τ') ⟨0, Nat.zero_lt_succ d⟩ = β := rfl
      rw [hR0]
      congr 1
    rw [hhead]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hidx : (⟨0 + 1 + r.1, by omega⟩ : Fin (d + 2)) = r.succ := by ext; simp; omega
    have hright :
        (if hr : r.1 < d then τ' ⟨r.1, hr⟩ else 0) =
          if hr : r.1 + 1 < d + 1 then
            finConsEquiv (Fin (M + 1)) (β, τ') ⟨r.1 + 1, hr⟩
          else 0 := by
      by_cases hr : r.1 < d
      · have hr' : r.1 + 1 < d + 1 := Nat.succ_lt_succ hr
        simp only [hr, hr', ↓reduceDIte]
        exact (finConsEquiv_succ β τ' ⟨r.1, hr⟩).symm
      · simp [hr]
    rw [hidx, hright]

/-! ### 5. Concrete `[Nontrivial]` Shift and Finite-Difference Witness -/

private theorem combTensor3D_shiftX_deltaX_witness :
    let C := CombTensor3D.const 2 (3 : ℝ)
    C.shiftX.eval 0 0 0 = 3 ∧
      C.shiftX.eval ⟨3, by decide⟩ 0 0 = 0 ∧
      (C.deltaX (by decide : 0 < 2) 4).eval 0 0 0 = 0 ∧
      (C.deltaX (by decide : 0 < 2) 4).eval ⟨3, by decide⟩ 0 0 = -12 ∧
      C.shiftX.eval 0 0 0 ≠ C.shiftX.eval ⟨3, by decide⟩ 0 0 := by
  intro C
  have hS0 : C.shiftX.eval 0 0 0 = 3 := by
    rw [CombTensor3D.eval_shiftX (by decide) C rfl]
    simp [C, CombTensor3D.eval_const]
  have hS3 : C.shiftX.eval ⟨3, by decide⟩ 0 0 = 0 := by
    rw [CombTensor3D.eval_shiftX (by decide) C rfl]
    simp
  have hD0 : (C.deltaX (by decide : 0 < 2) 4).eval 0 0 0 = 0 := by
    rw [CombTensor3D.eval_deltaX (by decide) C rfl rfl rfl]
    simp [C, CombTensor3D.eval_const]
  have hD3 : (C.deltaX (by decide : 0 < 2) 4).eval ⟨3, by decide⟩ 0 0 = -12 := by
    rw [CombTensor3D.eval_deltaX (by decide) C rfl rfl rfl]
    simp only [Nat.reducePow, Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte, zero_sub, C,
      CombTensor3D.eval_const]
    norm_num
  refine ⟨hS0, hS3, hD0, hD3, ?_⟩
  rw [hS0, hS3]
  norm_num

end MpoAndShift

end PaperLib.CombTensorNetwork
