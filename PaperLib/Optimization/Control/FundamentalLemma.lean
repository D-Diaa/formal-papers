/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.OneSided
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Block Hankel Subspaces, Persistency of Excitation, and Willems' Fundamental Lemma

This module develops behavioral controllability, block Hankel trajectory subspaces, persistency of
excitation, the Markovsky–Dörfler generalized fundamental lemma, the Nerode shift state-space
realization of causal input–output partitions, and Willems' Fundamental Lemma for one-sided
complete linear time-invariant behaviors (`LTIBehavior`):

1. **Controllability, block Hankel matrices, and Generalized Fundamental Lemma**:
   behavioral concatenation controllability `LTIBehavior.IsControllable`, `hankelMatrix`,
   `hankelMatrixFlat`, `hankelRange`, `IsPersistentlyExciting`, excitation horizon bounds
   `mul_le_of_isPersistentlyExciting` and `le_of_isPersistentlyExciting`, shift-invariance inclusion
   `LTIBehavior.hankelRange_le_restricted`, and `LTIBehavior.restricted_eq_hankelRange_iff`.
2. **State–input spanning, Nerode shift realization, and Willems' Fundamental Lemma**:
   `exists_hankel_weights_state_input`, input–output block-splitting utilities (`joinVec`,
   `fstVec`, `sndVec`, `joinSignal`, `joinTraj`, `causalConv`), `LTIBehavior.zeroInputSubmodule`,
   `LTIBehavior.IsInputOutputPartition`, Nerode shift realization structure identities
   (`LTIBehavior.inputDim_eq_of_isInputOutputPartition`,
   `LTIBehavior.order_eq_finrank_zeroInputSubmodule`,
   `LTIBehavior.lag_le_order_of_isInputOutputPartition`), and Willems' Fundamental Lemma
   `LTIBehavior.restricted_eq_hankelRange_of_isPersistentlyExciting` with rank corollary
   `LTIBehavior.rank_hankelMatrix_eq_of_isPersistentlyExciting`.
3. **Concrete first-order SISO system and excitation sharpness**:
   `sisoFirstOrderBehavior`, causal input–output partition, complexity `(1, 1, 1)`, exact
   controllability characterization `b ≠ 0`, impulse Fundamental Lemma witness, and zero-input
   non-spanning sharpness witness.

## Main declarations

* `PaperLib.BehavioralControl.LTIBehavior.IsControllable`,
  `PaperLib.BehavioralControl.hankelMatrix`, `PaperLib.BehavioralControl.hankelMatrixFlat`,
  `PaperLib.BehavioralControl.hankelRange`, `PaperLib.BehavioralControl.IsPersistentlyExciting`,
  `PaperLib.BehavioralControl.le_of_isPersistentlyExciting`,
  `PaperLib.BehavioralControl.LTIBehavior.hankelRange_le_restricted`,
  `PaperLib.BehavioralControl.LTIBehavior.restricted_eq_hankelRange_iff`
* `PaperLib.BehavioralControl.exists_hankel_weights_state_input`,
  `PaperLib.BehavioralControl.LTIBehavior.zeroInputSubmodule`,
  `PaperLib.BehavioralControl.LTIBehavior.IsInputOutputPartition`,
  `PaperLib.BehavioralControl.LTIBehavior.inputDim_eq_of_isInputOutputPartition`,
  `PaperLib.BehavioralControl.LTIBehavior.order_eq_finrank_zeroInputSubmodule`,
  `PaperLib.BehavioralControl.LTIBehavior.lag_le_order_of_isInputOutputPartition`,
  `PaperLib.BehavioralControl.LTIBehavior.restricted_eq_hankelRange_of_isPersistentlyExciting`,
  `PaperLib.BehavioralControl.LTIBehavior.rank_hankelMatrix_eq_of_isPersistentlyExciting`
* `PaperLib.BehavioralControl.sisoFirstOrderBehavior`,
  `PaperLib.BehavioralControl.isInputOutputPartition_sisoFirstOrderBehavior`,
  `PaperLib.BehavioralControl.complexity_sisoFirstOrderBehavior`,
  `PaperLib.BehavioralControl.isControllable_sisoFirstOrderBehavior_iff`
-/

public section

open scoped Matrix

namespace PaperLib.BehavioralControl

/-! ### Controllability, block Hankel matrices, and Generalized Fundamental Lemma -/

section HankelAndGeneralizedFL

/-- Behavioral concatenation controllability on `ℕ`: any initial window `w₁ ∈ B|_T` (`T > 0`) can
be concatenated after a finite transition horizon `T'` with any target trajectory `w₂ ∈ B`. -/
def LTIBehavior.IsControllable {q : ℕ} (B : LTIBehavior q) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ w₁ ∈ B.restricted T, ∀ w₂ ∈ B,
    ∃ T' : ℕ, ∃ w ∈ B, restrictTraj T w = w₁ ∧ ∀ t : ℕ, w (T + T' + t) = w₂ t

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.IsControllable`. -/
theorem LTIBehavior.isControllable_def {q : ℕ} (B : LTIBehavior q) :
    B.IsControllable =
      (∀ T : ℕ, 0 < T → ∀ w₁ ∈ B.restricted T, ∀ w₂ ∈ B,
        ∃ T' : ℕ, ∃ w ∈ B, restrictTraj T w = w₁ ∧ ∀ t : ℕ, w (T + T' + t) = w₂ t) := by rfl

@[grind =]
theorem LTIBehavior.isControllable_iff {q : ℕ} {B : LTIBehavior q} :
    B.IsControllable ↔
      ∀ T : ℕ, 0 < T → ∀ w₁ ∈ B.restricted T, ∀ w₂ ∈ B,
        ∃ T' : ℕ, ∃ w ∈ B, restrictTraj T w = w₁ ∧ ∀ t : ℕ, w (T + T' + t) = w₂ t := by rfl

/-- Depth-`L` block Hankel matrix `\mathcal{H}_L(w)` (`L ≤ T`) indexed by `(Fin L × Fin q)` rows
and `Fin (T - L + 1)` columns. -/
def hankelMatrix {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    Matrix (Fin L × Fin q) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun p j ↦ w ⟨j.1 + p.1.1, by omega⟩ p.2

/-- Definitional equation for `PaperLib.BehavioralControl.hankelMatrix`. -/
theorem hankelMatrix_def {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    hankelMatrix hL w = Matrix.of fun p j ↦ w ⟨j.1 + p.1.1, by omega⟩ p.2 := by rfl

@[simp, grind =]
theorem hankelMatrix_apply {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ))
    (p : Fin L × Fin q) (j : Fin (T - L + 1)) :
    hankelMatrix hL w p j = w ⟨j.1 + p.1.1, by omega⟩ p.2 := by rfl

/-- Flattened depth-`L` block Hankel matrix indexed by `Fin (L * q)` rows in stacked time-block
order `col(w(j), ..., w(j + L - 1))` via `finProdFinEquiv`. -/
def hankelMatrixFlat {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    Matrix (Fin (L * q)) (Fin (T - L + 1)) ℝ :=
  (hankelMatrix hL w).submatrix finProdFinEquiv.symm id

/-- Definitional equation for `PaperLib.BehavioralControl.hankelMatrixFlat`. -/
theorem hankelMatrixFlat_def {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    hankelMatrixFlat hL w = (hankelMatrix hL w).submatrix finProdFinEquiv.symm id := by rfl

@[simp]
theorem rank_hankelMatrixFlat {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    (hankelMatrixFlat hL w).rank = (hankelMatrix hL w).rank := by
  exact Matrix.rank_submatrix (hankelMatrix hL w) finProdFinEquiv.symm (Equiv.refl _)

/-- `ℝ`-linear uncurrying isomorphism `(Fin L → (Fin q → ℝ)) ≃ₗ[ℝ] (Fin L × Fin q → ℝ)`. -/
def trajUncurryEquiv (L q : ℕ) : (Fin L → (Fin q → ℝ)) ≃ₗ[ℝ] (Fin L × Fin q → ℝ) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `PaperLib.BehavioralControl.trajUncurryEquiv`. -/
theorem trajUncurryEquiv_def (L q : ℕ) (w : Fin L → (Fin q → ℝ)) :
    trajUncurryEquiv L q w = Function.uncurry w := by rfl

@[simp, grind =]
theorem trajUncurryEquiv_apply (L q : ℕ) (w : Fin L → (Fin q → ℝ)) (p : Fin L × Fin q) :
    trajUncurryEquiv L q w p = w p.1 p.2 := by rfl

@[simp, grind =]
theorem trajUncurryEquiv_symm_apply (L q : ℕ) (v : Fin L × Fin q → ℝ) (i : Fin L) (r : Fin q) :
    (trajUncurryEquiv L q).symm v i r = v (i, r) := by rfl

/-- The Hankel trajectory subspace `\mathrm{im}_{\mathrm{traj}} \mathcal{H}_L(w) ⊆ (Fin L → ℝ^q)`
spanned by the `T - L + 1` length-`L` windows of `w`. -/
def hankelRange {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    Submodule ℝ (Fin L → (Fin q → ℝ)) :=
  (LinearMap.range (hankelMatrix hL w).mulVecLin).map (trajUncurryEquiv L q).symm.toLinearMap

/-- Definitional equation for `PaperLib.BehavioralControl.hankelRange`. -/
theorem hankelRange_def {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    hankelRange hL w =
      (LinearMap.range (hankelMatrix hL w).mulVecLin).map
        (trajUncurryEquiv L q).symm.toLinearMap := by rfl

/-- Characterization of `hankelRange` as column-weight linear combinations of length-`L`
windows. -/
theorem mem_hankelRange_iff {L T q : ℕ} {hL : L ≤ T} {w : Fin T → (Fin q → ℝ)}
    {w' : Fin L → (Fin q → ℝ)} :
    w' ∈ hankelRange hL w ↔
      ∃ g : Fin (T - L + 1) → ℝ,
        ∑ j : Fin (T - L + 1), g j • (fun i : Fin L ↦ w ⟨j.1 + i.1, by omega⟩) = w' := by
  rw [hankelRange_def, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by ext i r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(hankelMatrix hL w).mulVecLin g, ⟨g, rfl⟩,
      by ext i r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩

/-- The dimension of `hankelRange hL w` equals `(hankelMatrix hL w).rank`. -/
@[simp]
theorem finrank_hankelRange {L T q : ℕ} (hL : L ≤ T) (w : Fin T → (Fin q → ℝ)) :
    Module.finrank ℝ (hankelRange hL w) = (hankelMatrix hL w).rank := by
  exact LinearEquiv.finrank_map_eq (trajUncurryEquiv L q).symm _

/-- A finite-horizon signal `u : Fin T → (Fin m → ℝ)` is persistently exciting of order `L`
(`L ≤ T`) if its depth-`L` block Hankel matrix has full row rank `m * L`. -/
def IsPersistentlyExciting {m T : ℕ} (L : ℕ) (hL : L ≤ T) (u : Fin T → (Fin m → ℝ)) : Prop :=
  (hankelMatrix hL u).rank = m * L

/-- Definitional equation for `PaperLib.BehavioralControl.IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {m T : ℕ} (L : ℕ) (hL : L ≤ T) (u : Fin T → (Fin m → ℝ)) :
    IsPersistentlyExciting L hL u = ((hankelMatrix hL u).rank = m * L) := by rfl

@[simp, grind =]
theorem isPersistentlyExciting_iff {m T : ℕ} {L : ℕ} {hL : L ≤ T} {u : Fin T → (Fin m → ℝ)} :
    IsPersistentlyExciting L hL u ↔ (hankelMatrix hL u).rank = m * L := by rfl

/-- `u` is persistently exciting of order `L` if and only if `hankelRange hL u = ⊤`. -/
theorem isPersistentlyExciting_iff_hankelRange_eq_top {m T : ℕ} {L : ℕ} {hL : L ≤ T}
    {u : Fin T → (Fin m → ℝ)} :
    IsPersistentlyExciting L hL u ↔ hankelRange hL u = ⊤ := by
  have htop : Module.finrank ℝ (Fin L → (Fin m → ℝ)) = m * L := by
    simp [Module.finrank_pi_fintype, mul_comm]
  rw [isPersistentlyExciting_iff, ← finrank_hankelRange]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans htop.symm),
    fun h ↦ by rw [h, finrank_top, htop]⟩

/-- Column-count lower bound from persistency of excitation: `m * L ≤ T - L + 1`. -/
theorem mul_le_of_isPersistentlyExciting {m T L : ℕ} {hL : L ≤ T} {u : Fin T → (Fin m → ℝ)}
    (hPE : IsPersistentlyExciting L hL u) : m * L ≤ T - L + 1 := by
  have h := (hankelMatrix hL u).rank_le_card_width
  rwa [hPE, Fintype.card_fin] at h

/-- Minimum data-length bound under persistency of excitation:
`IsPersistentlyExciting L hL u` implies `(m + 1) * L - 1 ≤ T`. -/
theorem le_of_isPersistentlyExciting {m T L : ℕ} {hL : L ≤ T} {u : Fin T → (Fin m → ℝ)}
    (hPE : IsPersistentlyExciting L hL u) : (m + 1) * L - 1 ≤ T := by
  have hcol := mul_le_of_isPersistentlyExciting hPE
  have hexp : (m + 1) * L = m * L + L := add_one_mul m L
  omega

/-- Every window column combination of a behavioral trajectory `w_d ∈ B.restricted T` belongs to
`B.restricted L`. -/
theorem LTIBehavior.hankelRange_le_restricted {q L T : ℕ} (B : LTIBehavior q) (hL : L ≤ T)
    {w_d : Fin T → (Fin q → ℝ)} (hw_d : w_d ∈ B.restricted T) :
    hankelRange hL w_d ≤ B.restricted L := by
  obtain ⟨v, hv, rfl⟩ := B.mem_restricted_iff.mp hw_d
  intro w' hw'
  obtain ⟨g, rfl⟩ := mem_hankelRange_iff.mp hw'
  refine (B.restricted L).sum_mem fun j _ ↦ (B.restricted L).smul_mem (g j) ?_
  exact B.mem_restricted_iff.mpr ⟨natShift j.1 v, B.natShift_mem j.1 hv, rfl⟩

/-- Markovsky–Dörfler Generalized Fundamental Lemma: for `w_d ∈ B.restricted T` and
`B.lag ≤ L ≤ T`, the Hankel trajectory subspace spans `B.restricted L` if and only if
`rank (hankelMatrix hL w_d) = B.inputDim * L + B.order`. -/
theorem LTIBehavior.restricted_eq_hankelRange_iff {q L T : ℕ} {B : LTIBehavior q} (hL : L ≤ T)
    (hLag : B.lag ≤ L) {w_d : Fin T → (Fin q → ℝ)} (hw_d : w_d ∈ B.restricted T) :
    B.restricted L = hankelRange hL w_d ↔
      (hankelMatrix hL w_d).rank = B.inputDim * L + B.order := by
  have hle := B.hankelRange_le_restricted hL hw_d
  have hdim := B.finrank_restricted_eq hLag
  refine ⟨fun heq ↦ by rw [← finrank_hankelRange, ← heq, hdim], fun hrank ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_hankelRange hL w_d).trans (hrank.trans hdim.symm))).symm

/-- Strict-lag specialization (`B.lag < L`) of `LTIBehavior.restricted_eq_hankelRange_iff`. -/
theorem LTIBehavior.restricted_eq_hankelRange_iff_of_lag_lt {q L T : ℕ} {B : LTIBehavior q}
    (hL : L ≤ T) (hLag : B.lag < L) {w_d : Fin T → (Fin q → ℝ)} (hw_d : w_d ∈ B.restricted T) :
    B.restricted L = hankelRange hL w_d ↔
      (hankelMatrix hL w_d).rank = B.inputDim * L + B.order :=
  B.restricted_eq_hankelRange_iff hL hLag.le hw_d

end HankelAndGeneralizedFL

/-! ### State–input spanning, Nerode shift realization, and Willems' Fundamental Lemma -/

section WillemsFundamentalLemma

private lemma dotProduct_single_one_right {n : ℕ} (v : Fin n → ℝ) (b : Fin n) :
    v ⬝ᵥ Pi.single b (1 : ℝ) = v b := by
  rw [dotProduct, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · exact fun h ↦ False.elim (h (Finset.mem_univ b))

private lemma dual_state_input_eq_zero {n m L T : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B_in : Matrix (Fin n) (Fin m) ℝ} (hAB : Matrix.IsControllable A B_in) (x₀ : Fin n → ℝ)
    (u : ℕ → (Fin m → ℝ)) (hLT : L + n ≤ T)
    (hPE : IsPersistentlyExciting (L + n) hLT (restrictTraj T u))
    (ξ : Fin n → ℝ) (η : Fin L → (Fin m → ℝ))
    (hcol : ∀ j : ℕ, j < T - L + 1 →
      ξ ⬝ᵥ Matrix.controlTrajectory A B_in x₀ u j + ∑ i : Fin L, η i ⬝ᵥ u (j + i.1) = 0) :
    ξ = 0 ∧ ∀ i : Fin L, η i = 0 := by
  let x_d : ℕ → (Fin n → ℝ) := Matrix.controlTrajectory A B_in x₀ u
  let c : ℕ → ℝ := fun r ↦ A.charpoly.coeff r
  have hcn : c n = 1 := by
    have hlead : A.charpoly.coeff (Fintype.card (Fin n)) = 1 := by
      rw [← A.charpoly_natDegree_eq_dim, Polynomial.coeff_natDegree]
      exact A.charpoly_monic.leadingCoeff
    simpa [c] using hlead
  have hch : ∑ r ∈ Finset.range (n + 1), c r • A ^ r = 0 := by
    have heval := Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at heval
  let Λ : (Fin (L + n) → (Fin m → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        ∑ r ∈ (Finset.range (n + 1)).attach, c r.1 *
          ((∑ k ∈ (Finset.range r.1).attach,
              ξ ⬝ᵥ ((A ^ (r.1 - 1 - k.1) * B_in) *ᵥ
                v ⟨k.1, by
                  have := Finset.mem_range.mp r.2; have := Finset.mem_range.mp k.2; omega⟩)) +
            ∑ i : Fin L, η i ⬝ᵥ v ⟨r.1 + i.1, by have := Finset.mem_range.mp r.2; omega⟩)
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add, Finset.sum_add_distrib]; ring
      map_smul' := fun a v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          ← Finset.mul_sum]
        ring }
  have hΛ_win : ∀ s : Fin (T - (L + n) + 1),
      Λ (fun d : Fin (L + n) ↦ restrictTraj T u ⟨s.1 + d.1, by omega⟩) = 0 := by
    intro s
    have hsum0 : ∑ r ∈ (Finset.range (n + 1)).attach,
        c r.1 * (ξ ⬝ᵥ x_d (s.1 + r.1) + ∑ i : Fin L, η i ⬝ᵥ u (s.1 + r.1 + i.1)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hcol (s.1 + r.1) (by have := Finset.mem_range.mp r.2; omega), mul_zero]
    have hx_step : ∀ r : ℕ, x_d (s.1 + r) = (A ^ r) *ᵥ x_d s.1 +
        ∑ k ∈ (Finset.range r).attach, (A ^ (r - 1 - k.1) * B_in) *ᵥ u (s.1 + k.1) := fun r ↦ by
      rw [show x_d (s.1 + r) = Matrix.controlTrajectory A B_in (x_d s.1) (fun k ↦ u (s.1 + k)) r
          from Matrix.controlTrajectory_add_time A B_in x₀ u s.1 r,
        Matrix.controlTrajectory_eq_pow_add_sum, ← Finset.sum_attach]
    have hch_cancel : ∑ r ∈ (Finset.range (n + 1)).attach,
        c r.1 * (ξ ⬝ᵥ ((A ^ r.1) *ᵥ x_d s.1)) = 0 := by
      rw [Finset.sum_attach (Finset.range (n + 1)) (fun r ↦ c r * (ξ ⬝ᵥ ((A ^ r) *ᵥ x_d s.1)))]
      have hvec : ∑ r ∈ Finset.range (n + 1), c r * (ξ ⬝ᵥ ((A ^ r) *ᵥ x_d s.1)) =
          ξ ⬝ᵥ ((∑ r ∈ Finset.range (n + 1), c r • A ^ r) *ᵥ x_d s.1) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hvec, hch, Matrix.zero_mulVec, dotProduct_zero]
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, restrictTraj_apply]
    have hsplit : ∑ r ∈ (Finset.range (n + 1)).attach,
          c r.1 * (ξ ⬝ᵥ x_d (s.1 + r.1) + ∑ i : Fin L, η i ⬝ᵥ u (s.1 + r.1 + i.1)) =
        (∑ r ∈ (Finset.range (n + 1)).attach, c r.1 * (ξ ⬝ᵥ ((A ^ r.1) *ᵥ x_d s.1))) +
        ∑ r ∈ (Finset.range (n + 1)).attach, c r.1 *
          ((∑ k ∈ (Finset.range r.1).attach,
              ξ ⬝ᵥ ((A ^ (r.1 - 1 - k.1) * B_in) *ᵥ u (s.1 + k.1))) +
            ∑ i : Fin L, η i ⬝ᵥ u (s.1 + (r.1 + i.1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hx_step r.1, dotProduct_add, dotProduct_sum]; simp only [Nat.add_assoc]; ring
    linarith
  have hΛ_zero : ∀ v : Fin (L + n) → (Fin m → ℝ), Λ v = 0 := fun v ↦ by
    have htop : v ∈ hankelRange hLT (restrictTraj T u) := by
      rw [isPersistentlyExciting_iff_hankelRange_eq_top.mp hPE]; trivial
    obtain ⟨g, rfl⟩ := mem_hankelRange_iff.mp htop
    rw [map_sum]; exact Finset.sum_eq_zero fun s _ ↦ by rw [map_smul, hΛ_win s, smul_zero]
  have hη_zero : ∀ i : Fin L, η i = 0 := by
    have hind : ∀ d : ℕ, ∀ i : Fin L, L - 1 - i.1 = d → η i = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hi
        ext b
        let z : Fin m → ℝ := Pi.single b 1
        let idx : Fin (L + n) := ⟨n + i.1, by omega⟩
        have hidx : idx.1 = n + i.1 := rfl
        have hval := hΛ_zero (Pi.single idx z)
        simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at hval
        have hfirst : ∀ r : { r // r ∈ Finset.range (n + 1) },
            ∑ k ∈ (Finset.range r.1).attach,
              ξ ⬝ᵥ ((A ^ (r.1 - 1 - k.1) * B_in) *ᵥ
                (Pi.single idx z : Fin (L + n) → (Fin m → ℝ))
                  ⟨k.1, by
                    have := Finset.mem_range.mp r.2; have := Finset.mem_range.mp k.2; omega⟩) =
              0 := fun r ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hne : (⟨k.1, by
              have := Finset.mem_range.mp r.2; have := Finset.mem_range.mp k.2; omega⟩ :
                Fin (L + n)) ≠ idx := by
            intro heq
            have hv : k.1 = idx.1 := congrArg Fin.val heq
            have := Finset.mem_range.mp r.2; have := Finset.mem_range.mp k.2; omega
          rw [Pi.single_eq_of_ne hne, Matrix.mulVec_zero, dotProduct_zero]
        simp_rw [hfirst, zero_add] at hval
        rw [Finset.sum_eq_single ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩] at hval
        · dsimp only at hval
          rw [hcn, one_mul, Finset.sum_eq_single i] at hval
          · have heq_idx : (⟨n + i.1, by omega⟩ : Fin (L + n)) = idx := rfl
            rw [heq_idx, Pi.single_eq_same, dotProduct_single_one_right] at hval
            exact hval
          · intro i' _ hi'
            have hne : (⟨n + i'.1, by omega⟩ : Fin (L + n)) ≠ idx := by
              intro heq
              have hv : n + i'.1 = idx.1 := congrArg Fin.val heq
              exact hi' (Fin.ext (by omega))
            rw [Pi.single_eq_of_ne hne, dotProduct_zero]
          · exact fun h ↦ False.elim (h (Finset.mem_univ i))
        · intro r _ hr
          have hr_lt : r.1 < n := by
            have := Finset.mem_range.mp r.2
            have : r.1 ≠ n := fun h ↦ hr (Subtype.ext h)
            omega
          suffices hsum_r : ∑ i' : Fin L, η i' ⬝ᵥ
              (Pi.single idx z : Fin (L + n) → (Fin m → ℝ)) ⟨r.1 + i'.1, by omega⟩ = 0 by
            rw [hsum_r, mul_zero]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          by_cases hmatch : r.1 + i'.1 = n + i.1
          · rw [ih (L - 1 - i'.1) (by omega) i' rfl, zero_dotProduct]
          · have hne : (⟨r.1 + i'.1, by omega⟩ : Fin (L + n)) ≠ idx :=
              fun heq ↦ hmatch (congrArg Fin.val heq)
            rw [Pi.single_eq_of_ne hne, dotProduct_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_attach _ _))
    exact fun i ↦ hind (L - 1 - i.1) i rfl
  have hξ_pow : ∀ q_pow : ℕ, q_pow < n → ∀ z : Fin m → ℝ,
      ξ ⬝ᵥ ((A ^ q_pow * B_in) *ᵥ z) = 0 := by
    intro q_pow
    induction q_pow using Nat.strong_induction_on with
    | ind q_pow ih =>
      intro hq z
      let idx : Fin (L + n) := ⟨n - 1 - q_pow, by omega⟩
      have hidx : idx.1 = n - 1 - q_pow := rfl
      have hval := hΛ_zero (Pi.single idx z)
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, hη_zero, zero_dotProduct,
        Finset.sum_const_zero, add_zero] at hval
      rw [Finset.sum_eq_single ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩] at hval
      · dsimp only at hval
        rw [hcn, one_mul, Finset.sum_eq_single
          ⟨n - 1 - q_pow, Finset.mem_range.mpr (by omega)⟩] at hval
        · dsimp only at hval
          have heq_idx : (⟨n - 1 - q_pow, by omega⟩ : Fin (L + n)) = idx := rfl
          rwa [heq_idx, Pi.single_eq_same, show n - 1 - (n - 1 - q_pow) = q_pow by omega] at hval
        · intro k _ hk
          have hne : (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin (L + n)) ≠ idx := by
            intro heq
            have hv : k.1 = idx.1 := congrArg Fin.val heq
            exact hk (Subtype.ext hv)
          rw [Pi.single_eq_of_ne hne, Matrix.mulVec_zero, dotProduct_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_attach _ _))
      · intro r _ hr
        have hr_lt : r.1 < n := by
          have := Finset.mem_range.mp r.2
          have : r.1 ≠ n := fun h ↦ hr (Subtype.ext h)
          omega
        suffices hsum_r : ∑ k ∈ (Finset.range r.1).attach,
            ξ ⬝ᵥ ((A ^ (r.1 - 1 - k.1) * B_in) *ᵥ
              (Pi.single idx z : Fin (L + n) → (Fin m → ℝ))
                ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) = 0 by
          rw [hsum_r, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hmatch : k.1 = n - 1 - q_pow
        · have hk_lt : k.1 < r.1 := Finset.mem_range.mp k.2
          have heq_idx : (⟨k.1, by omega⟩ : Fin (L + n)) = idx := Fin.ext hmatch
          rw [heq_idx, Pi.single_eq_same]
          exact ih (r.1 - 1 - k.1) (by omega) (by omega) z
        · have hne : (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin (L + n)) ≠ idx :=
            fun heq ↦ hmatch (congrArg Fin.val heq)
          rw [Pi.single_eq_of_ne hne, Matrix.mulVec_zero, dotProduct_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_attach _ _))
  have hξ_zero : ξ = 0 := by
    let φξ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ξ ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add ξ x y
        map_smul' := fun a x ↦ by simp [dotProduct_smul] }
    have hreach : Matrix.reachableSubmoduleUpTo A B_in n ≤ LinearMap.ker φξ := by
      rw [Matrix.reachableSubmoduleUpTo_def]
      refine iSup₂_le fun k hk ↦ ?_
      rintro _ ⟨z, rfl⟩
      exact hξ_pow k (Finset.mem_range.mp hk) z
    have htop := Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hAB
    rw [Fintype.card_fin] at htop; rw [htop] at hreach
    ext a
    have ha : φξ (Pi.single a (1 : ℝ)) = 0 := hreach trivial
    simpa [φξ, dotProduct_single_one_right] using ha
  exact ⟨hξ_zero, hη_zero⟩

/-- State–input Fundamental Lemma (Willems et al. 2005): if `(A, B_in)` is controllable and the
`T`-step input `restrictTraj T u` is persistently exciting of order `L + n` (`L + n ≤ T`), then
the column space of stacked initial states and length-`L` input windows spans the entire space
`(Fin n → ℝ) × (Fin L → (Fin m → ℝ))`. -/
theorem exists_hankel_weights_state_input {n m L T : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B_in : Matrix (Fin n) (Fin m) ℝ} (hAB : Matrix.IsControllable A B_in) (x₀ : Fin n → ℝ)
    (u : ℕ → (Fin m → ℝ)) (hLT : L + n ≤ T)
    (hPE : IsPersistentlyExciting (L + n) hLT (restrictTraj T u))
    (x_bar : Fin n → ℝ) (u_bar : Fin L → (Fin m → ℝ)) :
    ∃ g : Fin (T - L + 1) → ℝ,
      ∑ j : Fin (T - L + 1), g j • Matrix.controlTrajectory A B_in x₀ u j.1 = x_bar ∧
      ∑ j : Fin (T - L + 1), g j • (fun i : Fin L ↦ u (j.1 + i.1)) = u_bar := by
  let x_d : ℕ → (Fin n → ℝ) := Matrix.controlTrajectory A B_in x₀ u
  let Φ : (Fin (T - L + 1) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × (Fin L → (Fin m → ℝ))) :=
    { toFun := fun g ↦
        (∑ j : Fin (T - L + 1), g j • x_d j.1,
         ∑ j : Fin (T - L + 1), g j • fun i : Fin L ↦ u (j.1 + i.1))
      map_add' := fun _ _ ↦ by
        rw [Prod.ext_iff]; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        rw [Prod.ext_iff]; simp [Pi.smul_apply, mul_smul, Finset.smul_sum] }
  suffices hmem : (x_bar, u_bar) ∈ LinearMap.range Φ by
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range Φ) (x_bar, u_bar)]
  intro ψ hψ
  let ξ : Fin n → ℝ := fun a ↦ ψ (Pi.single a 1, 0)
  let η : Fin L → (Fin m → ℝ) := fun i b ↦ ψ (0, Pi.single i (Pi.single b 1))
  have hψ_rep : ∀ (x : Fin n → ℝ) (w : Fin L → (Fin m → ℝ)),
      ψ (x, w) = ξ ⬝ᵥ x + ∑ i : Fin L, η i ⬝ᵥ w i := by
    intro x w
    have hx : x = ∑ a : Fin n, x a • Pi.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ i : Fin L, ∑ b : Fin m, w i b • Pi.single i (Pi.single b (1 : ℝ)) := by
      ext i b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro r _ hr; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hr)]
        · exact fun h ↦ False.elim (h (Finset.mem_univ b))
      · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hr)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    have hpair : (x, w) = (x, 0) + (0, w) := by rw [Prod.ext_iff]; simp
    rw [hpair, map_add]
    congr 1
    · conv_lhs => rw [hx]
      have h1 : (∑ a : Fin n, x a • Pi.single a (1 : ℝ), (0 : Fin L → (Fin m → ℝ))) =
          ∑ a : Fin n, x a • (Pi.single a (1 : ℝ), (0 : Fin L → (Fin m → ℝ))) := by
        rw [Prod.ext_iff]; simp [Prod.fst_sum, Prod.snd_sum]
      rw [h1, map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, ξ, mul_comm]
    · conv_lhs => rw [hw]
      have h2 : ((0 : Fin n → ℝ),
            ∑ i : Fin L, ∑ b : Fin m, w i b • Pi.single i (Pi.single b (1 : ℝ))) =
          ∑ i : Fin L, ∑ b : Fin m, w i b •
            ((0 : Fin n → ℝ), Pi.single i (Pi.single b (1 : ℝ))) := by
        rw [Prod.ext_iff]; simp [Prod.fst_sum, Prod.snd_sum]
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, η, mul_comm]
  have hcol : ∀ j : ℕ, j < T - L + 1 →
      ξ ⬝ᵥ x_d j + ∑ i : Fin L, η i ⬝ᵥ u (j + i.1) = 0 := by
    intro j hj
    have h0 := (Submodule.mem_dualAnnihilator ψ).mp hψ (Φ (Pi.single ⟨j, hj⟩ 1))
      ⟨Pi.single ⟨j, hj⟩ 1, rfl⟩
    have hΦ : Φ (Pi.single ⟨j, hj⟩ 1) = (x_d j, fun i : Fin L ↦ u (j + i.1)) := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      refine ⟨?_, ?_⟩ <;> rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rwa [hΦ, hψ_rep] at h0
  obtain ⟨hξ_zero, hη_zero⟩ := dual_state_input_eq_zero hAB x₀ u hLT hPE ξ η hcol
  rw [hψ_rep, hξ_zero, zero_dotProduct, zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hη_zero i, zero_dotProduct]

/-- Concatenate an input vector `u : Fin m → ℝ` and an output vector `y : Fin p → ℝ` into a
manifest vector `Fin (m + p) → ℝ` via `finSumFinEquiv`. -/
def joinVec {m p : ℕ} (u : Fin m → ℝ) (y : Fin p → ℝ) : Fin (m + p) → ℝ :=
  Sum.elim u y ∘ finSumFinEquiv.symm

/-- Definitional equation for `PaperLib.BehavioralControl.joinVec`. -/
theorem joinVec_def {m p : ℕ} (u : Fin m → ℝ) (y : Fin p → ℝ) :
    joinVec u y = Sum.elim u y ∘ finSumFinEquiv.symm := by rfl

/-- Extract the `m`-dimensional input block of `w : Fin (m + p) → ℝ`. -/
def fstVec {m p : ℕ} (w : Fin (m + p) → ℝ) : Fin m → ℝ :=
  fun i ↦ w (finSumFinEquiv (Sum.inl i))

/-- Definitional equation for `PaperLib.BehavioralControl.fstVec`. -/
theorem fstVec_def {m p : ℕ} (w : Fin (m + p) → ℝ) :
    fstVec w = fun i ↦ w (finSumFinEquiv (Sum.inl i)) := by rfl

/-- Extract the `p`-dimensional output block of `w : Fin (m + p) → ℝ`. -/
def sndVec {m p : ℕ} (w : Fin (m + p) → ℝ) : Fin p → ℝ :=
  fun j ↦ w (finSumFinEquiv (Sum.inr j))

/-- Definitional equation for `PaperLib.BehavioralControl.sndVec`. -/
theorem sndVec_def {m p : ℕ} (w : Fin (m + p) → ℝ) :
    sndVec w = fun j ↦ w (finSumFinEquiv (Sum.inr j)) := by rfl

@[simp, grind =]
theorem fstVec_joinVec {m p : ℕ} (u : Fin m → ℝ) (y : Fin p → ℝ) :
    fstVec (joinVec u y) = u := by
  ext i; simp [fstVec, joinVec]

@[simp, grind =]
theorem sndVec_joinVec {m p : ℕ} (u : Fin m → ℝ) (y : Fin p → ℝ) :
    sndVec (joinVec u y) = y := by
  ext j; simp [sndVec, joinVec]

@[simp, grind =]
theorem joinVec_fstVec_sndVec {m p : ℕ} (w : Fin (m + p) → ℝ) :
    joinVec (fstVec w) (sndVec w) = w := by
  ext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r; cases s <;> simp [joinVec, fstVec, sndVec]

@[simp]
theorem joinVec_zero {m p : ℕ} : joinVec (0 : Fin m → ℝ) (0 : Fin p → ℝ) = 0 := by
  ext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r; cases s <;> simp [joinVec]

@[simp]
private lemma fstVec_zero {m p : ℕ} : fstVec (0 : Fin (m + p) → ℝ) = 0 := by rfl

@[simp]
private lemma sndVec_zero {m p : ℕ} : sndVec (0 : Fin (m + p) → ℝ) = 0 := by rfl

/-- Additivity of `joinVec` in both blocks. -/
theorem joinVec_add {m p : ℕ} (u₁ u₂ : Fin m → ℝ) (y₁ y₂ : Fin p → ℝ) :
    joinVec (u₁ + u₂) (y₁ + y₂) = joinVec u₁ y₁ + joinVec u₂ y₂ := by
  ext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r; cases s <;> simp [joinVec]

/-- Scalar homogeneity of `joinVec` in both blocks. -/
theorem joinVec_smul {m p : ℕ} (c : ℝ) (u : Fin m → ℝ) (y : Fin p → ℝ) :
    joinVec (c • u) (c • y) = c • joinVec u y := by
  ext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r; cases s <;> simp [joinVec]

/-- Combine infinite input and output sequences into `ℕ → (Fin (m + p) → ℝ)`. -/
def joinSignal {m p : ℕ} (u : ℕ → (Fin m → ℝ)) (y : ℕ → (Fin p → ℝ)) :
    ℕ → (Fin (m + p) → ℝ) :=
  fun t ↦ joinVec (u t) (y t)

/-- Definitional equation for `PaperLib.BehavioralControl.joinSignal`. -/
theorem joinSignal_def {m p : ℕ} (u : ℕ → (Fin m → ℝ)) (y : ℕ → (Fin p → ℝ)) :
    joinSignal u y = fun t ↦ joinVec (u t) (y t) := by rfl

@[simp, grind =]
theorem joinSignal_apply {m p : ℕ} (u : ℕ → (Fin m → ℝ)) (y : ℕ → (Fin p → ℝ)) (t : ℕ) :
    joinSignal u y t = joinVec (u t) (y t) := by rfl

@[simp]
private lemma joinSignal_fstVec_sndVec {m p : ℕ} (v : ℕ → (Fin (m + p) → ℝ)) :
    joinSignal (fun t ↦ fstVec (v t)) (fun t ↦ sndVec (v t)) = v := by
  ext t r; simp [joinSignal]

@[simp]
theorem natShift_joinSignal {m p : ℕ} (t : ℕ) (u : ℕ → (Fin m → ℝ)) (y : ℕ → (Fin p → ℝ)) :
    natShift t (joinSignal u y) = joinSignal (natShift t u) (natShift t y) := by rfl

/-- Combine `T`-step input and output trajectories into `Fin T → (Fin (m + p) → ℝ)`. -/
def joinTraj {m p T : ℕ} (u : Fin T → (Fin m → ℝ)) (y : Fin T → (Fin p → ℝ)) :
    Fin T → (Fin (m + p) → ℝ) :=
  fun t ↦ joinVec (u t) (y t)

/-- Definitional equation for `PaperLib.BehavioralControl.joinTraj`. -/
theorem joinTraj_def {m p T : ℕ} (u : Fin T → (Fin m → ℝ)) (y : Fin T → (Fin p → ℝ)) :
    joinTraj u y = fun t ↦ joinVec (u t) (y t) := by rfl

@[simp, grind =]
theorem joinTraj_apply {m p T : ℕ} (u : Fin T → (Fin m → ℝ)) (y : Fin T → (Fin p → ℝ))
    (t : Fin T) : joinTraj u y t = joinVec (u t) (y t) := by rfl

@[simp]
theorem restrictTraj_joinSignal {m p : ℕ} (T : ℕ) (u : ℕ → (Fin m → ℝ))
    (y : ℕ → (Fin p → ℝ)) :
    restrictTraj T (joinSignal u y) = joinTraj (restrictTraj T u) (restrictTraj T y) := by rfl

/-- Causal discrete-time convolution `(G * u) t = ∑_{k=0}^t G (t - k) *ᵥ u k` of Markov parameters
`g : ℕ → Matrix (Fin p) (Fin m) ℝ` with an input sequence `u : ℕ → (Fin m → ℝ)`. -/
def causalConv {m p : ℕ} (g : ℕ → Matrix (Fin p) (Fin m) ℝ) (u : ℕ → (Fin m → ℝ)) :
    ℕ → (Fin p → ℝ) :=
  fun t ↦ ∑ k ∈ Finset.range (t + 1), g (t - k) *ᵥ u k

/-- Definitional equation for `PaperLib.BehavioralControl.causalConv`. -/
theorem causalConv_def {m p : ℕ} (g : ℕ → Matrix (Fin p) (Fin m) ℝ) (u : ℕ → (Fin m → ℝ)) :
    causalConv g u = fun t ↦ ∑ k ∈ Finset.range (t + 1), g (t - k) *ᵥ u k := by rfl

@[simp, grind =]
theorem causalConv_apply {m p : ℕ} (g : ℕ → Matrix (Fin p) (Fin m) ℝ) (u : ℕ → (Fin m → ℝ))
    (t : ℕ) : causalConv g u t = ∑ k ∈ Finset.range (t + 1), g (t - k) *ᵥ u k := by rfl

@[simp]
theorem causalConv_zero {m p : ℕ} (g : ℕ → Matrix (Fin p) (Fin m) ℝ) :
    causalConv g 0 = 0 := by
  ext t j; simp [causalConv]

private lemma causalConv_single_zero {m p : ℕ} (g : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (v : Fin m → ℝ) (t : ℕ) :
    causalConv g (Pi.single (M := fun _ : ℕ ↦ Fin m → ℝ) 0 v) t = g t *ᵥ v := by
  rw [causalConv_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · exact fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ t)))

/-- Autonomous zero-input output behavior `B_0 = { y | joinSignal 0 y ∈ B }`. -/
def LTIBehavior.zeroInputSubmodule {m p : ℕ} (B : LTIBehavior (m + p)) :
    Submodule ℝ (ℕ → (Fin p → ℝ)) where
  carrier := { y | joinSignal 0 y ∈ B }
  zero_mem' := by
    have h0 : joinSignal (0 : ℕ → (Fin m → ℝ)) (0 : ℕ → (Fin p → ℝ)) = 0 := by
      ext t r; simp [joinSignal]
    rw [Set.mem_ofPred_eq, h0]; exact B.zero_mem
  add_mem' {y₁ y₂} h₁ h₂ := by
    have hadd : joinSignal (0 : ℕ → (Fin m → ℝ)) (y₁ + y₂) =
        joinSignal 0 y₁ + joinSignal 0 y₂ := by
      ext t r
      simpa [joinSignal] using congrFun (joinVec_add (0 : Fin m → ℝ) 0 (y₁ t) (y₂ t)) r
    rw [Set.mem_ofPred_eq, hadd]; exact B.add_mem h₁ h₂
  smul_mem' c {y} hy := by
    have hsmul : joinSignal (0 : ℕ → (Fin m → ℝ)) (c • y) = c • joinSignal 0 y := by
      ext t r
      simpa [joinSignal] using congrFun (joinVec_smul c (0 : Fin m → ℝ) (y t)) r
    rw [Set.mem_ofPred_eq, hsmul]; exact B.smul_mem c hy

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.zeroInputSubmodule`. -/
theorem LTIBehavior.zeroInputSubmodule_def {m p : ℕ} (B : LTIBehavior (m + p)) :
    (B.zeroInputSubmodule : Set (ℕ → (Fin p → ℝ))) = { y | joinSignal 0 y ∈ B } := by rfl

@[simp, grind =]
theorem LTIBehavior.mem_zeroInputSubmodule_iff {m p : ℕ} {B : LTIBehavior (m + p)}
    {y : ℕ → (Fin p → ℝ)} :
    y ∈ B.zeroInputSubmodule ↔ joinSignal 0 y ∈ B := by rfl

/-- `B : LTIBehavior (m + p)` admits `(u, y)` as a causal input–output partition if its zero-input
output behavior `B.zeroInputSubmodule` is finite-dimensional and there exists a causal Markov
parameter sequence `g` such that `joinSignal u (causalConv g u) ∈ B` for every input `u`. -/
def LTIBehavior.IsInputOutputPartition {m p : ℕ} (B : LTIBehavior (m + p)) : Prop :=
  Module.Finite ℝ B.zeroInputSubmodule ∧
    ∃ g : ℕ → Matrix (Fin p) (Fin m) ℝ, ∀ u : ℕ → (Fin m → ℝ), joinSignal u (causalConv g u) ∈ B

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.IsInputOutputPartition`. -/
theorem LTIBehavior.isInputOutputPartition_def {m p : ℕ} (B : LTIBehavior (m + p)) :
    B.IsInputOutputPartition =
      (Module.Finite ℝ B.zeroInputSubmodule ∧
        ∃ g : ℕ → Matrix (Fin p) (Fin m) ℝ,
          ∀ u : ℕ → (Fin m → ℝ), joinSignal u (causalConv g u) ∈ B) := by rfl

@[grind =]
theorem LTIBehavior.isInputOutputPartition_iff {m p : ℕ} {B : LTIBehavior (m + p)} :
    B.IsInputOutputPartition ↔
      Module.Finite ℝ B.zeroInputSubmodule ∧
        ∃ g : ℕ → Matrix (Fin p) (Fin m) ℝ,
          ∀ u : ℕ → (Fin m → ℝ), joinSignal u (causalConv g u) ∈ B := by rfl

/-- Nerode shift state-space realization of a causal input–output behavior `B : LTIBehavior (m + p)`
on state dimension `n = dim_ℝ B.zeroInputSubmodule`. -/
private lemma exists_nerode_realization {m p : ℕ} {B : LTIBehavior (m + p)}
    (hIO : B.IsInputOutputPartition) :
    let n := Module.finrank ℝ B.zeroInputSubmodule
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B_in : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ),
      Matrix.IsObservable A C ∧
      (∀ (u : ℕ → (Fin m → ℝ)) (y : ℕ → (Fin p → ℝ)),
        joinSignal u y ∈ B ↔
          ∃ x₀ : Fin n → ℝ, ∀ t : ℕ,
            y t = C *ᵥ Matrix.controlTrajectory A B_in x₀ u t + D *ᵥ u t) := by
  intro n
  have hfin : Module.Finite ℝ B.zeroInputSubmodule := hIO.1
  obtain ⟨g, hg⟩ := hIO.2
  let eX : B.zeroInputSubmodule ≃ₗ[ℝ] (Fin n → ℝ) :=
    (Module.finBasis ℝ B.zeroInputSubmodule).equivFun
  have hshift_zero : ∀ (k : ℕ) {z : ℕ → (Fin p → ℝ)},
      z ∈ B.zeroInputSubmodule → natShift k z ∈ B.zeroInputSubmodule := by
    intro k z hz
    rw [B.mem_zeroInputSubmodule_iff] at hz ⊢
    have h0 : natShift k (0 : ℕ → (Fin m → ℝ)) = 0 := rfl
    simpa [natShift_joinSignal, h0] using B.natShift_mem k hz
  let shiftX : B.zeroInputSubmodule →ₗ[ℝ] B.zeroInputSubmodule :=
    { toFun := fun z ↦ ⟨natShift 1 z.1, hshift_zero 1 z.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hin_mem : ∀ v : Fin m → ℝ, (fun s ↦ g (s + 1) *ᵥ v) ∈ B.zeroInputSubmodule := by
    intro v
    let uv : ℕ → (Fin m → ℝ) := Pi.single 0 v
    have h1 := B.natShift_mem 1 (hg uv)
    have heq : natShift 1 (joinSignal uv (causalConv g uv)) =
        joinSignal 0 (fun s ↦ g (s + 1) *ᵥ v) := by
      ext s r
      have hu : uv (1 + s) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ Fin m → ℝ) (by omega : 1 + s ≠ 0) v
      have hy : causalConv g uv (1 + s) = g (s + 1) *ᵥ v := by
        dsimp only [uv]; rw [causalConv_single_zero, Nat.add_comm 1 s]
      rw [natShift_apply, joinSignal_apply, joinSignal_apply, hu, hy, Pi.zero_apply]
    rw [B.mem_zeroInputSubmodule_iff]; rwa [heq] at h1
  let inX : (Fin m → ℝ) →ₗ[ℝ] B.zeroInputSubmodule :=
    { toFun := fun v ↦ ⟨fun s ↦ g (s + 1) *ᵥ v, hin_mem v⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext s j; simp [Matrix.mulVec_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext s j; simp [Matrix.mulVec_smul]) }
  let outX : B.zeroInputSubmodule →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun z ↦ z.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let A : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (eX.toLinearMap ∘ₗ shiftX ∘ₗ eX.symm.toLinearMap)
  let B_in : Matrix (Fin n) (Fin m) ℝ := LinearMap.toMatrix' (eX.toLinearMap ∘ₗ inX)
  let C : Matrix (Fin p) (Fin n) ℝ := LinearMap.toMatrix' (outX ∘ₗ eX.symm.toLinearMap)
  let D : Matrix (Fin p) (Fin m) ℝ := g 0
  have hA_mul : ∀ z : B.zeroInputSubmodule, A *ᵥ eX z = eX (shiftX z) := fun z ↦ by simp [A]
  have hB_mul : ∀ v : Fin m → ℝ, B_in *ᵥ v = eX (inX v) := fun v ↦ by simp [B_in]
  have hC_mul : ∀ z : B.zeroInputSubmodule, C *ᵥ eX z = z.1 0 := fun z ↦ by simp [C, outX]
  have hApow : ∀ (k : ℕ) (z : B.zeroInputSubmodule),
      (A ^ k) *ᵥ eX z = eX ⟨natShift k z.1, hshift_zero k z.2⟩ := by
    intro k
    induction k with
    | zero =>
      intro z
      have hz : (⟨natShift 0 z.1, hshift_zero 0 z.2⟩ : B.zeroInputSubmodule) = z :=
        Subtype.ext (natShift_zero z.1)
      rw [hz]; simp
    | succ k ih =>
      intro z
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih z, hA_mul]
      refine congrArg eX (Subtype.ext ?_)
      change natShift 1 (natShift k z.1) = natShift (k + 1) z.1
      rw [natShift_add, Nat.add_comm 1 k]
  have hCApow : ∀ (k : ℕ) (z : B.zeroInputSubmodule), (C * A ^ k) *ᵥ eX z = z.1 k := fun k z ↦ by
    rw [← Matrix.mulVec_mulVec, hApow k z, hC_mul]; simp [natShift_apply]
  have hObs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    let z : B.zeroInputSubmodule := eX.symm x
    have hz : z = 0 := Subtype.ext <| by
      ext k j; have hk := hx k; rw [← eX.apply_symm_apply x, hCApow k z] at hk; exact congrFun hk j
    simpa [z] using congrArg eX hz
  have hrollout : ∀ (z₀ : B.zeroInputSubmodule) (u : ℕ → (Fin m → ℝ)) (t : ℕ),
      C *ᵥ Matrix.controlTrajectory A B_in (eX z₀) u t + D *ᵥ u t =
        z₀.1 t + causalConv g u t := by
    intro z₀ u t
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hCApow t z₀, add_assoc]
    congr 1
    have hsum : C *ᵥ ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B_in) *ᵥ u k =
        ∑ k ∈ Finset.range t, g (t - k) *ᵥ u k := by
      rw [show C *ᵥ ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B_in) *ᵥ u k =
          ∑ k ∈ Finset.range t, C *ᵥ ((A ^ (t - 1 - k) * B_in) *ᵥ u k)
          from map_sum C.mulVecLin _ _]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      rw [← Matrix.mulVec_mulVec (u k) (A ^ (t - 1 - k)) B_in, hB_mul (u k),
        Matrix.mulVec_mulVec, hCApow (t - 1 - k) (inX (u k))]
      simp [inX, show t - 1 - k + 1 = t - k by omega]
    rw [hsum, causalConv_apply, Finset.sum_range_succ, Nat.sub_self]
  refine ⟨A, B_in, C, D, hObs, fun u y ↦ ⟨fun huy ↦ ?_, fun ⟨x₀, hy⟩ ↦ ?_⟩⟩
  · have hdiff : y - causalConv g u ∈ B.zeroInputSubmodule := by
      rw [B.mem_zeroInputSubmodule_iff]
      have heq : joinSignal 0 (y - causalConv g u) =
          joinSignal u y - joinSignal u (causalConv g u) := by
        ext t r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
        cases s <;> simp [joinSignal, joinVec]
      rw [heq]; exact B.sub_mem huy (hg u)
    let z₀ : B.zeroInputSubmodule := ⟨y - causalConv g u, hdiff⟩
    exact ⟨eX z₀, fun t ↦ by rw [hrollout z₀ u t]; simp [z₀]⟩
  · let z₀ : B.zeroInputSubmodule := eX.symm x₀
    have hy_eq : y = z₀.1 + causalConv g u := by
      ext t j; have ht := hy t; rw [← eX.apply_symm_apply x₀, hrollout z₀ u t] at ht
      exact congrFun ht j
    have hsum_sig : joinSignal u (z₀.1 + causalConv g u) =
        joinSignal 0 z₀.1 + joinSignal u (causalConv g u) := by
      ext t r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
      cases s <;> simp [joinSignal, joinVec]
    rw [hy_eq, hsum_sig]
    exact B.add_mem (B.mem_zeroInputSubmodule_iff.mp z₀.2) (hg u)

private lemma nerode_finrank_restricted {m p : ℕ} {B : LTIBehavior (m + p)}
    (hIO : B.IsInputOutputPartition) {L : ℕ}
    (hL : Module.finrank ℝ B.zeroInputSubmodule ≤ L) :
    Module.finrank ℝ (B.restricted L) = m * L + Module.finrank ℝ B.zeroInputSubmodule := by
  let n := Module.finrank ℝ B.zeroInputSubmodule
  obtain ⟨A, B_in, C, D, hObs, hmem⟩ := exists_nerode_realization hIO
  let padU : (Fin L → (Fin m → ℝ)) → (ℕ → (Fin m → ℝ)) :=
    fun u_win t ↦ if ht : t < L then u_win ⟨t, ht⟩ else 0
  let φ : ((Fin n → ℝ) × (Fin L → (Fin m → ℝ))) →ₗ[ℝ] B.restricted L :=
    { toFun := fun p_in ↦
        ⟨restrictTraj L (joinSignal (padU p_in.2)
          (fun t ↦ C *ᵥ Matrix.controlTrajectory A B_in p_in.1 (padU p_in.2) t +
            D *ᵥ padU p_in.2 t)),
         B.mem_restricted_iff.mpr ⟨_, (hmem _ _).mpr ⟨p_in.1, fun _ ↦ rfl⟩, rfl⟩⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext <| by
        ext i r
        have hpad : padU (p₁.2 + p₂.2) = padU p₁.2 + padU p₂.2 := by
          ext t s; simp only [padU, Pi.add_apply]; split_ifs <;> simp
        rw [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        simp only [restrictTraj_apply, joinSignal_apply, hpad,
          Matrix.controlTrajectory_add, Matrix.mulVec_add, Pi.add_apply]
        have hout : C *ᵥ Matrix.controlTrajectory A B_in p₁.1 (padU p₁.2) i.1 +
              C *ᵥ Matrix.controlTrajectory A B_in p₂.1 (padU p₂.2) i.1 +
              (D *ᵥ padU p₁.2 i.1 + D *ᵥ padU p₂.2 i.1) =
            (C *ᵥ Matrix.controlTrajectory A B_in p₁.1 (padU p₁.2) i.1 + D *ᵥ padU p₁.2 i.1) +
            (C *ᵥ Matrix.controlTrajectory A B_in p₂.1 (padU p₂.2) i.1 + D *ᵥ padU p₂.2 i.1) := by
          abel
        rw [hout]; exact congrFun (joinVec_add _ _ _ _) r
      map_smul' := fun c p₁ ↦ Subtype.ext <| by
        ext i r
        have hpad : padU (c • p₁.2) = c • padU p₁.2 := by
          ext t s; simp only [padU, Pi.smul_apply]; split_ifs <;> simp
        rw [Submodule.coe_smul_of_tower, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
        simp only [restrictTraj_apply, joinSignal_apply, hpad,
          Matrix.controlTrajectory_smul, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply,
          ← smul_add]
        exact congrFun (joinVec_smul c _ _) r }
  have hbij : Function.Bijective φ := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨w_win, hw⟩ ↦ ?_⟩
    · have hsub := congrArg Subtype.val (sub_eq_zero.mpr hp)
      rw [← map_sub] at hsub
      let d := p₁ - p₂
      have hu_zero : d.2 = 0 := by
        ext i s
        have hi := congrArg fstVec (congrFun hsub i)
        simpa [φ, padU, i.isLt, d] using congrFun hi s
      have hpad0 : padU d.2 = 0 := by ext t s; simp [padU, hu_zero]
      have hx_unobs : d.1 ∈ Matrix.unobservableSubmoduleUpTo A C n := by
        rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
        intro k hk
        have hyk := congrArg sndVec (congrFun hsub ⟨k, by omega⟩)
        change sndVec ((φ d).1 ⟨k, by omega⟩) = sndVec 0 at hyk
        simpa [φ, hpad0, Matrix.controlTrajectory_zero_control, Matrix.mulVec_mulVec] using hyk
      have hbot := Matrix.isObservable_iff_unobservableSubmoduleUpTo_card.mp hObs
      rw [Fintype.card_fin] at hbot; rw [hbot] at hx_unobs
      exact sub_eq_zero.mp (Prod.ext hx_unobs hu_zero)
    · obtain ⟨v, hv, rfl⟩ := B.mem_restricted_iff.mp hw
      let u : ℕ → (Fin m → ℝ) := fun t ↦ fstVec (v t)
      let y : ℕ → (Fin p → ℝ) := fun t ↦ sndVec (v t)
      rw [← joinSignal_fstVec_sndVec v] at hv
      obtain ⟨x₀, hx₀⟩ := (hmem u y).mp hv
      refine ⟨(x₀, restrictTraj L u), Subtype.ext ?_⟩
      ext i r
      have hcongr : Matrix.controlTrajectory A B_in x₀ (padU (restrictTraj L u)) i.1 =
          Matrix.controlTrajectory A B_in x₀ u i.1 :=
        Matrix.controlTrajectory_congr fun k hk ↦ by simp [padU, lt_trans hk i.isLt]
      have hpad_i : padU (restrictTraj L u) i.1 = u i.1 := by simp [padU, i.isLt]
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, restrictTraj_apply, joinSignal_apply,
        hcongr, hpad_i, ← hx₀ i.1, u, y, joinVec_fstVec_sndVec]
  have hequiv := LinearEquiv.ofBijective φ hbij
  rw [← hequiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_pi_fintype]
  simp [n, mul_comm, add_comm]

/-- Under a causal input–output partition on `B : LTIBehavior (m + p)`, the intrinsic input
cardinality `B.inputDim` equals `m`. -/
theorem LTIBehavior.inputDim_eq_of_isInputOutputPartition {m p : ℕ} {B : LTIBehavior (m + p)}
    (hIO : B.IsInputOutputPartition) : B.inputDim = m := by
  let n := Module.finrank ℝ B.zeroInputSubmodule
  let L₀ := max n B.lag
  have h1 := nerode_finrank_restricted hIO (le_max_left n B.lag)
  have h2 := B.finrank_restricted_eq (le_max_right n B.lag)
  have h3 := nerode_finrank_restricted hIO (Nat.le_succ_of_le (le_max_left n B.lag))
  have h4 := B.finrank_restricted_eq (Nat.le_succ_of_le (le_max_right n B.lag))
  have heq0 : m * L₀ + n = B.inputDim * L₀ + B.order := h1.symm.trans h2
  have heq1 : m * (L₀ + 1) + n = B.inputDim * (L₀ + 1) + B.order := h3.symm.trans h4
  rw [mul_add, mul_one, mul_add, mul_one] at heq1
  omega

/-- Under a causal input–output partition on `B : LTIBehavior (m + p)`, the intrinsic McMillan
order `B.order` equals `dim_ℝ B.zeroInputSubmodule`. -/
theorem LTIBehavior.order_eq_finrank_zeroInputSubmodule {m p : ℕ} {B : LTIBehavior (m + p)}
    (hIO : B.IsInputOutputPartition) :
    B.order = Module.finrank ℝ B.zeroInputSubmodule := by
  let n := Module.finrank ℝ B.zeroInputSubmodule
  let L₀ := max n B.lag
  have h1 := nerode_finrank_restricted hIO (le_max_left n B.lag)
  have h2 := B.finrank_restricted_eq (le_max_right n B.lag)
  rw [B.inputDim_eq_of_isInputOutputPartition hIO] at h2
  have heq : m * L₀ + n = m * L₀ + B.order := h1.symm.trans h2
  omega

/-- Under a causal input–output partition on `B : LTIBehavior (m + p)`, the minimal lag satisfies
`B.lag ≤ B.order`. -/
theorem LTIBehavior.lag_le_order_of_isInputOutputPartition {m p : ℕ} {B : LTIBehavior (m + p)}
    (hIO : B.IsInputOutputPartition) : B.lag ≤ B.order := by
  rw [B.order_eq_finrank_zeroInputSubmodule hIO]
  refine B.lag_le_of_isLagComplete fun w hw ↦ ?_
  let n := Module.finrank ℝ B.zeroInputSubmodule
  obtain ⟨A, B_in, C, D, hObs, hmem⟩ := exists_nerode_realization hIO
  let u : ℕ → (Fin m → ℝ) := fun t ↦ fstVec (w t)
  let y : ℕ → (Fin p → ℝ) := fun t ↦ sndVec (w t)
  have hex_x : ∀ t : ℕ, ∃ xt : Fin n → ℝ, ∀ k < n + 1,
      y (t + k) = C *ᵥ Matrix.controlTrajectory A B_in xt (natShift t u) k +
        D *ᵥ u (t + k) := by
    intro t
    obtain ⟨v, hv, hveq⟩ := B.mem_restricted_iff.mp (hw t)
    let uv : ℕ → (Fin m → ℝ) := fun s ↦ fstVec (v s)
    let yv : ℕ → (Fin p → ℝ) := fun s ↦ sndVec (v s)
    rw [← joinSignal_fstVec_sndVec v] at hv
    obtain ⟨xt, hxt⟩ := (hmem uv yv).mp hv
    refine ⟨xt, fun k hk ↦ ?_⟩
    have hu_eq : ∀ s < n + 1, uv s = natShift t u s := fun s hs ↦ by
      simpa [uv, u, restrictTraj_apply, natShift_apply] using
        congrArg fstVec (congrFun hveq ⟨s, hs⟩)
    have hy_eq : yv k = y (t + k) := by
      simpa [yv, y, restrictTraj_apply, natShift_apply] using
        congrArg sndVec (congrFun hveq ⟨k, hk⟩)
    have htraj_eq : Matrix.controlTrajectory A B_in xt uv k =
        Matrix.controlTrajectory A B_in xt (natShift t u) k :=
      Matrix.controlTrajectory_congr fun s hs ↦ hu_eq s (lt_trans hs hk)
    rw [← hy_eq, hxt k, htraj_eq, hu_eq k hk, natShift_apply]
  choose xseq hxseq using hex_x
  have hstep : ∀ t : ℕ, xseq (t + 1) = A *ᵥ xseq t + B_in *ᵥ u t := by
    intro t
    have hunobs : xseq (t + 1) - (A *ᵥ xseq t + B_in *ᵥ u t) ∈
        Matrix.unobservableSubmoduleUpTo A C n := by
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
      intro j hj
      have h1 := hxseq t (j + 1) (by omega)
      have h2 := hxseq (t + 1) j (by omega)
      have hshift_u : (fun s ↦ u (t + (1 + s))) = natShift (t + 1) u := by
        ext s; simp [natShift_apply, Nat.add_assoc]
      have htraj1 : Matrix.controlTrajectory A B_in (xseq t) (natShift t u) (1 + j) =
          Matrix.controlTrajectory A B_in (A *ᵥ xseq t + B_in *ᵥ u t)
            (natShift (t + 1) u) j := by
        have hadd := Matrix.controlTrajectory_add_time A B_in (xseq t) (natShift t u) 1 j
        simpa [natShift_apply, hshift_u] using hadd
      rw [Nat.add_comm j 1, htraj1, show t + (1 + j) = t + 1 + j by omega] at h1
      have hdiff : C *ᵥ (Matrix.controlTrajectory A B_in (xseq (t + 1)) (natShift (t + 1) u) j -
          Matrix.controlTrajectory A B_in (A *ᵥ xseq t + B_in *ᵥ u t) (natShift (t + 1) u) j) =
            0 := by
        rw [Matrix.mulVec_sub]
        ext r
        have hr := (congrFun h2 r).symm.trans (congrFun h1 r)
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr ⊢
        linarith
      rw [← Matrix.controlTrajectory_sub, sub_self,
        Matrix.controlTrajectory_zero_control, Matrix.mulVec_mulVec] at hdiff
      exact hdiff
    have hbot := Matrix.isObservable_iff_unobservableSubmoduleUpTo_card.mp hObs
    rw [Fintype.card_fin] at hbot; rw [hbot] at hunobs
    exact sub_eq_zero.mp hunobs
  have hx_eq : ∀ t : ℕ, xseq t = Matrix.controlTrajectory A B_in (xseq 0) u t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [Matrix.controlTrajectory_succ, ← ih, hstep t]
  rw [← joinSignal_fstVec_sndVec w]
  exact (hmem u y).mpr ⟨xseq 0, fun t ↦ by simpa [hx_eq t] using hxseq t 0 (Nat.zero_lt_succ n)⟩

private lemma nerode_isControllable {m p : ℕ} {B : LTIBehavior (m + p)}
    (hCtrl : B.IsControllable) {n : ℕ} (_hn : n = Module.finrank ℝ B.zeroInputSubmodule)
    {A : Matrix (Fin n) (Fin n) ℝ} {B_in : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C)
    (hmem : ∀ u y, joinSignal u y ∈ B ↔
      ∃ x₀ : Fin n → ℝ, ∀ t : ℕ, y t = C *ᵥ Matrix.controlTrajectory A B_in x₀ u t + D *ᵥ u t) :
    Matrix.IsControllable A B_in := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro xf
  let T₀ : ℕ := max 1 n
  let y₂ : ℕ → (Fin p → ℝ) := fun t ↦ C *ᵥ Matrix.controlTrajectory A B_in xf 0 t + D *ᵥ 0
  have hw₂ : joinSignal 0 y₂ ∈ B := (hmem 0 y₂).mpr ⟨xf, fun _ ↦ rfl⟩
  obtain ⟨T', w, hw_mem, hw_init, hw_tail⟩ :=
    hCtrl T₀ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)) 0 (B.restricted T₀).zero_mem
      (joinSignal 0 y₂) hw₂
  let u : ℕ → (Fin m → ℝ) := fun t ↦ fstVec (w t)
  let y : ℕ → (Fin p → ℝ) := fun t ↦ sndVec (w t)
  rw [← joinSignal_fstVec_sndVec w] at hw_mem
  obtain ⟨x₀, hy⟩ := (hmem u y).mp hw_mem
  have hx₀ : x₀ = 0 := by
    have hunobs : x₀ ∈ Matrix.unobservableSubmoduleUpTo A C n := by
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
      intro k hk
      have hkT : k < T₀ := lt_of_lt_of_le hk (le_max_right 1 n)
      have hu0 : ∀ s < T₀, u s = 0 := fun s hs ↦ by
        simpa [u, restrictTraj_apply] using congrArg fstVec (congrFun hw_init ⟨s, hs⟩)
      have hy0 : y k = 0 := by
        simpa [y, restrictTraj_apply] using congrArg sndVec (congrFun hw_init ⟨k, hkT⟩)
      have htraj0 : Matrix.controlTrajectory A B_in x₀ u k = (A ^ k) *ᵥ x₀ := by
        rw [Matrix.controlTrajectory_congr (v := 0) (fun s hs ↦ hu0 s (lt_trans hs hkT)),
          Matrix.controlTrajectory_zero_control]
      have hk_eq := hy k
      rw [hy0, htraj0, hu0 k hkT, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at hk_eq
      exact hk_eq.symm
    have hbot := Matrix.isObservable_iff_unobservableSubmoduleUpTo_card.mp hObs
    rw [Fintype.card_fin] at hbot; rwa [hbot] at hunobs
  let N := T₀ + T'
  refine ⟨N, u, ?_⟩
  have hobs_diff : Matrix.controlTrajectory A B_in 0 u N - xf ∈
      Matrix.unobservableSubmodule A C := by
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro t
    have huN : ∀ s : ℕ, u (N + s) = 0 := fun s ↦ by
      simpa [u, N] using congrArg fstVec (hw_tail s)
    have hyN : y (N + t) = C *ᵥ ((A ^ t) *ᵥ xf) := by
      simpa [y, y₂, N, Matrix.controlTrajectory_zero_control] using congrArg sndVec (hw_tail t)
    have htrajN : Matrix.controlTrajectory A B_in x₀ u (N + t) =
        (A ^ t) *ᵥ Matrix.controlTrajectory A B_in 0 u N := by
      rw [hx₀, Matrix.controlTrajectory_add_time,
        Matrix.controlTrajectory_congr (v := 0) (fun s _ ↦ huN s),
        Matrix.controlTrajectory_zero_control]
    have hyt := hy (N + t)
    rw [hyN, htrajN, huN t, Matrix.mulVec_zero, add_zero] at hyt
    rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hyt, sub_self]
  rw [Matrix.isObservable_iff.mp hObs] at hobs_diff
  exact sub_eq_zero.mp hobs_diff

/-- **Willems' Fundamental Lemma** (Willems et al. 2005): if `B : LTIBehavior (m + p)` is
controllable and admits `(u, y)` as a causal input–output partition, `w_d ∈ B.restricted T` is a
measured trajectory of length `T ≥ L + B.order`, and its input component `fun t ↦ fstVec (w_d t)`
is persistently exciting of order `L + B.order`, then `B.restricted L = hankelRange _ w_d`. -/
theorem LTIBehavior.restricted_eq_hankelRange_of_isPersistentlyExciting {m p L T : ℕ}
    {B : LTIBehavior (m + p)} (hCtrl : B.IsControllable) (hIO : B.IsInputOutputPartition)
    (hLT : L + B.order ≤ T) {w_d : Fin T → (Fin (m + p) → ℝ)} (hw_d : w_d ∈ B.restricted T)
    (hPE : IsPersistentlyExciting (L + B.order) hLT (fun t ↦ fstVec (w_d t))) :
    B.restricted L = hankelRange (Nat.le_of_add_right_le hLT) w_d := by
  have hL : L ≤ T := Nat.le_of_add_right_le hLT
  refine le_antisymm (fun w_bar hw_bar ↦ ?_) (B.hankelRange_le_restricted hL hw_d)
  let n := Module.finrank ℝ B.zeroInputSubmodule
  have hord : B.order = n := B.order_eq_finrank_zeroInputSubmodule hIO
  obtain ⟨A, B_in, C, D, hObs, hmem⟩ := exists_nerode_realization hIO
  have hAB : Matrix.IsControllable A B_in := nerode_isControllable hCtrl rfl hObs hmem
  obtain ⟨v_d, hv_d, rfl⟩ := B.mem_restricted_iff.mp hw_d
  let u_ext : ℕ → (Fin m → ℝ) := fun t ↦ fstVec (v_d t)
  let y_ext : ℕ → (Fin p → ℝ) := fun t ↦ sndVec (v_d t)
  rw [← joinSignal_fstVec_sndVec v_d] at hv_d
  obtain ⟨x₀, hy_ext⟩ := (hmem u_ext y_ext).mp hv_d
  obtain ⟨v_bar, hv_bar, rfl⟩ := B.mem_restricted_iff.mp hw_bar
  let u_b : ℕ → (Fin m → ℝ) := fun t ↦ fstVec (v_bar t)
  let y_b : ℕ → (Fin p → ℝ) := fun t ↦ sndVec (v_bar t)
  rw [← joinSignal_fstVec_sndVec v_bar] at hv_bar
  obtain ⟨x_bar, hy_b⟩ := (hmem u_b y_b).mp hv_bar
  have hLT' : L + n ≤ T := hord ▸ hLT
  have hPE' : IsPersistentlyExciting (L + n) hLT' (restrictTraj T u_ext) := by
    generalize hk : B.order = k at hLT hPE hord
    subst hord; exact hPE
  obtain ⟨g, hg_x, hg_u⟩ :=
    exists_hankel_weights_state_input hAB x₀ u_ext hLT' hPE' x_bar (restrictTraj L u_b)
  rw [mem_hankelRange_iff]
  refine ⟨g, ?_⟩
  let u_comb : ℕ → (Fin m → ℝ) := ∑ j : Fin (T - L + 1), g j • natShift j.1 u_ext
  have hu_comb_eq : ∀ k < L, u_comb k = u_b k := fun k hk ↦ by
    simpa [u_comb, Finset.sum_apply, natShift_apply] using congrFun hg_u ⟨k, hk⟩
  have hx_comb : ∀ i : Fin L,
      ∑ j : Fin (T - L + 1), g j • Matrix.controlTrajectory A B_in x₀ u_ext (j.1 + i.1) =
        Matrix.controlTrajectory A B_in x_bar u_b i.1 := by
    intro i
    have hlin : ∀ s : Finset (Fin (T - L + 1)),
        ∑ j ∈ s, g j • Matrix.controlTrajectory A B_in
            (Matrix.controlTrajectory A B_in x₀ u_ext j.1) (fun k ↦ u_ext (j.1 + k)) i.1 =
          Matrix.controlTrajectory A B_in
            (∑ j ∈ s, g j • Matrix.controlTrajectory A B_in x₀ u_ext j.1)
            (∑ j ∈ s, g j • fun k ↦ u_ext (j.1 + k)) i.1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Matrix.controlTrajectory_zero_init_zero_control]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
          Matrix.controlTrajectory_add, Matrix.controlTrajectory_smul, ih]
    simp_rw [fun j : Fin (T - L + 1) ↦ Matrix.controlTrajectory_add_time A B_in x₀ u_ext j.1 i.1]
    rw [hlin Finset.univ, hg_x]
    exact Matrix.controlTrajectory_congr fun k hk ↦ hu_comb_eq k (lt_trans hk i.isLt)
  ext i r
  have hu_sum : ∑ j : Fin (T - L + 1), g j • u_ext (j.1 + i.1) = u_b i.1 := by
    simpa [Finset.sum_apply] using congrFun hg_u i
  have hy_sum : ∑ j : Fin (T - L + 1), g j • y_ext (j.1 + i.1) = y_b i.1 := by
    simp_rw [hy_ext]
    simp only [smul_add, Finset.sum_add_distrib]
    have hC_sum : ∑ j : Fin (T - L + 1),
          g j • (C *ᵥ Matrix.controlTrajectory A B_in x₀ u_ext (j.1 + i.1)) =
        C *ᵥ Matrix.controlTrajectory A B_in x_bar u_b i.1 := by
      rw [← hx_comb i, show C *ᵥ ∑ j : Fin (T - L + 1),
            g j • Matrix.controlTrajectory A B_in x₀ u_ext (j.1 + i.1) =
          ∑ j : Fin (T - L + 1),
            C *ᵥ (g j • Matrix.controlTrajectory A B_in x₀ u_ext (j.1 + i.1))
          from map_sum C.mulVecLin _ _]
      exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mulVec_smul C (g j) _).symm
    have hD_sum : ∑ j : Fin (T - L + 1), g j • (D *ᵥ u_ext (j.1 + i.1)) = D *ᵥ u_b i.1 := by
      rw [← hu_sum, show D *ᵥ ∑ j : Fin (T - L + 1), g j • u_ext (j.1 + i.1) =
          ∑ j : Fin (T - L + 1), D *ᵥ (g j • u_ext (j.1 + i.1)) from map_sum D.mulVecLin _ _]
      exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mulVec_smul D (g j) _).symm
    rw [hC_sum, hD_sum, ← hy_b i.1]
  have hjoin_sum : ∀ s : Finset (Fin (T - L + 1)),
      ∑ j ∈ s, g j • v_d (j.1 + i.1) =
        joinVec (∑ j ∈ s, g j • u_ext (j.1 + i.1)) (∑ j ∈ s, g j • y_ext (j.1 + i.1)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, joinVec_add,
        joinVec_smul, ih]
      simp [u_ext, y_ext]
  have hfin := congrFun (hjoin_sum Finset.univ) r
  rw [hu_sum, hy_sum] at hfin
  simpa [Finset.sum_apply, u_b, y_b] using hfin

/-- `joinTraj` specialization of
`LTIBehavior.restricted_eq_hankelRange_of_isPersistentlyExciting`. -/
theorem LTIBehavior.restricted_eq_hankelRange_joinTraj {m p L T : ℕ}
    {B : LTIBehavior (m + p)} (hCtrl : B.IsControllable) (hIO : B.IsInputOutputPartition)
    (hLT : L + B.order ≤ T) {u_d : Fin T → (Fin m → ℝ)} {y_d : Fin T → (Fin p → ℝ)}
    (hw_d : joinTraj u_d y_d ∈ B.restricted T)
    (hPE : IsPersistentlyExciting (L + B.order) hLT u_d) :
    B.restricted L = hankelRange (Nat.le_of_add_right_le hLT) (joinTraj u_d y_d) := by
  refine B.restricted_eq_hankelRange_of_isPersistentlyExciting hCtrl hIO hLT hw_d ?_
  simpa using hPE

/-- Rank corollary of Willems' Fundamental Lemma: when `B.lag ≤ L` and `u_d` is persistently
exciting of order `L + B.order`, `(hankelMatrix _ w_d).rank = m * L + B.order`. -/
theorem LTIBehavior.rank_hankelMatrix_eq_of_isPersistentlyExciting {m p L T : ℕ}
    {B : LTIBehavior (m + p)} (hCtrl : B.IsControllable) (hIO : B.IsInputOutputPartition)
    (hLag : B.lag ≤ L) (hLT : L + B.order ≤ T) {w_d : Fin T → (Fin (m + p) → ℝ)}
    (hw_d : w_d ∈ B.restricted T)
    (hPE : IsPersistentlyExciting (L + B.order) hLT (fun t ↦ fstVec (w_d t))) :
    (hankelMatrix (Nat.le_of_add_right_le hLT) w_d).rank = m * L + B.order := by
  have heq := B.restricted_eq_hankelRange_of_isPersistentlyExciting hCtrl hIO hLT hw_d hPE
  have hrank := (B.restricted_eq_hankelRange_iff (Nat.le_of_add_right_le hLT) hLag hw_d).mp heq
  rwa [B.inputDim_eq_of_isInputOutputPartition hIO] at hrank

end WillemsFundamentalLemma

/-! ### Concrete first-order SISO system and excitation sharpness -/

section ConcreteWitnesses

/-- First-order scalar input–output complete LTI behavior
`B_{a, b} = { w : ℕ → ℝ^2 | ∀ t, w (t + 1) 1 = a * w t 1 + b * w t 0 }` in `LTIBehavior (1 + 1)`
(where channel `0` is input `u` and channel `1` is output `y`). -/
def sisoFirstOrderBehavior (a b : ℝ) : LTIBehavior (1 + 1) where
  toSubmodule :=
    { carrier := { w | ∀ t : ℕ, w (t + 1) 1 = a * w t 1 + b * w t 0 }
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {w₁ w₂} h₁ h₂ t ↦ by simp only [Pi.add_apply]; linarith [h₁ t, h₂ t]
      smul_mem' := fun c {w} hw t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hw t }
  natShift_mem' s w hw t := by simpa [natShift_apply, Nat.add_assoc] using hw (s + t)
  isClosed' := by
    have hset : ({ w : ℕ → (Fin (1 + 1) → ℝ) |
        ∀ t : ℕ, w (t + 1) 1 = a * w t 1 + b * w t 0 }) =
        ⋂ t : ℕ, { w | w (t + 1) 1 = a * w t 1 + b * w t 0 } := by ext w; simp
    change IsClosed
      { w : ℕ → (Fin (1 + 1) → ℝ) | ∀ t : ℕ, w (t + 1) 1 = a * w t 1 + b * w t 0 }
    rw [hset]
    refine isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
    · exact (continuous_apply (A := fun _ : Fin (1 + 1) ↦ ℝ) 1).comp
        (continuous_apply (A := fun _ : ℕ ↦ Fin (1 + 1) → ℝ) (t + 1))
    · exact ((continuous_const.mul
          ((continuous_apply (A := fun _ : Fin (1 + 1) ↦ ℝ) 1).comp
            (continuous_apply (A := fun _ : ℕ ↦ Fin (1 + 1) → ℝ) t))).add
        (continuous_const.mul
          ((continuous_apply (A := fun _ : Fin (1 + 1) ↦ ℝ) 0).comp
            (continuous_apply (A := fun _ : ℕ ↦ Fin (1 + 1) → ℝ) t))))

@[grind =]
theorem mem_sisoFirstOrderBehavior_iff {a b : ℝ} {w : ℕ → (Fin (1 + 1) → ℝ)} :
    w ∈ sisoFirstOrderBehavior a b ↔ ∀ t : ℕ, w (t + 1) 1 = a * w t 1 + b * w t 0 := by rfl

private lemma joinSignal_fin1_zero (u y : ℕ → (Fin 1 → ℝ)) (t : ℕ) :
    joinSignal u y t 0 = u t 0 := by
  have h0 : (0 : Fin (1 + 1)) = finSumFinEquiv (Sum.inl 0) := rfl
  rw [joinSignal_apply, h0]; exact congrFun (fstVec_joinVec (u t) (y t)) 0

private lemma joinSignal_fin1_one (u y : ℕ → (Fin 1 → ℝ)) (t : ℕ) :
    joinSignal u y t 1 = y t 0 := by
  have h1 : (1 : Fin (1 + 1)) = finSumFinEquiv (Sum.inr 0) := rfl
  rw [joinSignal_apply, h1]; exact congrFun (sndVec_joinVec (u t) (y t)) 0

private def sisoZeroInputEquiv (a b : ℝ) :
    ℝ ≃ₗ[ℝ] (sisoFirstOrderBehavior a b).zeroInputSubmodule where
  toFun c := ⟨fun t _ ↦ c * a ^ t, by
    rw [LTIBehavior.mem_zeroInputSubmodule_iff, mem_sisoFirstOrderBehavior_iff]
    intro t
    rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]
    simp only [Pi.zero_apply, mul_zero, add_zero, pow_succ]; ring⟩
  invFun y := y.1 0 0
  left_inv c := by simp
  right_inv y := Subtype.ext <| by
    ext t r; rw [Fin.eq_zero r]
    change y.1 0 0 * a ^ t = y.1 t 0
    have hy := mem_sisoFirstOrderBehavior_iff.mp (LTIBehavior.mem_zeroInputSubmodule_iff.mp y.2)
    induction t with
    | zero => simp
    | succ t ih =>
      have ht := hy t
      rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero] at ht
      simp only [Pi.zero_apply, mul_zero, add_zero] at ht
      rw [ht, ← ih, pow_succ]; ring
  map_add' c₁ c₂ := Subtype.ext (by ext t _; simp [add_mul])
  map_smul' r c := Subtype.ext (by ext t _; simp [mul_assoc])

/-- Every `sisoFirstOrderBehavior a b` admits `(u, y)` as a causal input–output partition. -/
theorem isInputOutputPartition_sisoFirstOrderBehavior (a b : ℝ) :
    (sisoFirstOrderBehavior a b).IsInputOutputPartition := by
  refine ⟨Module.Finite.equiv (sisoZeroInputEquiv a b),
    ⟨fun k ↦ if k = 0 then 0 else Matrix.of fun _ _ ↦ a ^ (k - 1) * b, fun u ↦ ?_⟩⟩
  rw [mem_sisoFirstOrderBehavior_iff]
  intro t
  rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]
  simp only [causalConv_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
    Finset.sum_range_succ (n := t), show t + 1 - t = 1 by omega]
  simp only [↓reduceIte, Matrix.zero_apply, zero_mul, add_zero, Nat.one_ne_zero, Nat.sub_self,
    pow_zero, one_mul, Matrix.of_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  have hne1 : t + 1 - k ≠ 0 := by omega
  have hne2 : t - k ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte, Matrix.of_apply,
    show t + 1 - k - 1 = (t - k - 1) + 1 by omega, pow_succ]
  ring

/-- The complexity of `sisoFirstOrderBehavior a b` is `(1, 1, 1)` for all `a, b : ℝ`. -/
theorem complexity_sisoFirstOrderBehavior (a b : ℝ) :
    (sisoFirstOrderBehavior a b).complexity = (1, 1, 1) := by
  have hIO := isInputOutputPartition_sisoFirstOrderBehavior a b
  have hm : (sisoFirstOrderBehavior a b).inputDim = 1 :=
    (sisoFirstOrderBehavior a b).inputDim_eq_of_isInputOutputPartition hIO
  have hn : (sisoFirstOrderBehavior a b).order = 1 := by
    rw [(sisoFirstOrderBehavior a b).order_eq_finrank_zeroInputSubmodule hIO,
      ← (sisoZeroInputEquiv a b).finrank_eq, Module.finrank_self]
  have hlag_le : (sisoFirstOrderBehavior a b).lag ≤ 1 := by
    have hle := (sisoFirstOrderBehavior a b).lag_le_order_of_isInputOutputPartition hIO; omega
  have hnot0 : ¬ (sisoFirstOrderBehavior a b).IsLagComplete 0 := by
    intro h0
    let w : ℕ → (Fin (1 + 1) → ℝ) :=
      joinSignal 0 (fun t _ ↦ if t = 0 then 0 else a ^ (t - 1))
    have hw_win : ∀ t : ℕ,
        restrictTraj 1 (natShift t w) ∈ (sisoFirstOrderBehavior a b).restricted 1 := by
      intro t
      let c_t : ℝ := if t = 0 then 0 else a ^ (t - 1)
      let v : ℕ → (Fin (1 + 1) → ℝ) := joinSignal 0 (fun s _ ↦ c_t * a ^ s)
      have hv : v ∈ sisoFirstOrderBehavior a b := by
        rw [mem_sisoFirstOrderBehavior_iff]; intro s; dsimp only [v]
        rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]
        simp only [Pi.zero_apply, mul_zero, add_zero, pow_succ]; ring
      refine LTIBehavior.mem_restricted_iff.mpr ⟨v, hv, ?_⟩
      ext i r; rw [Fin.eq_zero i]
      simp [v, w, c_t]
    have hw_mem := mem_sisoFirstOrderBehavior_iff.mp (h0 w hw_win) 0
    dsimp only [w] at hw_mem
    rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero] at hw_mem
    norm_num at hw_mem
  have hlag_ge : 1 ≤ (sisoFirstOrderBehavior a b).lag := by
    by_contra hlt
    have hl0 : (sisoFirstOrderBehavior a b).lag = 0 := by omega
    exact hnot0 (hl0 ▸ (sisoFirstOrderBehavior a b).isLagComplete_lag)
  rw [LTIBehavior.complexity_def, hm, le_antisymm hlag_le hlag_ge, hn]

/-- `sisoFirstOrderBehavior a b` is controllable if and only if `b ≠ 0`. -/
theorem isControllable_sisoFirstOrderBehavior_iff (a b : ℝ) :
    (sisoFirstOrderBehavior a b).IsControllable ↔ b ≠ 0 := by
  constructor
  · rintro hCtrl rfl
    by_cases ha : a = 0
    · subst ha
      let w₂ : ℕ → (Fin (1 + 1) → ℝ) := joinSignal 0 (fun t _ ↦ if t = 0 then 1 else 0)
      have hw₂ : w₂ ∈ sisoFirstOrderBehavior 0 0 := by
        rw [mem_sisoFirstOrderBehavior_iff]; intro t; dsimp only [w₂]
        rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]; simp
      obtain ⟨T', w, hw_mem, _, hw_tail⟩ :=
        hCtrl 1 Nat.zero_lt_one 0 ((sisoFirstOrderBehavior 0 0).restricted 1).zero_mem w₂ hw₂
      have h1 := congrFun (hw_tail 0) 1
      have h2 := mem_sisoFirstOrderBehavior_iff.mp hw_mem T'
      rw [show 1 + T' + 0 = T' + 1 by omega] at h1
      rw [h1] at h2; dsimp only [w₂] at h2
      rw [joinSignal_fin1_one] at h2; norm_num at h2
    · let w₂ : ℕ → (Fin (1 + 1) → ℝ) := joinSignal 0 (fun t _ ↦ a ^ t)
      have hw₂ : w₂ ∈ sisoFirstOrderBehavior a 0 := by
        rw [mem_sisoFirstOrderBehavior_iff]; intro t; dsimp only [w₂]
        rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]
        simp [pow_succ, mul_comm]
      obtain ⟨T', w, hw_mem, hw_init, hw_tail⟩ :=
        hCtrl 1 Nat.zero_lt_one 0 ((sisoFirstOrderBehavior a 0).restricted 1).zero_mem w₂ hw₂
      have hw0 : w 0 1 = 0 := by simpa using congrFun (congrFun hw_init 0) 1
      have hzero_all : ∀ t : ℕ, w t 1 = 0 := fun t ↦ by
        induction t with
        | zero => exact hw0
        | succ t ih =>
          have ht := mem_sisoFirstOrderBehavior_iff.mp hw_mem t
          rw [ih] at ht; linarith
      have h1 := congrFun (hw_tail 0) 1
      rw [hzero_all (1 + T' + 0)] at h1; dsimp only [w₂] at h1
      rw [joinSignal_fin1_one] at h1; norm_num at h1
  · intro hb T hT w₁ hw₁ w₂ hw₂
    obtain ⟨v₁, hv₁, rfl⟩ := LTIBehavior.mem_restricted_iff.mp hw₁
    let yT : ℝ := a * v₁ (T - 1) 1 + b * v₁ (T - 1) 0
    let uT : ℝ := b⁻¹ * (w₂ 0 1 - a * yT)
    let w : ℕ → (Fin (1 + 1) → ℝ) := fun t ↦
      if t < T then v₁ t else if t = T then ![uT, yT] else w₂ (t - T - 1)
    refine ⟨1, w, ?_, by ext i r; simp [w, i.isLt], fun s ↦ ?_⟩
    · rw [mem_sisoFirstOrderBehavior_iff]
      intro t
      by_cases ht1 : t + 1 < T
      · have ht0 : t < T := by omega
        simp only [w, ht1, ht0, ↓reduceIte]; exact mem_sisoFirstOrderBehavior_iff.mp hv₁ t
      · by_cases ht2 : t + 1 = T
        · have ht0 : t = T - 1 := by omega
          have ht_lt : t < T := by omega
          simp only [w, ht2, ↓reduceIte, Nat.lt_irrefl, ht_lt]; simp [yT, ht0]
        · by_cases ht3 : t = T
          · rw [ht3]
            have hnot1 : ¬ T + 1 < T := by omega
            have hnot2 : T + 1 ≠ T := by omega
            simp only [w, hnot1, hnot2, Nat.lt_irrefl, ↓reduceIte, show T + 1 - T - 1 = 0 by omega]
            change w₂ 0 1 = a * yT + b * uT
            dsimp only [uT]; rw [mul_inv_cancel_left₀ hb]; ring
          · have hnot1 : ¬ t < T := by omega
            have hnot2 : ¬ t + 1 < T := by omega
            have hnot3 : t + 1 ≠ T := by omega
            simp only [w, hnot1, hnot2, ht3, hnot3, ↓reduceIte,
              show t + 1 - T - 1 = (t - T - 1) + 1 by omega]
            exact mem_sisoFirstOrderBehavior_iff.mp hw₂ (t - T - 1)
    · have hnot1 : ¬ T + 1 + s < T := by omega
      have hnot2 : T + 1 + s ≠ T := by omega
      simp [w, hnot1, hnot2, show T + 1 + s - T - 1 = s by omega]

/-- Concrete Willems' Fundamental Lemma witness on the discrete integrator `y(t + 1) = y(t) + u(t)`
at horizon `L = 2`, `T = 5`: the single-impulse trajectory `u_d = (0, 0, 1, 0, 0)`,
`y_d = (0, 0, 0, 1, 1)` is persistently exciting of order `3`, spans `B|_2`, and has Hankel rank
`3`. -/
private theorem sisoFirstOrder_willems_fundamental_lemma_witness :
    let u_d : Fin 5 → (Fin 1 → ℝ) := fun t _ ↦ if t.1 = 2 then 1 else 0
    let y_d : Fin 5 → (Fin 1 → ℝ) := fun t _ ↦ if 3 ≤ t.1 then 1 else 0
    joinTraj u_d y_d ∈ (sisoFirstOrderBehavior 1 1).restricted 5 ∧
      IsPersistentlyExciting 3 (by decide) u_d ∧
      (sisoFirstOrderBehavior 1 1).restricted 2 =
        hankelRange (by decide) (joinTraj u_d y_d) ∧
      (hankelMatrix (L := 2) (by decide) (joinTraj u_d y_d)).rank = 3 := by
  intro u_d y_d
  have hmem5 : joinTraj u_d y_d ∈ (sisoFirstOrderBehavior 1 1).restricted 5 := by
    let v : ℕ → (Fin (1 + 1) → ℝ) :=
      joinSignal (fun t _ ↦ if t = 2 then 1 else 0) (fun t _ ↦ if 3 ≤ t then 1 else 0)
    have hv : v ∈ sisoFirstOrderBehavior 1 1 := by
      rw [mem_sisoFirstOrderBehavior_iff]; intro t; dsimp only [v]
      rw [joinSignal_fin1_one, joinSignal_fin1_one, joinSignal_fin1_zero]
      by_cases h2 : t = 2
      · subst h2; norm_num
      · by_cases h3 : 3 ≤ t
        · have h3' : 3 ≤ t + 1 := by omega
          simp [h2, h3, h3']
        · have h3' : ¬ 3 ≤ t + 1 := by omega
          simp [h2, h3, h3']
    exact LTIBehavior.mem_restricted_iff.mpr ⟨v, hv, rfl⟩
  have hPE3 : IsPersistentlyExciting 3 (by decide) u_d := by
    rw [isPersistentlyExciting_iff_hankelRange_eq_top, eq_top_iff]
    intro w _
    rw [mem_hankelRange_iff]
    refine ⟨fun j ↦ w ⟨2 - j.1, by omega⟩ 0, ?_⟩
    ext i r; rw [Fin.eq_zero r]
    change (∑ j : Fin 3, w ⟨2 - j.1, by omega⟩ 0 * u_d ⟨j.1 + i.1, by omega⟩ 0) = w i 0
    fin_cases i <;> simp [Fin.sum_univ_three, u_d]
  have hCtrl : (sisoFirstOrderBehavior 1 1).IsControllable :=
    (isControllable_sisoFirstOrderBehavior_iff 1 1).mpr one_ne_zero
  have hIO := isInputOutputPartition_sisoFirstOrderBehavior 1 1
  have hcomp := complexity_sisoFirstOrderBehavior 1 1
  have hlag : (sisoFirstOrderBehavior 1 1).lag = 1 :=
    congrArg (fun c : ℕ × ℕ × ℕ ↦ c.2.1) hcomp
  have hord : (sisoFirstOrderBehavior 1 1).order = 1 :=
    congrArg (fun c : ℕ × ℕ × ℕ ↦ c.2.2) hcomp
  have hLT : 2 + (sisoFirstOrderBehavior 1 1).order ≤ 5 := by rw [hord]; decide
  have hPE_ord : IsPersistentlyExciting (2 + (sisoFirstOrderBehavior 1 1).order) hLT
      (fun t ↦ fstVec (joinTraj u_d y_d t)) := by
    have hfst : (fun t ↦ fstVec (joinTraj u_d y_d t)) = u_d := by ext t r; simp
    rw [hfst]; revert hLT; rw [hord]; intro hLT; exact hPE3
  have hspan := (sisoFirstOrderBehavior 1 1).restricted_eq_hankelRange_of_isPersistentlyExciting
    hCtrl hIO hLT hmem5 hPE_ord
  have hrank := (sisoFirstOrderBehavior 1 1).rank_hankelMatrix_eq_of_isPersistentlyExciting
    hCtrl hIO (by omega) hLT hmem5 hPE_ord
  exact ⟨hmem5, hPE3, hspan, hrank.trans (by rw [hord])⟩

/-- Sharpness of persistency of excitation in Willems' Fundamental Lemma: for the zero trajectory
`0 ∈ (sisoFirstOrderBehavior 1 1).restricted 5`, `hankelRange _ 0 ≠ restricted 2`. -/
private theorem sisoFirstOrder_hankelRange_ne_restricted_zero_witness :
    (0 : Fin 5 → (Fin (1 + 1) → ℝ)) ∈ (sisoFirstOrderBehavior 1 1).restricted 5 ∧
      ¬ IsPersistentlyExciting 3 (by decide) (0 : Fin 5 → (Fin 1 → ℝ)) ∧
      hankelRange (L := 2) (by decide) (0 : Fin 5 → (Fin (1 + 1) → ℝ)) ≠
        (sisoFirstOrderBehavior 1 1).restricted 2 := by
  have hcomp := complexity_sisoFirstOrderBehavior 1 1
  have hm : (sisoFirstOrderBehavior 1 1).inputDim = 1 := congrArg Prod.fst hcomp
  have hl : (sisoFirstOrderBehavior 1 1).lag = 1 := congrArg (fun c : ℕ × ℕ × ℕ ↦ c.2.1) hcomp
  have hn : (sisoFirstOrderBehavior 1 1).order = 1 := congrArg (fun c : ℕ × ℕ × ℕ ↦ c.2.2) hcomp
  have hzero_mat : ∀ {L T q : ℕ} (hL : L ≤ T),
      hankelMatrix hL (0 : Fin T → (Fin q → ℝ)) = 0 := fun _ ↦ by ext p j; simp
  refine ⟨((sisoFirstOrderBehavior 1 1).restricted 5).zero_mem, ?_, ?_⟩
  · rw [isPersistentlyExciting_iff, hzero_mat, Matrix.rank_zero]; decide
  · intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Fin 2 → (Fin (1 + 1) → ℝ)) ↦ Module.finrank ℝ S) heq
    rw [finrank_hankelRange, hzero_mat, Matrix.rank_zero,
      (sisoFirstOrderBehavior 1 1).finrank_restricted_eq (by omega), hm, hn] at hdim
    norm_num at hdim

end ConcreteWitnesses

end PaperLib.BehavioralControl
