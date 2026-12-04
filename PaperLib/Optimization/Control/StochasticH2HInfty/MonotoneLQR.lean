/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.StochasticH2HInfty.CoupledGARE

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Pure Stochastic LQR Monotonicity and Coupled GARE Convergence

Convergence results proved under standard Lean axioms for infinite-horizon discrete-time
stochastic $H_2/H_\infty$ control:

1. **Pure stochastic LQR (`[IsEmpty m₂]`)**: Loewner monotonicity of $P_1^{(i)} = -P_2^{(i)}$ and
   $P_2^{(i)}$ for all $Q \ge 0$, uniform Loewner upper boundedness under control admissibility, and
   global well-definedness and entrywise convergence to a stabilizing coupled GARE solution under
   exact observability and admissibility.
2. **General coupled $H_2/H_\infty$ limit theorem (`m₂` arbitrary)**: convergence of feedback
   gains and the stabilizing coupled GARE property from entrywise iterate convergence.

## Main results

- `PaperLib.Matrix.stochH2HInftyIter_empty_m2_monotone`: zero-sum symmetry
  $P_1^{(i)} = -P_2^{(i)}$ and Loewner monotonicity along the coupled iteration when `m₂` is empty.
- `PaperLib.Matrix.stochH2HInftyIter_bounded_of_isEmpty_m2`: uniform Loewner upper bound for
  $P_2^{(i)}$ whenever an admissible state-feedback gain `K₂` exists.
- `PaperLib.Matrix.stochH2HInftyIter_tendsto_of_isEmpty_m2`: global well-definedness and
  convergence to a stabilizing coupled GARE solution under exact observability and admissibility.
- `PaperLib.Matrix.isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter`: stabilizing coupled
  GARE convergence for arbitrary disturbance dimension `m₂` from entrywise iterate convergence.

## References

- Weihai Zhang, Limin Ma, and Tianliang Zhang, *Discrete-time mean-field stochastic $H_2/H_\infty$
  control*, Journal of Systems Science and Complexity **30** (2017), 322–342,
  doi:10.1007/s11424-017-5010-6.
- M. A. Rami and L. El Ghaoui, *LMI optimization for nonstandard Riccati equations arising in
  stochastic control*, IEEE Transactions on Automatic Control **41** (1996), 1666–1671,
  doi:10.1109/9.544005.
-/

public section

open Filter _root_.Matrix
open scoped Topology Matrix

namespace PaperLib.Matrix

section PrivateHelpers

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma posSemidef_of_isSymm_of_forall_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma exists_quadratic_bounds_of_posDef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ μmin μmax : ℝ, 0 < μmin ∧ 0 < μmax ∧
      ∀ x : n → ℝ, μmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ μmax * (x ⬝ᵥ x) := by
  classical
  obtain ⟨μmin, μmax, hmin, hmax, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨μmin, μmax, hmin, hmax, fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using hbds () (WithLp.toLp 2 x)

private lemma abs_dotProduct_mulVec_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (∑ r : n, ∑ s : n, |M r s|) * (x ⬝ᵥ x) := by
  have hpt : |x ⬝ᵥ (M *ᵥ x)| ≤ ∑ r : n, ∑ s : n, |M r s| * (|x r| * |x s|) := by
    rw [show x ⬝ᵥ (M *ᵥ x) = ∑ r : n, ∑ s : n, M r s * (x r * x s) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, abs_mul]
  have hsq : ∀ r s : n, |x r| * |x s| ≤ x ⬝ᵥ x := fun r s ↦ by
    have hmem : ∀ t : n, x t ^ 2 ≤ x ⬝ᵥ x := fun t ↦ by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun u : n ↦ x u * x u)
        (fun u _ ↦ mul_self_nonneg (x u)) (Finset.mem_univ t)
    nlinarith [sq_abs (x r), sq_abs (x s), sq_nonneg (|x r| - |x s|), hmem r, hmem s]
  calc |x ⬝ᵥ (M *ᵥ x)|
      ≤ ∑ r : n, ∑ s : n, |M r s| * (|x r| * |x s|) := hpt
    _ ≤ ∑ r : n, ∑ s : n, |M r s| * (x ⬝ᵥ x) := Finset.sum_le_sum fun r _ ↦
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsq r s) (abs_nonneg _)
    _ = (∑ r : n, ∑ s : n, |M r s|) * (x ⬝ᵥ x) := by simp_rw [← Finset.sum_mul]

private lemma stochClosedLoopOp_eq_stochLyapunovMap_of_isEmpty_m2 {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [Fintype m₂] [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (P : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ = stochLyapunovMap (A₁ + B₁ * K₂) A₂ P := by
  have hC1 : C₁ = 0 := Subsingleton.elim _ _
  have hC2 : C₂ = 0 := Subsingleton.elim _ _
  rw [stochClosedLoopOp_def, stochLyapunovMap_def, hC1, hC2]
  simp only [Matrix.zero_mul, add_zero]

private lemma tendsto_matrix_iff {ι r s R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix r s R} {M : Matrix r s R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma tendsto_matrix_mul_of_tendsto {α : Type*} {l : Filter α} {r s t : Type*} [Fintype s]
    {f : α → Matrix r s ℝ} {g : α → Matrix s t ℝ} {F : Matrix r s ℝ} {G : Matrix s t ℝ}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun k ↦ f k * g k) l (𝓝 (F * G)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (F, G)).comp (hf.prodMk_nhds hg)

private lemma tendsto_matrix_transpose_of_tendsto {α : Type*} {l : Filter α} {r s : Type*}
    {f : α → Matrix r s ℝ} {F : Matrix r s ℝ} (hf : Tendsto f l (𝓝 F)) :
    Tendsto (fun k ↦ (f k)ᵀ) l (𝓝 Fᵀ) :=
  (continuous_id.matrix_transpose.tendsto F).comp hf

private lemma tendsto_dotProduct_mulVec_of_tendsto {n : Type*} [Fintype n]
    {f : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ} (hf : Tendsto f atTop (𝓝 M)) (x : n → ℝ) :
    Tendsto (fun k ↦ x ⬝ᵥ (f k *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (M *ᵥ x))) :=
  ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto M).comp hf

private lemma tendsto_matrix_inv_of_isUnit_det {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ → Matrix α α ℝ} {M₀ : Matrix α α ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) (hdet : IsUnit M₀.det) :
    Tendsto (fun i ↦ (M i)⁻¹) atTop (𝓝 M₀⁻¹) := by
  have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) M₀.det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet.ne_zero
  have hcont : ContinuousAt (fun N : Matrix α α ℝ ↦ N⁻¹) M₀ := by
    rw [show (fun N : Matrix α α ℝ ↦ N⁻¹) = fun N ↦ Ring.inverse N.det • N.adjugate from
      funext Matrix.inv_def]
    exact (hring.comp continuous_id.matrix_det.continuousAt).smul
      continuous_id.matrix_adjugate.continuousAt
  exact hcont.tendsto.comp hM

private lemma isSymm_of_tendsto_isSymm {n : Type*} {P : ℕ → Matrix n n ℝ} {Ps : Matrix n n ℝ}
    (hP : Tendsto P atTop (𝓝 Ps)) (hsymm : ∀ i : ℕ, (P i).IsSymm) : Ps.IsSymm := by
  ext r s
  exact tendsto_nhds_unique (tendsto_matrix_iff.mp hP s r)
    ((tendsto_matrix_iff.mp hP r s).congr fun i ↦ ((hsymm i).apply r s).symm)

private lemma iterate_stochLyapunovMap_eq_succ_add {n : Type*} [Fintype n]
    (F₁ F₂ : Matrix n n ℝ) {P R : Matrix n n ℝ} (hP : P = stochLyapunovMap F₁ F₂ P + R) (m : ℕ) :
    (stochLyapunovMap F₁ F₂)^[m] P =
      (stochLyapunovMap F₁ F₂)^[m + 1] P + (stochLyapunovMap F₁ F₂)^[m] R := by
  conv_lhs => rw [hP, iterate_stochLyapunovMap_add, ← Function.iterate_succ_apply]

private lemma sum_range_iterate_stochLyapunovMap {n : Type*} [Fintype n]
    (F₁ F₂ : Matrix n n ℝ) {P R : Matrix n n ℝ} (hP : P = stochLyapunovMap F₁ F₂ P + R) (m : ℕ) :
    ∑ k ∈ Finset.range m, (stochLyapunovMap F₁ F₂)^[k] R =
      P - (stochLyapunovMap F₁ F₂)^[m] P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, iterate_stochLyapunovMap_eq_succ_add F₁ F₂ hP m]; abel

private lemma tendsto_mul3 {r s n : Type*} [Fintype n] {X : ℕ → Matrix n n ℝ}
    {Xs : Matrix n n ℝ} (M : Matrix n r ℝ) (N : Matrix n s ℝ) (hX : Tendsto X atTop (𝓝 Xs)) :
    Tendsto (fun i ↦ Mᵀ * X i * N) atTop (𝓝 (Mᵀ * Xs * N)) :=
  tendsto_matrix_mul_of_tendsto
    (tendsto_matrix_mul_of_tendsto (tendsto_const_nhds (x := Mᵀ)) hX)
    (tendsto_const_nhds (x := N))

private lemma coupledGARE_of_tendsto_iter {n m₁ m₂ p : Type*} [Fintype n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ) {P₁s P₂s : Matrix n n ℝ}
    (hP₁ : Tendsto (fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1) atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2) atTop (𝓝 P₂s))
    (hwd : IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁s P₂s) :
    let P₁ : ℕ → Matrix n n ℝ := fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1
    let P₂ : ℕ → Matrix n n ℝ := fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
    let K₁ : ℕ → Matrix m₂ n ℝ := fun i ↦ gareGain1 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
    let K₂ : ℕ → Matrix m₁ n ℝ := fun i ↦ gareGain2 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
    let K₁s := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    let K₂s := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s) ∧
      IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
      (P₁s = stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - Cᵀ * C - K₂sᵀ * K₂s +
        (γ ^ 2) • (K₁sᵀ * K₁s)) ∧
      (P₂s = stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s + Cᵀ * C + K₂sᵀ * K₂s) := by
  intro P₁ P₂ K₁ K₂ K₁s K₂s
  have hQ_symm : (Cᵀ * C).IsSymm := (posSemidef_transpose_mul_self C).isHermitian.isSymm
  have hP₁s_symm : P₁s.IsSymm :=
    isSymm_of_tendsto_isSymm hP₁ fun i ↦ (isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i).1
  have hP₂s_symm : P₂s.IsSymm :=
    isSymm_of_tendsto_isSymm hP₂ fun i ↦ (isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i).2
  have hblk_lim : Tendsto (fun i ↦ gareCoupledBlock B₁ C₁ C₂ γ (P₁ i) (P₂ i))
      atTop (𝓝 (gareCoupledBlock B₁ C₁ C₂ γ P₁s P₂s)) := by
    have h11 : Tendsto (fun i ↦ gareDelta1 C₁ C₂ γ (P₁ i)) atTop (𝓝 (gareDelta1 C₁ C₂ γ P₁s)) := by
      simp only [gareDelta1_def]
      exact ((tendsto_const_nhds (x := (γ ^ 2) • (1 : Matrix m₂ m₂ ℝ))).add
        (tendsto_mul3 C₁ C₁ hP₁)).add (tendsto_mul3 C₂ C₂ hP₁)
    have h22 : Tendsto (fun i ↦ gareDelta2 B₁ (P₂ i)) atTop (𝓝 (gareDelta2 B₁ P₂s)) := by
      simp only [gareDelta2_def]
      exact (tendsto_const_nhds (x := (1 : Matrix m₁ m₁ ℝ))).add (tendsto_mul3 B₁ B₁ hP₂)
    have h12 := tendsto_mul3 C₁ B₁ hP₁
    have h21 := tendsto_mul3 B₁ C₁ hP₂
    refine tendsto_matrix_iff.mpr fun r c ↦ ?_
    rcases r with r | r <;> rcases c with c | c
    · exact tendsto_matrix_iff.mp h11 r c
    · exact tendsto_matrix_iff.mp h12 r c
    · exact tendsto_matrix_iff.mp h21 r c
    · exact tendsto_matrix_iff.mp h22 r c
  have hrhs_lim : Tendsto (fun i ↦ gareCoupledRHS A₁ A₂ B₁ C₁ C₂ (P₁ i) (P₂ i))
      atTop (𝓝 (gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁s P₂s)) := by
    have hr1 := (tendsto_mul3 C₁ A₁ hP₁).add (tendsto_mul3 C₂ A₂ hP₁)
    have hr2 := tendsto_mul3 B₁ A₁ hP₂
    refine tendsto_matrix_iff.mpr fun r s ↦ ?_
    rcases r with r | r
    · exact tendsto_matrix_iff.mp hr1 r s
    · exact tendsto_matrix_iff.mp hr2 r s
  have hgp_lim : Tendsto (fun i ↦ gareGainPair A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i))
      atTop (𝓝 (gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)) := by
    simpa only [gareGainPair_def] using
      (tendsto_matrix_mul_of_tendsto
        (tendsto_matrix_inv_of_isUnit_det hblk_lim hwd.2.2) hrhs_lim).neg
  have hK₁_lim : Tendsto K₁ atTop (𝓝 K₁s) :=
    tendsto_matrix_iff.mpr fun r s ↦ tendsto_matrix_iff.mp hgp_lim (Sum.inl r) s
  have hK₂_lim : Tendsto K₂ atTop (𝓝 K₂s) :=
    tendsto_matrix_iff.mpr fun r s ↦ tendsto_matrix_iff.mp hgp_lim (Sum.inr r) s
  have hcl_lim : ∀ {X : ℕ → Matrix n n ℝ} {Xs : Matrix n n ℝ}, Tendsto X atTop (𝓝 Xs) →
      Tendsto (fun i ↦ stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (X i) (K₁ i) (K₂ i))
        atTop (𝓝 (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Xs K₁s K₂s)) := fun hX ↦ by
    simp only [stochClosedLoopOp_def]
    have hA₁ := ((tendsto_const_nhds (x := A₁)).add
      (tendsto_matrix_mul_of_tendsto (tendsto_const_nhds (x := B₁)) hK₂_lim)).add
      (tendsto_matrix_mul_of_tendsto (tendsto_const_nhds (x := C₁)) hK₁_lim)
    have hA₂ := (tendsto_const_nhds (x := A₂)).add
      (tendsto_matrix_mul_of_tendsto (tendsto_const_nhds (x := C₂)) hK₁_lim)
    exact (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto
      (tendsto_matrix_transpose_of_tendsto hA₁) hX) hA₁).add
      (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto
        (tendsto_matrix_transpose_of_tendsto hA₂) hX) hA₂)
  have hstep_lim : Tendsto (fun i ↦ stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (P₁ i) (P₂ i))
      atTop (𝓝 (stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁s P₂s)) := by
    have hK₁sq :=
      tendsto_matrix_mul_of_tendsto (tendsto_matrix_transpose_of_tendsto hK₁_lim) hK₁_lim
    have hK₂sq :=
      tendsto_matrix_mul_of_tendsto (tendsto_matrix_transpose_of_tendsto hK₂_lim) hK₂_lim
    exact ((((hcl_lim hP₁).sub (tendsto_const_nhds (x := Cᵀ * C))).sub hK₂sq).add
      (hK₁sq.const_smul (γ ^ 2))).prodMk_nhds
      (((hcl_lim hP₂).add (tendsto_const_nhds (x := Cᵀ * C))).add hK₂sq)
  have hfp : (P₁s, P₂s) = stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁s P₂s :=
    tendsto_nhds_unique ((hP₁.prodMk_nhds hP₂).comp (tendsto_add_atTop_nat 1)) hstep_lim
  have hgain_s := gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hP₁s_symm hP₂s_symm hwd
  have hric_s := stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ
    hP₁s_symm hP₂s_symm hgain_s.1.1 hgain_s.1.2
    (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne')
  have hP₁s_step : P₁s =
      stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - Cᵀ * C - K₂sᵀ * K₂s +
        (γ ^ 2) • (K₁sᵀ * K₁s) := congrArg Prod.fst hfp
  have hP₂s_step : P₂s =
      stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s + Cᵀ * C + K₂sᵀ * K₂s :=
    congrArg Prod.snd hfp
  have hGARE1 : -P₁s + (A₁ + B₁ * K₂s)ᵀ * P₁s * (A₁ + B₁ * K₂s) - Cᵀ * C + A₂ᵀ * P₁s * A₂ -
      K₂sᵀ * K₂s - ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂) * (gareDelta1 C₁ C₂ γ P₁s)⁻¹ *
        ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂)ᵀ = 0 := by
    rw [show -P₁s + (A₁ + B₁ * K₂s)ᵀ * P₁s * (A₁ + B₁ * K₂s) - Cᵀ * C + A₂ᵀ * P₁s * A₂ -
        K₂sᵀ * K₂s - ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂) *
          (gareDelta1 C₁ C₂ γ P₁s)⁻¹ * ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂)ᵀ =
        ((A₁ + B₁ * K₂s)ᵀ * P₁s * (A₁ + B₁ * K₂s) + A₂ᵀ * P₁s * A₂ - Cᵀ * C - K₂sᵀ * K₂s -
          ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂) * (gareDelta1 C₁ C₂ γ P₁s)⁻¹ *
            ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂)ᵀ) - P₁s by abel,
      ← hric_s.2.1, ← hP₁s_step, sub_self]
  have hGARE2 : -P₂s + (A₁ + C₁ * K₁s)ᵀ * P₂s * (A₁ + C₁ * K₁s) + Cᵀ * C +
      (A₂ + C₂ * K₁s)ᵀ * P₂s * (A₂ + C₂ * K₁s) -
      ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁) * (gareDelta2 B₁ P₂s)⁻¹ *
        ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁)ᵀ = 0 := by
    rw [show -P₂s + (A₁ + C₁ * K₁s)ᵀ * P₂s * (A₁ + C₁ * K₁s) + Cᵀ * C +
        (A₂ + C₂ * K₁s)ᵀ * P₂s * (A₂ + C₂ * K₁s) -
        ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁) * (gareDelta2 B₁ P₂s)⁻¹ *
          ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁)ᵀ =
        ((A₁ + C₁ * K₁s)ᵀ * P₂s * (A₁ + C₁ * K₁s) + (A₂ + C₂ * K₁s)ᵀ * P₂s * (A₂ + C₂ * K₁s) +
          Cᵀ * C - ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁) * (gareDelta2 B₁ P₂s)⁻¹ *
            ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁)ᵀ) - P₂s by abel,
      ← hric_s.2.2.2, ← hP₂s_step, sub_self]
  exact ⟨hK₁_lim, hK₂_lim, ⟨hP₁s_symm, hP₂s_symm, hwd, hGARE1, hGARE2, hgain_s.1.1, hgain_s.1.2⟩,
    hP₁s_step, hP₂s_step⟩

private lemma posDef_of_lyap_eq_obs_add {n m₁ p : Type*} [Fintype n] [Fintype m₁] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ)
    (hobs : IsExactObservable A₁ A₂ C) {P R_extra : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR_extra : R_extra.PosSemidef)
    (hlyap : P = stochLyapunovMap (A₁ + B₁ * K₂) A₂ P + (Cᵀ * C + K₂ᵀ * K₂ + R_extra)) :
    P.PosDef := by
  refine posDef_of_isSymm_of_forall_pos hP.isHermitian.isSymm fun x hx ↦ ?_
  rcases lt_or_eq_of_le (posSemidef_quad_nonneg hP x) with hpos | h0
  · exact hpos
  · exfalso; apply hx (hobs x fun k ↦ ?_)
    have hstep : ∀ y : n → ℝ, y ⬝ᵥ (P *ᵥ y) = 0 → C *ᵥ y = 0 ∧ K₂ *ᵥ y = 0 ∧
        ((A₁ + B₁ * K₂) *ᵥ y) ⬝ᵥ (P *ᵥ ((A₁ + B₁ * K₂) *ᵥ y)) = 0 ∧
        (A₂ *ᵥ y) ⬝ᵥ (P *ᵥ (A₂ *ᵥ y)) = 0 := fun y hy ↦ by
      have hmC : y ⬝ᵥ ((Cᵀ * C) *ᵥ y) = (C *ᵥ y) ⬝ᵥ (C *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec y Cᵀ (C *ᵥ y), vecMul_transpose]
      have hmK : y ⬝ᵥ ((K₂ᵀ * K₂) *ᵥ y) = (K₂ *ᵥ y) ⬝ᵥ (K₂ *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec y K₂ᵀ (K₂ *ᵥ y), vecMul_transpose]
      have heq : y ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (stochLyapunovMap (A₁ + B₁ * K₂) A₂ P *ᵥ y) +
          ((C *ᵥ y) ⬝ᵥ (C *ᵥ y) + (K₂ *ᵥ y) ⬝ᵥ (K₂ *ᵥ y) + y ⬝ᵥ (R_extra *ᵥ y)) := by
        conv_lhs => rw [hlyap]
        simp only [add_mulVec, dotProduct_add, hmC, hmK, add_assoc]
      have hT_nn := posSemidef_quad_nonneg (posSemidef_stochLyapunovMap (A₁ + B₁ * K₂) A₂ hP) y
      have hC_nn := dotProduct_self_nonneg (C *ᵥ y)
      have hK_nn := dotProduct_self_nonneg (K₂ *ᵥ y)
      have hE_nn := posSemidef_quad_nonneg hR_extra y
      have hT0 : y ⬝ᵥ (stochLyapunovMap (A₁ + B₁ * K₂) A₂ P *ᵥ y) = 0 := by linarith
      rw [dotProduct_stochLyapunovMap_mulVec] at hT0
      have h1_nn := posSemidef_quad_nonneg hP ((A₁ + B₁ * K₂) *ᵥ y)
      have h2_nn := posSemidef_quad_nonneg hP (A₂ *ᵥ y)
      exact ⟨dotProduct_self_eq_zero.mp (by linarith),
        dotProduct_self_eq_zero.mp (by linarith), by linarith, by linarith⟩
    have hind : ∀ m : ℕ, ∀ y : n → ℝ, y ⬝ᵥ (P *ᵥ y) = 0 →
        y ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[m] (Cᵀ * C) *ᵥ y) = 0 := fun m ↦ by
      induction m with
      | zero =>
        intro y hy
        rw [Function.iterate_zero, id_eq, ← mulVec_mulVec, dotProduct_mulVec y Cᵀ (C *ᵥ y),
          vecMul_transpose, (hstep y hy).1, dotProduct_zero]
      | succ m ih =>
        intro y hy
        have hs := hstep y hy
        have hy1 : (A₁ + B₁ * K₂) *ᵥ y = A₁ *ᵥ y := by
          rw [add_mulVec, ← mulVec_mulVec, hs.2.1, Matrix.mulVec_zero, add_zero]
        have hAy1 : (A₁ *ᵥ y) ⬝ᵥ (P *ᵥ (A₁ *ᵥ y)) = 0 := by simpa [hy1] using hs.2.2.1
        rw [Function.iterate_succ_apply', dotProduct_stochLyapunovMap_mulVec,
          ih _ hAy1, ih _ hs.2.2.2, add_zero]
    exact hind k x h0.symm

private lemma tendsto_iterate_stochLyapunovMap_of_isASMS {n : Type*} [Fintype n] [DecidableEq n]
    {F₁ F₂ : Matrix n n ℝ} (hF : IsASMS F₁ F₂) {S : Matrix n n ℝ} (hS : S.IsSymm) :
    Tendsto (fun k : ℕ ↦ (stochLyapunovMap F₁ F₂)^[k] S) atTop (𝓝 0) := by
  let c : ℝ := ∑ i : n, ∑ j : n, |S i j|
  have hupp : (c • (1 : Matrix n n ℝ) - S).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg ((isSymm_one.smul c).sub hS) fun x ↦ ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    exact (le_abs_self _).trans (abs_dotProduct_mulVec_le S x)
  have hlow : (c • (1 : Matrix n n ℝ) + S).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg ((isSymm_one.smul c).add hS) fun x ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [neg_abs_le (x ⬝ᵥ (S *ᵥ x)), abs_dotProduct_mulVec_le S x]
  have hS_quad_zero : ∀ x : n → ℝ,
      Tendsto (fun k : ℕ ↦ x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] S *ᵥ x)) atTop (𝓝 0) := fun x ↦ by
    have hbd : ∀ k : ℕ,
        -(c * (x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] 1 *ᵥ x))) ≤
          x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] S *ᵥ x) ∧
        x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] S *ᵥ x) ≤
          c * (x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] 1 *ᵥ x)) := fun k ↦ by
      have hU := posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap F₁ F₂ hupp k) x
      have hL := posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap F₁ F₂ hlow k) x
      have hsub_eq : (stochLyapunovMap F₁ F₂)^[k] (c • (1 : Matrix n n ℝ) - S) =
          c • (stochLyapunovMap F₁ F₂)^[k] 1 - (stochLyapunovMap F₁ F₂)^[k] S := by
        rw [show c • (1 : Matrix n n ℝ) - S = c • (1 : Matrix n n ℝ) + (-1 : ℝ) • S by simp; abel,
          iterate_stochLyapunovMap_add, iterate_stochLyapunovMap_smul,
          iterate_stochLyapunovMap_smul]
        simp; abel
      have hadd_eq : (stochLyapunovMap F₁ F₂)^[k] (c • (1 : Matrix n n ℝ) + S) =
          c • (stochLyapunovMap F₁ F₂)^[k] 1 + (stochLyapunovMap F₁ F₂)^[k] S := by
        rw [iterate_stochLyapunovMap_add, iterate_stochLyapunovMap_smul]
      rw [hsub_eq, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hU
      rw [hadd_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hL
      exact ⟨by linarith, hU⟩
    have hrhs : Tendsto (fun k : ℕ ↦ c * (x ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] 1 *ᵥ x)))
        atTop (𝓝 0) := by simpa using (hF x).const_mul c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hrhs.neg) hrhs
      (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2)
  refine tendsto_matrix_iff.mpr fun i j ↦ ?_
  let Tk : ℕ → Matrix n n ℝ := fun k ↦ (stochLyapunovMap F₁ F₂)^[k] S
  have hdiag : ∀ r : n, Tendsto (fun k ↦ Tk k r r) atTop (𝓝 0) := fun r ↦
    (hS_quad_zero (Pi.single r 1)).congr fun k ↦ by
      simp [Tk, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hquad : Tendsto (fun k ↦ Tk k i i + 2 * Tk k i j + Tk k j j) atTop (𝓝 0) := by
    refine (hS_quad_zero (Pi.single i 1 + Pi.single j 1)).congr fun k ↦ ?_
    have hdot : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
        (Tk k *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1)) =
        Tk k i i + Tk k i j + Tk k j i + Tk k j j := by
      simp only [mulVec_add, mulVec_single, MulOpposite.op_one, one_smul, dotProduct_add,
        add_dotProduct, single_dotProduct, one_mul, col_apply]; ring
    have hsymm : Tk k j i = Tk k i j := (isSymm_iterate_stochLyapunovMap F₁ F₂ hS k).apply i j
    rw [hdot, hsymm]; ring
  have hlim : Tendsto (fun k ↦
      ((Tk k i i + 2 * Tk k i j + Tk k j j) - Tk k i i - Tk k j j) / 2) atTop
      (𝓝 (((0 - 0 - 0) : ℝ) / 2)) := ((hquad.sub (hdiag i)).sub (hdiag j)).div_const 2
  rw [show ((0 - 0 - 0 : ℝ) / 2) = 0 by norm_num] at hlim
  exact hlim.congr fun k ↦ by dsimp [Tk]; ring

private lemma isWellDefined_empty_m2 {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [IsEmpty m₂]
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    (P₁ : Matrix n n ℝ) {P₂ : Matrix n n ℝ} (hP₂ : P₂.PosSemidef) :
    IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂ := by
  have hsub : Subsingleton (Matrix m₂ m₂ ℝ) := inferInstance
  have h1 : gareDelta1 C₁ C₂ γ P₁ = (1 : Matrix m₂ m₂ ℝ) := hsub.elim _ _
  refine ⟨h1 ▸ PosDef.one, posDef_gareDelta2 B₁ hP₂, ?_⟩
  rw [show (gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂).det = (gareDelta2 B₁ P₂).det by
    rw [← Matrix.det_reindex_self (Equiv.emptySum m₂ m₁) (gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂)]
    congr 1]
  exact Ne.isUnit (posDef_gareDelta2 B₁ hP₂).det_pos.ne'

private lemma stochClosedLoopOp_lqr_quad_diff {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {P₂ : Matrix n n ℝ} (hP₂ : P₂.IsSymm) (hΔ₂ : IsUnit (gareDelta2 B₁ P₂).det)
    (K₁ : Matrix m₂ n ℝ) {K₂ : Matrix m₁ n ℝ}
    (hK₂ : K₂ = -(gareDelta2 B₁ P₂)⁻¹ * ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁)ᵀ)
    (Y : Matrix m₁ n ℝ) :
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ 0 Y + Yᵀ * Y) -
      (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + K₂ᵀ * K₂) =
      (Y - K₂)ᵀ * gareDelta2 B₁ P₂ * (Y - K₂) := by
  have hC1 : C₁ = 0 := Subsingleton.elim _ _
  have hC2 : C₂ = 0 := Subsingleton.elim _ _
  have hK1 : K₁ = 0 := Subsingleton.elim _ _
  subst hC1 hC2 hK1
  have hΔ₂_symm : (gareDelta2 B₁ P₂).IsSymm := isSymm_gareDelta2 B₁ hP₂
  have hK₂' : K₂ = -(gareDelta2 B₁ P₂)⁻¹ * (A₁ᵀ * P₂ * B₁)ᵀ := by
    simpa [Matrix.zero_mul, add_zero] using hK₂
  have hM₂ : B₁ᵀ * (P₂ * A₁) = -(gareDelta2 B₁ P₂ * K₂) := by
    calc B₁ᵀ * (P₂ * A₁)
        = (A₁ᵀ * P₂ * B₁)ᵀ := by simp [Matrix.transpose_mul, hP₂.eq, Matrix.mul_assoc]
      _ = gareDelta2 B₁ P₂ * ((gareDelta2 B₁ P₂)⁻¹ * (A₁ᵀ * P₂ * B₁)ᵀ) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΔ₂, Matrix.one_mul]
      _ = -(gareDelta2 B₁ P₂ * K₂) := by rw [hK₂', Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hM₂T : A₁ᵀ * (P₂ * B₁) = -(K₂ᵀ * gareDelta2 B₁ P₂) := by
    calc A₁ᵀ * (P₂ * B₁) = (B₁ᵀ * (P₂ * A₁))ᵀ := by
          simp [Matrix.transpose_mul, hP₂.eq, Matrix.mul_assoc]
      _ = -(K₂ᵀ * gareDelta2 B₁ P₂) := by
          rw [hM₂, Matrix.transpose_neg, Matrix.transpose_mul, hΔ₂_symm.eq]
  have hcross1 : A₁ᵀ * (P₂ * (B₁ * Y)) = -(K₂ᵀ * (gareDelta2 B₁ P₂ * Y)) := by
    rw [← Matrix.mul_assoc P₂ B₁ Y, ← Matrix.mul_assoc A₁ᵀ (P₂ * B₁) Y,
      hM₂T, Matrix.neg_mul, Matrix.mul_assoc]
  have hcross2 : Yᵀ * (B₁ᵀ * (P₂ * A₁)) = -(Yᵀ * (gareDelta2 B₁ P₂ * K₂)) := by
    rw [hM₂, Matrix.mul_neg]
  have hcross3 : A₁ᵀ * (P₂ * (B₁ * K₂)) = -(K₂ᵀ * (gareDelta2 B₁ P₂ * K₂)) := by
    rw [← Matrix.mul_assoc P₂ B₁ K₂, ← Matrix.mul_assoc A₁ᵀ (P₂ * B₁) K₂,
      hM₂T, Matrix.neg_mul, Matrix.mul_assoc]
  simp only [stochClosedLoopOp_def, gareDelta2_def, Matrix.mul_zero, add_zero, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hcross1, hcross2, hcross3, hM₂]
  simp only [gareDelta2_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_neg,
    Matrix.mul_assoc]; abel

private lemma exists_posDef_partialSum_stochLyapunovMap {n m₁ p : Type*} [Fintype n]
    [Fintype m₁] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ)
    (hobs : IsExactObservable A₁ A₂ C) {P : Matrix n n ℝ} (hP_psd : P.PosSemidef)
    (hP_symm : P.IsSymm)
    (hP_lyap : P = stochLyapunovMap (A₁ + B₁ * K₂) A₂ P + (Cᵀ * C + K₂ᵀ * K₂)) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∑ k ∈ Finset.range M,
        (stochLyapunovMap (A₁ + B₁ * K₂) A₂)^[k] (Cᵀ * C + K₂ᵀ * K₂)).PosDef := by
  let T : Matrix n n ℝ → Matrix n n ℝ := stochLyapunovMap (A₁ + B₁ * K₂) A₂
  let R : Matrix n n ℝ := Cᵀ * C + K₂ᵀ * K₂
  have hR_psd : R.PosSemidef :=
    (posSemidef_transpose_mul_self C).add (posSemidef_transpose_mul_self K₂)
  let S : ℕ → Matrix n n ℝ := fun m ↦ ∑ k ∈ Finset.range m, T^[k] R
  have hS_eq : ∀ m : ℕ, S m = P - T^[m] P :=
    sum_range_iterate_stochLyapunovMap (A₁ + B₁ * K₂) A₂ hP_lyap
  have hS_mono : ∀ m : ℕ, (S (m + 1) - S m).PosSemidef := fun m ↦ by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
    exact posSemidef_iterate_stochLyapunovMap _ _ hR_psd m
  have hS_bdd : ∀ m : ℕ, (P - S m).PosSemidef := fun m ↦ by
    rw [hS_eq m, sub_sub_cancel]; exact posSemidef_iterate_stochLyapunovMap _ _ hP_psd m
  -- Step 1: Pass to the monotone Loewner limit S_inf = T(S_inf) + R and deduce S_inf > 0.
  let S_inf : Matrix n n ℝ := loewnerLim S
  have hS_lim : Tendsto S atTop (𝓝 S_inf) := tendsto_loewnerLim hS_mono hS_bdd
  have hS_inf_psd : S_inf.PosSemidef :=
    posSemidef_loewnerLim (by simp [S, PosSemidef.zero]) hS_mono hS_bdd
  have hS_shift : ∀ m : ℕ, S (m + 1) = R + T (S m) := fun m ↦ by
    induction m with
    | zero => simp [S, T, stochLyapunovMap_zero]
    | succ m ihm =>
      dsimp only [S, T] at ihm ⊢
      conv_lhs => rw [Finset.sum_range_succ, ihm]
      conv_rhs =>
        rw [Finset.sum_range_succ, stochLyapunovMap_add,
          ← Function.iterate_succ_apply' (stochLyapunovMap (A₁ + B₁ * K₂) A₂) m R]
      abel
  have hS_inf_eq : S_inf = T S_inf + R := by
    have hTm : Tendsto (fun m ↦ T (S m)) atTop (𝓝 (T S_inf)) := by
      simp only [T, stochLyapunovMap_def]
      exact (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto
        tendsto_const_nhds hS_lim) tendsto_const_nhds).add
        (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto
          tendsto_const_nhds hS_lim) tendsto_const_nhds)
    have hS1 : Tendsto (fun m ↦ R + T (S m)) atTop (𝓝 S_inf) :=
      (hS_lim.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ hS_shift m
    have hlim_eq : S_inf = R + T S_inf :=
      tendsto_nhds_unique hS1 (tendsto_const_nhds.add hTm)
    conv_lhs => rw [hlim_eq, add_comm]
  have hS_inf_pd : S_inf.PosDef := posDef_of_lyap_eq_obs_add A₁ A₂ B₁ C K₂ hobs hS_inf_psd
    PosSemidef.zero (by simpa [R] using hS_inf_eq)
  -- Step 2: Entrywise approximation of S_inf yields S M > 0 for some M ≥ 1.
  obtain ⟨μS_min, _, hμS_min, _, hS_bds⟩ := exists_quadratic_bounds_of_posDef hS_inf_pd
  let δ : ℝ := μS_min / ((Fintype.card n : ℝ) * (Fintype.card n : ℝ) * 2 + 1)
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ M : ℕ in atTop, ∀ r s : n, |S_inf r s - S M r s| ≤ δ :=
    eventually_all.mpr fun r ↦ eventually_all.mpr fun s ↦ by
      have hball : ∀ᶠ M : ℕ in atTop, S_inf r s - S M r s ∈ Metric.ball (0 : ℝ) δ :=
        ((tendsto_const_nhds (x := S_inf r s)).sub
          (tendsto_matrix_iff.mp hS_lim r s)).eventually
          (by rw [sub_self]; exact Metric.ball_mem_nhds (0 : ℝ) hδ)
      filter_upwards [hball] with M hM
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hM
      exact hM.le
  obtain ⟨M, hM, hM1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨M, hM1, ?_⟩
  change (S M).PosDef
  refine posDef_of_isSymm_of_forall_pos ?_ fun x hx ↦ ?_
  · rw [show S M = P - (P - S M) by abel]
    exact hP_symm.sub (hS_bdd M).isHermitian.isSymm
  · have hdiff_le : x ⬝ᵥ ((S_inf - S M) *ᵥ x) ≤ (μS_min / 2) * (x ⬝ᵥ x) := by
      have hsum_le : (∑ r : n, ∑ s : n, |S_inf r s - S M r s|) ≤
          (Fintype.card n : ℝ) * (Fintype.card n : ℝ) * δ :=
        (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hM r s).trans_eq (by
          simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hδ_card : (Fintype.card n : ℝ) * (Fintype.card n : ℝ) * δ ≤ μS_min / 2 := by
        dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have hxx := dotProduct_self_nonneg x
      calc x ⬝ᵥ ((S_inf - S M) *ᵥ x)
          ≤ |x ⬝ᵥ ((S_inf - S M) *ᵥ x)| := le_abs_self _
        _ ≤ (∑ r : n, ∑ s : n, |(S_inf - S M) r s|) * (x ⬝ᵥ x) :=
            abs_dotProduct_mulVec_le (S_inf - S M) x
        _ ≤ ((Fintype.card n : ℝ) * (Fintype.card n : ℝ) * δ) * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right hsum_le hxx
        _ ≤ (μS_min / 2) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hδ_card hxx
    have hS_pos : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hlow := (hS_bds x).1
    rw [sub_mulVec, dotProduct_sub] at hdiff_le; nlinarith

private lemma isASMS_of_tendsto_quad_zero_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {F₁ F₂ P : Matrix n n ℝ} (hP_pd : P.PosDef) (hP_symm : P.IsSymm)
    (hzero : ∀ x₀ : n → ℝ, Tendsto (fun k ↦ x₀ ⬝ᵥ ((stochLyapunovMap F₁ F₂)^[k] P *ᵥ x₀))
      atTop (𝓝 0)) :
    IsASMS F₁ F₂ := by
  obtain ⟨μP_min, _, hμP_min, _, hP_bds⟩ := exists_quadratic_bounds_of_posDef hP_pd
  have hdom : (μP_min⁻¹ • P - 1).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg ((hP_symm.smul _).sub isSymm_one) fun z ↦ ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    have hz : (z ⬝ᵥ z) * μP_min ≤ z ⬝ᵥ (P *ᵥ z) := by rw [mul_comm]; exact (hP_bds z).1
    rwa [← le_div_iff₀ hμP_min, div_eq_inv_mul] at hz
  intro x₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hzero x₀).const_mul μP_min⁻¹)
    (fun k ↦ posSemidef_quad_nonneg
      (posSemidef_iterate_stochLyapunovMap F₁ F₂ PosDef.one.posSemidef k) x₀)
    fun k ↦ by
      have hk := posSemidef_quad_nonneg
        (posSemidef_iterate_stochLyapunovMap_sub F₁ F₂ hdom k) x₀
      rwa [iterate_stochLyapunovMap_smul, sub_mulVec, smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hk

private lemma isASMS_of_lyap_eq_obs_add {n m₁ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ)
    (hobs : IsExactObservable A₁ A₂ C) {P : Matrix n n ℝ} (hP_pd : P.PosDef) (hP_symm : P.IsSymm)
    (hP_lyap : P = stochLyapunovMap (A₁ + B₁ * K₂) A₂ P + (Cᵀ * C + K₂ᵀ * K₂)) :
    IsASMS (A₁ + B₁ * K₂) A₂ := by
  let T : Matrix n n ℝ → Matrix n n ℝ := stochLyapunovMap (A₁ + B₁ * K₂) A₂
  let R : Matrix n n ℝ := Cᵀ * C + K₂ᵀ * K₂
  have hP_psd : P.PosSemidef := hP_pd.posSemidef
  have hR_psd : R.PosSemidef :=
    (posSemidef_transpose_mul_self C).add (posSemidef_transpose_mul_self K₂)
  -- Step 1: Obtain M ≥ 1 with positive definite partial sum S M = P - T^[M] P.
  obtain ⟨M, _, hSM_pd⟩ :=
    exists_posDef_partialSum_stochLyapunovMap A₁ A₂ B₁ C K₂ hobs hP_psd hP_symm hP_lyap
  have hS_eq : ∑ k ∈ Finset.range M, T^[k] R = P - T^[M] P :=
    sum_range_iterate_stochLyapunovMap (A₁ + B₁ * K₂) A₂ hP_lyap M
  -- Step 2: Establish the M-step contraction T^[M] P ≤ (1 - θ) • P and block-power decay.
  obtain ⟨μM_min, _, hμM_min, _, hSM_bds⟩ := exists_quadratic_bounds_of_posDef hSM_pd
  obtain ⟨_, μP_max, _, hμP_max, hP_bds⟩ := exists_quadratic_bounds_of_posDef hP_pd
  let θ : ℝ := min (μM_min / μP_max) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (div_pos hμM_min hμP_max) (by norm_num)
  have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  have h1mθ_lt : 1 - θ < 1 := sub_lt_self 1 hθ_pos
  have hcontr : ((1 - θ) • P - T^[M] P).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg
      ((hP_symm.smul _).sub (isSymm_iterate_stochLyapunovMap _ _ hP_symm M)) fun x ↦ ?_
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg,
      show T^[M] P = P - ∑ k ∈ Finset.range M, T^[k] R by rw [hS_eq]; abel,
      sub_mulVec, dotProduct_sub]
    have h1 : θ * (x ⬝ᵥ (P *ᵥ x)) ≤ μM_min * (x ⬝ᵥ x) := by
      calc θ * (x ⬝ᵥ (P *ᵥ x))
          ≤ (μM_min / μP_max) * (μP_max * (x ⬝ᵥ x)) :=
            mul_le_mul (min_le_left _ _) (hP_bds x).2
              (posSemidef_quad_nonneg hP_psd x) (by positivity)
        _ = μM_min * (x ⬝ᵥ x) := by field_simp
    linarith [(hSM_bds x).1]
  have hblock_pow : ∀ q : ℕ, ((1 - θ) ^ q • P - T^[M * q] P).PosSemidef := fun q ↦ by
    induction q with
    | zero => simp [PosSemidef.zero]
    | succ q ih =>
      have hiter : T^[M * (q + 1)] P = T^[M * q] (T^[M] P) := by
        rw [mul_add, mul_one, Function.iterate_add_apply]
      have hstep1 := posSemidef_iterate_stochLyapunovMap_sub (A₁ + B₁ * K₂) A₂ hcontr (M * q)
      rw [iterate_stochLyapunovMap_smul] at hstep1
      have hstep2 : ((1 - θ) ^ (q + 1) • P - (1 - θ) • T^[M * q] P).PosSemidef := by
        rw [show (1 - θ) ^ (q + 1) • P - (1 - θ) • T^[M * q] P =
            (1 - θ) • ((1 - θ) ^ q • P - T^[M * q] P) by
          rw [smul_sub, ← smul_assoc, smul_eq_mul, pow_succ']]
        exact ih.smul h1mθ_nn
      rw [show (1 - θ) ^ (q + 1) • P - T^[M * (q + 1)] P =
          ((1 - θ) ^ (q + 1) • P - (1 - θ) • T^[M * q] P) +
          ((1 - θ) • T^[M * q] P - T^[M * q] (T^[M] P)) by rw [hiter]; abel]
      exact hstep2.add hstep1
  -- Step 3: Combine antitone decay with block-subsequence convergence to conclude ASMS.
  refine isASMS_of_tendsto_quad_zero_posDef hP_pd hP_symm fun x₀ ↦ ?_
  have hanti : Antitone (fun k : ℕ ↦ x₀ ⬝ᵥ (T^[k] P *ᵥ x₀)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hk : (T^[k] P - T^[k + 1] P).PosSemidef := by
        rw [show T^[k] P - T^[k + 1] P = T^[k] R by
          rw [iterate_stochLyapunovMap_eq_succ_add (A₁ + B₁ * K₂) A₂ hP_lyap k]; abel]
        exact posSemidef_iterate_stochLyapunovMap _ _ hR_psd k
      have hq := posSemidef_quad_nonneg hk x₀
      rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hq; exact hq
  have hsub : Tendsto (fun q : ℕ ↦ x₀ ⬝ᵥ (T^[M * q] P *ᵥ x₀)) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun q : ℕ ↦ (1 - θ) ^ q * (x₀ ⬝ᵥ (P *ᵥ x₀))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1mθ_nn h1mθ_lt).mul_const
        (x₀ ⬝ᵥ (P *ᵥ x₀))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun q ↦ posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap _ _ hP_psd (M * q)) x₀)
      fun q ↦ by
        have hq := posSemidef_quad_nonneg (hblock_pow q) x₀
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          sub_nonneg] at hq
        exact hq
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hsub ε hε
  refine ⟨M * Q, fun k hk ↦ ?_⟩
  have h1 := hanti hk
  have h2 := posSemidef_quad_nonneg
    (posSemidef_iterate_stochLyapunovMap (A₁ + B₁ * K₂) A₂ hP_psd k) x₀
  have hQ_dist := hQ Q le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (posSemidef_quad_nonneg
    (posSemidef_iterate_stochLyapunovMap (A₁ + B₁ * K₂) A₂ hP_psd (M * Q)) x₀)] at hQ_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith

end PrivateHelpers

/-! ### Section 1: Pure stochastic LQR (`[IsEmpty m₂]`) monotonicity, boundedness, and convergence
-/

section PureStochasticLQR

/-- **Pure stochastic LQR specialization (`IsEmpty m₂`)**: when the external disturbance space
`m₂` is empty, the zero-initialized coupled recursion satisfies $P_1^{(i)} = -P_2^{(i)}$,
$P_2^{(i+1)} \ge P_2^{(i)} \ge 0$, and $P_1^{(i+1)} \le P_1^{(i)} \le 0$ unconditionally in
Lean under standard Lean axioms for all $Q \ge 0$. -/
theorem stochH2HInftyIter_empty_m2_monotone
    {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ) :
    let pair := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i
    let next := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    pair.1 = -pair.2 ∧ (next.2 - pair.2).PosSemidef ∧ (pair.1 - next.1).PosSemidef := by
  classical
  -- Step 1: Zero-sum symmetry P₁^(k) = -P₂^(k) follows by induction using m₂ = ∅.
  have hfst_eq : ∀ k : ℕ,
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).1 =
        -(stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).2 := fun k ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    induction k with
    | zero => simp
    | succ k ih =>
      rw [stochH2HInftyIter_succ, stochH2HInftyStep_def]
      have hK1e : gareGain1 A₁ A₂ B₁ C₁ C₂ γ
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).1
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).2 = 0 := Subsingleton.elim _ _
      rw [hK1e, eq_neg_of_add_eq_zero_left ih]
      ext r s; simp [stochClosedLoopOp_def]; ring
  -- Step 2: Loewner monotonicity of P₂^(k) via completion of squares in K₂^(k).
  have hmono2 : ∀ k : ℕ,
      ((stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1)).2 -
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).2).PosSemidef := fun k ↦ by
    induction k with
    | zero =>
      simp only [stochH2HInftyIter_zero, sub_zero]
      exact posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ 1
    | succ k ih =>
      set P₁k := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).1
      set P₂k := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ k).2
      set P₁k1 := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1)).1
      set P₂k1 := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1)).2
      set K₁k := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁k P₂k
      set K₂k := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁k P₂k
      set K₁k1 := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁k1 P₂k1
      set K₂k1 := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁k1 P₂k1
      have hsymm_k := isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ.isHermitian.isSymm γ k
      have hwd_k := isWellDefined_empty_m2 B₁ C₁ C₂ γ P₁k
        (posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ k)
      have hgain_k := gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm_k.1 hsymm_k.2 hwd_k
      have hK11_zero : K₁k1 = 0 := Subsingleton.elim _ _
      have hdecomp : (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1 + 1)).2 - P₂k1 =
          stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (P₂k1 - P₂k) K₁k1 K₂k1 +
            ((stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂k 0 K₂k1 + K₂k1ᵀ * K₂k1) -
              (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂k K₁k K₂k + K₂kᵀ * K₂k)) := by
        have h2 : P₂k1 = stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂k K₁k K₂k + Q + K₂kᵀ * K₂k := rfl
        have h3 : (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1 + 1)).2 =
            stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂k1 K₁k1 K₂k1 + Q + K₂k1ᵀ * K₂k1 := rfl
        rw [h3, hK11_zero, stochClosedLoopOp_sub, h2]; abel
      have hquad := stochClosedLoopOp_lqr_quad_diff A₁ A₂ B₁ C₁ C₂ hsymm_k.2
        (Ne.isUnit hwd_k.2.1.det_pos.ne') K₁k hgain_k.1.2 K₂k1
      change ((stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (k + 1 + 1)).2 - P₂k1).PosSemidef
      rw [hdecomp, hquad]
      exact (posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ ih K₁k1 K₂k1).add
        (posSemidef_transpose_mul_mul (K₂k1 - K₂k) hwd_k.2.1.posSemidef)
  refine ⟨hfst_eq i, hmono2 i, ?_⟩
  rw [show (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1 -
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).1 =
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).2 -
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2 by rw [hfst_eq i, hfst_eq (i + 1)]; abel]
  exact hmono2 i

/-- **Uniform Loewner upper bound for pure stochastic LQR (`IsEmpty m₂`)**: when an admissible
state-feedback gain `K₂` exists and `Q ≥ 0`, the zero-initialized iterates $P_2^{(i)}$ are
uniformly bounded above in the Loewner order by a symmetric positive semidefinite matrix `Y`. -/
theorem stochH2HInftyIter_bounded_of_isEmpty_m2
    {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, IsAdmissibleCtrl A₁ A₂ B₁ K₂) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧ Y.IsSymm ∧
      ∀ i : ℕ, (Y - (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2).PosSemidef := by
  -- Step 1: Extract a Lyapunov matrix L > 0 for an admissible gain K_adm and scale to Y = c • L.
  obtain ⟨K_adm, hK_adm⟩ := hadm
  rw [isAdmissibleCtrl_iff, isASMS_iff_exists_posDef_lyapunov] at hK_adm
  obtain ⟨L, hL, hΔL⟩ := hK_adm
  let ΔL : Matrix n n ℝ := L - stochLyapunovMap (A₁ + B₁ * K_adm) A₂ L
  let R : Matrix n n ℝ := Q + K_admᵀ * K_adm
  have hR_symm : R.IsSymm :=
    hQ.isHermitian.isSymm.add (posSemidef_transpose_mul_self K_adm).isHermitian.isSymm
  obtain ⟨μmin, _, hμmin, _, hΔL_bds⟩ := exists_quadratic_bounds_of_posDef hΔL
  let M : ℝ := ∑ r : n, ∑ s : n, |R r s|
  let c : ℝ := (M + 1) / μmin
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc_pos : 0 < c := div_pos (by linarith) hμmin
  have hLyap_dom : (c • ΔL - R).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg
      ((hΔL.isHermitian.isSymm.smul c).sub hR_symm) fun x ↦ ?_
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hc_eq : c * μmin = M + 1 := div_mul_cancel₀ (M + 1) hμmin.ne'
    have h2 : M * (x ⬝ᵥ x) ≤ c * (μmin * (x ⬝ᵥ x)) := by
      have hxx := dotProduct_self_nonneg x; nlinarith
    exact ((le_abs_self _).trans (abs_dotProduct_mulVec_le R x)).trans
      (h2.trans (mul_le_mul_of_nonneg_left (hΔL_bds x).1 hc_pos.le))
  let Y : Matrix n n ℝ := c • L
  have hY_pd : Y.PosDef := hL.smul hc_pos
  have hY_step :
      (Y - (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm)).PosSemidef := by
    have heq : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm =
        c • stochLyapunovMap (A₁ + B₁ * K_adm) A₂ L := by
      rw [stochClosedLoopOp_eq_stochLyapunovMap_of_isEmpty_m2, stochLyapunovMap_smul]
    rw [show Y - (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm) =
        c • ΔL - R by rw [heq]; dsimp [Y, ΔL, R]; rw [smul_sub]; abel]
    exact hLyap_dom
  -- Step 2: Prove P₂^(i) ≤ Y by induction using LQR gain optimality.
  refine ⟨Y, hY_pd.posSemidef, hY_pd.isHermitian.isSymm, fun i ↦ ?_⟩
  induction i with
  | zero => simpa using hY_pd.posSemidef
  | succ i ih =>
    set P₁i := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1
    set P₂i := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2
    set K₁i := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁i P₂i
    set K₂i := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁i P₂i
    have hsymm_i := isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ.isHermitian.isSymm γ i
    have hwd_i := isWellDefined_empty_m2 B₁ C₁ C₂ γ P₁i
      (posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ i)
    have hgain_i := gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm_i.1 hsymm_i.2 hwd_i
    have hquad_diff := stochClosedLoopOp_lqr_quad_diff A₁ A₂ B₁ C₁ C₂ hsymm_i.2
      (Ne.isUnit hwd_i.2.1.det_pos.ne') K₁i hgain_i.1.2 K_adm
    have h1 : ((stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm) -
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).2).PosSemidef := by
      rw [show (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).2 =
          stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i K₁i K₂i + Q + K₂iᵀ * K₂i from rfl,
        show (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm) -
          (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i K₁i K₂i + Q + K₂iᵀ * K₂i) =
          (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + K_admᵀ * K_adm) -
          (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i K₁i K₂i + K₂iᵀ * K₂i) by abel, hquad_diff]
      exact posSemidef_transpose_mul_mul (K_adm - K₂i) hwd_i.2.1.posSemidef
    have h2 : ((stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm) -
        (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm)).PosSemidef := by
      rw [show (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm) -
          (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm) =
          stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (Y - P₂i) 0 K_adm by rw [stochClosedLoopOp_sub]; abel]
      exact posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ ih 0 K_adm
    rw [show Y - (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).2 =
        (Y - (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm)) +
        ((stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Y 0 K_adm + Q + K_admᵀ * K_adm) -
          (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm)) +
        ((stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂i 0 K_adm + Q + K_admᵀ * K_adm) -
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)).2) by abel]
    exact (hY_step.add h2).add h1

/-- **Pure stochastic LQR coupled GARE convergence (`IsEmpty m₂`)**: when the external
disturbance space `m₂` is empty, exact observability of `(A₁, A₂; C)` and existence of an
admissible control gain `K₂` imply global well-definedness of `stochH2HInftyIter` and entrywise
convergence of `(P₁^{(i)}, K₁^{(i)}, P₂^{(i)}, K₂^{(i)})` to a stabilizing coupled GARE solution
with $P_1^* = -P_2^*$, proved unconditionally under standard Lean axioms. -/
theorem stochH2HInftyIter_tendsto_of_isEmpty_m2
    {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [IsEmpty m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (hobs : IsExactObservable A₁ A₂ C)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, IsAdmissibleCtrl A₁ A₂ B₁ K₂) :
    let P₁ : ℕ → Matrix n n ℝ := fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1
    let P₂ : ℕ → Matrix n n ℝ := fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
    let K₁ : ℕ → Matrix m₂ n ℝ := fun i ↦ gareGain1 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
    let K₂ : ℕ → Matrix m₁ n ℝ := fun i ↦ gareGain2 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
    (∀ i : ℕ, IsWellDefinedCoupledGARE B₁ C₁ C₂ γ (P₁ i) (P₂ i)) ∧
      ∃ P₁s : Matrix n n ℝ, ∃ K₁s : Matrix m₂ n ℝ, ∃ P₂s : Matrix n n ℝ, ∃ K₂s : Matrix m₁ n ℝ,
        P₁s = -P₂s ∧ IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
        Tendsto P₁ atTop (𝓝 P₁s) ∧ Tendsto P₂ atTop (𝓝 P₂s) ∧
        Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s) := by
  intro P₁ P₂ K₁ K₂
  have hQ : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  -- Step 1: Global well-definedness follows from unconditional P₂ ≥ 0 when m₂ is empty.
  refine ⟨fun i ↦ isWellDefined_empty_m2 B₁ C₁ C₂ γ (P₁ i)
    (posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ i), ?_⟩
  -- Step 2: Monotone Loewner convergence gives symmetric limits P₂s ≥ 0 and P₁s = -P₂s.
  have hmono : ∀ i : ℕ, (P₂ (i + 1) - P₂ i).PosSemidef := fun i ↦
    (stochH2HInftyIter_empty_m2_monotone A₁ A₂ B₁ C₁ C₂ hQ γ i).2.1
  obtain ⟨Y, _, hY_symm, hbdd⟩ := stochH2HInftyIter_bounded_of_isEmpty_m2 A₁ A₂ B₁ C₁ C₂ hQ γ hadm
  let P₂s : Matrix n n ℝ := loewnerLim P₂
  let P₁s : Matrix n n ℝ := -P₂s
  have hP₂_lim : Tendsto P₂ atTop (𝓝 P₂s) := tendsto_loewnerLim hmono hbdd
  have hP₁_eq : P₁ = fun i ↦ -P₂ i := funext fun i ↦
    (stochH2HInftyIter_empty_m2_monotone A₁ A₂ B₁ C₁ C₂ hQ γ i).1
  have hP₁_lim : Tendsto P₁ atTop (𝓝 P₁s) := by rw [hP₁_eq]; exact hP₂_lim.neg
  have hP₂s_symm : P₂s.IsSymm := isSymm_loewnerLim hY_symm hmono hbdd
  have hP₂s_psd : P₂s.PosSemidef := posSemidef_loewnerLim
    (posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ 0) hmono hbdd
  -- Step 3: Pass to the coupled GARE limit and deduce P₂s > 0, -P₁s > 0 from observability.
  let K₁s : Matrix m₂ n ℝ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
  let K₂s : Matrix m₁ n ℝ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
  obtain ⟨hK₁_lim, hK₂_lim, hcoupled, _, hP₂s_step⟩ :=
    coupledGARE_of_tendsto_iter A₁ A₂ B₁ C₁ C₂ C γ hP₁_lim hP₂_lim
      (isWellDefined_empty_m2 B₁ C₁ C₂ γ P₁s hP₂s_psd)
  have hP₂s_lyap : P₂s = stochLyapunovMap (A₁ + B₁ * K₂s) A₂ P₂s + (Cᵀ * C + K₂sᵀ * K₂s) := by
    conv_lhs => rw [hP₂s_step, stochClosedLoopOp_eq_stochLyapunovMap_of_isEmpty_m2]
    dsimp [K₂s]; abel
  have hP₂s_pd : P₂s.PosDef := posDef_of_lyap_eq_obs_add A₁ A₂ B₁ C K₂s hobs hP₂s_psd
    PosSemidef.zero (by simpa only [add_zero] using hP₂s_lyap)
  have hnegP₁s_pd : (-P₁s).PosDef := by simpa [P₁s] using hP₂s_pd
  -- Step 4: Deduce closed-loop ASMS from P₂s > 0 and exact observability.
  have hasms1 : IsASMS (A₁ + B₁ * K₂s) A₂ :=
    isASMS_of_lyap_eq_obs_add A₁ A₂ B₁ C K₂s hobs hP₂s_pd hP₂s_symm hP₂s_lyap
  have hasms2 : IsASMS (A₁ + B₁ * K₂s + C₁ * K₁s) (A₂ + C₂ * K₁s) := by
    have hC1 : C₁ = 0 := Subsingleton.elim _ _
    have hC2 : C₂ = 0 := Subsingleton.elim _ _
    simpa [hC1, hC2] using hasms1
  exact ⟨P₁s, K₁s, P₂s, K₂s, rfl, ⟨hcoupled, hnegP₁s_pd, hP₂s_pd, hasms1, hasms2⟩,
    hP₁_lim, hP₂_lim, hK₁_lim, hK₂_lim⟩

end PureStochasticLQR

/-! ### Section 2: General coupled $H_2/H_\infty$ limit theorem (`m₂` arbitrary) -/

section GeneralLimitTheorem

/-- **General coupled $H_2/H_\infty$ limit theorem**: for arbitrary disturbance dimension `m₂`,
if `(A₁, A₂; C)` is exactly observable and the zero-initialized coupled recursion converges
entrywise to a well-defined pair `(P₁*, P₂*)` whose control gain `K₂*` is admissible and whose
coupled closed loop is ASMS, then the gain sequences converge entrywise and `(P₁*, K₁*, P₂*, K₂*)`
is a stabilizing coupled GARE solution under standard Lean axioms. -/
theorem isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter
    {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (hobs : IsExactObservable A₁ A₂ C)
    {P₁s P₂s : Matrix n n ℝ}
    (hP₁ : Tendsto (fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1) atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2) atTop (𝓝 P₂s))
    (hwd : IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁s P₂s)
    (hadm : IsAdmissibleCtrl A₁ A₂ B₁ (gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s))
    (hcl : IsASMS
      (A₁ + B₁ * gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s +
        C₁ * gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)
      (A₂ + C₂ * gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)) :
    let K₁ : ℕ → Matrix m₂ n ℝ :=
      fun i ↦ gareGain1 A₁ A₂ B₁ C₁ C₂ γ
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
    let K₂ : ℕ → Matrix m₁ n ℝ :=
      fun i ↦ gareGain2 A₁ A₂ B₁ C₁ C₂ γ
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1
        (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
    let K₁s := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    let K₂s := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s) ∧
      IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s := by
  intro K₁ K₂ K₁s K₂s
  -- Step 1: Pass symmetry, feedback gains, and the coupled GARE identity to the limit.
  have hQ_symm : (Cᵀ * C).IsSymm := (posSemidef_transpose_mul_self C).isHermitian.isSymm
  have hP₁s_symm : P₁s.IsSymm :=
    isSymm_of_tendsto_isSymm hP₁ fun i ↦ (isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i).1
  have hP₂s_symm : P₂s.IsSymm :=
    isSymm_of_tendsto_isSymm hP₂ fun i ↦ (isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i).2
  obtain ⟨hK₁_lim, hK₂_lim, hcoupled, hP₁s_step, _⟩ :=
    coupledGARE_of_tendsto_iter A₁ A₂ B₁ C₁ C₂ C γ hP₁ hP₂ hwd
  refine ⟨hK₁_lim, hK₂_lim, ?_⟩
  -- Step 2: Rewrite -P₁s as a discrete stochastic Lyapunov fixed point with nonnegative RHS.
  have hgain_s := gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hP₁s_symm hP₂s_symm hwd
  have hric_s := stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ
    hP₁s_symm hP₂s_symm hgain_s.1.1 hgain_s.1.2
    (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne')
  let T₁ : Matrix n n ℝ → Matrix n n ℝ := stochLyapunovMap (A₁ + B₁ * K₂s) A₂
  let Δ₁s := gareDelta1 C₁ C₂ γ P₁s
  let R₁ : Matrix n n ℝ := Cᵀ * C + K₂sᵀ * K₂s + K₁sᵀ * Δ₁s * K₁s
  have hR₁_psd : R₁.PosSemidef :=
    ((posSemidef_transpose_mul_self C).add (posSemidef_transpose_mul_self K₂s)).add
      (posSemidef_transpose_mul_mul K₁s hwd.1.posSemidef)
  have hnegP₁s_step : -P₁s = T₁ (-P₁s) + R₁ := by
    have h1 : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - Cᵀ * C - K₂sᵀ * K₂s +
        (γ ^ 2) • (K₁sᵀ * K₁s) = T₁ P₁s - Cᵀ * C - K₂sᵀ * K₂s - K₁sᵀ * Δ₁s * K₁s := by
      simpa [T₁, stochLyapunovMap_def, Δ₁s] using hric_s.1
    rw [show T₁ (-P₁s) = -T₁ P₁s by
      simp only [T₁, stochLyapunovMap_def, Matrix.mul_neg, Matrix.neg_mul]; abel,
      show -P₁s = -(T₁ P₁s - Cᵀ * C - K₂sᵀ * K₂s - K₁sᵀ * Δ₁s * K₁s) by rw [← h1, ← hP₁s_step]]
    dsimp [R₁]; abel
  -- Step 3: Admissibility gives T₁^[N](-P₁s) → 0, whence -P₁s ≥ 0 and then -P₁s > 0, P₂s > 0.
  have hadm' : IsASMS (A₁ + B₁ * K₂s) A₂ := hadm
  have hT₁_lim : Tendsto (fun N : ℕ ↦ T₁^[N] (-P₁s)) atTop (𝓝 0) :=
    tendsto_iterate_stochLyapunovMap_of_isASMS hadm' hP₁s_symm.neg
  have hnegP₁s_psd : (-P₁s).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg hP₁s_symm.neg fun x ↦ ?_
    have hid : ∀ N : ℕ, (∑ k ∈ Finset.range N, x ⬝ᵥ (T₁^[k] R₁ *ᵥ x)) =
        x ⬝ᵥ ((-P₁s) *ᵥ x) - x ⬝ᵥ (T₁^[N] (-P₁s) *ᵥ x) := fun N ↦ by
      rw [← dotProduct_sum, ← sum_mulVec,
        sum_range_iterate_stochLyapunovMap (A₁ + B₁ * K₂s) A₂ hnegP₁s_step N,
        sub_mulVec, dotProduct_sub]
    have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, x ⬝ᵥ (T₁^[k] R₁ *ᵥ x))
        atTop (𝓝 (x ⬝ᵥ ((-P₁s) *ᵥ x))) :=
      (((tendsto_const_nhds (x := x ⬝ᵥ ((-P₁s) *ᵥ x))).sub
        (by simpa using tendsto_dotProduct_mulVec_of_tendsto hT₁_lim x)).congr
        fun N ↦ (hid N).symm).trans (by simp)
    exact ge_of_tendsto hlim (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦
      posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap _ _ hR₁_psd k) x)
  have hnegP₁s_pd : (-P₁s).PosDef := posDef_of_lyap_eq_obs_add A₁ A₂ B₁ C K₂s hobs hnegP₁s_psd
    (posSemidef_transpose_mul_mul K₁s hwd.1.posSemidef) (by simpa [R₁] using hnegP₁s_step)
  have hP₂s_sub : (P₂s - (-P₁s)).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_nonneg (hP₂s_symm.sub hP₁s_symm.neg) fun x ↦ ?_
    have hge : 0 ≤ x ⬝ᵥ ((P₁s + P₂s) *ᵥ x) :=
      ge_of_tendsto (tendsto_dotProduct_mulVec_of_tendsto (hP₁.add hP₂) x)
        (Eventually.of_forall fun i ↦
          posSemidef_quad_nonneg (posSemidef_stochH2HInftyIter_add A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) x)
    simpa [sub_neg_eq_add, add_comm] using hge
  exact ⟨hcoupled, hnegP₁s_pd, posDef_of_posDef_of_posSemidef_sub hnegP₁s_pd hP₂s_sub, hadm', hcl⟩

end GeneralLimitTheorem

end PaperLib.Matrix
