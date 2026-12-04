module

public import PaperLib.Geometry.MetricMagnitude.Compact

import PaperLib.Geometry.MetricMagnitude.HeineBorel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Finite-Dimensional $L_1$ Magnitude Bound and One-Point Property

This module proves unconditionally (under standard Lean axioms) that every compact subset of a
finite-dimensional real linear subspace of $L_1(\Omega, \mu)$ has finite magnitude at every
nonnegative scale and (when nonempty) satisfies the one-point property (Leinster--Meckes 2023,
Theorem 3.1).

The proof proceeds in three stages:
1. Matrix magnitude comparison and submultiplicativity for positive definite real matrices
   (pullback and principal submatrix monotonicity, Kronecker multiplicativity, and Hadamard
   submultiplicativity via the Schur product theorem);
2. An explicit upper bound
   $\mathrm{mag}(Z) \le \prod_{k} \bigl(1 + c_k (b_k - a_k) / 2\bigr)
   \le \exp\bigl(\tfrac{1}{2} \sum_k c_k (b_k - a_k)\bigr)$
   for positive definite weighted $\ell_1$ similarity matrices, proved by factoring $Z$ as a limit
   of Hadamard products of regularized 1D positive definite kernels;
3. Simple-function approximation of a basis of any finite-dimensional subspace $W \le L_1(\mu)$,
   which approximates the similarity matrix on any finite subset $F \subseteq K$ by positive
   definite weighted $\ell_1$ similarity matrices with uniformly bounded total variation, yielding
   $\mathrm{mag}_t(F) \le \exp(t C / 2)$ for all $t \ge 0$ and finite $F \subseteq K$.

## Main declarations

* `Metric.matrix_magnitude_nonneg_of_posDef`, `Metric.matrix_magnitude_le_of_submatrix_le`,
  `Metric.matrix_magnitude_le_of_posDef_le`, `Metric.matrix_magnitude_submatrix_le`,
  `Metric.matrix_magnitude_kronecker`, `Metric.matrix_magnitude_hadamard_le_mul`: matrix magnitude
  comparison and submultiplicativity for positive definite real matrices.
* `Metric.matrix_magnitude_weighted_l1_le_prod`, `Metric.matrix_magnitude_weighted_l1_le_exp`:
  product and exponential upper bounds for positive definite weighted $\ell_1$ similarity matrices.
* `Metric.exists_const_finiteMagAt_le_exp_of_isCompact_finiteDim_lp_one`: uniform exponential
  bound $\mathrm{mag}_t(F) \le \exp(t C / 2)$ for finite subsets of a compact subset of a
  finite-dimensional subspace of $L_1(\Omega, \mu)$.
* `Metric.hasFiniteMagAt_and_onePointProperty_finiteDim_lp_one`: every compact subset of a
  finite-dimensional subspace $W \le L_1(\Omega, \mu)$ has finite magnitude at every scale
  $t \ge 0$ and (when nonempty) satisfies the one-point property.
-/

@[expose] public section

open Filter Set PaperLib
open scoped ENNReal Matrix Topology

namespace Metric

/-! ### Positive definite matrix magnitude comparison and submultiplicativity -/

section MatrixComparison

/-- For any positive definite real matrix `A`, `0 ≤ A.magnitude`. -/
theorem matrix_magnitude_nonneg_of_posDef {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} (hA : A.PosDef) : 0 ≤ A.magnitude := by
  classical
  let wA : α → ℝ := A⁻¹ *ᵥ 1
  have hwA : A.IsWeighting wA := Matrix.isWeighting_inv_mulVec_one hA.isUnit
  have hmagA : A.magnitude = ∑ i : α, wA i := hwA.magnitude_eq_sum hA.hasMagnitude
  have hnn : 0 ≤ star wA ⬝ᵥ (A *ᵥ wA) := hA.posSemidef.dotProduct_mulVec_nonneg wA
  rw [(Matrix.isWeighting_iff A wA).mp hwA] at hnn
  simpa [hmagA, dotProduct] using hnn

/-- Kronecker product of positive definite real matrices has multiplicative magnitude. -/
theorem matrix_magnitude_kronecker {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerMap (· * ·) A B).magnitude = A.magnitude * B.magnitude := by
  classical
  let wA : α → ℝ := A⁻¹ *ᵥ 1
  let wB : β → ℝ := B⁻¹ *ᵥ 1
  have hwA : A.IsWeighting wA := Matrix.isWeighting_inv_mulVec_one hA.isUnit
  have hwB : B.IsWeighting wB := Matrix.isWeighting_inv_mulVec_one hB.isUnit
  let w : α × β → ℝ := fun p ↦ wA p.1 * wB p.2
  have hw : (Matrix.kroneckerMap (· * ·) A B).IsWeighting w := by
    rw [Matrix.isWeighting_iff_sum]
    intro ⟨a, b⟩
    have hrowA : ∑ a' : α, A a a' * wA a' = 1 := (Matrix.isWeighting_iff_sum A wA).mp hwA a
    have hrowB : ∑ b' : β, B b b' * wB b' = 1 := (Matrix.isWeighting_iff_sum B wB).mp hwB b
    rw [Fintype.sum_prod_type]
    calc ∑ a' : α, ∑ b' : β, A a a' * B b b' * (wA a' * wB b')
        = ∑ a' : α, (A a a' * wA a') * ∑ b' : β, B b b' * wB b' := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b' _ ↦ by ring
      _ = ∑ a' : α, A a a' * wA a' := by simp [hrowB]
      _ = 1 := hrowA
  have hKpd : (Matrix.kroneckerMap (· * ·) A B).PosDef := hA.kronecker hB
  rw [hw.magnitude_eq_sum hKpd.hasMagnitude, hwA.magnitude_eq_sum hA.hasMagnitude,
    hwB.magnitude_eq_sum hB.hasMagnitude, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

/-- Pushforward of a weighting `w` along `f : ι → β`, summing over fibers. -/
private lemma sum_pushforward_mul {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → β) (w : ι → ℝ) (g : β → ℝ) :
    (∑ b : β, (∑ i : ι, if f i = b then w i else 0) * g b) = ∑ i : ι, w i * g (f i) := by
  calc ∑ b : β, (∑ i : ι, if f i = b then w i else 0) * g b
      = ∑ b : β, ∑ i : ι, (if f i = b then w i * g b else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ i : ι, ∑ b : β, (if f i = b then w i * g b else 0) := Finset.sum_comm
    _ = ∑ i : ι, w i * g (f i) := by simp

/-- Pullback comparison for positive definite matrices: if `A : Matrix β β ℝ` and
`M : Matrix ι ι ℝ` are positive definite and `M - A.submatrix f f` is positive semidefinite for a
map `f : ι → β`, then `M.magnitude ≤ A.magnitude`. -/
theorem matrix_magnitude_le_of_submatrix_le {ι β : Type*} [Fintype ι] [Fintype β]
    {A : Matrix β β ℝ} (hA : A.PosDef) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (f : ι → β) (hdiff : (M - A.submatrix f f).PosSemidef) :
    M.magnitude ≤ A.magnitude := by
  classical
  let wA : β → ℝ := A⁻¹ *ᵥ 1
  let wM : ι → ℝ := M⁻¹ *ᵥ 1
  have hwA : A.IsWeighting wA := Matrix.isWeighting_inv_mulVec_one hA.isUnit
  have hwM : M.IsWeighting wM := Matrix.isWeighting_inv_mulVec_one hM.isUnit
  have hAwA_eq : A *ᵥ wA = 1 := (Matrix.isWeighting_iff A wA).mp hwA
  have hMwM_eq : M *ᵥ wM = 1 := (Matrix.isWeighting_iff M wM).mp hwM
  let v : β → ℝ := fun b ↦ ∑ i : ι, if f i = b then wM i else 0
  have hv_sum : ∀ g : β → ℝ, (∑ b : β, v b * g b) = ∑ i : ι, wM i * g (f i) :=
    sum_pushforward_mul f wM
  have hv_sum' : ∀ g : β → ℝ, (∑ b : β, g b * v b) = ∑ i : ι, g (f i) * wM i := fun g ↦ by
    simpa only [mul_comm] using hv_sum g
  have hv_AwA : star v ⬝ᵥ (A *ᵥ wA) = M.magnitude := by
    rw [hAwA_eq, hwM.magnitude_eq_sum hM.hasMagnitude]
    change ∑ b : β, v b * 1 = ∑ i : ι, wM i
    simpa only [mul_one] using hv_sum (fun _ ↦ 1)
  have hwA_Av : star wA ⬝ᵥ (A *ᵥ v) = M.magnitude := by
    have hsym : Aᵀ = A := hA.isHermitian
    calc star wA ⬝ᵥ (A *ᵥ v)
        = (wA ᵥ* A) ⬝ᵥ v := by simp [Matrix.dotProduct_mulVec]
      _ = (Aᵀ *ᵥ wA) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ wA) ⬝ᵥ v := by rw [hsym]
      _ = (1 : β → ℝ) ⬝ᵥ v := by rw [hAwA_eq]
      _ = ∑ b : β, 1 * v b := rfl
      _ = ∑ i : ι, 1 * wM i := hv_sum' (fun _ ↦ 1)
      _ = M.magnitude := by simp [hwM.magnitude_eq_sum hM.hasMagnitude]
  have hv_Av_eq : star v ⬝ᵥ (A *ᵥ v) = star wM ⬝ᵥ ((A.submatrix f f) *ᵥ wM) := by
    change ∑ b : β, v b * (∑ b' : β, A b b' * v b') =
      ∑ i : ι, wM i * (∑ j : ι, A (f i) (f j) * wM j)
    rw [hv_sum (fun b ↦ ∑ b' : β, A b b' * v b')]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv_sum' (fun b' ↦ A (f i) b')]
  have hv_Av_le : star v ⬝ᵥ (A *ᵥ v) ≤ M.magnitude := by
    rw [hv_Av_eq]
    have hM_val : star wM ⬝ᵥ (M *ᵥ wM) = M.magnitude := by
      rw [hMwM_eq, hwM.magnitude_eq_sum hM.hasMagnitude]
      simp [dotProduct]
    have hnn := hdiff.dotProduct_mulVec_nonneg wM
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
    linarith
  have hwA_AwA : star wA ⬝ᵥ (A *ᵥ wA) = A.magnitude := by
    rw [hAwA_eq, hwA.magnitude_eq_sum hA.hasMagnitude]
    simp [dotProduct]
  have hnn : 0 ≤ star (wA - v) ⬝ᵥ (A *ᵥ (wA - v)) :=
    hA.posSemidef.dotProduct_mulVec_nonneg (wA - v)
  rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hwA_AwA, hwA_Av, hv_AwA] at hnn
  linarith

/-- If `A` and `B` are positive definite real matrices with `(B - A).PosSemidef`, then
`B.magnitude ≤ A.magnitude`. -/
theorem matrix_magnitude_le_of_posDef_le {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    B.magnitude ≤ A.magnitude :=
  matrix_magnitude_le_of_submatrix_le hA hB id (by simpa using hAB)

/-- Principal submatrix monotonicity of magnitude for positive definite real matrices: if
`e : β → α` is injective and `A` is positive definite, then
`(A.submatrix e e).magnitude ≤ A.magnitude`. -/
theorem matrix_magnitude_submatrix_le {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} (hA : A.PosDef) {e : β → α} (he : Function.Injective e) :
    (A.submatrix e e).magnitude ≤ A.magnitude :=
  matrix_magnitude_le_of_submatrix_le hA (hA.submatrix he) e (by simp [Matrix.PosSemidef.zero])

/-- Hadamard product submultiplicativity of magnitude for positive definite real matrices:
if `A` and `B` are positive definite, then `(A ⊙ B).magnitude ≤ A.magnitude * B.magnitude`. -/
theorem matrix_magnitude_hadamard_le_mul {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.hadamard A B).magnitude ≤ A.magnitude * B.magnitude := by
  have hdiag : Matrix.hadamard A B =
      (Matrix.kroneckerMap (· * ·) A B).submatrix (fun i : α ↦ (i, i)) (fun i : α ↦ (i, i)) := by
    ext i j
    simp [Matrix.hadamard_apply]
  rw [hdiag, ← matrix_magnitude_kronecker hA hB]
  exact matrix_magnitude_submatrix_le (hA.kronecker hB) fun i j h ↦ (Prod.mk.inj h).1

/-- Pullback of a positive definite matrix along any (not necessarily injective) map `f : ι → β`
has regularized magnitude bounded by the target positive definite matrix's magnitude:
for `ε > 0`, `(A.submatrix f f + ε • 1).magnitude ≤ A.magnitude`. -/
private lemma matrix_magnitude_submatrix_add_smul_one_le {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq ι] {A : Matrix β β ℝ} (hA : A.PosDef) (f : ι → β) {ε : ℝ} (hε : 0 < ε) :
    (A.submatrix f f + ε • (1 : Matrix ι ι ℝ)).magnitude ≤ A.magnitude := by
  have hI_pd : (ε • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hε
  have hM_pd : (A.submatrix f f + ε • (1 : Matrix ι ι ℝ)).PosDef := by
    rw [add_comm]
    exact hI_pd.add_posSemidef (hA.posSemidef.submatrix f)
  refine matrix_magnitude_le_of_submatrix_le hA hM_pd f ?_
  simpa using hI_pd.posSemidef

/-- `Matrix.magnitude` is continuous at every positive definite real matrix. -/
private lemma continuousAt_matrix_magnitude_of_posDef {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosDef) : ContinuousAt Matrix.magnitude Z := by
  classical
  have hopen : IsOpen {A : Matrix ι ι ℝ | IsUnit A} := by
    have : {A : Matrix ι ι ℝ | IsUnit A} = (Matrix.det : Matrix ι ι ℝ → ℝ) ⁻¹' {0}ᶜ := by
      ext A; simp [Matrix.isUnit_iff_isUnit_det]
    rw [this]
    exact isOpen_compl_singleton.preimage continuous_id.matrix_det
  exact Matrix.continuousOn_magnitude_isUnit.continuousAt (hopen.mem_nhds hZ.isUnit)

end MatrixComparison

/-! ### 1D and weighted finite $\ell_1$-product magnitude bounds -/

section WeightedL1Bound

/-- Finite magnitude bound for subsets of a real interval `[a, b]` at any scale `c ≥ 0`. -/
private lemma finiteMagAt_subset_Icc_le {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) : finiteMagAt S c ≤ 1 + c * (b - a) / 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [finiteMagAt_empty]
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    linarith [show 0 ≤ c * (b - a) / 2 by positivity]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hSne.card_pos.ne'
    let y : Fin (m + 1) → ℝ := S.orderEmbOfFin hm
    have hy : StrictMono y := (S.orderEmbOfFin hm).strictMono
    have himg : Finset.image y Finset.univ = S := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem S hm k, fun hr ↦ ?_⟩
      have : r ∈ Set.range y := by rw [Finset.range_orderEmbOfFin]; exact hr
      exact this
    have hform : finiteMagAt S c = 1 + ∑ k : Fin m,
        Real.tanh (c * (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) / 2) := by
      rw [← himg, finiteMagAt_image_strictMono_real (Nat.succ_pos m) hy c]
      rfl
    have hle_tanh : ∑ k : Fin m,
          Real.tanh (c * (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) / 2) ≤
        ∑ k : Fin m, c * (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) / 2 := by
      refine Finset.sum_le_sum fun k _ ↦ Real.tanh_le_self ?_
      have hdiff : 0 ≤ y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩ :=
        sub_nonneg.mpr (hy (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))).le
      positivity
    have hsum_adj : ∀ (p : ℕ) (z : Fin (p + 1) → ℝ),
        ∑ k : Fin p, (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) =
          z ⟨p, Nat.lt_succ_self p⟩ - z ⟨0, Nat.succ_pos p⟩ := by
      intro p
      induction p with
      | zero => intro z; simp
      | succ q ih =>
        intro z
        rw [Fin.sum_univ_castSucc]
        have hstep := ih (fun j : Fin (q + 1) ↦ z ⟨j.1, by omega⟩)
        have heq : ∑ k : Fin q, (z ⟨(k.castSucc : Fin (q + 1)).1 + 1, by omega⟩ -
              z ⟨(k.castSucc : Fin (q + 1)).1, by omega⟩) =
            ∑ k : Fin q, (z ⟨k.1 + 1, by omega⟩ - z ⟨k.1, by omega⟩) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_castSucc]
        rw [heq, hstep]
        simp only [Fin.val_last]
        ring
    have htele : ∑ k : Fin m, c * (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) / 2 =
        c * (y ⟨m, Nat.lt_succ_self m⟩ - y ⟨0, Nat.succ_pos m⟩) / 2 := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_adj m y]
    have ha0 : a ≤ y ⟨0, Nat.succ_pos m⟩ :=
      (hS (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem S hm ⟨0, Nat.succ_pos m⟩))).1
    have hbm : y ⟨m, Nat.lt_succ_self m⟩ ≤ b :=
      (hS (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem S hm ⟨m, Nat.lt_succ_self m⟩))).2
    have hmul_le : c * (y ⟨m, Nat.lt_succ_self m⟩ - y ⟨0, Nat.succ_pos m⟩) / 2 ≤
        c * (b - a) / 2 := by
      have := mul_le_mul_of_nonneg_left (show y ⟨m, Nat.lt_succ_self m⟩ -
        y ⟨0, Nat.succ_pos m⟩ ≤ b - a by linarith) hc
      linarith
    linarith [hform, hle_tanh, htele, hmul_le]

/-- For any finite type `ι`, any map `x : ι → ℝ` taking values in `[a, b]` (`a ≤ b`), any
`c ≥ 0`, and any `ε > 0`, the regularized 1D similarity matrix
`K i j = exp (-c * |x i - x j|) + ε * δ_{i,j}` is positive definite with magnitude at most
`1 + c * (b - a) / 2`. -/
private lemma oneDim_regularized_posDef_and_mag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {a b c ε : ℝ} (hab : a ≤ b) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hc : 0 ≤ c) (hε : 0 < ε) :
    let K : Matrix ι ι ℝ :=
      Matrix.of (fun i j ↦ Real.exp (-c * |x i - x j|)) + ε • (1 : Matrix ι ι ℝ)
    K.PosDef ∧ K.magnitude ≤ 1 + c * (b - a) / 2 := by
  intro K
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    have hA : A.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; rfl, fun v hv ↦ ?_⟩
      have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun u ↦ by cases u; exact h)
      have hval : star v ⬝ᵥ (A *ᵥ v) = v () * v () := by simp [dotProduct, Matrix.mulVec, A]
      rw [hval]
      exact mul_self_pos.mpr hv0
    have hsub : Matrix.of (fun i j : ι ↦ Real.exp (-0 * |x i - x j|)) =
        A.submatrix (fun _ : ι ↦ ()) (fun _ : ι ↦ ()) := by ext i j; simp [A]
    have hA_mag : A.magnitude = 1 := by
      have hw : A.IsWeighting (fun _ ↦ 1) := by rw [Matrix.isWeighting_iff_sum]; intro; simp [A]
      rw [hw.magnitude_eq_sum hA.hasMagnitude]; simp
    have hK_eq : K = A.submatrix (fun _ : ι ↦ ()) (fun _ : ι ↦ ()) + ε • (1 : Matrix ι ι ℝ) := by
      dsimp only [K]; rw [hsub]
    have hK_pd : K.PosDef := by
      rw [hK_eq, add_comm]
      exact (Matrix.PosDef.one.smul hε).add_posSemidef (hA.posSemidef.submatrix _)
    refine ⟨hK_pd, ?_⟩
    rw [hK_eq]
    have hle := matrix_magnitude_submatrix_add_smul_one_le hA (fun _ : ι ↦ ()) hε
    rw [hA_mag] at hle
    simpa using hle
  · let S : Finset ℝ := Finset.univ.image x
    let f : ι → ↥S := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
    let A : Matrix ↥S ↥S ℝ := MagnitudeHomology.similarityMatrix (↥S) (Real.exp (-c))
    have hA : A.PosDef := isPosDefAt_real hc_pos S
    have hsub : Matrix.of (fun i j : ι ↦ Real.exp (-c * |x i - x j|)) = A.submatrix f f := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, A,
        MagnitudeHomology.similarityMatrix_apply, Subtype.dist_eq, f, Real.dist_eq]
      rw [Real.rpow_def_of_pos (Real.exp_pos (-c)), Real.log_exp]
    have hK_eq : K = A.submatrix f f + ε • (1 : Matrix ι ι ℝ) := by dsimp only [K]; rw [hsub]
    have hS_sub : (S : Set ℝ) ⊆ Set.Icc a b := fun r hr ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      exact hx i
    have hK_pd : K.PosDef := by
      rw [hK_eq, add_comm]
      exact (Matrix.PosDef.one.smul hε).add_posSemidef (hA.posSemidef.submatrix f)
    refine ⟨hK_pd, ?_⟩
    rw [hK_eq]
    exact (matrix_magnitude_submatrix_add_smul_one_le hA f hε).trans
      (finiteMagAt_subset_Icc_le hab hc_pos.le hS_sub)

/-- Iterated Hadamard product magnitude bound for `n ≥ 1` positive definite real matrices. -/
private lemma hadamard_fin_mag_le_prod {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ), 0 < n → ∀ (K : Fin n → Matrix ι ι ℝ), (∀ k, (K k).PosDef) →
      ∀ (B : Fin n → ℝ), (∀ k, (K k).magnitude ≤ B k) →
      (Matrix.of fun i j : ι ↦ ∏ k : Fin n, K k i j).PosDef ∧
      (Matrix.of fun i j : ι ↦ ∏ k : Fin n, K k i j).magnitude ≤ ∏ k : Fin n, B k := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    intro _ K hK B hB
    rcases m with _ | m'
    · have heq : Matrix.of (fun i j : ι ↦ ∏ k : Fin 1, K k i j) = K 0 := by
        ext i j; simp
      rw [heq, Fin.prod_univ_one]
      exact ⟨hK 0, hB 0⟩
    · let K' : Fin (m' + 1) → Matrix ι ι ℝ := fun k ↦ K k.castSucc
      let B' : Fin (m' + 1) → ℝ := fun k ↦ B k.castSucc
      obtain ⟨hpd', hmag'⟩ := ih (Nat.succ_pos m') K' (fun k ↦ hK k.castSucc) B'
        (fun k ↦ hB k.castSucc)
      let M' : Matrix ι ι ℝ := Matrix.of fun i j : ι ↦ ∏ k : Fin (m' + 1), K' k i j
      have heq : Matrix.of (fun i j : ι ↦ ∏ k : Fin (m' + 2), K k i j) =
          Matrix.hadamard M' (K (Fin.last (m' + 1))) := by
        ext i j
        simp [Matrix.hadamard_apply, Fin.prod_univ_castSucc, K', M']
      rw [heq, Fin.prod_univ_castSucc]
      have hpd : (Matrix.hadamard M' (K (Fin.last (m' + 1)))).PosDef :=
        hpd'.hadamard (hK (Fin.last (m' + 1)))
      have hnnM' : 0 ≤ M'.magnitude := matrix_magnitude_nonneg_of_posDef hpd'
      have hnnLast : 0 ≤ (K (Fin.last (m' + 1))).magnitude :=
        matrix_magnitude_nonneg_of_posDef (hK (Fin.last (m' + 1)))
      have hB'_nn : 0 ≤ ∏ k : Fin (m' + 1), B' k := hnnM'.trans hmag'
      refine ⟨hpd, ?_⟩
      calc (Matrix.hadamard M' (K (Fin.last (m' + 1)))).magnitude
          ≤ M'.magnitude * (K (Fin.last (m' + 1))).magnitude :=
            matrix_magnitude_hadamard_le_mul hpd' (hK (Fin.last (m' + 1)))
        _ ≤ (∏ k : Fin (m' + 1), B' k) * B (Fin.last (m' + 1)) :=
            mul_le_mul hmag' (hB (Fin.last (m' + 1))) hnnLast hB'_nn

/-- **Weighted finite $\ell_1$-product magnitude bound**: for any finite index type `ι`, any
positive definite matrix `Z : Matrix ι ι ℝ` given by
`Z i j = exp (-∑ k : Fin n, c k * |x k i - x k j|)` with `c k ≥ 0` and `x k i ∈ [a k, b k]`,
we have `Z.magnitude ≤ ∏ k : Fin n, (1 + c k * (b k - a k) / 2)`. -/
theorem matrix_magnitude_weighted_l1_le_prod {ι : Type*} [Fintype ι]
    {n : ℕ} (x : Fin n → ι → ℝ) (c a b : Fin n → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hab : ∀ k, a k ≤ b k)
    (hx : ∀ k i, x k i ∈ Set.Icc (a k) (b k))
    (hZ_pd : (Matrix.of fun i j : ι ↦ Real.exp (-∑ k : Fin n, c k * |x k i - x k j|)).PosDef) :
    (Matrix.of fun i j : ι ↦ Real.exp (-∑ k : Fin n, c k * |x k i - x k j|)).magnitude ≤
      ∏ k : Fin n, (1 + c k * (b k - a k) / 2) := by
  classical
  let Z : Matrix ι ι ℝ :=
    Matrix.of fun i j : ι ↦ Real.exp (-∑ k : Fin n, c k * |x k i - x k j|)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hZ_one : Z = Matrix.of fun _ _ : ι ↦ (1 : ℝ) := by ext i j; simp [Z]
    have hprod : (∏ k : Fin 0, (1 + c k * (b k - a k) / 2)) = 1 := by simp
    rw [hprod]
    rcases isEmpty_or_nonempty ι with hEmpty | hNe
    · simp [Matrix.magnitude_of_isEmpty]
    · obtain ⟨i₀⟩ := hNe
      have hsub : Subsingleton ι := by
        refine ⟨fun i j ↦ ?_⟩
        by_contra hij
        let v : ι → ℝ := fun u ↦ if u = i then 1 else if u = j then -1 else 0
        have hv : v ≠ 0 := fun h ↦ by have hi := congrFun h i; simp [v] at hi
        have hpos := hZ_pd.dotProduct_mulVec_pos hv
        have hsum_v : ∑ u : ι, v u = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))]
          · rw [Finset.sum_pair hij]; have hji : j ≠ i := Ne.symm hij; simp [v, hji]
          · intro u _ hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [v, hu.1, hu.2]
        have hquad : star v ⬝ᵥ (Z *ᵥ v) = 0 := by
          rw [hZ_one]
          change ∑ u : ι, v u * (∑ u' : ι, 1 * v u') = 0
          simp_rw [one_mul, hsum_v, mul_zero, Finset.sum_const_zero]
        linarith
      have huniv : (Finset.univ : Finset ι) = {i₀} := by ext u; simp [Subsingleton.elim u i₀]
      have hw : Z.IsWeighting (fun _ ↦ 1) := by
        rw [Matrix.isWeighting_iff_sum]
        intro _; rw [hZ_one, huniv, Finset.sum_singleton]; simp
      rw [hw.magnitude_eq_sum hZ_pd.hasMagnitude, huniv, Finset.sum_singleton]
  · let K : ℝ → Fin n → Matrix ι ι ℝ := fun ε k ↦
      Matrix.of (fun i j ↦ Real.exp (-c k * |x k i - x k j|)) + ε • (1 : Matrix ι ι ℝ)
    let M : ℝ → Matrix ι ι ℝ := fun ε ↦ Matrix.of fun i j : ι ↦ ∏ k : Fin n, K ε k i j
    have hM_bound : ∀ ε : ℝ, 0 < ε →
        (M ε).PosDef ∧ (M ε).magnitude ≤ ∏ k : Fin n, (1 + c k * (b k - a k) / 2) := fun ε hε ↦ by
      have hK := fun k ↦ oneDim_regularized_posDef_and_mag_le (x k) (hab k) (hx k) (hc k) hε
      exact hadamard_fin_mag_le_prod n hn_pos (K ε) (fun k ↦ (hK k).1)
        (fun k ↦ 1 + c k * (b k - a k) / 2) (fun k ↦ (hK k).2)
    have hM_zero : M 0 = Z := by
      ext i j
      simp only [M, Z, K, Matrix.of_apply, Matrix.add_apply, zero_smul, Matrix.zero_apply,
        add_zero, ← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]
    have hM_cont : Continuous M := by
      refine continuous_matrix fun i j ↦ ?_
      change Continuous fun ε : ℝ ↦ ∏ k : Fin n, K ε k i j
      refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
      change Continuous fun ε : ℝ ↦
        Real.exp (-c k * |x k i - x k j|) + ε * (1 : Matrix ι ι ℝ) i j
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hM_tendsto : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 Z) := by
      rw [← hM_zero]
      exact (hM_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmag_tendsto : Tendsto (fun ε : ℝ ↦ (M ε).magnitude) (𝓝[>] (0 : ℝ)) (𝓝 Z.magnitude) :=
      (continuousAt_matrix_magnitude_of_posDef hZ_pd).tendsto.comp hM_tendsto
    refine le_of_tendsto hmag_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hM_bound ε (Set.mem_Ioi.mp hε)).2

/-- Exponential form of the weighted $\ell_1$-product magnitude bound: using `1 + u ≤ exp u`,
`Z.magnitude ≤ exp (∑ k, c k * (b k - a k) / 2)`. -/
theorem matrix_magnitude_weighted_l1_le_exp {ι : Type*} [Fintype ι]
    {n : ℕ} (x : Fin n → ι → ℝ) (c a b : Fin n → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hab : ∀ k, a k ≤ b k)
    (hx : ∀ k i, x k i ∈ Set.Icc (a k) (b k))
    (hZ_pd : (Matrix.of fun i j : ι ↦ Real.exp (-∑ k : Fin n, c k * |x k i - x k j|)).PosDef) :
    (Matrix.of fun i j : ι ↦ Real.exp (-∑ k : Fin n, c k * |x k i - x k j|)).magnitude ≤
      Real.exp (∑ k : Fin n, c k * (b k - a k) / 2) := by
  refine (matrix_magnitude_weighted_l1_le_prod x c a b hc hab hx hZ_pd).trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have : 0 ≤ b k - a k := sub_nonneg.mpr (hab k)
    have : 0 ≤ c k := hc k
    linarith [show 0 ≤ c k * (b k - a k) / 2 by positivity]
  · linarith [Real.add_one_le_exp (c k * (b k - a k) / 2)]

end WeightedL1Bound

/-! ### Simple-function approximation and Leinster--Meckes theorem on finite-dimensional $L_1$ -/

section FiniteDimLpOne

open MeasureTheory

/-- Any $d$-tuple of integrable simple functions $g : \mathrm{Fin}\, d \to \Omega \to_s \mathbb{R}$
induces a finite partition of $\Omega$ via the joint evaluation map, reducing the $L_1$-norm of
every linear combination to a finite weighted sum. -/
private lemma simpleFunc_tuple_integral_abs_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (g : Fin d → SimpleFunc Ω ℝ)
    (hg : ∀ j, Integrable (g j) μ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Fin d → ℝ),
      (∀ k, 0 ≤ w k) ∧
      (∀ c : Fin d → ℝ,
        ∫ ω, |∑ j : Fin d, c j * g j ω| ∂μ =
          ∑ k : Fin n, w k * |∑ j : Fin d, c j * v k j|) ∧
      (∀ j : Fin d, ∑ k : Fin n, w k * |v k j| = ∫ ω, |g j ω| ∂μ) := by
  classical
  let G : Ω → (Fin d → ℝ) := fun ω j ↦ g j ω
  have hG_meas : ∀ y : Fin d → ℝ, MeasurableSet (G ⁻¹' {y}) := fun y ↦ by
    have heq : G ⁻¹' {y} = ⋂ j : Fin d, (g j) ⁻¹' {y j} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, G, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (g j).measurableSet_fiber (y j)
  have hG_fin : (Set.range G).Finite := by
    have hsub : Set.range G ⊆ Set.pi Set.univ fun j : Fin d ↦ ((g j).range : Set ℝ) := by
      rintro _ ⟨ω, rfl⟩ j _; exact Finset.mem_coe.mpr ((g j).mem_range_self ω)
    exact (Set.Finite.pi fun j ↦ (g j).range.finite_toSet).subset hsub
  let Gs : SimpleFunc Ω (Fin d → ℝ) := SimpleFunc.mk G hG_meas hG_fin
  let R : Finset (Fin d → ℝ) := Gs.range.filter (fun y ↦ y ≠ 0)
  have hR_fin : ∀ y ∈ R, μ (Gs ⁻¹' {y}) ≠ ⊤ := fun y hy ↦ by
    have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
    obtain ⟨j, hj⟩ : ∃ j : Fin d, y j ≠ 0 := by
      by_contra h; push Not at h; exact hy0 (funext h)
    have hsub : Gs ⁻¹' {y} ⊆ (g j) ⁻¹' {y j} := fun ω hω ↦
      Set.mem_singleton_iff.mpr (congrFun (Set.mem_singleton_iff.mp hω) j)
    exact (lt_of_le_of_lt (measure_mono hsub)
      (SimpleFunc.measure_preimage_lt_top_of_integrable (g j) (hg j) hj)).ne
  let e : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let w : Fin R.card → ℝ := fun k ↦ μ.real (Gs ⁻¹' {(e k).1})
  let v : Fin R.card → Fin d → ℝ := fun k ↦ (e k).1
  have hlin : ∀ c : Fin d → ℝ,
      ∫ ω, |∑ j : Fin d, c j * g j ω| ∂μ =
        ∑ k : Fin R.card, w k * |∑ j : Fin d, c j * v k j| := fun c ↦ by
    let φ : (Fin d → ℝ) → ℝ := fun y ↦ |∑ j : Fin d, c j * y j|
    let h : SimpleFunc Ω ℝ := Gs.map φ
    have hh_eq : (h : Ω → ℝ) = fun ω ↦ |∑ j : Fin d, c j * g j ω| := rfl
    have hh_int : Integrable (h : Ω → ℝ) μ := by
      have hlin_int : Integrable (fun ω ↦ ∑ j : Fin d, c j * g j ω) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hg j).const_mul (c j)
      simpa only [hh_eq, ← Real.norm_eq_abs] using hlin_int.norm
    have hsum_range : ∫ ω, (h : Ω → ℝ) ω ∂μ = ∑ y ∈ Gs.range, μ.real (Gs ⁻¹' {y}) * φ y := by
      rw [SimpleFunc.integral_eq_sum h hh_int, SimpleFunc.range_map φ Gs]
      refine Finset.sum_image' (fun y ↦ μ.real (Gs ⁻¹' {y}) * φ y) fun y _ ↦ ?_
      simp only [smul_eq_mul]
      have hpre : h ⁻¹' {φ y} = ⋃ z ∈ Gs.range.filter (fun z ↦ φ z = φ y), Gs ⁻¹' {z} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
          SimpleFunc.mem_range]
        exact ⟨fun hω ↦ ⟨Gs ω, ⟨⟨ω, rfl⟩, hω⟩, rfl⟩,
          fun ⟨z, ⟨_, hφz⟩, hz⟩ ↦ by change φ (Gs ω) = φ y; rw [hz, hφz]⟩
      by_cases hφ0 : φ y = 0
      · rw [hφ0, mul_zero]
        exact (Finset.sum_eq_zero fun z hz ↦ by
          rw [(Finset.mem_filter.mp hz).2, mul_zero]).symm
      · have hne_top : ∀ z ∈ Gs.range.filter (fun z ↦ φ z = φ y), μ (Gs ⁻¹' {z}) ≠ ⊤ := by
          intro z hz
          have hz_ne0 : z ≠ 0 := fun hz0 ↦ by
            have hφz : φ z = φ y := (Finset.mem_filter.mp hz).2
            rw [hz0] at hφz; simp [φ] at hφz; exact hφ0 hφz.symm
          exact hR_fin z (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hz_ne0⟩)
        have hdisj : (Gs.range.filter (fun z ↦ φ z = φ y) : Set (Fin d → ℝ)).PairwiseDisjoint
            (fun z ↦ Gs ⁻¹' {z}) := fun _ _ _ _ hne ↦
          Disjoint.preimage Gs (Set.disjoint_singleton.mpr hne)
        rw [hpre, MeasureTheory.measureReal_biUnion_finset hdisj
          (fun z _ ↦ Gs.measurableSet_fiber z) hne_top, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [← hh_eq, hsum_range]
    have hdrop0 : ∑ y ∈ Gs.range, μ.real (Gs ⁻¹' {y}) * φ y =
        ∑ y ∈ R, μ.real (Gs ⁻¹' {y}) * φ y := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hyR ↦ ?_).symm
      have hy0 : y = 0 := by by_contra hne; exact hyR (Finset.mem_filter.mpr ⟨hy, hne⟩)
      subst hy0; simp [φ]
    rw [hdrop0, ← Finset.sum_coe_sort R, ← e.sum_comp]
  refine ⟨R.card, w, v, fun _ ↦ MeasureTheory.measureReal_nonneg, hlin, fun j ↦ ?_⟩
  simpa [Pi.single_apply] using (hlin (Pi.single j (1 : ℝ))).symm

/-- If a sequence of symmetric real matrices `A m` converges entrywise to a positive definite real
matrix `Z`, then `A m` is eventually positive definite. -/
private lemma eventually_posDef_of_tendsto_symm {ι : Type*} [Finite ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosDef) {A : ℕ → Matrix ι ι ℝ}
    (hAsym : ∀ m, (A m).IsHermitian)
    (hAtend : ∀ p q : ι, Tendsto (fun m ↦ A m p q) atTop (𝓝 (Z p q))) :
    ∀ᶠ m in atTop, (A m).PosDef := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · exact Eventually.of_forall fun m ↦ Matrix.posDef_of_isEmpty _
  · let S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hS_ne : S.Nonempty := by
      obtain ⟨p₀⟩ := hNe
      refine ⟨Pi.single p₀ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    have hquad_cont : Continuous (fun v : ι → ℝ ↦ star v ⬝ᵥ (Z *ᵥ v)) :=
      continuous_finsetSum _ fun p _ ↦ (continuous_apply p).mul
        (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_apply q))
    obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne hquad_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀S
    set δ : ℝ := star v₀ ⬝ᵥ (Z *ᵥ v₀)
    have hδ_pos : 0 < δ := hZ.dotProduct_mulVec_pos hv₀_ne
    let Ncard : ℝ := (Fintype.card ι : ℝ)
    have hNcard_pos : 0 < Ncard := Nat.cast_pos.mpr Fintype.card_pos
    have hclose : ∀ᶠ m in atTop, ∀ p q : ι, |A m p q - Z p q| < δ / (2 * Ncard ^ 2) :=
      Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun q ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hAtend p q) (δ / (2 * Ncard ^ 2)) (by positivity)
        exact Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by simpa [Real.dist_eq] using hN m hm⟩
    filter_upwards [hclose] with m hm
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAsym m, fun v hv ↦ ?_⟩
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : ι → ℝ := ‖v‖⁻¹ • v
    have huS : u ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv_norm_pos), inv_mul_cancel₀ hv_norm_pos.ne']
    have hu_le1 : ∀ p : ι, |u p| ≤ 1 := fun p ↦ by
      have h1 : ‖u p‖ ≤ ‖u‖ := norm_le_pi_norm u p
      rw [Metric.mem_sphere, dist_zero_right] at huS
      simpa [Real.norm_eq_abs, huS] using h1
    have hZ_u : δ ≤ star u ⬝ᵥ (Z *ᵥ u) := hv₀_min huS
    have hdiff_u : |star u ⬝ᵥ (A m *ᵥ u) - star u ⬝ᵥ (Z *ᵥ u)| ≤ δ / 2 := by
      have hEq : star u ⬝ᵥ (A m *ᵥ u) - star u ⬝ᵥ (Z *ᵥ u) =
          ∑ p : ι, ∑ q : ι, u p * (A m p q - Z p q) * u q := by
        change (∑ p : ι, u p * ∑ q : ι, A m p q * u q) -
            (∑ p : ι, u p * ∑ q : ι, Z p q * u q) = _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hEq]
      calc |∑ p : ι, ∑ q : ι, u p * (A m p q - Z p q) * u q|
          ≤ ∑ p : ι, ∑ q : ι, |u p * (A m p q - Z p q) * u q| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _p : ι, ∑ _q : ι, (δ / (2 * Ncard ^ 2)) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_mul]
              calc |u p| * |A m p q - Z p q| * |u q|
                  ≤ 1 * (δ / (2 * Ncard ^ 2)) * 1 :=
                    mul_le_mul (mul_le_mul (hu_le1 p) (hm p q).le (abs_nonneg _) zero_le_one)
                      (hu_le1 q) (abs_nonneg _) (by positivity)
                _ = δ / (2 * Ncard ^ 2) := by ring
        _ = δ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ncard]
            field_simp [hNcard_pos.ne']
    have hu_pos : 0 < star u ⬝ᵥ (A m *ᵥ u) := by linarith [(abs_le.mp hdiff_u).1]
    have hv_eq : star v ⬝ᵥ (A m *ᵥ v) = ‖v‖ ^ 2 * (star u ⬝ᵥ (A m *ᵥ u)) := by
      have hv_smul : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_norm_pos.ne']
      conv_lhs => rw [hv_smul]
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_trivial, smul_eq_mul]
      ring
    rw [hv_eq]
    exact mul_pos (sq_pos_of_pos hv_norm_pos) hu_pos

/-- At scale `t = 0`, every finite subset of a pseudo-metric space has `finiteMagAt F 0 ≤ 1`. -/
private lemma finiteMagAt_zero_le_one {M : Type*} [PseudoMetricSpace M] (F : Finset M) :
    finiteMagAt F 0 ≤ 1 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [finiteMagAt_empty]; norm_num
  · obtain ⟨p₀, hp₀⟩ := hFne
    let w0 : ↥F → ℝ := fun p ↦ if p.1 = p₀ then 1 else 0
    have hw0 : MagnitudeHomology.IsWeightingVector (Real.exp (-0)) w0 := by
      rw [← isWeighting_similarityMatrix_iff, Matrix.isWeighting_iff_sum]
      intro p
      simp only [MagnitudeHomology.similarityMatrix_apply, neg_zero, Real.exp_zero,
        Real.one_rpow, one_mul, w0]
      rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
      · simp
      · intro q _ hq
        have : q.1 ≠ p₀ := fun h ↦ hq (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [finiteMagAt_eq_sum_of_isWeightingVector hw0, Finset.sum_eq_single ⟨p₀, hp₀⟩]
    · simp [w0]
    · intro q _ hq
      have : q.1 ≠ p₀ := fun h ↦ hq (Subtype.ext h)
      simp [w0, this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- L¹ integral bound on `|f ω - g ω|` from an `eLpNorm` bound. -/
private lemma integral_abs_sub_le_of_eLpNorm_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Lp ℝ 1 μ) (g : SimpleFunc Ω ℝ) (hg_int : Integrable (g : Ω → ℝ) μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hgt : eLpNorm ((⇑f : Ω → ℝ) - ⇑g) 1 μ < ENNReal.ofReal ε) :
    ∫ ω, |f ω - g ω| ∂μ ≤ ε := by
  have hdiff_mem : MemLp ((⇑f : Ω → ℝ) - ⇑g) 1 μ :=
    (Lp.memLp f).sub (memLp_one_iff_integrable.mpr hg_int)
  have hint_eq : ∫ ω, |f ω - g ω| ∂μ = (eLpNorm ((⇑f : Ω → ℝ) - ⇑g) 1 μ).toReal := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hdiff_mem.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [hint_eq]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgt.le
  rwa [ENNReal.toReal_ofReal hε] at hle

/-- L¹-distance approximation error when replacing a basis `b` of a finite-dimensional subspace
`W ≤ Lp ℝ 1 μ` by integrable simple functions `g : Fin d → SimpleFunc Ω ℝ`. -/
private lemma dist_sub_simpleFunc_approx_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Submodule ℝ (Lp ℝ 1 μ)} {d : ℕ} (b : Module.Basis (Fin d) ℝ W)
    (g : Fin d → SimpleFunc Ω ℝ) (hg_int : ∀ j, Integrable (g j) μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hg_lt : ∀ j, eLpNorm ((⇑(b j : Lp ℝ 1 μ) : Ω → ℝ) - ⇑(g j)) 1 μ < ENNReal.ofReal ε)
    (p q : W) :
    |dist p q - ∫ ω, |∑ j : Fin d, (b.coord j p - b.coord j q) * g j ω| ∂μ| ≤
      ∑ j : Fin d, |b.coord j p - b.coord j q| * ε := by
  have hpq_rep : (p : Lp ℝ 1 μ) - (q : Lp ℝ 1 μ) =
      ∑ j : Fin d, (b.coord j p - b.coord j q) • (b j : Lp ℝ 1 μ) := by
    have hsum_w : p - q = ∑ j : Fin d, (b.coord j p - b.coord j q) • b j := by
      conv_lhs => rw [(b.sum_repr p).symm, (b.sum_repr q).symm]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul]; rfl
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg (fun u : W ↦ (u : Lp ℝ 1 μ)) hsum_w
  let f_diff : Ω → ℝ := fun ω ↦ ∑ j : Fin d, (b.coord j p - b.coord j q) * (b j : Lp ℝ 1 μ) ω
  let g_diff : Ω → ℝ := fun ω ↦ ∑ j : Fin d, (b.coord j p - b.coord j q) * g j ω
  have hae_diff : ⇑((p : Lp ℝ 1 μ) - (q : Lp ℝ 1 μ)) =ᵐ[μ] f_diff := by
    rw [hpq_rep]
    refine (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin d ↦ (b.coord j p - b.coord j q) • (b j : Lp ℝ 1 μ))).trans ?_
    have hterm : ∀ j : Fin d,
        ⇑((b.coord j p - b.coord j q) • (b j : Lp ℝ 1 μ)) =ᵐ[μ]
          fun ω ↦ (b.coord j p - b.coord j q) * (b j : Lp ℝ 1 μ) ω := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (b.coord j p - b.coord j q) (b j : Lp ℝ 1 μ)] with ω hω
      simpa [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [Filter.eventually_all.mpr hterm] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  have hf_int : Integrable f_diff μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (L1.integrable_coeFn (b j : Lp ℝ 1 μ)).const_mul _
  have hg_diff_int : Integrable g_diff μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hg_int j).const_mul _
  have hdist_eq : dist p q = ∫ ω, |f_diff ω| ∂μ := by
    change dist (p : Lp ℝ 1 μ) (q : Lp ℝ 1 μ) = _
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae_diff, toReal_eLpNorm,
      lpNorm_one_eq_integral_norm hf_int.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [hdist_eq]
  have hsub_le : |∫ ω, |f_diff ω| ∂μ - ∫ ω, |g_diff ω| ∂μ| ≤ ∫ ω, |f_diff ω - g_diff ω| ∂μ := by
    rw [← integral_sub hf_int.abs hg_diff_int.abs]
    calc |∫ ω, (|f_diff ω| - |g_diff ω|) ∂μ|
        ≤ ∫ ω, |(|f_diff ω| - |g_diff ω|)| ∂μ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ |f_diff ω| - |g_diff ω|)
      _ ≤ ∫ ω, |f_diff ω - g_diff ω| ∂μ :=
          integral_mono (hf_int.abs.sub hg_diff_int.abs).abs (hf_int.sub hg_diff_int).abs
            fun ω ↦ abs_abs_sub_abs_le_abs_sub (f_diff ω) (g_diff ω)
  refine hsub_le.trans ?_
  have hpt : ∀ ω : Ω, |f_diff ω - g_diff ω| ≤
      ∑ j : Fin d, |b.coord j p - b.coord j q| * |(b j : Lp ℝ 1 μ) ω - g j ω| := fun ω ↦ by
    have hEq : f_diff ω - g_diff ω =
        ∑ j : Fin d, (b.coord j p - b.coord j q) * ((b j : Lp ℝ 1 μ) ω - g j ω) := by
      dsimp only [f_diff, g_diff]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hEq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
  have hint_rhs : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω ↦ |b.coord j p - b.coord j q| * |(b j : Lp ℝ 1 μ) ω - g j ω|) μ :=
    fun j _ ↦ (((L1.integrable_coeFn (b j : Lp ℝ 1 μ)).sub (hg_int j)).abs).const_mul _
  calc ∫ ω, |f_diff ω - g_diff ω| ∂μ
      ≤ ∫ ω, (∑ j : Fin d, |b.coord j p - b.coord j q| * |(b j : Lp ℝ 1 μ) ω - g j ω|) ∂μ :=
        integral_mono (hf_int.sub hg_diff_int).abs (integrable_finsetSum _ hint_rhs) hpt
    _ = ∑ j : Fin d, |b.coord j p - b.coord j q| * ∫ ω, |(b j : Lp ℝ 1 μ) ω - g j ω| ∂μ := by
        rw [integral_finsetSum _ hint_rhs]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ j : Fin d, |b.coord j p - b.coord j q| * ε :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (integral_abs_sub_le_of_eLpNorm_lt (b j : Lp ℝ 1 μ) (g j) (hg_int j) hε (hg_lt j))
          (abs_nonneg _)

/-- Uniform coordinate bound on a compact subset of a finite-dimensional real normed space. -/
private lemma exists_coord_bound_of_isCompact {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} (b : Module.Basis (Fin d) ℝ W)
    {K : Set W} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin d, ∀ u ∈ K, |b.coord j u| ≤ M := by
  let coord : Fin d → W →L[ℝ] ℝ := fun j ↦ (b.coord j).toContinuousLinearMap
  have hbound_j : ∀ j : Fin d, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ u ∈ K, |b.coord j u| ≤ Mj := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := (hK.image (continuous_abs.comp (coord j).continuous)).bddAbove
    exact ⟨max 0 Mj, le_max_left _ _, fun u hu ↦ (hMj ⟨u, hu, rfl⟩).trans (le_max_right _ _)⟩
  choose Mj hMj_nn hMj using hbound_j
  refine ⟨∑ j : Fin d, Mj j, Finset.sum_nonneg fun j _ ↦ hMj_nn j, fun j u hu ↦ ?_⟩
  exact (hMj j u hu).trans (Finset.single_le_sum (fun i _ ↦ hMj_nn i) (Finset.mem_univ j))

/-- Triangle bound on the $L_1$-norm of a simple-function approximation to an element of `Lp ℝ 1 μ`.
-/
private lemma integral_abs_simpleFunc_le_of_eLpNorm_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Lp ℝ 1 μ) (g : SimpleFunc Ω ℝ) (hg_int : Integrable (g : Ω → ℝ) μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hgt : eLpNorm ((⇑f : Ω → ℝ) - ⇑g) 1 μ < ENNReal.ofReal ε) :
    ∫ ω, |g ω| ∂μ ≤ ‖f‖ + ε := by
  have hf_int := L1.integrable_coeFn f
  have hdiff_abs_int : Integrable (fun ω ↦ |f ω - g ω|) μ := (hf_int.sub hg_int).abs
  have htri : ∫ ω, |g ω| ∂μ ≤ ∫ ω, |f ω| ∂μ + ∫ ω, |f ω - g ω| ∂μ := by
    rw [← integral_add hf_int.abs hdiff_abs_int]
    refine integral_mono hg_int.abs (hf_int.abs.add hdiff_abs_int) fun ω ↦ ?_
    have := abs_sub_le (g ω) (f ω) 0
    simp only [sub_zero] at this
    rw [abs_sub_comm (g ω)] at this
    linarith
  have hnorm_f : ∫ ω, |f ω| ∂μ = ‖f‖ := by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _)]
    simp [Real.norm_eq_abs]
  linarith [integral_abs_sub_le_of_eLpNorm_lt f g hg_int hε hgt]

/-- Magnitude upper bound for a positive definite similarity matrix generated by a tuple of
integrable simple functions approximating a basis of `W ≤ Lp ℝ 1 μ`. -/
private lemma simpleFunc_approx_matrix_magnitude_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Submodule ℝ (Lp ℝ 1 μ)} {d : ℕ} (b : Module.Basis (Fin d) ℝ W)
    {K : Set W} {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ j : Fin d, ∀ u ∈ K, |b.coord j u| ≤ M)
    {F : Finset W} (hFK : (F : Set W) ⊆ K) {t : ℝ} (ht : 0 ≤ t)
    (g : Fin d → SimpleFunc Ω ℝ) (hg_int : ∀ j, Integrable (g j) μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hg_lt : ∀ j, eLpNorm ((⇑(b j : Lp ℝ 1 μ) : Ω → ℝ) - ⇑(g j)) 1 μ < ENNReal.ofReal ε)
    (hZ_pd : (Matrix.of fun p q : ↥F ↦
      Real.exp (-t * ∫ ω, |∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * g j ω| ∂μ)).PosDef) :
    (Matrix.of fun p q : ↥F ↦
      Real.exp (-t * ∫ ω, |∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * g j ω| ∂μ)).magnitude ≤
      Real.exp (t * (2 * M * (∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + 2 * M * (d : ℝ) * ε) / 2) := by
  obtain ⟨n, w, v, hw_nn, hlin, hbasis⟩ := simpleFunc_tuple_integral_abs_eq_sum μ g hg_int
  let x : Fin n → ↥F → ℝ := fun k p ↦ ∑ j : Fin d, b.coord j p.1 * v k j
  let S : Fin n → ℝ := fun k ↦ ∑ j : Fin d, |v k j|
  let a : Fin n → ℝ := fun k ↦ -(M * S k)
  let bnd : Fin n → ℝ := fun k ↦ M * S k
  let c : Fin n → ℝ := fun k ↦ t * w k
  have hab : ∀ k, a k ≤ bnd k := fun k ↦ by
    have hS : 0 ≤ S k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [a, bnd]; linarith [mul_nonneg hM_nn hS]
  have hx_mem : ∀ k p, x k p ∈ Set.Icc (a k) (bnd k) := fun k p ↦ by
    have hpK : p.1 ∈ K := hFK (Finset.mem_coe.mpr p.2)
    refine abs_le.mp ?_
    calc |∑ j : Fin d, b.coord j p.1 * v k j|
        ≤ ∑ j : Fin d, |b.coord j p.1 * v k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |b.coord j p.1| * |v k j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin d, M * |v k j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM j p.1 hpK) (abs_nonneg _)
      _ = M * S k := (Finset.mul_sum _ _ _).symm
  have hZ_eq : (Matrix.of fun p q : ↥F ↦
      Real.exp (-t * ∫ ω, |∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * g j ω| ∂μ)) =
      Matrix.of fun p q : ↥F ↦ Real.exp (-∑ k : Fin n, c k * |x k p - x k q|) := by
    ext p q
    simp only [Matrix.of_apply, c, x]
    congr 1
    rw [hlin (fun j ↦ b.coord j p.1 - b.coord j q.1), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (∑ j : Fin d, b.coord j p.1 * v k j) - (∑ j : Fin d, b.coord j q.1 * v k j) =
        ∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * v k j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub]; ring
  have hbound := matrix_magnitude_weighted_l1_le_exp x c a bnd
    (fun k ↦ mul_nonneg ht (hw_nn k)) hab hx_mem (hZ_eq ▸ hZ_pd)
  rw [← hZ_eq] at hbound
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hsum_eq : ∑ k : Fin n, c k * (bnd k - a k) / 2 =
      t * (2 * M * ∑ j : Fin d, ∫ ω, |g j ω| ∂μ) / 2 := by
    have h1 : ∑ k : Fin n, c k * (bnd k - a k) / 2 =
        t * (2 * M * ∑ k : Fin n, w k * S k) / 2 := by
      simp only [c, bnd, a, sub_neg_eq_add]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k : Fin n, w k * S k = ∑ j : Fin d, ∫ ω, |g j ω| ∂μ := by
      simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ hbasis j
    rw [h1, h2]
  rw [hsum_eq]
  have hsum_le : ∑ j : Fin d, ∫ ω, |g j ω| ∂μ ≤
      (∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + (d : ℝ) * ε := by
    calc ∑ j : Fin d, ∫ ω, |g j ω| ∂μ
        ≤ ∑ j : Fin d, (‖(b j : Lp ℝ 1 μ)‖ + ε) :=
          Finset.sum_le_sum fun j _ ↦
            integral_abs_simpleFunc_le_of_eLpNorm_lt (b j : Lp ℝ 1 μ) (g j) (hg_int j) hε (hg_lt j)
      _ = (∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + (d : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hmul_le : 2 * M * ∑ j : Fin d, ∫ ω, |g j ω| ∂μ ≤
      2 * M * (∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + 2 * M * (d : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 2 * M)
    linarith [show 2 * M * ((∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + (d : ℝ) * ε) =
      2 * M * (∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖) + 2 * M * (d : ℝ) * ε by ring]
  linarith [mul_le_mul_of_nonneg_left hmul_le ht]

/-- Uniform exponential magnitude bound for compact subsets of finite-dimensional subspaces of
$L_1(\Omega, \mu)$: there exists a constant $C \ge 0$ (depending only on $W$ and $K$) such that
for every $t \ge 0$ and every finite subset $F \subseteq K$,
`finiteMagAt F t ≤ Real.exp (t * C / 2)`. -/
theorem exists_const_finiteMagAt_le_exp_of_isCompact_finiteDim_lp_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ W]
    {K : Set W} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ F : Finset W, (F : Set W) ⊆ K →
      finiteMagAt F t ≤ Real.exp (t * C / 2) := by
  classical
  let d : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  obtain ⟨M, hM_nn, hM⟩ := exists_coord_bound_of_isCompact b hK
  let C : ℝ := 2 * M * ∑ j : Fin d, ‖(b j : Lp ℝ 1 μ)‖
  have hC_nn : 0 ≤ C := mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨C, hC_nn, fun {t} ht F hFK ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [zero_mul, zero_div, Real.exp_zero] using finiteMagAt_zero_le_one F
  · have happrox : ∀ (m : ℕ) (j : Fin d),
        ∃ g : SimpleFunc Ω ℝ,
          Integrable (g : Ω → ℝ) μ ∧
          eLpNorm ((⇑(b j : Lp ℝ 1 μ) : Ω → ℝ) - ⇑g) 1 μ <
            ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m j ↦ by
      have hpos : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      obtain ⟨g, hg_lt, hg_mem⟩ :=
        (Lp.memLp (b j : Lp ℝ 1 μ)).exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hpos
      exact ⟨g, memLp_one_iff_integrable.mp hg_mem, hg_lt⟩
    choose g hg_int hg_lt using happrox
    let Z : Matrix ↥F ↥F ℝ := MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))
    let ZApprox : ℕ → Matrix ↥F ↥F ℝ := fun m ↦ Matrix.of fun p q : ↥F ↦
      Real.exp (-t * ∫ ω, |∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * g m j ω| ∂μ)
    have hZ_pd : Z.PosDef := (isPosDefAt_lp_one μ ht_pos).subtype (W : Set _) F
    have hZ_tendsto_entry : ∀ p q : ↥F, Tendsto (fun m ↦ ZApprox m p q) atTop (𝓝 (Z p q)) := by
      intro p q
      change Tendsto (fun m : ℕ ↦ Real.exp (-t * _)) atTop (𝓝 ((Real.exp (-t)) ^ dist p q))
      rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]
      refine (Real.continuous_exp.continuousAt.tendsto).comp (tendsto_const_nhds.mul ?_)
      have hzero : Tendsto
          (fun m : ℕ ↦ ∑ j : Fin d, |b.coord j p.1 - b.coord j q.1| * (1 / ((m : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa [Finset.sum_mul, mul_zero] using
          (tendsto_const_nhds (x := ∑ j : Fin d, |b.coord j p.1 - b.coord j q.1|)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hzero ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hN' := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hN'
      rw [Real.dist_eq, abs_sub_comm]
      exact (dist_sub_simpleFunc_approx_le b (g m) (hg_int m) (by positivity)
        (hg_lt m) p.1 q.1).trans_lt hN'
    have hZ_tendsto : Tendsto ZApprox atTop (𝓝 Z) :=
      tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ hZ_tendsto_entry p q
    have hZApprox_sym : ∀ m, (ZApprox m).IsHermitian := fun m ↦ by
      ext p q
      simp only [Matrix.conjTranspose_apply, star_trivial, ZApprox, Matrix.of_apply]
      congr 2
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hneg : ∑ j : Fin d, (b.coord j q.1 - b.coord j p.1) * g m j ω =
          -(∑ j : Fin d, (b.coord j p.1 - b.coord j q.1) * g m j ω) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hneg, abs_neg]
    have hZApprox_ev_le : ∀ᶠ m in atTop,
        (ZApprox m).magnitude ≤
          Real.exp (t * (C + 2 * M * (d : ℝ) * (1 / ((m : ℝ) + 1))) / 2) := by
      filter_upwards [eventually_posDef_of_tendsto_symm hZ_pd hZApprox_sym hZ_tendsto_entry]
        with m hm_pd
      exact simpleFunc_approx_matrix_magnitude_le b hM_nn hM hFK ht_pos.le (g m) (hg_int m)
        (by positivity) (hg_lt m) hm_pd
    have hlhs_tendsto : Tendsto (fun m : ℕ ↦ (ZApprox m).magnitude) atTop (𝓝 Z.magnitude) :=
      (continuousAt_matrix_magnitude_of_posDef hZ_pd).tendsto.comp hZ_tendsto
    have hrhs_tendsto :
        Tendsto (fun m : ℕ ↦ Real.exp (t * (C + 2 * M * (d : ℝ) * (1 / ((m : ℝ) + 1))) / 2))
          atTop (𝓝 (Real.exp (t * C / 2))) := by
      have hdiv : Tendsto (fun m : ℕ ↦ 2 * M * (d : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := 2 * M * (d : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have harg : Tendsto (fun m : ℕ ↦ t * (C + 2 * M * (d : ℝ) * (1 / ((m : ℝ) + 1))) / 2)
          atTop (𝓝 (t * C / 2)) := by
        simpa [add_zero] using ((tendsto_const_nhds.add hdiv).const_mul t).div_const 2
      exact (Real.continuous_exp.continuousAt.tendsto).comp harg
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto hZApprox_ev_le

/-- **Leinster--Meckes theorem for arbitrary measure spaces**: every compact subset of a
finite-dimensional real linear subspace of $L_1(\Omega, \mu)$ has finite magnitude at every scale
$t \ge 0$ and (when nonempty) satisfies the one-point property. -/
theorem hasFiniteMagAt_and_onePointProperty_finiteDim_lp_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ W]
    {K : Set W} (hK : IsCompact K) :
    (∀ {t : ℝ}, 0 ≤ t → HasFiniteMagAt K t) ∧ (K.Nonempty → HasOnePointProperty K) := by
  obtain ⟨C, _, hC⟩ := exists_const_finiteMagAt_le_exp_of_isCompact_finiteDim_lp_one μ W hK
  have hfin : ∀ {t : ℝ}, 0 ≤ t → HasFiniteMagAt K t := fun {t} ht ↦
    (hasFiniteMagAt_iff K t).mpr ⟨Real.exp (t * C / 2), fun F hFK ↦ hC ht F hFK⟩
  refine ⟨hfin, fun hKne ↦ ?_⟩
  have hev_fin : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hfin (Set.mem_Ioi.mp ht).le
  refine ⟨hKne, hev_fin, ?_⟩
  have hupper : Tendsto (fun t : ℝ ↦ Real.exp (t * C / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (t * C / 2)) :=
      Real.continuous_exp.comp ((continuous_id.mul continuous_const).div_const 2)
    simpa only [zero_mul, zero_div, Real.exp_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hev_fin] with t ht
    exact one_le_compactMagAt hKne ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact compactMagAt_le_of_forall fun F hFK ↦ hC (Set.mem_Ioi.mp ht).le F hFK

end FiniteDimLpOne

end Metric
