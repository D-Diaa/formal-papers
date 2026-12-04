/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.ConvexCorner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Sequences

/-!
# Conic PSD Liftings of Convex Corners

Conic positive-semidefinite liftings of convex corners associated with diagonally scaling-invariant
closed convex PSD matrix cones $K \subseteq \mathbb{S}_+^V$:

* The copositive zero-interior lemma: a symmetric copositive matrix vanishing at a strictly
  positive vector is positive semidefinite.
* Diagonally scaling-invariant PSD cones `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone`
  and their induced theta corners `PaperLib.Optimization.ConvexCorner.coneThetaCorner`.
* The trace-one support function identity expressing $\sigma_{C(K)}(w)$ as the supremum of
  $\sqrt{w}^\top X \sqrt{w}$ over trace-one matrices $X \in K$.
* The conic lifted entropy splitting / matrix normalization lemma producing $R \in K$ with
  $\sqrt{p}\sqrt{p}^\top \preceq R \preceq I$ and $\mathrm{diag}(R) \in C(K)^\ast$, together with
  its eigenvector and trace consequences.

## Main declarations

* `PaperLib.Optimization.ConvexCorner.posSemidef_of_copositive_of_pos_zero`: copositive
  zero-interior lemma.
* `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone`,
  `PaperLib.Optimization.ConvexCorner.isDiagScaleInvPsdCone_def`,
  `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.add_mem`,
  `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.zero_mem`,
  `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.one_mem`,
  `PaperLib.Optimization.ConvexCorner.isDiagScaleInvPsdCone_psd`,
  `PaperLib.Optimization.ConvexCorner.not_isDiagScaleInvPsdCone_singleton_zero`: diagonally
  scaling-invariant PSD cones and non-vacuity witnesses.
* `PaperLib.Optimization.ConvexCorner.coneThetaCorner`,
  `PaperLib.Optimization.ConvexCorner.coneThetaCorner_def`,
  `PaperLib.Optimization.ConvexCorner.mem_coneThetaCorner_iff`,
  `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.isConvexCorner_coneThetaCorner`: cone
  theta corner and its convex-corner structure.
* `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.cornerSupportFun_coneThetaCorner`:
  trace-one support function identity.
* `PaperLib.Optimization.ConvexCorner.IsDiagScaleInvPsdCone.exists_mem_cone_sqrt_le_le_one`,
  `PaperLib.Optimization.ConvexCorner.mulVec_sqrt_eq_of_sqrt_le_le_one`,
  `PaperLib.Optimization.ConvexCorner.trace_le_cornerSupportFun_antiblocker`: conic lifted entropy
  splitting / matrix normalization lemma and consequences.

## References

* M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer-Verlag, Berlin (1993), DOI: `10.1007/978-3-642-78240-4`.
* S. P. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI: `10.1017/cbo9780511804441`.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Transactions on Information Theory 25
  (1979), 1–7, DOI: `10.1109/tit.1979.1055985`.
* L. Lovász, A. Schrijver, *Cones of Matrices and Set-Functions and 0–1 Optimization*, SIAM
  Journal on Optimization 1 (1991), 166–190, DOI: `10.1137/0801013`.
* I. Csiszár, J. Körner, L. Lovász, K. Marton, G. Simonyi, *Entropy splitting for antiblocking
  corners and perfect graphs*, Combinatorica 10 (1990), 27–40, DOI: `10.1007/bf02122693`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace PaperLib.Optimization.ConvexCorner

/-! ### Private matrix topology and PSD helpers -/

section PrivateHelpers

private lemma isClosed_posSemidef {V : Type*} [Finite V] :
    IsClosed {X : Matrix V V ℝ | X.PosSemidef} := by
  let _ := Fintype.ofFinite V
  have hEq : {X : Matrix V V ℝ | X.PosSemidef} =
      (⋂ i : V, ⋂ j : V, {X : Matrix V V ℝ | X j i = X i j}) ∩
        ⋂ x : V → ℝ, {X : Matrix V V ℝ | 0 ≤ dotProduct x (X *ᵥ x)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial, ← Matrix.ext_iff,
      Matrix.transpose_apply]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i) :
        Continuous fun X : Matrix V V ℝ ↦ X i j).mul continuous_const))

private lemma posSemidef_entry_abs_le {V : Type*} [Finite V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (i j : V) :
    |X i j| ≤ (X i i + X j j) / 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hsymm : X j i = X i j := by
    have h := congrFun (congrFun hX.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hpos := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hneg := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hval_add : dotProduct (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      (X *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
      X i i + X j j + 2 * X i j := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single,
      single_dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_one, one_mul, Matrix.col_apply, hsymm]
    ring
  have hval_sub : dotProduct (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
      (X *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
      X i i + X j j - 2 * X i j := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single,
      single_dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_one, one_mul, Matrix.col_apply, hsymm]
    ring
  rw [star_trivial, hval_add] at hpos
  rw [star_trivial, hval_sub] at hneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma posSemidef_sub_rankOne_mulVec {V : Type*} [Fintype V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (s : V → ℝ) (hα : 0 < dotProduct s (X *ᵥ s)) :
    (X - (dotProduct s (X *ᵥ s))⁻¹ • Matrix.vecMulVec (X *ᵥ s) (X *ᵥ s)).PosSemidef := by
  set α : ℝ := dotProduct s (X *ᵥ s)
  set v : V → ℝ := X *ᵥ s
  have hX_symm : Xᵀ = X := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.isHermitian
  have hHerm : (X - α⁻¹ • Matrix.vecMulVec v v).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, hX_symm]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  rw [star_trivial]
  set t : ℝ := -(dotProduct z v) / α
  have hquad := hX.dotProduct_mulVec_nonneg (z + t • s)
  rw [star_trivial] at hquad
  have hcross : dotProduct s (X *ᵥ z) = dotProduct z v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX_symm, dotProduct_comm]
  have hexp : dotProduct (z + t • s) (X *ᵥ (z + t • s)) =
      dotProduct z (X *ᵥ z) + 2 * t * dotProduct z v + t ^ 2 * α := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, α, v]
    ring
  have hsub_val : dotProduct z ((X - α⁻¹ • Matrix.vecMulVec v v) *ᵥ z) =
      dotProduct z (X *ᵥ z) - α⁻¹ * (dotProduct z v) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp] at hquad
  rw [hsub_val]
  have halg : dotProduct z (X *ᵥ z) + 2 * t * dotProduct z v + t ^ 2 * α =
      dotProduct z (X *ᵥ z) - α⁻¹ * (dotProduct z v) ^ 2 := by
    simp only [t]
    field_simp [hα.ne']
    ring
  linarith

private lemma posSemidef_diag_zero_imp_mulVec_zero {V : Type*} [Fintype V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) {i : V} (hii : X i i = 0) (s : V → ℝ) :
    (X *ᵥ s) i = 0 := by
  classical
  have hzero : dotProduct (star (Pi.single i (1 : ℝ))) (X *ᵥ Pi.single i (1 : ℝ)) = 0 := by
    simpa [Matrix.mulVec_single, single_dotProduct] using hii
  have hcol : X *ᵥ Pi.single i (1 : ℝ) = 0 := hX.dotProduct_mulVec_zero_iff.1 hzero
  have hsymm : ∀ j, X i j = 0 := fun j ↦ by
    have hji : X j i = 0 := by
      have := congrFun hcol j
      simpa [Matrix.mulVec_single] using this
    have hh := congrFun (congrFun hX.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hh
    rw [← hh, hji]
  simp [Matrix.mulVec, dotProduct, hsymm]

end PrivateHelpers

/-! ### Copositive zero-interior lemma -/

section CopositiveZero

/-- **Copositive zero-interior lemma**: a real symmetric matrix $T$ that is copositive on the
nonnegative orthant and satisfies $v^\top T v = 0$ for some coordinatewise strictly positive vector
$v$ is positive semidefinite. -/
theorem posSemidef_of_copositive_of_pos_zero {V : Type*} [Fintype V]
    {T : Matrix V V ℝ} (hT : T.IsSymm)
    (hcop : ∀ a : V → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ dotProduct a (T *ᵥ a))
    (hzero : ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ dotProduct v (T *ᵥ v) = 0) :
    T.PosSemidef := by
  have hHerm : T.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hT
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  obtain ⟨v, hv_pos, hv_zero⟩ := hzero
  let M : ℝ := 1 + ∑ i : V, |x i| / v i
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ i : V, |x i| / v i :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hv_pos i).le
    linarith
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.2 hM_pos
  have ht_bound : ∀ i : V, t * |x i| ≤ v i := fun i ↦ by
    have hle : |x i| / v i ≤ M := by
      have hsingle : |x i| / v i ≤ ∑ j : V, |x j| / v j :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hv_pos j).le) (Finset.mem_univ i)
      linarith
    have hmul : |x i| ≤ M * v i := by
      simpa [div_mul_cancel₀ _ (hv_pos i).ne'] using mul_le_mul_of_nonneg_right hle (hv_pos i).le
    simpa [t, inv_mul_cancel_left₀ hM_pos.ne'] using mul_le_mul_of_nonneg_left hmul ht_pos.le
  have h1 : 0 ≤ dotProduct (v + t • x) (T *ᵥ (v + t • x)) := hcop (v + t • x) fun i ↦ by
    have habs := neg_abs_le (x i)
    have hb := ht_bound i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have h2 : 0 ≤ dotProduct (v - t • x) (T *ᵥ (v - t • x)) := hcop (v - t • x) fun i ↦ by
    have habs := le_abs_self (x i)
    have hb := ht_bound i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hsum : dotProduct (v + t • x) (T *ᵥ (v + t • x)) +
      dotProduct (v - t • x) (T *ᵥ (v - t • x)) =
      2 * t ^ 2 * dotProduct x (T *ᵥ x) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hv_zero]
    ring
  have hprod_nonneg : 0 ≤ 2 * t ^ 2 * dotProduct x (T *ᵥ x) := by linarith
  exact nonneg_of_mul_nonneg_right hprod_nonneg (by positivity)

end CopositiveZero

/-! ### Diagonally scaling-invariant PSD cones -/

section DiagScaleInvPsdCone

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set $K \subseteq \mathbb{R}^{V \times V}$ is a *diagonally scaling-invariant PSD cone* if it
is a closed convex cone of positive semidefinite matrices that contains all nonnegative diagonal
matrices and is invariant under congruence $X \mapsto \mathrm{diag}(d)\, X\, \mathrm{diag}(d)$ by
nonnegative diagonal matrices. -/
@[expose] def IsDiagScaleInvPsdCone (K : Set (Matrix V V ℝ)) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ X ∈ K, X.PosSemidef) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ X ∈ K, c • X ∈ K) ∧
    (∀ d : V → ℝ, (∀ i, 0 ≤ d i) → Matrix.diagonal d ∈ K) ∧
    (∀ X ∈ K, ∀ d : V → ℝ, (∀ i, 0 ≤ d i) →
      Matrix.diagonal d * X * Matrix.diagonal d ∈ K)

/-- Defining condition of `IsDiagScaleInvPsdCone`. -/
theorem isDiagScaleInvPsdCone_def (K : Set (Matrix V V ℝ)) :
    IsDiagScaleInvPsdCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (∀ X ∈ K, X.PosSemidef) ∧
        (∀ c : ℝ, 0 ≤ c → ∀ X ∈ K, c • X ∈ K) ∧
        (∀ d : V → ℝ, (∀ i, 0 ≤ d i) → Matrix.diagonal d ∈ K) ∧
        (∀ X ∈ K, ∀ d : V → ℝ, (∀ i, 0 ≤ d i) →
          Matrix.diagonal d * X * Matrix.diagonal d ∈ K) := Iff.rfl

/-- A diagonally scaling-invariant PSD cone is closed. -/
theorem IsDiagScaleInvPsdCone.isClosed {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) : IsClosed K := hK.1

/-- A diagonally scaling-invariant PSD cone is convex over $\mathbb{R}$. -/
theorem IsDiagScaleInvPsdCone.convex {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) : Convex ℝ K := hK.2.1

/-- Every element of a diagonally scaling-invariant PSD cone is positive semidefinite. -/
theorem IsDiagScaleInvPsdCone.posSemidef {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {X : Matrix V V ℝ} (hX : X ∈ K) :
    X.PosSemidef := hK.2.2.1 X hX

/-- A diagonally scaling-invariant PSD cone is closed under nonnegative scalar multiplication. -/
theorem IsDiagScaleInvPsdCone.smul_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {c : ℝ} (hc : 0 ≤ c) {X : Matrix V V ℝ} (hX : X ∈ K) :
    c • X ∈ K := hK.2.2.2.1 c hc X hX

/-- Every nonnegative diagonal matrix belongs to a diagonally scaling-invariant PSD cone. -/
theorem IsDiagScaleInvPsdCone.diagonal_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.diagonal d ∈ K := hK.2.2.2.2.1 d hd

/-- A diagonally scaling-invariant PSD cone is closed under nonnegative diagonal congruence. -/
theorem IsDiagScaleInvPsdCone.conj_diagonal_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {X : Matrix V V ℝ} (hX : X ∈ K)
    {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.diagonal d * X * Matrix.diagonal d ∈ K := hK.2.2.2.2.2 X hX d hd

/-- A diagonally scaling-invariant PSD cone is closed under matrix addition. -/
theorem IsDiagScaleInvPsdCone.add_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {X Y : Matrix V V ℝ} (hX : X ∈ K) (hY : Y ∈ K) :
    X + Y ∈ K := by
  have hmid : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ∈ K :=
    hK.convex hX hY (by norm_num) (by norm_num) (by norm_num)
  have hsmul : (2 : ℝ) • ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) ∈ K :=
    hK.smul_mem (by norm_num) hmid
  simpa [smul_add, smul_smul] using hsmul

/-- The zero matrix belongs to every diagonally scaling-invariant PSD cone. -/
theorem IsDiagScaleInvPsdCone.zero_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) : (0 : Matrix V V ℝ) ∈ K := by
  simpa [Matrix.diagonal_zero] using hK.diagonal_mem (d := 0) fun _ ↦ le_rfl

/-- The identity matrix belongs to every diagonally scaling-invariant PSD cone. -/
theorem IsDiagScaleInvPsdCone.one_mem {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) : (1 : Matrix V V ℝ) ∈ K := by
  simpa [Matrix.diagonal_one] using hK.diagonal_mem (d := 1) fun _ ↦ zero_le_one

/-- Non-tautology witness: on any nonempty finite index type `V`, the singleton `{0}` is not a
diagonally scaling-invariant PSD cone. -/
theorem not_isDiagScaleInvPsdCone_singleton_zero [Nonempty V] :
    ¬ IsDiagScaleInvPsdCone ({(0 : Matrix V V ℝ)} : Set (Matrix V V ℝ)) := by
  rintro hK
  have h1 : (1 : Matrix V V ℝ) = 0 := Set.mem_singleton_iff.1 hK.one_mem
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hdiag := congrFun (congrFun h1 i₀) i₀
  simp at hdiag

end DiagScaleInvPsdCone

/-- Non-vacuity witness: the full positive semidefinite cone $\{X \in \mathbb{R}^{V \times V} \mid
X \succeq 0\}$ is a diagonally scaling-invariant PSD cone. -/
theorem isDiagScaleInvPsdCone_psd (V : Type*) [Fintype V] [DecidableEq V] :
    IsDiagScaleInvPsdCone {X : Matrix V V ℝ | X.PosSemidef} := by
  refine ⟨isClosed_posSemidef, ?_, fun _ hX ↦ hX, fun _ hc _ hX ↦ hX.smul hc,
    fun _ hd ↦ Matrix.PosSemidef.diagonal hd, fun _ hX d _ ↦ ?_⟩
  · intro X hX Y hY a b ha hb _
    exact (hX.smul ha).add (hY.smul hb)
  · simpa [Matrix.diagonal_conjTranspose] using hX.mul_mul_conjTranspose_same (Matrix.diagonal d)

/-! ### Cone theta corner and trace-one support function identity -/

section ConeThetaCorner

/-- The *cone theta corner* induced by a matrix cone $K \subseteq \mathbb{R}^{V \times V}$,
defined by
$C(K) := \{x \in \mathbb{R}_+^V \mid \exists X \in K,\ \mathrm{diag}(X) = x \land
X \succeq x x^\top\}$. -/
@[expose] def coneThetaCorner {V : Type*} (K : Set (Matrix V V ℝ)) : Set (V → ℝ) :=
  {x : V → ℝ | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ K, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}

/-- Defining formula of `coneThetaCorner`. -/
theorem coneThetaCorner_def {V : Type*} (K : Set (Matrix V V ℝ)) :
    coneThetaCorner K =
      {x : V → ℝ | (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ K, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef} := rfl

/-- Membership characterization of `coneThetaCorner K`. -/
@[grind =] theorem mem_coneThetaCorner_iff {V : Type*}
    {K : Set (Matrix V V ℝ)} {x : V → ℝ} :
    x ∈ coneThetaCorner K ↔
      (∀ i, 0 ≤ x i) ∧ ∃ X ∈ K, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef := Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The theta corner $C(K)$ of any diagonally scaling-invariant PSD cone $K$ is a convex corner. -/
theorem IsDiagScaleInvPsdCone.isConvexCorner_coneThetaCorner {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) : IsConvexCorner (coneThetaCorner K) := by
  refine ⟨?_, ?_, fun _ hx ↦ hx.1, ?_, ?_⟩
  · -- Compactness via projection from the compact graph of witnesses `(x, X)`
    let S : Set ((V → ℝ) × Matrix V V ℝ) :=
      {p | (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ K ∧ p.2.diag = p.1 ∧
        (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef}
    have hproj : coneThetaCorner K = Prod.fst '' S := by
      ext x
      simp only [mem_coneThetaCorner_iff, Set.mem_image, Prod.exists, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, X, hXK, hdiag, hpsd⟩ ↦ ⟨x, X, ⟨hx, hXK, hdiag, hpsd⟩, rfl⟩,
        fun ⟨_, X, ⟨hx, hXK, hdiag, hpsd⟩, heq⟩ ↦ by subst heq; exact ⟨hx, X, hXK, hdiag, hpsd⟩⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | ∀ i, 0 ≤ p.1 i} := by
        rw [show {p : (V → ℝ) × Matrix V V ℝ | ∀ i, 0 ≤ p.1 i} =
            ⋂ i : V, {p : (V → ℝ) × Matrix V V ℝ | 0 ≤ p.1 i} by ext p; simp]
        exact isClosed_iInter fun i ↦
          isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | p.2 ∈ K} :=
        hK.isClosed.preimage continuous_snd
      have h3 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | p.2.diag = p.1} :=
        isClosed_eq (continuous_pi fun i ↦
          (continuous_apply i).comp ((continuous_apply i).comp continuous_snd)) continuous_fst
      have h4 : IsClosed {p : (V → ℝ) × Matrix V V ℝ |
          (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef} := by
        have hcont : Continuous (fun p : (V → ℝ) × Matrix V V ℝ ↦
            p.2 - Matrix.vecMulVec p.1 p.1) :=
          continuous_snd.sub (continuous_pi fun i ↦ continuous_pi fun j ↦
            ((continuous_apply i).comp continuous_fst).mul
              ((continuous_apply j).comp continuous_fst))
        exact isClosed_posSemidef.preimage hcont
      simpa only [S, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
    let B : Set ((V → ℝ) × Matrix V V ℝ) :=
      unitCube V ×ˢ Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1))
    have hB_compact : IsCompact B :=
      (isCompact_unitCube V).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hS_sub : S ⊆ B := by
      rintro ⟨x, X⟩ ⟨hx_nonneg, hXK, hdiag, hpsd⟩
      dsimp only at hx_nonneg hXK hdiag hpsd
      have hx_le : ∀ i, x i ≤ 1 := fun i ↦ by
        have hdi : 0 ≤ (X - Matrix.vecMulVec x x) i i := hpsd.diag_nonneg
        have hXii : X i i = x i := congrFun hdiag i
        simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hXii] at hdi
        nlinarith [hx_nonneg i]
      refine ⟨mem_unitCube_iff.2 fun i ↦ ⟨hx_nonneg i, hx_le i⟩, fun i _ j _ ↦ ?_⟩
      have habs := posSemidef_entry_abs_le (hK.posSemidef hXK) i j
      have hXi : X i i = x i := congrFun hdiag i
      have hXj : X j j = x j := congrFun hdiag j
      rw [hXi, hXj] at habs
      exact abs_le.1 (habs.trans (by linarith [hx_le i, hx_le j]))
    rw [hproj]
    exact (hB_compact.of_isClosed_subset hS_closed hS_sub).image continuous_fst
  · -- Convexity
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    obtain ⟨hx₁_nonneg, X₁, hX₁K, hX₁_diag, hX₁_psd⟩ := hx₁
    obtain ⟨hx₂_nonneg, X₂, hX₂K, hX₂_diag, hX₂_psd⟩ := hx₂
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₁_nonneg i)) (mul_nonneg hb (hx₂_nonneg i)),
      a • X₁ + b • X₂, hK.convex hX₁K hX₂K ha hb hab, ?_, ?_⟩
    · ext i
      have h1 : X₁ i i = x₁ i := congrFun hX₁_diag i
      have h2 : X₂ i i = x₂ i := congrFun hX₂_diag i
      simp [Matrix.diag, h1, h2]
    · have hid : (a • X₁ + b • X₂) - Matrix.vecMulVec (a • x₁ + b • x₂) (a • x₁ + b • x₂) =
          a • (X₁ - Matrix.vecMulVec x₁ x₁) + b • (X₂ - Matrix.vecMulVec x₂ x₂) +
            (a * b) • Matrix.vecMulVec (x₁ - x₂) (x₁ - x₂) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        linear_combination -(a * x₁ i * x₁ j + b * x₂ i * x₂ j) * hab
      rw [hid]
      exact ((hX₁_psd.smul ha).add (hX₂_psd.smul hb)).add
        ((Matrix.posSemidef_vecMulVec_self_star (x₁ - x₂)).smul (mul_nonneg ha hb))
  · -- Strictly positive vector `c • 1` with `c = (card V + 1)⁻¹`
    set c : ℝ := ((Fintype.card V : ℝ) + 1)⁻¹
    have hc_pos : 0 < c := by positivity
    refine ⟨fun _ ↦ c, ⟨fun _ ↦ hc_pos.le, c • (1 : Matrix V V ℝ),
      hK.smul_mem hc_pos.le hK.one_mem, ?_, ?_⟩, fun _ ↦ hc_pos⟩
    · ext i; simp [Matrix.diag]
    · have hHerm : (c • (1 : Matrix V V ℝ) -
          Matrix.vecMulVec (fun _ ↦ c) (fun _ ↦ c)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one]
        congr 1
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hrank : dotProduct u (Matrix.vecMulVec (fun _ ↦ c) (fun _ ↦ c) *ᵥ u) =
          c ^ 2 * (∑ i : V, u i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hcs : (∑ i : V, u i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, (u i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := u)
      have hdot : dotProduct u u = ∑ i : V, (u i) ^ 2 := by
        simp [dotProduct, sq]
      rw [hrank, hdot]
      have hcard_le : c ^ 2 * (Fintype.card V : ℝ) ≤ c := by
        have h1 : c * ((Fintype.card V : ℝ) + 1) = 1 :=
          inv_mul_cancel₀ (by positivity : (Fintype.card V : ℝ) + 1 ≠ 0)
        nlinarith
      have hsum_nonneg : 0 ≤ ∑ i : V, (u i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
      nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg c),
        mul_le_mul_of_nonneg_right hcard_le hsum_nonneg]
  · -- Downward closure
    intro x hx z hz
    obtain ⟨_, X, hXK, hdiag, hpsd⟩ := hx
    let d : V → ℝ := fun i ↦ if 0 < x i then z i / x i else 0
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
      simp only [d]; split_ifs with h
      · exact div_nonneg (hz i).1 h.le
      · exact le_rfl
    have hd_le_one : ∀ i, d i ≤ 1 := fun i ↦ by
      simp only [d]; split_ifs with h
      · exact (div_le_one h).2 (hz i).2
      · exact zero_le_one
    have hdx : ∀ i, d i * x i = z i := fun i ↦ by
      simp only [d]; split_ifs with h
      · exact div_mul_cancel₀ (z i) h.ne'
      · have hx0 : x i = 0 := le_antisymm (not_lt.1 h) ((hz i).1.trans (hz i).2)
        have hz0 : z i = 0 := le_antisymm ((hz i).2.trans_eq hx0) (hz i).1
        rw [zero_mul, hz0]
    let r : V → ℝ := fun i ↦ z i - d i * z i
    have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ by
      have : d i * z i ≤ 1 * z i := mul_le_mul_of_nonneg_right (hd_le_one i) (hz i).1
      simpa [r] using this
    let X' : Matrix V V ℝ := Matrix.diagonal d * X * Matrix.diagonal d + Matrix.diagonal r
    refine ⟨fun i ↦ (hz i).1, X',
      hK.add_mem (hK.conj_diagonal_mem hXK hd_nonneg) (hK.diagonal_mem hr_nonneg), ?_, ?_⟩
    · ext i
      have hXii : X i i = x i := congrFun hdiag i
      simp only [Matrix.diag, X', Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq, hXii, r]
      rw [hdx i]
      ring
    · have hid : X' - Matrix.vecMulVec z z =
          Matrix.diagonal d * (X - Matrix.vecMulVec x x) * Matrix.diagonal d +
            Matrix.diagonal r := by
        ext i j
        simp only [X', Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.vecMulVec_apply]
        rw [← hdx i, ← hdx j]
        ring
      rw [hid]
      have hconj :
          (Matrix.diagonal d * (X - Matrix.vecMulVec x x) * Matrix.diagonal d).PosSemidef := by
        simpa [Matrix.diagonal_conjTranspose] using
          hpsd.mul_mul_conjTranspose_same (Matrix.diagonal d)
      exact hconj.add (Matrix.PosSemidef.diagonal hr_nonneg)

private lemma quad_sqrt_le_cornerSupportFun {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {X : Matrix V V ℝ} (hXK : X ∈ K) (htr : X.trace = 1) :
    ∑ i, ∑ j, Real.sqrt (w i) * X i j * Real.sqrt (w j) ≤
      cornerSupportFun (coneThetaCorner K) w := by
  let s : V → ℝ := fun i ↦ Real.sqrt (w i)
  let v : V → ℝ := X *ᵥ s
  let α : ℝ := dotProduct s v
  have hX_psd : X.PosSemidef := hK.posSemidef hXK
  have hquad_eq : ∑ i, ∑ j, Real.sqrt (w i) * X i j * Real.sqrt (w j) = α := by
    simp only [α, v, s, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  have hα_nonneg : 0 ≤ α := by simpa [α, v, star_trivial] using hX_psd.dotProduct_mulVec_nonneg s
  rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
  · rw [← hα0]
    exact cornerSupportFun_nonneg hK.isConvexCorner_coneThetaCorner w
  · let P : Finset V := Finset.univ.filter (fun i ↦ 0 < v i)
    have hXii_pos : ∀ i ∈ P, 0 < X i i := fun i hi ↦ by
      have hvi : 0 < v i := (Finset.mem_filter.1 hi).2
      refine lt_of_le_of_ne hX_psd.diag_nonneg fun h0 ↦ ?_
      have hv0 : v i = 0 := posSemidef_diag_zero_imp_mulVec_zero hX_psd h0.symm s
      linarith
    let d : V → ℝ := fun i ↦ if 0 < v i then v i / (Real.sqrt α * X i i) else 0
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
      simp only [d]; split_ifs with h
      · exact div_nonneg h.le (mul_nonneg (Real.sqrt_nonneg α) hX_psd.diag_nonneg)
      · exact le_rfl
    let Y : Matrix V V ℝ := Matrix.diagonal d * X * Matrix.diagonal d
    have hYK : Y ∈ K := hK.conj_diagonal_mem hXK hd_nonneg
    let y : V → ℝ := Y.diag
    have hy_formula : ∀ i, y i = d i * v i / Real.sqrt α := fun i ↦ by
      simp only [y, Y, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, d]
      split_ifs with h
      · have hXi : X i i ≠ 0 := (hXii_pos i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)).ne'
        have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
        field_simp [hXi, hsα]
      · simp
    have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ by
      simp only [y, Y, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact mul_nonneg (mul_nonneg (hd_nonneg i) hX_psd.diag_nonneg) (hd_nonneg i)
    have hy_mem : y ∈ coneThetaCorner K := by
      refine ⟨hy_nonneg, Y, hYK, rfl, ?_⟩
      have hX_sub : (X - α⁻¹ • Matrix.vecMulVec v v).PosSemidef :=
        posSemidef_sub_rankOne_mulVec hX_psd s hα_pos
      have hid : Y - Matrix.vecMulVec y y =
          Matrix.diagonal d * (X - α⁻¹ • Matrix.vecMulVec v v) * Matrix.diagonal d := by
        ext i j
        simp only [Y, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hy_formula]
        have hsα : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα_pos.le
        have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
        field_simp [hne, hα_pos.ne']
        rw [hsα]
        ring
      rw [hid]
      simpa [Matrix.diagonal_conjTranspose] using
        hX_sub.mul_mul_conjTranspose_same (Matrix.diagonal d)
    have hα_le_P : α ≤ ∑ i ∈ P, s i * v i := by
      have hcompl : ∑ i ∈ Finset.univ \ P, s i * v i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ by
          have hv_le : v i ≤ 0 := not_lt.1 fun hlt ↦
            (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (w i)) hv_le
      have hsplit : ∑ i ∈ P, s i * v i + ∑ i ∈ Finset.univ \ P, s i * v i = α := by
        simp [α, dotProduct]
      linarith
    have hcs : (∑ i ∈ P, s i * v i) ^ 2 ≤
        (∑ i ∈ P, (s i * v i / Real.sqrt (X i i)) ^ 2) * ∑ i ∈ P, (Real.sqrt (X i i)) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq P
        (fun i ↦ s i * v i / Real.sqrt (X i i)) (fun i ↦ Real.sqrt (X i i))
      have hEq : ∑ i ∈ P, s i * v i / Real.sqrt (X i i) * Real.sqrt (X i i) =
          ∑ i ∈ P, s i * v i := Finset.sum_congr rfl fun i hi ↦
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (hXii_pos i hi)).ne'
      rwa [hEq] at h
    have htr_P : ∑ i ∈ P, (Real.sqrt (X i i)) ^ 2 ≤ 1 := by
      have h1 : ∑ i ∈ P, (Real.sqrt (X i i)) ^ 2 = ∑ i ∈ P, X i i :=
        Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hXii_pos i hi).le
      rw [h1, ← htr]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hX_psd.diag_nonneg
    have hterm_eq : ∑ i ∈ P, (s i * v i / Real.sqrt (X i i)) ^ 2 = α * ∑ i, w i * y i := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ P)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hvi : 0 < v i := (Finset.mem_filter.1 hi).2
        have hXi : 0 < X i i := hXii_pos i hi
        have hyi : y i = (v i) ^ 2 / (α * X i i) := by
          rw [hy_formula i]
          simp only [d, hvi, ↓reduceIte]
          have hsα : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα_pos.le
          have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
          field_simp [hne, hXi.ne', hα_pos.ne']
          rw [hsα]
        rw [hyi, div_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt hXi.le]
        field_simp [hXi.ne', hα_pos.ne']
      · intro i _ hi
        have hv_not : ¬ 0 < v i := fun hlt ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
        simp [hy_formula i, d, hv_not]
    have hsq_le : α ^ 2 ≤ α * ∑ i, w i * y i := by
      have h1 : α ^ 2 ≤ (∑ i ∈ P, s i * v i) ^ 2 :=
        sq_le_sq' (by linarith) hα_le_P
      have hsum_nonneg : 0 ≤ α * ∑ i, w i * y i :=
        mul_nonneg hα_pos.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hy_nonneg i))
      rw [hterm_eq] at hcs
      nlinarith
    have hα_le_wy : α ≤ ∑ i, w i * y i := by nlinarith
    exact hα_le_wy.trans (le_cornerSupportFun hK.isConvexCorner_coneThetaCorner hy_mem w)

/-- **Trace-one support function identity**: for a diagonally scaling-invariant PSD cone $K$ on a
nonempty finite index set $V$ and any nonnegative weight vector $w \in \mathbb{R}_+^V$,
$\sigma_{C(K)}(w) = \sup \{ \sum_{i,j} \sqrt{w_i}\, X_{ij}\, \sqrt{w_j} \mid
X \in K,\ \mathrm{tr}(X) = 1 \}$. -/
theorem IsDiagScaleInvPsdCone.cornerSupportFun_coneThetaCorner [Nonempty V]
    {K : Set (Matrix V V ℝ)} (hK : IsDiagScaleInvPsdCone K)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    cornerSupportFun (coneThetaCorner K) w =
      sSup ((fun X : Matrix V V ℝ ↦ ∑ i, ∑ j, Real.sqrt (w i) * X i j * Real.sqrt (w j)) ''
        {X ∈ K | X.trace = 1}) := by
  let f : Matrix V V ℝ → ℝ := fun X ↦ ∑ i, ∑ j, Real.sqrt (w i) * X i j * Real.sqrt (w j)
  let T : Set (Matrix V V ℝ) := {X ∈ K | X.trace = 1}
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let X₀ : Matrix V V ℝ := (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)
  have hX₀_mem : X₀ ∈ T := by
    refine ⟨hK.smul_mem (inv_nonneg.2 hcard_pos.le) hK.one_mem, ?_⟩
    simp [X₀, Matrix.trace, Matrix.diag]
  have hne : (f '' T).Nonempty := ⟨f X₀, X₀, hX₀_mem, rfl⟩
  have hbdd : BddAbove (f '' T) := ⟨cornerSupportFun (coneThetaCorner K) w, by
    rintro _ ⟨X, ⟨hXK, htr⟩, rfl⟩
    exact quad_sqrt_le_cornerSupportFun hK hw hXK htr⟩
  refine le_antisymm ?_ (csSup_le hne <| by
    rintro _ ⟨X, ⟨hXK, htr⟩, rfl⟩
    exact quad_sqrt_le_cornerSupportFun hK hw hXK htr)
  refine (cornerSupportFun_le_iff hK.isConvexCorner_coneThetaCorner).2 fun x hx ↦ ?_
  obtain ⟨hx_nonneg, Y, hYK, hY_diag, hY_psd⟩ := hx
  have hsum_nonneg : 0 ≤ ∑ i, w i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hx_nonneg i)
  rcases hsum_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hX₀_nonneg : 0 ≤ f X₀ := by
      have hquad := (hK.posSemidef hX₀_mem.1).dotProduct_mulVec_nonneg (fun i ↦ Real.sqrt (w i))
      have heq : f X₀ = dotProduct (fun i ↦ Real.sqrt (w i)) (X₀ *ᵥ (fun i ↦ Real.sqrt (w i))) := by
        simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simpa [heq, star_trivial] using hquad
    exact hX₀_nonneg.trans (le_csSup hbdd ⟨X₀, hX₀_mem, rfl⟩)
  · set t : ℝ := ∑ i, w i * x i
    let s : V → ℝ := fun i ↦ Real.sqrt (w i)
    let M : Matrix V V ℝ := Matrix.diagonal s * Y * Matrix.diagonal s
    have hMK : M ∈ K := hK.conj_diagonal_mem hYK fun i ↦ Real.sqrt_nonneg (w i)
    have hM_tr : M.trace = t := by
      simp only [Matrix.trace, Matrix.diag, M, Matrix.mul_diagonal, Matrix.diagonal_mul, s, t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hYii : Y i i = x i := congrFun hY_diag i
      rw [hYii, show Real.sqrt (w i) * x i * Real.sqrt (w i) =
        (Real.sqrt (w i)) ^ 2 * x i by ring, Real.sq_sqrt (hw i)]
    let Z : Matrix V V ℝ := t⁻¹ • M
    have hZT : Z ∈ T := ⟨hK.smul_mem (inv_nonneg.2 hpos.le) hMK, by
      simp [Z, Matrix.trace_smul, hM_tr, inv_mul_cancel₀ hpos.ne']⟩
    have hfM_ge : t ^ 2 ≤ f M := by
      have hquad := hY_psd.dotProduct_mulVec_nonneg w
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hquad
      have hrank : dotProduct w (Matrix.vecMulVec x x *ᵥ w) = t ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, t, sq, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hfM_eq : f M = dotProduct w (Y *ᵥ w) := by
        simp only [f, M, Matrix.mul_diagonal, Matrix.diagonal_mul, dotProduct, Matrix.mulVec,
          Finset.mul_sum, s]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hwi : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
        have hwj : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt (hw j)
        calc Real.sqrt (w i) * (Real.sqrt (w i) * Y i j * Real.sqrt (w j)) * Real.sqrt (w j)
            = (Real.sqrt (w i) * Real.sqrt (w i)) * Y i j *
                (Real.sqrt (w j) * Real.sqrt (w j)) := by ring
          _ = w i * (Y i j * w j) := by rw [hwi, hwj]; ring
      linarith
    have hfZ_eq : f Z = t⁻¹ * f M := by
      simp only [f, Z, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ht_le_fZ : t ≤ f Z := by
      rw [hfZ_eq]
      have := mul_le_mul_of_nonneg_left hfM_ge (inv_nonneg.2 hpos.le)
      have hinv : t⁻¹ * t ^ 2 = t := by field_simp [hpos.ne']
      linarith
    exact ht_le_fZ.trans (le_csSup hbdd ⟨Z, hZT, rfl⟩)

end ConeThetaCorner

/-! ### Conic lifted entropy splitting (matrix normalization lemma) -/

section MatrixNormalization

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_mem_cone_sqrt_le_le_one_pos
    {K : Set (Matrix V V ℝ)} (hK : IsDiagScaleInvPsdCone K)
    {p : V → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    ∃ R ∈ K,
      (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i))
        (fun i ↦ Real.sqrt (p i))).PosSemidef ∧
      (1 - R).PosSemidef ∧
      R.diag ∈ antiblocker (coneThetaCorner K) := by
  have hC := hK.isConvexCorner_coneThetaCorner
  obtain ⟨x, hx, y, hy, hx_pos, hy_pos, hmul⟩ := hC.exists_pos_antiblocker_mul_eq hp hsum
  obtain ⟨_, X, hXK, hX_diag, hX_psd⟩ := hx
  let d : V → ℝ := fun i ↦ Real.sqrt (y i / x i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ Real.sqrt_nonneg _
  let R : Matrix V V ℝ := Matrix.diagonal d * X * Matrix.diagonal d
  have hRK : R ∈ K := hK.conj_diagonal_mem hXK hd_nonneg
  have hR_diag : R.diag = y := by
    ext i
    have hXii : X i i = x i := congrFun hX_diag i
    simp only [R, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, hXii, d]
    rw [show Real.sqrt (y i / x i) * x i * Real.sqrt (y i / x i) =
      (Real.sqrt (y i / x i)) ^ 2 * x i by ring,
      Real.sq_sqrt (div_nonneg (hy_pos i).le (hx_pos i).le),
      div_mul_cancel₀ _ (hx_pos i).ne']
  have hdx : ∀ i, d i * x i = Real.sqrt (p i) := fun i ↦ by
    have hsq : (d i * x i) ^ 2 = p i := by
      simp only [d, mul_pow, Real.sq_sqrt (div_nonneg (hy_pos i).le (hx_pos i).le)]
      rw [div_mul_eq_mul_div, sq, mul_div_assoc, mul_div_cancel_right₀ _ (hx_pos i).ne', mul_comm,
        hmul i]
    rw [← hsq, Real.sqrt_sq (mul_nonneg (hd_nonneg i) (hx_pos i).le)]
  have hR_ge : (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i))
      (fun i ↦ Real.sqrt (p i))).PosSemidef := by
    have hid : R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i)) =
        Matrix.diagonal d * (X - Matrix.vecMulVec x x) * Matrix.diagonal d := by
      ext i j
      simp only [R, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.vecMulVec_apply, ← hdx]
      ring
    rw [hid]
    simpa [Matrix.diagonal_conjTranspose] using
      hX_psd.mul_mul_conjTranspose_same (Matrix.diagonal d)
  have hR_le : (1 - R).PosSemidef := by
    have hsymm : (1 - R).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one]
      have hRs : Rᵀ = R := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hK.posSemidef hRK).isHermitian
      rw [hRs]
    have hcop : ∀ a : V → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ dotProduct a ((1 - R) *ᵥ a) := fun a ha ↦ by
      have ha_sq_nonneg : 0 ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
      rcases ha_sq_nonneg.eq_or_lt with h0 | hpos
      · have ha0 : a = 0 := funext fun i ↦ by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (a j))).1 h0.symm i
            (Finset.mem_univ i)
          exact sq_eq_zero_iff.1 this
        simp [ha0]
      · let t : V → ℝ := fun i ↦ a i / Real.sqrt (y i)
        have ht_nonneg : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (ha i) (Real.sqrt_nonneg _)
        let B : Matrix V V ℝ := Matrix.diagonal t * R * Matrix.diagonal t
        have hBK : B ∈ K := hK.conj_diagonal_mem hRK ht_nonneg
        have hB_tr : B.trace = ∑ i, (a i) ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, B, Matrix.mul_diagonal, Matrix.diagonal_mul, t]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hRii : R i i = y i := congrFun hR_diag i
          have hsy : Real.sqrt (y i) ≠ 0 := (Real.sqrt_pos.2 (hy_pos i)).ne'
          rw [hRii]
          have hsq : (Real.sqrt (y i)) ^ 2 = y i := Real.sq_sqrt (hy_pos i).le
          field_simp [hsy]
          rw [hsq]
        let Z : Matrix V V ℝ := (B.trace)⁻¹ • B
        have hZK : Z ∈ K := hK.smul_mem (inv_nonneg.2 (hB_tr ▸ hpos.le)) hBK
        have hZ_tr : Z.trace = 1 := by
          simp [Z, Matrix.trace_smul, inv_mul_cancel₀ (hB_tr ▸ hpos.ne')]
        have hquad_le := quad_sqrt_le_cornerSupportFun hK (fun i ↦ (hy_pos i).le) hZK hZ_tr
        have hsup_le : cornerSupportFun (coneThetaCorner K) y ≤ 1 :=
          (hC.mem_antiblocker_iff_cornerSupportFun_le_one.1 hy).2
        have hquad_eq : ∑ i, ∑ j, Real.sqrt (y i) * Z i j * Real.sqrt (y j) =
            (B.trace)⁻¹ * dotProduct a (R *ᵥ a) := by
          simp only [Z, B, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
            dotProduct, Matrix.mulVec, Finset.mul_sum, t]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsi : Real.sqrt (y i) ≠ 0 := (Real.sqrt_pos.2 (hy_pos i)).ne'
          have hsj : Real.sqrt (y j) ≠ 0 := (Real.sqrt_pos.2 (hy_pos j)).ne'
          field_simp [hsi, hsj]
        have hratio_le : (B.trace)⁻¹ * dotProduct a (R *ᵥ a) ≤ 1 := by linarith
        have hRa_le : dotProduct a (R *ᵥ a) ≤ ∑ i, (a i) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hratio_le (hB_tr ▸ hpos.le)
          rw [mul_inv_cancel_left₀ (hB_tr ▸ hpos.ne'), mul_one, hB_tr] at this
          exact this
        have hdot_one : dotProduct a ((1 - R) *ᵥ a) = (∑ i, (a i) ^ 2) - dotProduct a (R *ᵥ a) := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
          simp [dotProduct, sq]
        linarith
    refine posSemidef_of_copositive_of_pos_zero hsymm hcop
      ⟨fun i ↦ Real.sqrt (p i), fun i ↦ Real.sqrt_pos.2 (hp i), ?_⟩
    let v : V → ℝ := fun i ↦ Real.sqrt (p i)
    have hvv : dotProduct v v = 1 := by
      simpa [v, dotProduct, ← sq, Real.sq_sqrt (hp _).le] using hsum
    have hge0 : 0 ≤ dotProduct v ((1 - R) *ᵥ v) := hcop v fun i ↦ Real.sqrt_nonneg _
    have hle0 : dotProduct v ((1 - R) *ᵥ v) ≤ 0 := by
      have h1 := hR_ge.dotProduct_mulVec_nonneg v
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
      have hrank : dotProduct v (Matrix.vecMulVec v v *ᵥ v) = 1 := by
        have hEq : dotProduct v (Matrix.vecMulVec v v *ᵥ v) = (dotProduct v v) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hEq, hvv, one_pow]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hvv]
      linarith
    exact le_antisymm hle0 hge0
  exact ⟨R, hRK, hR_ge, hR_le, hR_diag.symm ▸ hy⟩

/-- **Conic lifted entropy splitting (matrix normalization lemma)**: for any diagonally
scaling-invariant PSD cone $K \subseteq \mathbb{S}_+^V$ and any probability distribution $p$ on
$V$, there exists $R \in K$ satisfying $\sqrt{p}\sqrt{p}^\top \preceq R \preceq I$ and
$\mathrm{diag}(R) \in C(K)^\ast$. -/
theorem IsDiagScaleInvPsdCone.exists_mem_cone_sqrt_le_le_one
    {K : Set (Matrix V V ℝ)} (hK : IsDiagScaleInvPsdCone K)
    {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ R ∈ K,
      (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i))
        (fun i ↦ Real.sqrt (p i))).PosSemidef ∧
      (1 - R).PosSemidef ∧
      R.diag ∈ antiblocker (coneThetaCorner K) := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    norm_num at hsum
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by positivity
  let pSeq : ℕ → V → ℝ := fun m i ↦ (p i + δ m) / (1 + (Fintype.card V : ℝ) * δ m)
  have hpSeq_pos : ∀ m i, 0 < pSeq m i := fun m i ↦
    div_pos (by linarith [hp i, hδ_pos m]) (by positivity)
  have hpSeq_sum : ∀ m, ∑ i, pSeq m i = 1 := fun m ↦ by
    simp only [pSeq, ← Finset.sum_div, Finset.sum_add_distrib, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact div_self (by positivity)
  have hR_exists : ∀ m, ∃ R ∈ K,
      (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (pSeq m i))
        (fun i ↦ Real.sqrt (pSeq m i))).PosSemidef ∧
      (1 - R).PosSemidef ∧
      R.diag ∈ antiblocker (coneThetaCorner K) := fun m ↦
    exists_mem_cone_sqrt_le_le_one_pos hK (hpSeq_pos m) (hpSeq_sum m)
  choose RSeq hRSeq_K hRSeq_ge hRSeq_le hRSeq_diag using hR_exists
  let S : Set (Matrix V V ℝ) := {R | R ∈ K ∧ (1 - R).PosSemidef}
  have hS_closed : IsClosed S :=
    hK.isClosed.inter (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))
  have hS_compact : IsCompact S := by
    let box : Set (Matrix V V ℝ) :=
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hS_closed fun R ⟨hRK, hle⟩ i _ j _ ↦ ?_
    have hRii_le : R i i ≤ 1 := by
      have h : 0 ≤ (1 - R) i i := hle.diag_nonneg
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
      linarith
    have hRjj_le : R j j ≤ 1 := by
      have h : 0 ≤ (1 - R) j j := hle.diag_nonneg
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
      linarith
    exact abs_le.1 ((posSemidef_entry_abs_le (hK.posSemidef hRK) i j).trans (by linarith))
  have : FirstCountableTopology (Matrix V V ℝ) :=
    show FirstCountableTopology (V → V → ℝ) from inferInstance
  obtain ⟨R, ⟨hRK, hR_le⟩, φ, hφ_mono, hR_tendsto⟩ :=
    hS_compact.tendsto_subseq (fun m ↦ ⟨hRSeq_K m, hRSeq_le m⟩)
  have hδ_tendsto : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦
        let ⟨N, hN⟩ := exists_nat_ge b
        ⟨N, fun m hm ↦ by linarith [hN, (Nat.cast_le (α := ℝ)).2 hm]⟩
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hnat
    simpa [δ, one_div] using hinv
  have hp_tendsto : Tendsto pSeq atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    have hnum : Tendsto (fun m ↦ p i + δ m) atTop (𝓝 (p i + 0)) :=
      tendsto_const_nhds.add hδ_tendsto
    have hden : Tendsto (fun m ↦ 1 + (Fintype.card V : ℝ) * δ m) atTop
        (𝓝 (1 + (Fintype.card V : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)
    have hdiv : Tendsto (fun m ↦ pSeq m i) atTop
        (𝓝 ((p i + 0) / (1 + (Fintype.card V : ℝ) * 0))) := hnum.div hden (by norm_num)
    simpa using hdiv
  have hsqrt_cont : Continuous (fun q : V → ℝ ↦
      Matrix.vecMulVec (fun i ↦ Real.sqrt (q i)) (fun i ↦ Real.sqrt (q i))) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (Real.continuous_sqrt.comp (continuous_apply i)).mul
        (Real.continuous_sqrt.comp (continuous_apply j))
  have hsqrt_tendsto : Tendsto (fun m ↦ Matrix.vecMulVec (fun i ↦ Real.sqrt (pSeq (φ m) i))
      (fun i ↦ Real.sqrt (pSeq (φ m) i))) atTop
      (𝓝 (Matrix.vecMulVec (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i)))) :=
    (hsqrt_cont.tendsto p).comp (hp_tendsto.comp hφ_mono.tendsto_atTop)
  have hR_ge : (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i))
      (fun i ↦ Real.sqrt (p i))).PosSemidef :=
    isClosed_posSemidef.mem_of_tendsto (hR_tendsto.sub hsqrt_tendsto)
      (Eventually.of_forall fun m ↦ hRSeq_ge (φ m))
  have hR_diag : R.diag ∈ antiblocker (coneThetaCorner K) := by
    have hdiag_cont : Continuous (fun M : Matrix V V ℝ ↦ M.diag) :=
      continuous_pi fun i ↦ (continuous_apply i).comp (continuous_apply i)
    exact (isClosed_antiblocker (coneThetaCorner K)).mem_of_tendsto
      ((hdiag_cont.tendsto R).comp hR_tendsto) (Eventually.of_forall fun m ↦ hRSeq_diag (φ m))
  exact ⟨R, hRK, hR_ge, hR_le, hR_diag⟩

/-- If a matrix $R$ satisfies $\sqrt{p}\sqrt{p}^\top \preceq R \preceq I$ for a probability
distribution $p$ on $V$, then $\sqrt{p}$ is a fixed eigenvector of $R$:
$R \sqrt{p} = \sqrt{p}$. -/
theorem mulVec_sqrt_eq_of_sqrt_le_le_one {R : Matrix V V ℝ} {p : V → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hge : (R - Matrix.vecMulVec (fun i ↦ Real.sqrt (p i))
      (fun i ↦ Real.sqrt (p i))).PosSemidef)
    (hle : (1 - R).PosSemidef) :
    R *ᵥ (fun i ↦ Real.sqrt (p i)) = fun i ↦ Real.sqrt (p i) := by
  let v : V → ℝ := fun i ↦ Real.sqrt (p i)
  have hvv : dotProduct v v = 1 := by
    simpa [v, dotProduct, ← sq, Real.sq_sqrt (hp _)] using hsum
  have h1 := hle.dotProduct_mulVec_nonneg v
  have h2 := hge.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hvv] at h1
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h2
  have hrank : dotProduct v (Matrix.vecMulVec v v *ᵥ v) = 1 := by
    have hEq : dotProduct v (Matrix.vecMulVec v v *ᵥ v) = (dotProduct v v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hEq, hvv, one_pow]
  have hzero : dotProduct (star v) ((1 - R) *ᵥ v) = 0 := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hvv]
    linarith
  have hker : (1 - R) *ᵥ v = 0 := hle.dotProduct_mulVec_zero_iff.1 hzero
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
  exact hker.symm

/-- If the diagonal of $R$ lies in the antiblocker $C(K)^\ast$ of the cone theta corner, then the
trace of $R$ is bounded above by the support function of $C(K)^\ast$ at the all-ones vector. -/
theorem trace_le_cornerSupportFun_antiblocker {K : Set (Matrix V V ℝ)}
    (hK : IsDiagScaleInvPsdCone K) {R : Matrix V V ℝ}
    (hdiag : R.diag ∈ antiblocker (coneThetaCorner K)) :
    R.trace ≤ cornerSupportFun (antiblocker (coneThetaCorner K)) (fun _ ↦ 1) := by
  have htr : R.trace = ∑ i : V, (1 : ℝ) * R.diag i := by simp [Matrix.trace]
  rw [htr]
  exact le_cornerSupportFun hK.isConvexCorner_coneThetaCorner.isConvexCorner_antiblocker
    hdiag (fun _ ↦ 1)

end MatrixNormalization

end PaperLib.Optimization.ConvexCorner
