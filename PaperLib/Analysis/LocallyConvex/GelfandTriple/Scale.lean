/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Hilbert Scales for Rigged Hilbert Spaces

Given a Hilbert basis `b : HilbertBasis ι 𝕜 H` of a Hilbert space `H` over `[RCLike 𝕜]` and
strictly positive spectral weights `w : ι → ℝ`, this module develops the canonical Hilbert scale
$\mathcal{H}_p$ (`p : ℝ`) defined by the weighted $\ell^2$ condition
$\sum_i w_i^{2p} \| \langle b_i, v \rangle \|^2 < \infty$, together with scale inclusions, dual
restriction maps, Parseval's formula on $\mathcal{H}_p^*$, and the Hilbert–Schmidt / trace-class
criteria for inclusions $\mathcal{H}_q \to \mathcal{H}_p$.

## Main declarations

- `PaperLib.GelfandTriple.MemScale`, `PaperLib.GelfandTriple.scaleNorm`,
  `PaperLib.GelfandTriple.scaleSubmodule`: weighted scale membership, scale norm, and ambient
  submodule.
- `PaperLib.GelfandTriple.ScaleSpace`: the bundled inner product space $\mathcal{H}_p$, its
  `InnerProductSpace 𝕜` structure, isometric equivalence `ScaleSpace.toLpEquiv` with
  $\ell^2(\iota, \mathbb{K})$ for `0 ≤ p` and uniformly lower-bounded weights, `CompleteSpace`
  (`ScaleSpace.completeSpace`), order-zero identification `ScaleSpace.zeroEquiv`, canonical basis
  vectors `ScaleSpace.basisVec`, and orthonormal basis `ScaleSpace.hilbertBasis`.
- `PaperLib.GelfandTriple.inclusionCLM`, `PaperLib.GelfandTriple.toAmbientCLM`,
  `PaperLib.GelfandTriple.dualRestrictCLM`: continuous contractive scale inclusions, dense-range
  embeddings, and injective dual restrictions.
- `PaperLib.GelfandTriple.summable_dual_weight_sq`,
  `PaperLib.GelfandTriple.dual_norm_sq_eq_tsum`,
  `PaperLib.GelfandTriple.existsUnique_dual_of_summable`: Parseval characterization of
  $\mathcal{H}_p^*$.
- `PaperLib.GelfandTriple.isHilbertSchmidt_inclusionCLM_iff`,
  `PaperLib.GelfandTriple.hilbertSchmidtNorm_inclusionCLM_sq`,
  `PaperLib.GelfandTriple.inclusionCLM_mem_nuclearOperators_of_two_step`: exact Hilbert–Schmidt
  criterion and nuclearity of two-step Hilbert–Schmidt compositions.
-/

public section

open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal

namespace PaperLib.GelfandTriple

section ScaleNorm

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Membership predicate for the Hilbert scale $\mathcal{H}_p$ attached to a Hilbert basis `b`
and spectral weight `w : ι → ℝ`: the weighted squared coefficients
`w i ^ (2 * p) * ‖b.repr v i‖ ^ 2` are summable. -/
def MemScale (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) : Prop :=
  Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2

theorem memScale_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    MemScale b w p v ↔ Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2 :=
  Iff.rfl

theorem memScale_iff_inner (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    MemScale b w p v ↔ Summable fun i ↦ (w i) ^ (2 * p) * ‖⟪b i, v⟫_𝕜‖ ^ 2 := by
  simp only [MemScale, b.repr_apply_apply]

/-- Weighted Hilbert scale norm $\left(\sum_i w_i^{2p} \|\langle b_i, v\rangle\|^2\right)^{1/2}$. -/
noncomputable def scaleNorm (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) : ℝ :=
  Real.sqrt (∑' i, (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2)

theorem scaleNorm_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    scaleNorm b w p v = Real.sqrt (∑' i, (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2) := by
  rfl

/-- `scaleNorm` is always nonnegative. -/
theorem scaleNorm_nonneg (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    0 ≤ scaleNorm b w p v :=
  Real.sqrt_nonneg _

/-- For nonnegative spectral weights, the square of `scaleNorm` equals the weighted series. -/
theorem scaleNorm_sq (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ℝ) (v : H) :
    (scaleNorm b w p v) ^ 2 = ∑' i, (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (hw i) _) (sq_nonneg _))

@[simp]
theorem scaleNorm_zero (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) :
    scaleNorm b w p 0 = 0 := by
  simp [scaleNorm]

/-- `scaleNorm` is homogeneous with respect to scalar multiplication. -/
theorem scaleNorm_smul (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (c : 𝕜) (v : H) :
    scaleNorm b w p (c • v) = ‖c‖ * scaleNorm b w p v := by
  rw [scaleNorm, scaleNorm]
  have hterm :
      (fun i ↦ (w i) ^ (2 * p) * ‖b.repr (c • v) i‖ ^ 2) =
        fun i ↦ ‖c‖ ^ 2 * ((w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2) := by
    ext i
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  rw [hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

@[simp]
theorem scaleNorm_neg (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    scaleNorm b w p (-v) = scaleNorm b w p v := by
  simpa using scaleNorm_smul b w p (-1 : 𝕜) v

@[simp]
theorem memScale_zero (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) :
    MemScale b w p 0 := by
  simp [MemScale]

/-- `MemScale` is closed under scalar multiplication. -/
theorem memScale_smul (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (c : 𝕜) {v : H}
    (hv : MemScale b w p v) : MemScale b w p (c • v) := by
  have hterm :
      (fun i ↦ (w i) ^ (2 * p) * ‖b.repr (c • v) i‖ ^ 2) =
        fun i ↦ ‖c‖ ^ 2 * ((w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2) := by
    ext i
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  rw [MemScale, hterm]
  exact hv.mul_left (‖c‖ ^ 2)

/-- `MemScale` is closed under negation. -/
theorem memScale_neg (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) {v : H}
    (hv : MemScale b w p v) : MemScale b w p (-v) := by
  simpa using memScale_smul b w p (-1 : 𝕜) hv

@[simp]
theorem memScale_neg_iff (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    MemScale b w p (-v) ↔ MemScale b w p v :=
  ⟨fun h ↦ by simpa using memScale_neg b w p h, memScale_neg b w p⟩

/-- `MemScale` is closed under addition. -/
theorem memScale_add (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) {u v : H}
    (hu : MemScale b w p u) (hv : MemScale b w p v) : MemScale b w p (u + v) := by
  refine Summable.of_norm_bounded ((hu.abs.mul_left 2).add (hv.abs.mul_left 2)) fun i ↦ ?_
  simp only [map_add, lp.coeFn_add, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_sq]
  have hnorm : ‖b.repr u i + b.repr v i‖ ^ 2 ≤ 2 * ‖b.repr u i‖ ^ 2 + 2 * ‖b.repr v i‖ ^ 2 := by
    have htri : ‖b.repr u i + b.repr v i‖ ≤ ‖b.repr u i‖ + ‖b.repr v i‖ := norm_add_le _ _
    have hsq : ‖b.repr u i + b.repr v i‖ ^ 2 ≤ (‖b.repr u i‖ + ‖b.repr v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖b.repr u i‖ - ‖b.repr v i‖)]
  have hmul := mul_le_mul_of_nonneg_left hnorm (abs_nonneg ((w i) ^ (2 * p)))
  linarith

/-- `MemScale` is closed under subtraction. -/
theorem memScale_sub (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) {u v : H}
    (hu : MemScale b w p u) (hv : MemScale b w p v) : MemScale b w p (u - v) := by
  rw [sub_eq_add_neg]
  exact memScale_add b w p hu (memScale_neg b w p hv)

@[simp]
theorem memScale_basis (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (i : ι) :
    MemScale b w p (b i) := by
  classical
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  have hne : j ≠ i := Finset.mem_singleton.not.mp hj
  simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hne]

/-- The scale norm of a basis vector `b i` with nonnegative weight is `(w i) ^ p`. -/
theorem scaleNorm_basis (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} {i : ι}
    (hi : 0 ≤ w i) (p : ℝ) : scaleNorm b w p (b i) = (w i) ^ p := by
  classical
  rw [scaleNorm]
  have hsum : ∑' j, (w j) ^ (2 * p) * ‖b.repr (b i) j‖ ^ 2 = (w i) ^ (2 * p) := by
    rw [tsum_eq_single i]
    · simp [b.repr_self, lp.single_apply]
    · intro j hj
      simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hj]
  rw [hsum, mul_comm (2 : ℝ) p, Real.rpow_mul hi, Real.rpow_two,
    Real.sqrt_sq (Real.rpow_nonneg hi p)]

@[simp]
theorem memScale_zero_exp (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) :
    MemScale b w 0 v := by
  rw [memScale_iff_inner]
  simpa only [mul_zero, Real.rpow_zero, one_mul] using b.summable_norm_sq_inner v

@[simp]
theorem scaleNorm_zero_exp (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) :
    scaleNorm b w 0 v = ‖v‖ := by
  rw [scaleNorm]
  have hsum : ∑' i, (w i) ^ (2 * (0 : ℝ)) * ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [mul_zero, Real.rpow_zero, one_mul, b.repr_apply_apply] using b.tsum_norm_sq_inner v
  rw [hsum, Real.sqrt_sq (norm_nonneg v)]

private theorem rpow_two_mul_le_of_le {w : ι → ℝ} {c p q : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ w i) (hpq : p ≤ q) (i : ι) :
    (w i) ^ (2 * p) ≤ c ^ (2 * (p - q)) * (w i) ^ (2 * q) := by
  have hi : 0 < w i := hc.trans_le (hlow i)
  have hsplit : (w i) ^ (2 * p) = (w i) ^ (2 * (p - q)) * (w i) ^ (2 * q) := by
    rw [← Real.rpow_add hi]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hc (hlow i) (by linarith))
    (Real.rpow_nonneg hi.le _)

/-- Monotonicity of scale membership when `c ≤ w i` for a positive constant `c`. -/
theorem MemScale.mono {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {c p q : ℝ} {v : H}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hpq : p ≤ q) (hv : MemScale b w q v) :
    MemScale b w p v := by
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hv.mul_left (c ^ (2 * (p - q))))
  · exact mul_nonneg (Real.rpow_nonneg (hc.trans_le (hlow i)).le _) (sq_nonneg _)
  · calc
      (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2
          ≤ (c ^ (2 * (p - q)) * (w i) ^ (2 * q)) * ‖b.repr v i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
      _ = c ^ (2 * (p - q)) * ((w i) ^ (2 * q) * ‖b.repr v i‖ ^ 2) := by ring

/-- Scale membership holds automatically for nonpositive exponents when `1 ≤ w i`. -/
theorem MemScale.of_nonpos (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p : ℝ} (hp : p ≤ 0) (v : H) : MemScale b w p v :=
  MemScale.mono zero_lt_one hw hp (memScale_zero_exp b w v)

/-- Scale norm comparison for `p ≤ q` when `c ≤ w i` for `c > 0`. -/
theorem scaleNorm_le_mul_of_le (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} {c p q : ℝ} {v : H}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hpq : p ≤ q) (hv : MemScale b w q v) :
    scaleNorm b w p v ≤ c ^ (p - q) * scaleNorm b w q v := by
  have hsum :
      ∑' i, (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2 ≤
        c ^ (2 * (p - q)) * ∑' i, (w i) ^ (2 * q) * ‖b.repr v i‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine (hv.mono hc hlow hpq).tsum_le_tsum (fun i ↦ ?_) (hv.mul_left (c ^ (2 * (p - q))))
    calc
      (w i) ^ (2 * p) * ‖b.repr v i‖ ^ 2
          ≤ (c ^ (2 * (p - q)) * (w i) ^ (2 * q)) * ‖b.repr v i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
      _ = c ^ (2 * (p - q)) * ((w i) ^ (2 * q) * ‖b.repr v i‖ ^ 2) := by ring
  calc
    scaleNorm b w p v
        ≤ Real.sqrt (c ^ (2 * (p - q)) * ∑' i, (w i) ^ (2 * q) * ‖b.repr v i‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (c ^ (2 * (p - q))) * scaleNorm b w q v :=
      Real.sqrt_mul (Real.rpow_nonneg hc.le _) _
    _ = c ^ (p - q) * scaleNorm b w q v := by
      rw [mul_comm (2 : ℝ) (p - q), Real.rpow_mul hc.le, Real.rpow_two,
        Real.sqrt_sq (Real.rpow_nonneg hc.le _)]

/-- When `1 ≤ w i`, the scale norms are monotone in `p`. -/
theorem scaleNorm_le_of_le (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℝ} (hpq : p ≤ q) {v : H} (hv : MemScale b w q v) :
    scaleNorm b w p v ≤ scaleNorm b w q v := by
  simpa using scaleNorm_le_mul_of_le b zero_lt_one hw hpq hv

/-- Ambient norm bound by the `p`-th scale norm for `0 ≤ p` and `1 ≤ w i`. -/
theorem norm_le_scaleNorm (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p : ℝ} (hp : 0 ≤ p) {v : H} (hv : MemScale b w p v) :
    ‖v‖ ≤ scaleNorm b w p v := by
  simpa only [scaleNorm_zero_exp] using scaleNorm_le_of_le b hw hp hv

/-- Ambient `𝕜`-subspace of `H` consisting of vectors in the `p`-th Hilbert scale. -/
def scaleSubmodule (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) : Submodule 𝕜 H where
  carrier := {v | MemScale b w p v}
  add_mem' hu hv := memScale_add b w p hu hv
  zero_mem' := memScale_zero b w p
  smul_mem' c _ hv := memScale_smul b w p c hv

@[simp]
theorem mem_scaleSubmodule (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℝ) (v : H) :
    v ∈ scaleSubmodule b w p ↔ MemScale b w p v :=
  Iff.rfl

end ScaleNorm

section ScaleSpaceDef

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma weight_pos {w : ι → ℝ} (hlow : ∀ i, 1 ≤ w i) (i : ι) : 0 < w i :=
  zero_lt_one.trans_le (hlow i)

private lemma weight_nonneg {w : ι → ℝ} (hlow : ∀ i, 1 ≤ w i) (i : ι) : 0 ≤ w i :=
  (weight_pos hlow i).le

/-- The Hilbert scale space $\mathcal{H}_p$ ($p \ge 0$) associated to a Hilbert basis
`b : HilbertBasis ι 𝕜 H`, spectral weights `w : ι → ℝ` satisfying `1 ≤ w i`, and nonnegative
order `p : ℝ≥0`. -/
@[ext]
structure ScaleSpace (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0) where
  /-- The underlying vector in the ambient Hilbert space `H`. -/
  val : H
  /-- Membership of `val` in the `p`-th Hilbert scale. -/
  mem : MemScale b w (p : ℝ) val

namespace ScaleSpace

section Instances

variable {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {hlow : ∀ i, 1 ≤ w i} {p : ℝ≥0}

/-- Additive commutative group structure on `ScaleSpace` (backing the normed/inner instances). -/
@[instance_reducible]
def rawAddCommGroup : AddCommGroup (ScaleSpace b w hlow p) :=
  let _ : Zero (ScaleSpace b w hlow p) := ⟨⟨0, memScale_zero b w (p : ℝ)⟩⟩
  let _ : Add (ScaleSpace b w hlow p) :=
    ⟨fun u v ↦ ⟨u.val + v.val, memScale_add b w (p : ℝ) u.mem v.mem⟩⟩
  let _ : Neg (ScaleSpace b w hlow p) :=
    ⟨fun u ↦ ⟨-u.val, memScale_neg b w (p : ℝ) u.mem⟩⟩
  let _ : Sub (ScaleSpace b w hlow p) :=
    ⟨fun u v ↦ ⟨u.val - v.val, memScale_sub b w (p : ℝ) u.mem v.mem⟩⟩
  { add_assoc := fun u v w ↦ by ext; exact add_assoc u.val v.val w.val
    zero_add := fun u ↦ by ext; exact zero_add u.val
    add_zero := fun u ↦ by ext; exact add_zero u.val
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun u ↦ by ext; exact neg_add_cancel u.val
    add_comm := fun u v ↦ by ext; exact add_comm u.val v.val
    sub_eq_add_neg := fun u v ↦ by ext; exact sub_eq_add_neg u.val v.val }

/-- `𝕜`-module structure on `ScaleSpace` (backing the inner-product instance). -/
@[instance_reducible]
def rawModule :
    @Module 𝕜 (ScaleSpace b w hlow p) _
      (rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p)).toAddCommMonoid :=
  let _ := rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p)
  let _ : SMul 𝕜 (ScaleSpace b w hlow p) :=
    ⟨fun c u ↦ ⟨c • u.val, memScale_smul b w (p : ℝ) c u.mem⟩⟩
  { one_smul := fun u ↦ by ext; exact one_smul 𝕜 u.val
    mul_smul := fun c₁ c₂ u ↦ by ext; exact mul_smul c₁ c₂ u.val
    smul_zero := fun c ↦ by ext; exact smul_zero c
    smul_add := fun c u v ↦ by ext; exact smul_add c u.val v.val
    add_smul := fun c₁ c₂ u ↦ by ext; exact add_smul c₁ c₂ u.val
    zero_smul := fun u ↦ by ext; exact zero_smul 𝕜 u.val }

/-- Summability of the series defining the `ScaleSpace` inner product. -/
theorem summable_inner_terms (u v : ScaleSpace b w hlow p) :
    Summable fun i ↦
      ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i := by
  refine Summable.of_norm_bounded (u.mem.add v.mem) fun i ↦ ?_
  have hwp : 0 ≤ (w i) ^ (2 * (p : ℝ)) := Real.rpow_nonneg (weight_nonneg hlow i) _
  have hnorm :
      ‖((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i‖ =
        (w i) ^ (2 * (p : ℝ)) * (‖b.repr u.val i‖ * ‖b.repr v.val i‖) := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hwp, RCLike.norm_conj, mul_assoc]
  have hxy :
      ‖b.repr u.val i‖ * ‖b.repr v.val i‖ ≤ ‖b.repr u.val i‖ ^ 2 + ‖b.repr v.val i‖ ^ 2 := by
    nlinarith [sq_nonneg (‖b.repr u.val i‖ - ‖b.repr v.val i‖)]
  rw [hnorm]
  calc
    (w i) ^ (2 * (p : ℝ)) * (‖b.repr u.val i‖ * ‖b.repr v.val i‖)
        ≤ (w i) ^ (2 * (p : ℝ)) * (‖b.repr u.val i‖ ^ 2 + ‖b.repr v.val i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hxy hwp
    _ = (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2 +
          (w i) ^ (2 * (p : ℝ)) * ‖b.repr v.val i‖ ^ 2 := by
      ring

/-- The `InnerProductSpace.Core 𝕜` structure underlying `ScaleSpace`. -/
@[instance_reducible]
noncomputable def innerProductCore :
    @InnerProductSpace.Core 𝕜 (ScaleSpace b w hlow p) _
      (rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p))
      (rawModule (b := b) (w := w) (hlow := hlow) (p := p)) :=
  let _ := rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p)
  let _ := rawModule (b := b) (w := w) (hlow := hlow) (p := p)
  { inner := fun u v ↦
      ∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i
    conj_inner_symm := fun u v ↦ by
      have h1 := (RCLike.conjCLE (K := 𝕜)).map_tsum (L := .unconditional ι) (f := fun i ↦
        ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr v.val i) * b.repr u.val i)
      simp only [RCLike.conjCLE_apply] at h1
      change conj (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
          conj (b.repr v.val i) * b.repr u.val i) =
        ∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i
      rw [h1]
      congr 1
      ext i
      simp only [map_mul, RCLike.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    re_inner_nonneg := fun u ↦ by
      have h1 := (RCLike.reCLM (K := 𝕜)).map_tsum (summable_inner_terms u u)
      simp only [RCLike.reCLM_apply] at h1
      change 0 ≤ RCLike.re
        (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr u.val i)
      rw [h1]
      refine tsum_nonneg fun i ↦ ?_
      have hmul :
          conj (b.repr u.val i) * b.repr u.val i = ((‖b.repr u.val i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
      rw [mul_assoc, hmul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact mul_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) _) (sq_nonneg _)
    add_left := fun u₁ u₂ v ↦ by
      have hadd : (u₁ + u₂).val = u₁.val + u₂.val := rfl
      have hterm :
          (fun i ↦ ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
              conj (b.repr (u₁ + u₂).val i) * b.repr v.val i) =
            fun i ↦ ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u₁.val i) * b.repr v.val i +
              ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u₂.val i) * b.repr v.val i := by
        ext i
        rw [hadd]
        simp only [map_add, lp.coeFn_add, Pi.add_apply]
        ring
      change (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
          conj (b.repr (u₁ + u₂).val i) * b.repr v.val i) =
        (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u₁.val i) * b.repr v.val i) +
          (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u₂.val i) * b.repr v.val i)
      rw [hterm]
      exact (summable_inner_terms u₁ v).tsum_add (summable_inner_terms u₂ v)
    smul_left := fun u v c ↦ by
      have hsmul : (c • u).val = c • u.val := rfl
      have hterm :
          (fun i ↦ ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
              conj (b.repr (c • u).val i) * b.repr v.val i) =
            fun i ↦ conj c *
              (((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i) := by
        ext i
        rw [hsmul]
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      change (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
          conj (b.repr (c • u).val i) * b.repr v.val i) =
        conj c * ∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i
      rw [hterm, tsum_mul_left]
    definite := fun u hu ↦ by
      have hre := congr_arg RCLike.re hu
      rw [map_zero] at hre
      change RCLike.re
          (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr u.val i) = 0
        at hre
      have h1 := (RCLike.reCLM (K := 𝕜)).map_tsum (summable_inner_terms u u)
      simp only [RCLike.reCLM_apply] at h1
      rw [h1] at hre
      have hsq : ∑' i, (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2 = 0 := by
        refine hre.symm.trans (tsum_congr fun i ↦ ?_) |>.symm
        have hmul :
            conj (b.repr u.val i) * b.repr u.val i = ((‖b.repr u.val i‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
        rw [mul_assoc, hmul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hzero : ∀ i, (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2 = 0 := fun i ↦
        le_antisymm
          (hsq ▸ u.mem.le_tsum i fun j _ ↦
            mul_nonneg (Real.rpow_nonneg (weight_nonneg hlow j) _) (sq_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) _) (sq_nonneg _))
      have hval0 : u.val = 0 := by
        apply b.repr.injective
        ext i
        simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
        have hpos : (w i) ^ (2 * (p : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (weight_pos hlow i) _).ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i)).resolve_left hpos))
      ext
      exact hval0 }

/-- Normed additive commutative group structure on `ScaleSpace`. -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ScaleSpace b w hlow p) :=
  @InnerProductSpace.Core.toNormedAddCommGroup 𝕜 (ScaleSpace b w hlow p) _
    (rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p))
    (rawModule (b := b) (w := w) (hlow := hlow) (p := p))
    (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p))

/-- The norm on `ScaleSpace` equals `scaleNorm`. -/
theorem norm_eq_scaleNorm (u : ScaleSpace b w hlow p) :
    ‖u‖ = scaleNorm b w (p : ℝ) u.val := by
  have h1 := (RCLike.reCLM (K := 𝕜)).map_tsum (summable_inner_terms u u)
  simp only [RCLike.reCLM_apply] at h1
  change Real.sqrt (RCLike.re
      (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr u.val i)) =
    Real.sqrt (∑' i, (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2)
  rw [h1]
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hmul : conj (b.repr u.val i) * b.repr u.val i = ((‖b.repr u.val i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
  rw [mul_assoc, hmul, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- `𝕜`-inner product space structure on `ScaleSpace`. -/
@[instance_reducible]
noncomputable instance instInnerProductSpace :
    InnerProductSpace 𝕜 (ScaleSpace b w hlow p) :=
  let _ := rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p)
  let _ := rawModule (b := b) (w := w) (hlow := hlow) (p := p)
  { toNormedSpace :=
      @InnerProductSpace.Core.toNormedSpace 𝕜 (ScaleSpace b w hlow p) _
        (rawAddCommGroup (b := b) (w := w) (hlow := hlow) (p := p))
        (rawModule (b := b) (w := w) (hlow := hlow) (p := p))
        (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p)).toCore
    inner := (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p)).inner
    norm_sq_eq_re_inner := fun u ↦ by
      rw [norm_eq_scaleNorm, scaleNorm_sq b (weight_nonneg hlow) (p : ℝ) u.val]
      have h1 := (RCLike.reCLM (K := 𝕜)).map_tsum (summable_inner_terms u u)
      simp only [RCLike.reCLM_apply] at h1
      change (∑' i, (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2) =
        RCLike.re (∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr u.val i)
      rw [h1]
      refine tsum_congr fun i ↦ ?_
      have hmul :
          conj (b.repr u.val i) * b.repr u.val i = ((‖b.repr u.val i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
      rw [mul_assoc, hmul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    conj_inner_symm := (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p)).conj_inner_symm
    add_left := (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p)).add_left
    smul_left := (innerProductCore (b := b) (w := w) (hlow := hlow) (p := p)).smul_left }

@[simp] theorem val_zero : (0 : ScaleSpace b w hlow p).val = 0 := by rfl

@[simp] theorem val_add (u v : ScaleSpace b w hlow p) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : ScaleSpace b w hlow p) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : ScaleSpace b w hlow p) : (u - v).val = u.val - v.val := by rfl

@[simp]
theorem val_smul (c : 𝕜) (u : ScaleSpace b w hlow p) : (c • u).val = c • u.val := by rfl

/-- Explicit series formula for the inner product on `ScaleSpace`. -/
theorem inner_def (u v : ScaleSpace b w hlow p) :
    ⟪u, v⟫_𝕜 =
      ∑' i, ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i := by
  rfl

/-- Unconditional `HasSum` version of `inner_def`. -/
theorem hasSum_inner (u v : ScaleSpace b w hlow p) :
    HasSum (fun i ↦ ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) * b.repr v.val i)
      ⟪u, v⟫_𝕜 :=
  (summable_inner_terms u v).hasSum

/-- Weighted coordinates of an element of `ScaleSpace` belong to `ℓ²(ι, 𝕜)`. -/
theorem memℓp_toLp (u : ScaleSpace b w hlow p) :
    Memℓp (fun i ↦ ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine u.mem.congr fun i ↦ ?_
  have hwp : 0 ≤ (w i) ^ (p : ℝ) := Real.rpow_nonneg (weight_nonneg hlow i) (p : ℝ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg hwp, mul_pow]
  rw [← Real.rpow_two ((w i) ^ (p : ℝ)), ← Real.rpow_mul (weight_nonneg hlow i),
    mul_comm (p : ℝ) (2 : ℝ)]

/-- Embedding of an ambient basis vector `b i` into `ScaleSpace b w hlow p`. -/
noncomputable def basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (i : ι) : ScaleSpace b w hlow p :=
  ⟨b i, memScale_basis b w (p : ℝ) i⟩

@[simp]
theorem basisVec_val (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0)
    (i : ι) : (basisVec b w hlow p i).val = b i := by
  rfl

@[simp]
theorem norm_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0)
    (i : ι) : ‖basisVec b w hlow p i‖ = (w i) ^ (p : ℝ) := by
  rw [norm_eq_scaleNorm, basisVec_val, scaleNorm_basis b (weight_nonneg hlow i) (p : ℝ)]

/-- Inner product with `basisVec b w hlow p i` extracts the weighted coordinate
`(w i) ^ (2 * (p : ℝ)) * ⟪b i, v.val⟫_𝕜`. -/
theorem inner_basisVec_left (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (i : ι) (v : ScaleSpace b w hlow p) :
    ⟪basisVec b w hlow p i, v⟫_𝕜 = ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * b.repr v.val i := by
  classical
  rw [inner_def]
  have hterm :
      (fun j ↦ ((w j ^ (2 * (p : ℝ)) : ℝ) : 𝕜) *
          conj (b.repr (basisVec b w hlow p i).val j) * b.repr v.val j) =
        fun j ↦ if j = i then ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * b.repr v.val i else 0 := by
    ext j
    simp only [basisVec_val, b.repr_self, lp.single_apply]
    split_ifs with hj
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hterm, tsum_ite_eq]

/-- Right-slot inner product with `basisVec b w hlow p i`. -/
theorem inner_basisVec_right (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (u : ScaleSpace b w hlow p) (i : ι) :
    ⟪u, basisVec b w hlow p i⟫_𝕜 =
      ((w i ^ (2 * (p : ℝ)) : ℝ) : 𝕜) * conj (b.repr u.val i) := by
  rw [← inner_conj_symm, inner_basisVec_left, map_mul, RCLike.conj_ofReal]

end Instances

section Equivalences

/-- Canonical `𝕜`-linear isometric equivalence between `ScaleSpace b w hlow p` and
`lp (fun _ : ι ↦ 𝕜) 2`. -/
noncomputable def toLpEquiv (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) : ScaleSpace b w hlow p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := by
  have hfrom : ∀ f : lp (fun _ : ι ↦ 𝕜) 2,
      Memℓp (fun i ↦ ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * f i) 2 := by
    intro f
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hf : Summable fun i ↦ ‖f i‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hf
    have hw0 : 0 ≤ w i := zero_le_one.trans (hlow i)
    have hpow : ((w i) ^ (-(p : ℝ))) ^ 2 ≤ 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hw0]
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (hlow i)
        (by linarith [p.coe_nonneg])
    have hw_neg_nonneg : 0 ≤ (w i) ^ (-(p : ℝ)) :=
      Real.rpow_nonneg hw0 (-(p : ℝ))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg hw_neg_nonneg, mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact
    { toFun := fun u ↦ ⟨fun i ↦ ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i, memℓp_toLp u⟩
      map_add' := fun u v ↦ by
        ext i
        change ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr (u.val + v.val) i =
          ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i +
            ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr v.val i
        simp [mul_add]
      map_smul' := fun r u ↦ by
        ext i
        change ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr (r • u.val) i =
          r * (((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i)
        simp [mul_left_comm]
      invFun := fun f ↦
        ⟨b.repr.symm ⟨fun i ↦ ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * f i, hfrom f⟩, by
          rw [MemScale]
          have hterm :
              (fun i ↦ (w i) ^ (2 * (p : ℝ)) *
                ‖b.repr (b.repr.symm
                  ⟨fun j ↦ ((w j ^ (-(p : ℝ)) : ℝ) : 𝕜) * f j, hfrom f⟩) i‖ ^ 2) =
                fun i ↦ ‖f i‖ ^ 2 := by
            ext i
            have hw_pos : 0 < w i := zero_lt_one.trans_le (hlow i)
            simp only [LinearIsometryEquiv.apply_symm_apply, norm_mul, RCLike.norm_ofReal,
              abs_of_nonneg (Real.rpow_nonneg hw_pos.le (-(p : ℝ))), mul_pow,
              ← mul_assoc]
            rw [← Real.rpow_two ((w i) ^ (-(p : ℝ))),
              ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
            have hexp : 2 * (p : ℝ) + -(p : ℝ) * 2 = 0 := by ring
            rw [hexp, Real.rpow_zero, one_mul]
          rw [hterm]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)⟩
      left_inv := fun u ↦ by
        ext
        apply b.repr.injective
        ext i
        simp only [LinearIsometryEquiv.apply_symm_apply]
        rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add (zero_lt_one.trans_le (hlow i)),
          neg_add_cancel, Real.rpow_zero, RCLike.ofReal_one, one_mul]
      right_inv := fun f ↦ by
        ext i
        simp only [LinearIsometryEquiv.apply_symm_apply]
        rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add (zero_lt_one.trans_le (hlow i)),
          add_neg_cancel, Real.rpow_zero, RCLike.ofReal_one, one_mul]
      norm_map' := fun u ↦ by
        set y : lp (fun _ : ι ↦ 𝕜) 2 :=
          ⟨fun i ↦ ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i, memℓp_toLp u⟩
        change ‖y‖ = ‖u‖
        have hnorm : ‖y‖ ^ 2 = ‖u‖ ^ 2 := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
          have hterm :
              (fun i ↦ ‖y i‖ ^ (2 : ENNReal).toReal) =
                fun i ↦ (w i) ^ (2 * (p : ℝ)) * ‖b.repr u.val i‖ ^ 2 := by
            ext i
            have hw0 : 0 ≤ w i := zero_le_one.trans (hlow i)
            have hwp : 0 ≤ (w i) ^ (p : ℝ) := Real.rpow_nonneg hw0 (p : ℝ)
            simp only [y, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal,
              abs_of_nonneg hwp, mul_pow]
            rw [← Real.rpow_two ((w i) ^ (p : ℝ)), ← Real.rpow_mul hw0,
              mul_comm (p : ℝ) (2 : ℝ)]
          rw [hterm] at hlp
          rw [norm_eq_scaleNorm, scaleNorm_sq b (fun i ↦ zero_le_one.trans (hlow i)) (p : ℝ) u.val]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
        nlinarith [norm_nonneg u, norm_nonneg y] }

@[simp]
theorem toLpEquiv_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0)
    (u : ScaleSpace b w hlow p) (i : ι) :
    toLpEquiv b w hlow p u i = ((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr u.val i := by
  rfl

@[simp]
theorem repr_toLpEquiv_symm (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0)
    (f : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    b.repr ((toLpEquiv b w hlow p).symm f).val i = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * f i := by
  have h := congrArg (fun z : lp (fun _ : ι ↦ 𝕜) 2 ↦ z i)
    ((toLpEquiv b w hlow p).apply_symm_apply f)
  rw [toLpEquiv_apply] at h
  calc
    b.repr ((toLpEquiv b w hlow p).symm f).val i
        = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) *
            (((w i ^ (p : ℝ) : ℝ) : 𝕜) * b.repr ((toLpEquiv b w hlow p).symm f).val i) := by
          rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add (weight_pos hlow i),
            neg_add_cancel, Real.rpow_zero, RCLike.ofReal_one, one_mul]
    _ = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * f i := by rw [h]

/-- `ScaleSpace b w hlow p` is a complete Hilbert space. -/
instance completeSpace (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0) :
    CompleteSpace (ScaleSpace b w hlow p) := by
  let e := toLpEquiv b w hlow p
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

/-- Canonical orthonormal Hilbert basis `{ w_i^{-p} b_i }` of `ScaleSpace b w hlow p`. -/
noncomputable def hilbertBasis (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) : HilbertBasis ι 𝕜 (ScaleSpace b w hlow p) :=
  HilbertBasis.ofRepr (toLpEquiv b w hlow p)

@[simp]
theorem hilbertBasis_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (i : ι) :
    hilbertBasis b w hlow p i = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) • basisVec b w hlow p i := by
  classical
  ext
  apply b.repr.injective
  ext j
  change b.repr ((toLpEquiv b w hlow p).symm (lp.single 2 i 1)).val j =
    b.repr (((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) • basisVec b w hlow p i).val j
  rw [repr_toLpEquiv_symm, val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    basisVec_val, b.repr_self, lp.single_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

/-- Expresses `basisVec b w hlow p i` in terms of `hilbertBasis`. -/
theorem basisVec_eq_smul_hilbertBasis (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (i : ι) :
    basisVec b w hlow p i = ((w i ^ (p : ℝ) : ℝ) : 𝕜) • hilbertBasis b w hlow p i := by
  rw [hilbertBasis_apply, smul_smul, ← RCLike.ofReal_mul, ← Real.rpow_add (weight_pos hlow i),
    add_neg_cancel, Real.rpow_zero, RCLike.ofReal_one, one_smul]

/-- Canonical linear isometric equivalence identifying `ScaleSpace b w hlow 0` with `H`. -/
noncomputable def zeroEquiv (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) :
    ScaleSpace b w hlow 0 ≃ₗᵢ[𝕜] H where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, memScale_zero_exp b w v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖
    rw [norm_eq_scaleNorm, NNReal.coe_zero, scaleNorm_zero_exp]

@[simp]
theorem zeroEquiv_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (u : ScaleSpace b w hlow 0) :
    zeroEquiv b w hlow u = u.val := by
  rfl

@[simp]
theorem zeroEquiv_symm_val (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (v : H) :
    ((zeroEquiv b w hlow).symm v).val = v := by
  rfl

end Equivalences

end ScaleSpace

end ScaleSpaceDef

section InclusionsAndDuality

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Continuous inclusion $\mathcal{H}_q \to \mathcal{H}_p$ for `p ≤ q` and weights `1 ≤ w i`. -/
noncomputable def inclusionCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    ScaleSpace b w hlow q →L[𝕜] ScaleSpace b w hlow p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, MemScale.mono zero_lt_one hlow hpq u.mem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun u ↦ by
      rw [one_mul, ScaleSpace.norm_eq_scaleNorm, ScaleSpace.norm_eq_scaleNorm]
      exact scaleNorm_le_of_le b hlow hpq u.mem

@[simp]
theorem inclusionCLM_val (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) (u : ScaleSpace b w hlow q) :
    (inclusionCLM b w hlow hpq u).val = u.val := by
  rfl

@[simp]
theorem inclusionCLM_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) (i : ι) :
    inclusionCLM b w hlow hpq (ScaleSpace.basisVec b w hlow q i) =
      ScaleSpace.basisVec b w hlow p i := by
  rfl

/-- Operator norm of `inclusionCLM` is at most `1`. -/
theorem norm_inclusionCLM_le (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    ‖inclusionCLM b w hlow hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise norm contraction of `inclusionCLM`. -/
theorem norm_inclusionCLM_apply_le (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) (u : ScaleSpace b w hlow q) :
    ‖inclusionCLM b w hlow hpq u‖ ≤ ‖u‖ := by
  rw [ScaleSpace.norm_eq_scaleNorm, ScaleSpace.norm_eq_scaleNorm]
  exact scaleNorm_le_of_le b hlow hpq u.mem

/-- `inclusionCLM` is injective. -/
theorem inclusionCLM_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    Function.Injective (inclusionCLM b w hlow hpq) := fun _ _ huv ↦
  ScaleSpace.ext (by simpa only [inclusionCLM_val] using congrArg ScaleSpace.val huv)

/-- Functoriality of `inclusionCLM`. -/
theorem inclusionCLM_comp (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q r : ℝ≥0} (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM b w hlow hpq).comp (inclusionCLM b w hlow hqr) =
      inclusionCLM b w hlow (hpq.trans hqr) := by
  rfl

@[simp]
theorem inclusionCLM_self (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i) (p : ℝ≥0) :
    inclusionCLM b w hlow (le_refl p) = ContinuousLinearMap.id 𝕜 (ScaleSpace b w hlow p) := by
  rfl

/-- Canonical continuous embedding `ScaleSpace b w hlow p →L[𝕜] H`. -/
noncomputable def toAmbientCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) : ScaleSpace b w hlow p →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := ScaleSpace.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun u ↦ by
      rw [one_mul, ScaleSpace.norm_eq_scaleNorm]
      exact norm_le_scaleNorm b hlow p.coe_nonneg u.mem

@[simp]
theorem toAmbientCLM_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (u : ScaleSpace b w hlow p) :
    toAmbientCLM b w hlow p u = u.val := by
  rfl

/-- The image of `inclusionCLM` is dense in `ScaleSpace b w hlow p`. -/
theorem inclusionCLM_denseRange (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    DenseRange (inclusionCLM b w hlow hpq) := by
  let e := ScaleSpace.hilbertBasis b w hlow p
  refine dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  refine mem_closure_of_tendsto (e.hasSum_repr x) (Filter.Eventually.of_forall fun s ↦ ?_)
  let y : ScaleSpace b w hlow q :=
    ∑ i ∈ s, e.repr x i • ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) • ScaleSpace.basisVec b w hlow q i
  refine ⟨y, ?_⟩
  simp only [y, map_sum, map_smul, inclusionCLM_basisVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ScaleSpace.hilbertBasis_apply]

/-- Canonical dual restriction map
`StrongDual 𝕜 (ScaleSpace b w hlow p) →L[𝕜] StrongDual 𝕜 (ScaleSpace b w hlow q)` for `p ≤ q`. -/
noncomputable def dualRestrictCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    StrongDual 𝕜 (ScaleSpace b w hlow p) →L[𝕜] StrongDual 𝕜 (ScaleSpace b w hlow q) :=
  ContinuousLinearMap.precomp 𝕜 (inclusionCLM b w hlow hpq)

@[simp]
theorem dualRestrictCLM_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q)
    (Φ : StrongDual 𝕜 (ScaleSpace b w hlow p)) (u : ScaleSpace b w hlow q) :
    dualRestrictCLM b w hlow hpq Φ u = Φ (inclusionCLM b w hlow hpq u) := by
  rfl

/-- Contraction of dual norms: `‖dualRestrictCLM ... Φ‖ ≤ ‖Φ‖`. -/
theorem norm_dualRestrictCLM_apply_le (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) (Φ : StrongDual 𝕜 (ScaleSpace b w hlow p)) :
    ‖dualRestrictCLM b w hlow hpq Φ‖ ≤ ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun u ↦ ?_
  rw [dualRestrictCLM_apply]
  calc
    ‖Φ (inclusionCLM b w hlow hpq u)‖ ≤ ‖Φ‖ * ‖inclusionCLM b w hlow hpq u‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_inclusionCLM_apply_le b w hlow hpq u)
        (norm_nonneg Φ)

/-- Functoriality of dual restriction. -/
theorem dualRestrictCLM_comp (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q r : ℝ≥0} (hpq : p ≤ q) (hqr : q ≤ r) :
    (dualRestrictCLM b w hlow hqr).comp (dualRestrictCLM b w hlow hpq) =
      dualRestrictCLM b w hlow (hpq.trans hqr) := by
  rfl

/-- Dual restriction is injective. -/
theorem dualRestrictCLM_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    {p q : ℝ≥0} (hpq : p ≤ q) :
    Function.Injective (dualRestrictCLM b w hlow hpq) := fun Φ Ψ h ↦
  DFunLike.coe_injective (by
    have hd : DenseRange (inclusionCLM b w hlow hpq) := inclusionCLM_denseRange b w hlow hpq
    exact hd.equalizer Φ.continuous Ψ.continuous (funext fun v ↦ DFunLike.congr_fun h v))

section DualParseval

/-- Every continuous linear functional $\Phi \in \mathcal{H}_p^*$ (`1 ≤ w i`) has
square-summable weighted values $\sum_i w_i^{-2p} |\Phi(b_i)|^2 < \infty$. -/
theorem summable_dual_weight_sq (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (Φ : StrongDual 𝕜 (ScaleSpace b w hlow p)) :
    Summable fun i ↦ (w i) ^ (-2 * (p : ℝ)) * ‖Φ (ScaleSpace.basisVec b w hlow p i)‖ ^ 2 := by
  let e := ScaleSpace.hilbertBasis b w hlow p
  let u := (InnerProductSpace.toDual 𝕜 (ScaleSpace b w hlow p)).symm Φ
  have hsum : Summable fun i ↦ ‖⟪e i, u⟫_𝕜‖ ^ 2 := e.summable_norm_sq_inner u
  refine hsum.congr fun i ↦ ?_
  have hphi :
      Φ (ScaleSpace.basisVec b w hlow p i) = ((w i ^ (p : ℝ) : ℝ) : 𝕜) * ⟪u, e i⟫_𝕜 := by
    rw [ScaleSpace.basisVec_eq_smul_hilbertBasis b w hlow p i, map_smul, smul_eq_mul,
      ← InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (E := ScaleSpace b w hlow p)]
  rw [hphi, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) (p : ℝ)), mul_pow, norm_inner_symm,
    ← mul_assoc, ← Real.rpow_two ((w i) ^ (p : ℝ)), ← Real.rpow_mul (weight_nonneg hlow i),
    ← Real.rpow_add (weight_pos hlow i)]
  have hexp : -2 * (p : ℝ) + (p : ℝ) * 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- **Parseval identity on $\mathcal{H}_p^*$**: for `1 ≤ w i`,
$\|\Phi\|_{\mathcal{H}_p^*}^2 = \sum_i w_i^{-2p} |\Phi(b_i)|^2$. -/
theorem dual_norm_sq_eq_tsum (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) (Φ : StrongDual 𝕜 (ScaleSpace b w hlow p)) :
    ‖Φ‖ ^ 2 = ∑' i, (w i) ^ (-2 * (p : ℝ)) * ‖Φ (ScaleSpace.basisVec b w hlow p i)‖ ^ 2 := by
  let e := ScaleSpace.hilbertBasis b w hlow p
  let u := (InnerProductSpace.toDual 𝕜 (ScaleSpace b w hlow p)).symm Φ
  have hu_norm : ‖Φ‖ = ‖u‖ :=
    ((InnerProductSpace.toDual 𝕜 (ScaleSpace b w hlow p)).symm.norm_map Φ).symm
  rw [hu_norm, ← e.tsum_norm_sq_inner u]
  refine tsum_congr fun i ↦ ?_
  have hphi :
      Φ (ScaleSpace.basisVec b w hlow p i) = ((w i ^ (p : ℝ) : ℝ) : 𝕜) * ⟪u, e i⟫_𝕜 := by
    rw [ScaleSpace.basisVec_eq_smul_hilbertBasis b w hlow p i, map_smul, smul_eq_mul,
      ← InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (E := ScaleSpace b w hlow p)]
  rw [hphi, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) (p : ℝ)), mul_pow, norm_inner_symm,
    ← mul_assoc, ← Real.rpow_two ((w i) ^ (p : ℝ)), ← Real.rpow_mul (weight_nonneg hlow i),
    ← Real.rpow_add (weight_pos hlow i)]
  have hexp : -2 * (p : ℝ) + (p : ℝ) * 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- Converse to Parseval on $\mathcal{H}_p^*$: any coefficient family `f : ι → 𝕜` with
`Summable fun i ↦ w i ^ (-2 * (p : ℝ)) * ‖f i‖ ^ 2` uniquely determines
`Φ : StrongDual 𝕜 (ScaleSpace b w hlow p)` taking values `Φ (basisVec b w hlow p i) = f i`. -/
theorem existsUnique_dual_of_summable (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (hlow : ∀ i, 1 ≤ w i)
    (p : ℝ≥0) {f : ι → 𝕜}
    (hf : Summable fun i ↦ (w i) ^ (-2 * (p : ℝ)) * ‖f i‖ ^ 2) :
    ∃! Φ : StrongDual 𝕜 (ScaleSpace b w hlow p),
      ∀ i, Φ (ScaleSpace.basisVec b w hlow p i) = f i := by
  let e := ScaleSpace.hilbertBasis b w hlow p
  have hmem : Memℓp (fun i ↦ ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * conj (f i)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine hf.congr fun i ↦ ?_
    have hw_neg : 0 ≤ (w i) ^ (-(p : ℝ)) := Real.rpow_nonneg (weight_nonneg hlow i) (-(p : ℝ))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg hw_neg, RCLike.norm_conj, mul_pow]
    rw [← Real.rpow_two ((w i) ^ (-(p : ℝ))), ← Real.rpow_mul (weight_nonneg hlow i)]
    have hexp : -(p : ℝ) * 2 = -2 * (p : ℝ) := by ring
    rw [hexp]
  let g : lp (fun _ : ι ↦ 𝕜) 2 := ⟨fun i ↦ ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * conj (f i), hmem⟩
  let u := e.repr.symm g
  let Φ := InnerProductSpace.toDual 𝕜 (ScaleSpace b w hlow p) u
  refine ⟨Φ, fun i ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · have hue : ⟪e i, u⟫_𝕜 = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * conj (f i) := by
      rw [← e.repr_apply_apply]
      exact congrArg (fun z : lp (fun _ : ι ↦ 𝕜) 2 ↦ z i) (e.repr.apply_symm_apply g)
    rw [ScaleSpace.basisVec_eq_smul_hilbertBasis b w hlow p i, map_smul, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, ← inner_conj_symm, hue, map_mul, RCLike.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc, ← RCLike.ofReal_mul,
      ← Real.rpow_add (weight_pos hlow i), add_neg_cancel, Real.rpow_zero, RCLike.ofReal_one,
      one_mul]
  · ext x
    have hbasis : ∀ i, Ψ (e i) = Φ (e i) := fun i ↦ by
      rw [ScaleSpace.hilbertBasis_apply, map_smul, map_smul, hΨ i]
      congr 1
      rw [ScaleSpace.basisVec_eq_smul_hilbertBasis b w hlow p i, map_smul, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, ← inner_conj_symm]
      have hue : ⟪e i, u⟫_𝕜 = ((w i ^ (-(p : ℝ)) : ℝ) : 𝕜) * conj (f i) := by
        rw [← e.repr_apply_apply]
        exact congrArg (fun z : lp (fun _ : ι ↦ 𝕜) 2 ↦ z i) (e.repr.apply_symm_apply g)
      rw [hue, map_mul, RCLike.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
        ← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add (weight_pos hlow i), add_neg_cancel,
        Real.rpow_zero, RCLike.ofReal_one, one_mul]
    exact ((e.hasSum_repr x).mapL Ψ).unique ((e.hasSum_repr x).mapL Φ |>.congr_fun fun i ↦ by
      simp [hbasis i])

end DualParseval

section HilbertSchmidtNuclear

/-- Exact Hilbert–Schmidt energy of `inclusionCLM` relative to `ScaleSpace.hilbertBasis`. -/
theorem hilbertSchmidtEnergy_inclusionCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ)
    (hlow : ∀ i, 1 ≤ w i) {p q : ℝ≥0} (hpq : p ≤ q) :
    (inclusionCLM b w hlow hpq).hilbertSchmidtEnergy (ScaleSpace.hilbertBasis b w hlow q) =
      ∑' i, ENNReal.ofReal ((w i) ^ (2 * ((p : ℝ) - (q : ℝ)))) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine tsum_congr fun i ↦ ?_
  have hnorm :
      ‖inclusionCLM b w hlow hpq (ScaleSpace.hilbertBasis b w hlow q i)‖ =
        (w i) ^ ((p : ℝ) - (q : ℝ)) := by
    rw [ScaleSpace.hilbertBasis_apply, map_smul, inclusionCLM_basisVec, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) _),
      ScaleSpace.norm_basisVec, ← Real.rpow_add (weight_pos hlow i), neg_add_eq_sub,
      sub_eq_add_neg, add_comm]
  rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_pow (Real.rpow_nonneg (weight_nonneg hlow i) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (weight_nonneg hlow i), Nat.cast_ofNat,
    mul_comm ((p : ℝ) - (q : ℝ)) 2]

/-- **Hilbert–Schmidt criterion for scale inclusions**: for `p ≤ q` and `1 ≤ w i`,
`inclusionCLM : ScaleSpace q →L[𝕜] ScaleSpace p` is Hilbert–Schmidt if and only if
`Summable fun i ↦ (w i) ^ (2 * ((p : ℝ) - (q : ℝ)))`. -/
theorem isHilbertSchmidt_inclusionCLM_iff (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ)
    (hlow : ∀ i, 1 ≤ w i) {p q : ℝ≥0} (hpq : p ≤ q) :
    (inclusionCLM b w hlow hpq).IsHilbertSchmidt ↔
      Summable fun i ↦ (w i) ^ (2 * ((p : ℝ) - (q : ℝ))) := by
  let eq := ScaleSpace.hilbertBasis b w hlow q
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ eq,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ eq]
  refine summable_congr fun i ↦ ?_
  have hnorm : ‖inclusionCLM b w hlow hpq (eq i)‖ = (w i) ^ ((p : ℝ) - (q : ℝ)) := by
    simp only [eq, ScaleSpace.hilbertBasis_apply, map_smul, inclusionCLM_basisVec, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) _),
      ScaleSpace.norm_basisVec, ← Real.rpow_add (weight_pos hlow i)]
    ring_nf
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (weight_nonneg hlow i), Nat.cast_ofNat,
    mul_comm ((p : ℝ) - (q : ℝ)) 2]

/-- Exact squared Hilbert–Schmidt norm of `inclusionCLM`. -/
theorem hilbertSchmidtNorm_inclusionCLM_sq (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ)
    (hlow : ∀ i, 1 ≤ w i) {p q : ℝ≥0} (hpq : p ≤ q)
    (hhs : (inclusionCLM b w hlow hpq).IsHilbertSchmidt) :
    (inclusionCLM b w hlow hpq).hilbertSchmidtNorm ^ 2 =
      ∑' i, (w i) ^ (2 * ((p : ℝ) - (q : ℝ))) := by
  let eq := ScaleSpace.hilbertBasis b w hlow q
  rw [← hhs.tsum_norm_sq_apply eq]
  refine tsum_congr fun i ↦ ?_
  have hnorm : ‖inclusionCLM b w hlow hpq (eq i)‖ = (w i) ^ ((p : ℝ) - (q : ℝ)) := by
    simp only [eq, ScaleSpace.hilbertBasis_apply, map_smul, inclusionCLM_basisVec, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (weight_nonneg hlow i) _),
      ScaleSpace.norm_basisVec, ← Real.rpow_add (weight_pos hlow i)]
    ring_nf
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (weight_nonneg hlow i), Nat.cast_ofNat,
    mul_comm ((p : ℝ) - (q : ℝ)) 2]

/-- **Two-step nuclearity of scale inclusions**: if `p ≤ r ≤ q` and both inclusions
`inclusionCLM : ScaleSpace q → ScaleSpace r` and `inclusionCLM : ScaleSpace r → ScaleSpace p` are
Hilbert–Schmidt, then `inclusionCLM : ScaleSpace q → ScaleSpace p` belongs to
`TauCeti.nuclearOperators`. -/
theorem inclusionCLM_mem_nuclearOperators_of_two_step (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ)
    (hlow : ∀ i, 1 ≤ w i) {p r q : ℝ≥0} (hpr : p ≤ r) (hrq : r ≤ q)
    (hs₁ : Summable fun i ↦ (w i) ^ (2 * ((p : ℝ) - (r : ℝ))))
    (hs₂ : Summable fun i ↦ (w i) ^ (2 * ((r : ℝ) - (q : ℝ)))) :
    inclusionCLM b w hlow (hpr.trans hrq) ∈
      TauCeti.nuclearOperators 𝕜 (ScaleSpace b w hlow q) (ScaleSpace b w hlow p) := by
  rw [TauCeti.mem_nuclearOperators_iff_mem_traceClass, ← inclusionCLM_comp b w hlow hpr hrq]
  exact ((isHilbertSchmidt_inclusionCLM_iff b w hlow hpr).2 hs₁).comp_mem_traceClass
    ((isHilbertSchmidt_inclusionCLM_iff b w hlow hrq).2 hs₂)

end HilbertSchmidtNuclear

end InclusionsAndDuality

section Witnesses

/-- Canonical Hilbert basis of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def stdComplexL2Basis :
    HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

/-- Standard linear-growth spectral weight `n ↦ (n : ℝ) + 1` on `ℕ`. -/
def natWeight (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Lower bound `1 ≤ natWeight n`. -/
theorem natWeight_one_le (n : ℕ) : 1 ≤ natWeight n := by
  dsimp [natWeight]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma summable_nat_add_one_rpow_neg_two :
    Summable fun n : ℕ ↦ (natWeight n) ^ (2 * (-(1 : ℝ))) := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr hbase).congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [natWeight, Nat.cast_add, Nat.cast_one, mul_neg, mul_one, Real.rpow_neg hpos.le,
    Real.rpow_two]

/- Positive nontrivial witness on `lp (fun _ : ℕ ↦ ℂ) 2`: with weights `n + 1`, the inclusion
from order `p + 1` to order `p` is Hilbert–Schmidt for every `p : ℝ≥0`. -/
example (p : ℝ≥0) :
    (inclusionCLM stdComplexL2Basis natWeight natWeight_one_le (p := p) (q := p + 1)
      le_self_add).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_inclusionCLM_iff]
  simpa [sub_eq_add_neg] using summable_nat_add_one_rpow_neg_two

/- Positive nontrivial witness on `lp (fun _ : ℕ ↦ ℂ) 2`: with weights `n + 1`, the inclusion
from order `p + 2` to order `p` is nuclear for every `p : ℝ≥0`. -/
example (p : ℝ≥0) :
    inclusionCLM stdComplexL2Basis natWeight natWeight_one_le (p := p) (q := p + 2) le_self_add ∈
      TauCeti.nuclearOperators ℂ
        (ScaleSpace stdComplexL2Basis natWeight natWeight_one_le (p + 2))
        (ScaleSpace stdComplexL2Basis natWeight natWeight_one_le p) := by
  refine inclusionCLM_mem_nuclearOperators_of_two_step _ _ _ (p := p) (r := p + 1)
    (q := p + 2) le_self_add (by simp) ?_ ?_
  · refine summable_nat_add_one_rpow_neg_two.congr fun n ↦ ?_
    congr 1; push_cast; ring
  · refine summable_nat_add_one_rpow_neg_two.congr fun n ↦ ?_
    congr 1; push_cast; ring

/- Negative nontrivial witness on `lp (fun _ : ℕ ↦ ℂ) 2`: with constant weights `1`, the
inclusion from order `1` to order `0` is not Hilbert–Schmidt. -/
example :
    ¬ (inclusionCLM stdComplexL2Basis (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ le_rfl)
      (p := (0 : ℝ≥0)) (q := (1 : ℝ≥0)) zero_le_one).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_inclusionCLM_iff]
  simp only [Real.one_rpow]
  intro hsum
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h1

end Witnesses

end PaperLib.GelfandTriple
