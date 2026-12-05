/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Countably Hilbertian Scales and Gel'fand Triples

Weighted Hilbert scale spaces `ScaleSpace b w p` ($S_p$) and the scale inclusion / compactness
infrastructure underlying nuclear Fréchet test spaces and Gel'fand triples associated to a real or
complex Hilbert space `H` (`[RCLike 𝕜]`), an orthonormal Hilbert basis `b : HilbertBasis ι 𝕜 H`,
and weights `w : ι → ℝ`.

## Main definitions

- `PaperLib.HilbertScale.scaleSubmodule`, `PaperLib.HilbertScale.ScaleSpace`: the $p$-th Hilbert
  scale submodule and space $S_p \subseteq H$ consisting of vectors with
  $\sum_{i \in \iota} w_i^{2p} |\langle b_i, x \rangle|^2 < \infty$.
- `PaperLib.HilbertScale.ScaleSpace.effWeight`: the clamped weight $\max(1, |w_i|)$ powering the
  unconditional Hilbert-space structure on `ScaleSpace b w p`.
- `PaperLib.HilbertScale.ScaleSpace.toLpLinear`, `PaperLib.HilbertScale.scaleEquivLpLinear`,
  `PaperLib.HilbertScale.scaleEquivLp`: linear and isometric identifications
  `ScaleSpace b w p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`.
- `PaperLib.HilbertScale.ScaleSpace.basisVec`, `PaperLib.HilbertScale.ScaleSpace.scaleBasis`:
  ambient basis vectors $b_i \in S_p$ and the normalized orthonormal Hilbert basis $(w_i^{-p} b_i)$.
- `PaperLib.HilbertScale.scaleIncl`, `PaperLib.HilbertScale.scaleToAmbientCLM`,
  `PaperLib.HilbertScale.scaleZeroEquiv`: canonical scale inclusions $S_q \to S_p$, the continuous
  ambient inclusion $S_p \to H$, and the isometric identification $S_0 \simeq H$.

## Main results

- `PaperLib.HilbertScale.scaleSubmodule_zero`, `PaperLib.HilbertScale.scaleSubmodule_anti`,
  `PaperLib.HilbertScale.ScaleSpace.norm_val_le`: $S_0 = H$, scale monotonicity for $p \le q$, and
  the unconditional ambient norm bound $\|x\|_H \le \|x\|_p$.
- `PaperLib.HilbertScale.ScaleSpace.hasSum_inner`, `PaperLib.HilbertScale.ScaleSpace.inner_eq`,
  `PaperLib.HilbertScale.ScaleSpace.hasSum_norm_sq`,
  `PaperLib.HilbertScale.ScaleSpace.norm_sq_eq`, `PaperLib.HilbertScale.ScaleSpace.hasSum_repr`:
  Parseval inner-product / norm expansions and unconditional Fourier expansion in `basisVec`.
- `PaperLib.HilbertScale.denseRange_scaleIncl`, `PaperLib.HilbertScale.isCompactOperator_scaleIncl`:
  dense-range contractive scale inclusions and the Rellich-type compactness criterion when
  $w_i \to \infty$ along `cofinite` and $p < q$, all proved on standard Lean axioms.

## References

- S. G. Krein and Yu. I. Petunin, *Scales of Banach Spaces*, Russian Math. Surveys **21** (1966),
  no. 2, 85–159.
- Yu. M. Berezanskiĭ, *Selfadjoint Operators in Spaces of Functions of Infinitely Many Variables*,
  Transl. Math. Monogr. **63**, Amer. Math. Soc., 1986.
- F. Natterer, *Error bounds for Tikhonov regularization in Hilbert scales*, Applicable Anal. **18**
  (1984), 29–37.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I, Academic Press, 1972.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace PaperLib.HilbertScale

/-! ### 1. Weighted Hilbert Scale `ScaleSpace b w p` -/

section ScaleSpaceDef

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `𝕜`-submodule of `H` consisting of vectors whose `b`-coordinates are `w ^ p`-weighted
square-summable: `Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2`. -/
def scaleSubmodule (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) : Submodule 𝕜 H where
  carrier := {x : H | Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2}
  add_mem' {x y} hx hy := by
    refine Summable.of_norm_bounded ((hx.abs.mul_left 2).add (hy.abs.mul_left 2)) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_sq, map_add, lp.coeFn_add, Pi.add_apply]
    have h1 := norm_add_le (b.repr x i) (b.repr y i)
    have htri : ‖b.repr x i + b.repr y i‖ ^ 2 ≤
        2 * ‖b.repr x i‖ ^ 2 + 2 * ‖b.repr y i‖ ^ 2 := by
      have hsq : (‖b.repr x i‖ - ‖b.repr y i‖) ^ 2 ≥ 0 := sq_nonneg _
      have hpow : ‖b.repr x i + b.repr y i‖ ^ 2 ≤ (‖b.repr x i‖ + ‖b.repr y i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [hsq, hpow]
    have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg ((w i) ^ (2 * p)))
    simpa only [abs_mul, abs_sq] using
      hmul.trans_eq (by ring : |w i ^ (2 * p)| * (2 * ‖b.repr x i‖ ^ 2 + 2 * ‖b.repr y i‖ ^ 2) =
        2 * (|w i ^ (2 * p)| * ‖b.repr x i‖ ^ 2) + 2 * (|w i ^ (2 * p)| * ‖b.repr y i‖ ^ 2))
  zero_mem' := by simp
  smul_mem' c x hx := by
    have hterm : (fun i ↦ (w i) ^ (2 * p) * ‖b.repr (c • x) i‖ ^ 2) =
        fun i ↦ ‖c‖ ^ 2 * ((w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2) := by
      ext i
      simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
    rw [Set.mem_ofPred_eq, hterm]
    exact hx.mul_left (‖c‖ ^ 2)

/-- Definitional unfolding of `scaleSubmodule`. -/
theorem scaleSubmodule_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    (scaleSubmodule b w p : Set H) =
      {x : H | Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2} := by
  rfl

@[simp, grind =]
theorem mem_scaleSubmodule_iff (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : H) :
    x ∈ scaleSubmodule b w p ↔ Summable fun i ↦ (w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2 := by
  rfl

/-- At `p = 0`, every vector of `H` lies in `scaleSubmodule b w 0`. -/
@[simp]
theorem scaleSubmodule_zero (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    scaleSubmodule b w 0 = ⊤ := by
  refine Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [mem_scaleSubmodule_iff]
  simpa only [mul_zero, pow_zero, one_mul, b.repr_apply_apply] using b.summable_norm_sq_inner x

/-- Monotonicity of scale submodules: if `p ≤ q` and `∀ i, 1 ≤ w i`, then
`scaleSubmodule b w q ≤ scaleSubmodule b w p`. -/
theorem scaleSubmodule_anti (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) : scaleSubmodule b w q ≤ scaleSubmodule b w p := by
  intro x hx
  rw [mem_scaleSubmodule_iff] at hx ⊢
  refine hx.of_nonneg_of_le (fun i ↦ mul_nonneg (pow_nonneg (by linarith [hw i]) _) (sq_nonneg _))
    fun i ↦ ?_
  gcongr
  exact hw i

/-- The `p`-th Hilbert scale space `ScaleSpace b w p` ($S_p$) associated to a Hilbert basis `b`,
weights `w : ι → ℝ`, and index `p : ℕ`. -/
@[ext]
structure ScaleSpace (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) where
  /-- The underlying vector in the ambient Hilbert space `H`. -/
  val : H
  /-- Proof that `val` belongs to `scaleSubmodule b w p`. -/
  mem : val ∈ scaleSubmodule b w p

end ScaleSpaceDef

namespace ScaleSpace

section AlgebraicInstances

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ}

instance instZero : Zero (ScaleSpace b w p) where
  zero := ⟨0, (scaleSubmodule b w p).zero_mem⟩

instance instAdd : Add (ScaleSpace b w p) where
  add x y := ⟨x.val + y.val, (scaleSubmodule b w p).add_mem x.mem y.mem⟩

instance instNeg : Neg (ScaleSpace b w p) where
  neg x := ⟨-x.val, (scaleSubmodule b w p).neg_mem x.mem⟩

instance instSub : Sub (ScaleSpace b w p) where
  sub x y := ⟨x.val - y.val, (scaleSubmodule b w p).sub_mem x.mem y.mem⟩

instance instAddCommGroup : AddCommGroup (ScaleSpace b w p) where
  add_assoc x y z := ScaleSpace.ext (add_assoc x.val y.val z.val)
  zero_add x := ScaleSpace.ext (zero_add x.val)
  add_zero x := ScaleSpace.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val, (scaleSubmodule b w p).nsmul_mem x.mem n⟩
  nsmul_zero x := ScaleSpace.ext (zero_nsmul x.val)
  nsmul_succ n x := ScaleSpace.ext (succ_nsmul x.val n)
  zsmul z x := ⟨z • x.val, zsmul_mem x.mem z⟩
  zsmul_zero' x := ScaleSpace.ext (zero_zsmul x.val)
  zsmul_succ' n x := ScaleSpace.ext (by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ScaleSpace.ext (by
    change (Int.negSucc n : ℤ) • x.val = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel x := ScaleSpace.ext (neg_add_cancel x.val)
  add_comm x y := ScaleSpace.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ScaleSpace.ext (sub_eq_add_neg x.val y.val)

instance instSMul {R : Type*} [DivisionSemiring R] [Module R 𝕜] :
    SMul R (ScaleSpace b w p) where
  smul r x := ⟨(r • (1 : 𝕜)) • x.val, (scaleSubmodule b w p).smul_mem (r • (1 : 𝕜)) x.mem⟩

instance instModule {R : Type*} [DivisionSemiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    Module R (ScaleSpace b w p) where
  one_smul x := ScaleSpace.ext (by change (1 • (1 : 𝕜)) • x.val = x.val; simp)
  mul_smul r s x := ScaleSpace.ext (by
    change ((r * s) • (1 : 𝕜)) • x.val = (r • (1 : 𝕜)) • ((s • (1 : 𝕜)) • x.val)
    rw [mul_smul, ← smul_assoc (r • (1 : 𝕜)) (s • (1 : 𝕜)) x.val, smul_eq_mul,
      smul_mul_assoc, one_mul])
  smul_zero r := ScaleSpace.ext (by
    change (r • (1 : 𝕜)) • (0 : H) = 0
    simp)
  smul_add r x y := ScaleSpace.ext (by
    change (r • (1 : 𝕜)) • (x.val + y.val) = (r • (1 : 𝕜)) • x.val + (r • (1 : 𝕜)) • y.val
    rw [smul_add])
  add_smul r s x := ScaleSpace.ext (by
    change ((r + s) • (1 : 𝕜)) • x.val = (r • (1 : 𝕜)) • x.val + (s • (1 : 𝕜)) • x.val
    rw [add_smul, add_smul])
  zero_smul x := ScaleSpace.ext (by
    change ((0 : R) • (1 : 𝕜)) • x.val = 0
    simp)

instance instIsScalarTower {R₁ R₂ : Type*} [DivisionSemiring R₁] [DivisionSemiring R₂]
    [SMul R₁ R₂] [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] : IsScalarTower R₁ R₂ (ScaleSpace b w p) where
  smul_assoc r₁ r₂ x := ScaleSpace.ext (by
    change ((r₁ • r₂) • (1 : 𝕜)) • x.val = (r₁ • (1 : 𝕜)) • ((r₂ • (1 : 𝕜)) • x.val)
    rw [smul_assoc r₁ r₂ (1 : 𝕜), ← smul_assoc (r₁ • (1 : 𝕜)) (r₂ • (1 : 𝕜)) x.val,
      smul_eq_mul, smul_mul_assoc, one_mul])

@[simp, grind =] theorem val_zero : (0 : ScaleSpace b w p).val = 0 := by rfl

@[simp, grind =] theorem val_add (x y : ScaleSpace b w p) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_neg (x : ScaleSpace b w p) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem val_sub (x y : ScaleSpace b w p) :
    (x - y).val = x.val - y.val := by rfl

theorem val_smul_of_scalar {R : Type*} [DivisionSemiring R] [Module R 𝕜]
    (r : R) (x : ScaleSpace b w p) : (r • x).val = (r • (1 : 𝕜)) • x.val := by
  rfl

@[simp, grind =] theorem val_smul (c : 𝕜) (x : ScaleSpace b w p) :
    (c • x).val = c • x.val := by
  rw [val_smul_of_scalar, smul_eq_mul, mul_one]

@[simp, grind =] theorem val_nsmul (n : ℕ) (x : ScaleSpace b w p) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] theorem val_zsmul (z : ℤ) (x : ScaleSpace b w p) :
    (z • x).val = z • x.val := by rfl

@[simp, grind =] theorem val_real_smul [Module ℝ H] [IsScalarTower ℝ 𝕜 H]
    (r : ℝ) (x : ScaleSpace b w p) : (r • x).val = r • x.val := by
  rw [val_smul_of_scalar, smul_assoc, one_smul]

/-- Injectivity of the underlying-vector projection `ScaleSpace.val`. -/
theorem val_injective : Function.Injective (ScaleSpace.val (b := b) (w := w) (p := p)) :=
  fun _ _ h ↦ ScaleSpace.ext h

@[simp, grind =]
theorem val_sum {κ : Type*} (s : Finset κ) (f : κ → ScaleSpace b w p) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, val_add, ih]

end AlgebraicInstances

section HilbertInstances

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Clamped weight `max 1 |w i|` used internally so that `ScaleSpace b w p` carries global
normed, inner-product, and complete instances without requiring `1 ≤ w` in type signatures. -/
noncomputable def effWeight (w : ι → ℝ) (i : ι) : ℝ := max 1 |w i|

/-- Definitional unfolding of `effWeight`. -/
theorem effWeight_def (w : ι → ℝ) (i : ι) : effWeight w i = max 1 |w i| := by rfl

/-- Every clamped weight satisfies `1 ≤ effWeight w i`. -/
theorem one_le_effWeight (w : ι → ℝ) (i : ι) : 1 ≤ effWeight w i := le_max_left _ _

/-- Every clamped weight is strictly positive. -/
theorem effWeight_pos (w : ι → ℝ) (i : ι) : 0 < effWeight w i :=
  lt_of_lt_of_le one_pos (one_le_effWeight w i)

/-- When `∀ i, 1 ≤ w i`, `effWeight w i = w i`. -/
theorem effWeight_eq_of_one_le {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (i : ι) :
    effWeight w i = w i := by
  have h0 : 0 ≤ w i := by linarith [hw i]
  rw [effWeight_def, abs_of_nonneg h0, max_eq_right (hw i)]

private lemma summable_effWeight_iff (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : H) :
    Summable (fun i ↦ (effWeight w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2) ↔
      Summable (fun i ↦ (w i) ^ (2 * p) * ‖b.repr x i‖ ^ 2) := by
  have hH : Summable (fun i ↦ ‖b.repr x i‖ ^ 2) := by
    simpa only [b.repr_apply_apply] using b.summable_norm_sq_inner x
  constructor
  · intro h
    refine h.of_nonneg_of_le (fun i ↦ mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
      fun i ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (w i) ^ (2 * p) = ((w i) ^ 2) ^ p := by rw [← pow_mul]
      _ = (|w i| ^ 2) ^ p := by rw [sq_abs]
      _ = |w i| ^ (2 * p) := by rw [← pow_mul]
      _ ≤ (effWeight w i) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  · intro h
    refine (hH.add h).of_nonneg_of_le (fun i ↦ mul_nonneg (pow_nonneg (effWeight_pos w i).le _)
      (sq_nonneg _)) fun i ↦ ?_
    by_cases hw : |w i| ≤ 1
    · have heff : effWeight w i = 1 := max_eq_left hw
      rw [heff, one_pow, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
    · have heff : effWeight w i = |w i| := max_eq_right (le_of_not_ge hw)
      have hpow : (effWeight w i) ^ (2 * p) = (w i) ^ (2 * p) := by
        rw [heff, pow_mul, pow_mul]
        congr 1
        exact sq_abs (w i)
      rw [hpow]
      exact le_add_of_nonneg_left (sq_nonneg _)

private lemma memℓp_effWeight {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ}
    (x : ScaleSpace b w p) : Memℓp (fun i ↦ (effWeight w i : 𝕜) ^ p * b.repr x.val i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx := (summable_effWeight_iff b w p x.val).mpr
    ((mem_scaleSubmodule_iff b w p x.val).mp x.mem)
  refine hx.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (effWeight_pos w i), mul_pow, ← pow_mul]
  rw [mul_comm p 2]

private lemma memℓp_inv_effWeight (w : ι → ℝ) (p : ℕ) (f : lp (fun _ : ι ↦ 𝕜) 2) :
    Memℓp (fun i ↦ ((effWeight w i : 𝕜) ^ p)⁻¹ * f i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf : Summable fun i ↦ ‖f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine hf.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, norm_pow,
    RCLike.norm_ofReal, abs_of_pos (effWeight_pos w i), mul_pow]
  have hinv : ((effWeight w i) ^ p)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (one_le_effWeight w i)))
  simpa using mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖f i‖)

/-- Internal linear equivalence `ScaleSpace b w p ≃ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2` using the
clamped weight `effWeight w i = max 1 |w i|`. -/
noncomputable def toLpLinear (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    ScaleSpace b w p ≃ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun x := ⟨fun i ↦ (effWeight w i : 𝕜) ^ p * b.repr x.val i, memℓp_effWeight x⟩
  map_add' x y := by
    ext i
    simp only [lp.coeFn_add, Pi.add_apply]
    change (effWeight w i : 𝕜) ^ p * b.repr (x + y).val i =
      (effWeight w i : 𝕜) ^ p * b.repr x.val i + (effWeight w i : 𝕜) ^ p * b.repr y.val i
    rw [val_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (effWeight w i : 𝕜) ^ p * b.repr (c • x).val i =
      c * ((effWeight w i : 𝕜) ^ p * b.repr x.val i)
    rw [val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  invFun f :=
    ⟨b.repr.symm ⟨fun i ↦ ((effWeight w i : 𝕜) ^ p)⁻¹ * f i, memℓp_inv_effWeight w p f⟩, by
      rw [mem_scaleSubmodule_iff, ← summable_effWeight_iff]
      have hsum : Summable fun i ↦ ‖f i‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      refine hsum.congr fun i ↦ ?_
      let g : lp (fun _ : ι ↦ 𝕜) 2 :=
        ⟨fun j ↦ ((effWeight w j : 𝕜) ^ p)⁻¹ * f j, memℓp_inv_effWeight w p f⟩
      have hrep : b.repr (b.repr.symm g) i = g i := by
        rw [LinearIsometryEquiv.apply_symm_apply]
      change ‖f i‖ ^ 2 = effWeight w i ^ (2 * p) * ‖b.repr (b.repr.symm g) i‖ ^ 2
      rw [hrep]
      change ‖f i‖ ^ 2 = effWeight w i ^ (2 * p) * ‖((effWeight w i : 𝕜) ^ p)⁻¹ * f i‖ ^ 2
      rw [norm_mul, norm_inv, norm_pow, RCLike.norm_ofReal,
        abs_of_pos (effWeight_pos w i), mul_pow, inv_pow, ← mul_assoc, mul_comm 2 p, pow_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 (pow_ne_zero p (effWeight_pos w i).ne')), one_mul]⟩
  left_inv x := by
    ext
    apply b.repr.injective
    ext i
    let g : lp (fun _ : ι ↦ 𝕜) 2 :=
      ⟨fun j ↦ ((effWeight w j : 𝕜) ^ p)⁻¹ * ((effWeight w j : 𝕜) ^ p * b.repr x.val j),
        memℓp_inv_effWeight w p ⟨fun j ↦ (effWeight w j : 𝕜) ^ p * b.repr x.val j,
          memℓp_effWeight x⟩⟩
    have hrep : b.repr (b.repr.symm g) i = g i := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    change b.repr (b.repr.symm g) i = b.repr x.val i
    rw [hrep]
    change ((effWeight w i : 𝕜) ^ p)⁻¹ * ((effWeight w i : 𝕜) ^ p * b.repr x.val i) = _
    rw [← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (effWeight_pos w i).ne')),
      one_mul]
  right_inv f := by
    ext i
    let g : lp (fun _ : ι ↦ 𝕜) 2 :=
      ⟨fun j ↦ ((effWeight w j : 𝕜) ^ p)⁻¹ * f j, memℓp_inv_effWeight w p f⟩
    have hrep : b.repr (b.repr.symm g) i = g i := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    change (effWeight w i : 𝕜) ^ p * b.repr (b.repr.symm g) i = f i
    rw [hrep]
    change (effWeight w i : 𝕜) ^ p * (((effWeight w i : 𝕜) ^ p)⁻¹ * f i) = f i
    rw [← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (effWeight_pos w i).ne')),
      one_mul]

@[simp, grind =]
theorem toLpLinear_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ)
    (x : ScaleSpace b w p) (i : ι) :
    toLpLinear b w p x i = (effWeight w i : 𝕜) ^ p * b.repr x.val i := by
  rfl

noncomputable instance instNormedAddCommGroup {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ} :
    NormedAddCommGroup (ScaleSpace b w p) :=
  NormedAddCommGroup.induced _ _ (toLpLinear b w p) (toLpLinear b w p).injective

noncomputable instance instInnerProductSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ} :
    InnerProductSpace 𝕜 (ScaleSpace b w p) :=
  InnerProductSpace.induced (toLpLinear b w p)

noncomputable instance instNormedSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ} :
    NormedSpace 𝕜 (ScaleSpace b w p) :=
  inferInstance

/-- Norm characterization `‖x‖ = ‖toLpLinear b w p x‖` on `ScaleSpace b w p`. -/
theorem norm_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : ScaleSpace b w p) :
    ‖x‖ = ‖toLpLinear b w p x‖ := by
  rfl

/-- Inner product characterization `inner 𝕜 x y = inner 𝕜 (toLpLinear b w p x) (toLpLinear b w p y)`
on `ScaleSpace b w p`. -/
theorem inner_eq_toLpLinear (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ)
    (x y : ScaleSpace b w p) :
    inner 𝕜 x y = inner 𝕜 (toLpLinear b w p x) (toLpLinear b w p y) := by
  rfl

/-- Unconditional ambient norm bound `‖x.val‖ ≤ ‖x‖` for every `x : ScaleSpace b w p`. -/
theorem norm_val_le (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : ScaleSpace b w p) :
    ‖x.val‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_def]
  have hlp := lp.hasSum_norm (p := 2) (by norm_num) (toLpLinear b w p x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, toLpLinear_apply] at hlp
  rw [← hlp.tsum_eq, ← b.tsum_norm_sq_inner x.val]
  have hsumH : Summable fun i ↦ ‖⟪b i, x.val⟫_𝕜‖ ^ 2 := b.summable_norm_sq_inner x.val
  refine hsumH.tsum_le_tsum (fun i ↦ ?_) hlp.summable
  have heff1 : 1 ≤ effWeight w i := one_le_effWeight w i
  rw [b.repr_apply_apply, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (effWeight_pos w i), mul_pow]
  have h1 : 1 ≤ (effWeight w i ^ p) ^ 2 := one_le_pow₀ (one_le_pow₀ heff1)
  simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖⟪b i, x.val⟫_𝕜‖)

/-- Isometric identification `ScaleSpace b w p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2` for clamped weights. -/
private noncomputable def toLpLIE (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    ScaleSpace b w p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toLinearEquiv := toLpLinear b w p
  norm_map' _ := rfl

instance instCompleteSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} {p : ℕ} :
    CompleteSpace (ScaleSpace b w p) :=
  (toLpLIE b w p).toIsometryEquiv.completeSpace_iff.2 inferInstance

end HilbertInstances

end ScaleSpace

section ScaleEquivAndAPI

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Linear equivalence `scaleEquivLpLinear b hw p : ScaleSpace b w p ≃ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`
sending `x ↦ (i ↦ (w i : 𝕜) ^ p * b.repr x.val i)` when `∀ i, 1 ≤ w i`. -/
noncomputable def scaleEquivLpLinear (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ}
    (_hw : ∀ i, 1 ≤ w i) (p : ℕ) : ScaleSpace b w p ≃ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  ScaleSpace.toLpLinear b w p

/-- Definitional unfolding of `scaleEquivLpLinear`. -/
theorem scaleEquivLpLinear_def (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) : scaleEquivLpLinear b hw p = ScaleSpace.toLpLinear b w p := by
  rfl

@[simp, grind =]
theorem scaleEquivLpLinear_apply (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (x : ScaleSpace b w p) (i : ι) :
    scaleEquivLpLinear b hw p x i = (w i : 𝕜) ^ p * b.repr x.val i := by
  rw [scaleEquivLpLinear_def, ScaleSpace.toLpLinear_apply, ScaleSpace.effWeight_eq_of_one_le hw i]

@[simp, grind =]
theorem repr_scaleEquivLpLinear_symm (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (f : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    b.repr ((scaleEquivLpLinear b hw p).symm f).val i = ((w i : 𝕜) ^ p)⁻¹ * f i := by
  have h := congr_arg (fun g : lp (fun _ : ι ↦ 𝕜) 2 ↦ g i)
    ((scaleEquivLpLinear b hw p).apply_symm_apply f)
  rw [scaleEquivLpLinear_apply b hw p] at h
  have hne : (w i : 𝕜) ^ p ≠ 0 :=
    pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw i)).ne')
  calc b.repr ((scaleEquivLpLinear b hw p).symm f).val i
      = ((w i : 𝕜) ^ p)⁻¹ *
          ((w i : 𝕜) ^ p * b.repr ((scaleEquivLpLinear b hw p).symm f).val i) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((w i : 𝕜) ^ p)⁻¹ * f i := by rw [h]

/-- Linear isometric equivalence
`scaleEquivLp b hw p : ScaleSpace b w p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`
sending `x ↦ (i ↦ (w i : 𝕜) ^ p * b.repr x.val i)`. -/
noncomputable def scaleEquivLp (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) : ScaleSpace b w p ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toLinearEquiv := scaleEquivLpLinear b hw p
  norm_map' x := (ScaleSpace.norm_def b w p x).symm

@[simp, grind =]
theorem scaleEquivLp_apply (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (x : ScaleSpace b w p) (i : ι) :
    scaleEquivLp b hw p x i = (w i : 𝕜) ^ p * b.repr x.val i :=
  scaleEquivLpLinear_apply b hw p x i

@[simp, grind =]
theorem repr_scaleEquivLp_symm (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (f : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    b.repr ((scaleEquivLp b hw p).symm f).val i = ((w i : 𝕜) ^ p)⁻¹ * f i :=
  repr_scaleEquivLpLinear_symm b hw p f i

namespace ScaleSpace

/-- Unconditional series formula for the weighted inner product on `ScaleSpace b w p`. -/
theorem hasSum_inner {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {p : ℕ}
    (x y : ScaleSpace b w p) :
    HasSum (fun i ↦ ((w i) ^ (2 * p) : 𝕜) * starRingEnd 𝕜 (b.repr x.val i) * b.repr y.val i)
      (inner 𝕜 x y) := by
  have h : inner 𝕜 x y = inner 𝕜 (scaleEquivLp b hw p x) (scaleEquivLp b hw p y) :=
    inner_eq_toLpLinear b w p x y
  rw [h]
  refine (lp.hasSum_inner (scaleEquivLp b hw p x) (scaleEquivLp b hw p y)).congr_fun fun i ↦ ?_
  rw [scaleEquivLp_apply b hw p x i, scaleEquivLp_apply b hw p y i, RCLike.inner_apply, map_mul,
    map_pow, RCLike.conj_ofReal, starRingEnd_apply]
  push_cast
  rw [pow_mul]
  ring

/-- Series formula for the weighted inner product on `ScaleSpace b w p`:
`inner 𝕜 x y = ∑' i, ((w i) ^ (2 * p) : 𝕜) * starRingEnd 𝕜 (b.repr x.val i) * b.repr y.val i`. -/
theorem inner_eq {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {p : ℕ}
    (x y : ScaleSpace b w p) :
    inner 𝕜 x y =
      ∑' i, ((w i) ^ (2 * p) : 𝕜) * starRingEnd 𝕜 (b.repr x.val i) * b.repr y.val i :=
  (hasSum_inner hw x y).tsum_eq.symm

/-- Unconditional series formula for the squared norm on `ScaleSpace b w p`. -/
theorem hasSum_norm_sq {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {p : ℕ}
    (x : ScaleSpace b w p) :
    HasSum (fun i ↦ (w i) ^ (2 * p) * ‖b.repr x.val i‖ ^ 2) (‖x‖ ^ 2) := by
  have hnorm : ‖x‖ = ‖scaleEquivLp b hw p x‖ := ((scaleEquivLp b hw p).norm_map x).symm
  rw [hnorm]
  have hlp := lp.hasSum_norm (p := 2) (by norm_num) (scaleEquivLp b hw p x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  refine hlp.congr_fun fun i ↦ ?_
  simp only [scaleEquivLp_apply b hw p x i, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (lt_of_lt_of_le one_pos (hw i)), mul_pow, ← pow_mul]
  rw [mul_comm p 2]

/-- Series formula for the squared norm on `ScaleSpace b w p`:
`‖x‖ ^ 2 = ∑' i, (w i) ^ (2 * p) * ‖b.repr x.val i‖ ^ 2`. -/
theorem norm_sq_eq {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {p : ℕ}
    (x : ScaleSpace b w p) :
    ‖x‖ ^ 2 = ∑' i, (w i) ^ (2 * p) * ‖b.repr x.val i‖ ^ 2 :=
  (hasSum_norm_sq hw x).tsum_eq.symm

/-- Basis vectors `b i` viewed as elements of `ScaleSpace b w p`. -/
noncomputable def basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (i : ι) :
    ScaleSpace b w p :=
  ⟨b i, by
    classical
    rw [mem_scaleSubmodule_iff]
    refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    have hne : j ≠ i := Finset.mem_singleton.not.mp hj
    simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hne]⟩

@[simp, grind =]
theorem val_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (i : ι) :
    (basisVec b w p i).val = b i := by
  rfl

/-- In `ScaleSpace b w p`, the normalized vector `((w i) ^ p : 𝕜)⁻¹ • basisVec b w p i` has
unit norm and forms an orthonormal Hilbert basis `ScaleSpace.scaleBasis`. -/
noncomputable def scaleBasis (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ) :
    HilbertBasis ι 𝕜 (ScaleSpace b w p) :=
  HilbertBasis.ofRepr (scaleEquivLp b hw p)

@[simp, grind =]
theorem scaleBasis_apply (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ)
    (i : ι) :
    scaleBasis b hw p i = (((w i) ^ p : ℝ)⁻¹ : 𝕜) • basisVec b w p i := by
  classical
  apply val_injective
  apply b.repr.injective
  ext j
  have hrep : scaleEquivLp b hw p (scaleBasis b hw p i) = lp.single 2 i (1 : 𝕜) :=
    (scaleEquivLp b hw p).apply_symm_apply _
  have hcoord := congr_arg (fun f : lp (fun _ : ι ↦ 𝕜) 2 ↦ f j) hrep
  rw [scaleEquivLp_apply] at hcoord
  have hwpos : 0 < w i := lt_of_lt_of_le one_pos (hw i)
  by_cases hj : j = i
  · subst hj
    simp only [lp.single_apply, Pi.single_eq_same] at hcoord
    have hne : (w j : 𝕜) ^ p ≠ 0 := pow_ne_zero p (RCLike.ofReal_ne_zero.mpr hwpos.ne')
    have hval : b.repr (scaleBasis b hw p j).val j = ((w j : 𝕜) ^ p)⁻¹ := by
      calc b.repr (scaleBasis b hw p j).val j
          = ((w j : 𝕜) ^ p)⁻¹ * ((w j : 𝕜) ^ p * b.repr (scaleBasis b hw p j).val j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = ((w j : 𝕜) ^ p)⁻¹ * 1 := by rw [hcoord]
        _ = ((w j : 𝕜) ^ p)⁻¹ := mul_one _
    rw [hval, val_smul, val_basisVec, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      b.repr_self, lp.single_apply, Pi.single_eq_same, mul_one]
    push_cast
    rfl
  · simp only [lp.single_apply, Pi.single_eq_of_ne hj] at hcoord
    have hwposj : 0 < w j := lt_of_lt_of_le one_pos (hw j)
    have hne : (w j : 𝕜) ^ p ≠ 0 := pow_ne_zero p (RCLike.ofReal_ne_zero.mpr hwposj.ne')
    have hval : b.repr (scaleBasis b hw p i).val j = 0 := by
      calc b.repr (scaleBasis b hw p i).val j
          = ((w j : 𝕜) ^ p)⁻¹ * ((w j : 𝕜) ^ p * b.repr (scaleBasis b hw p i).val j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = ((w j : 𝕜) ^ p)⁻¹ * 0 := by rw [hcoord]
        _ = 0 := mul_zero _
    rw [hval, val_smul, val_basisVec, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      b.repr_self, lp.single_apply, Pi.single_eq_of_ne hj, mul_zero]

/-- Unconditional Fourier expansion of `x : ScaleSpace b w p` in `basisVec b w p`. -/
theorem hasSum_repr (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ)
    (x : ScaleSpace b w p) :
    HasSum (fun i ↦ b.repr x.val i • basisVec b w p i) x := by
  have h := (scaleBasis b hw p).hasSum_repr x
  refine h.congr_fun fun i ↦ ?_
  have hr : (scaleBasis b hw p).repr x i = (w i : 𝕜) ^ p * b.repr x.val i :=
    scaleEquivLp_apply b hw p x i
  rw [hr, scaleBasis_apply b hw p i, smul_smul]
  have hne : (w i : 𝕜) ^ p ≠ 0 :=
    pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw i)).ne')
  congr 1
  push_cast
  field_simp [hne]

end ScaleSpace

section ScaleMaps

/-- Continuous linear inclusion `ScaleSpace b w q →L[𝕜] ScaleSpace b w p` for `p ≤ q`. -/
noncomputable def scaleIncl (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) : ScaleSpace b w q →L[𝕜] ScaleSpace b w p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.val, scaleSubmodule_anti b hw hpq x.mem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ ScaleSpace.ext (by simp) }
    1
    fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      let y : ScaleSpace b w p := ⟨x.val, scaleSubmodule_anti b hw hpq x.mem⟩
      change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [ScaleSpace.norm_sq_eq hw y, ScaleSpace.norm_sq_eq hw x]
      refine (ScaleSpace.hasSum_norm_sq hw y).summable.tsum_le_tsum (fun i ↦ ?_)
        (ScaleSpace.hasSum_norm_sq hw x).summable
      change (w i) ^ (2 * p) * ‖b.repr x.val i‖ ^ 2 ≤ (w i) ^ (2 * q) * ‖b.repr x.val i‖ ^ 2
      gcongr
      exact hw i

@[simp, grind =]
theorem val_scaleIncl (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) (x : ScaleSpace b w q) :
    (scaleIncl b hw hpq x).val = x.val := by
  rfl

/-- The scale inclusion `scaleIncl b hw hpq` is injective. -/
theorem scaleIncl_injective (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) : Function.Injective (scaleIncl b hw hpq) :=
  fun _ _ h ↦ ScaleSpace.ext (congr_arg (ScaleSpace.val (p := p)) h)

/-- The scale inclusion `scaleIncl b hw hpq` is contractive (`‖scaleIncl b hw hpq‖ ≤ 1`). -/
theorem norm_scaleIncl_le (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) : ‖scaleIncl b hw hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem scaleIncl_refl (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ) :
    scaleIncl b hw (le_refl p) = ContinuousLinearMap.id 𝕜 (ScaleSpace b w p) := by
  ext x
  rfl

/-- Composition law for scale inclusions `scaleIncl`. -/
theorem scaleIncl_comp (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    (scaleIncl b hw hpq).comp (scaleIncl b hw hqr) = scaleIncl b hw (hpq.trans hqr) := by
  ext x
  rfl

/-- Every scale inclusion `scaleIncl b hw hpq : ScaleSpace b w q →L[𝕜] ScaleSpace b w p` has
dense range. -/
theorem denseRange_scaleIncl (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) : DenseRange (scaleIncl b hw hpq) := by
  intro x
  refine mem_closure_of_tendsto (ScaleSpace.hasSum_repr b hw p x) (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, b.repr x.val i • ScaleSpace.basisVec b w q i, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  rfl

/-- Continuous linear inclusion `scaleToAmbientCLM b w p : ScaleSpace b w p →L[𝕜] H` sending
`x ↦ x.val`. -/
noncomputable def scaleToAmbientCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    ScaleSpace b w p →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := ScaleSpace.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ ScaleSpace.val_smul c x }
    1
    fun x ↦ by
      rw [one_mul]
      exact ScaleSpace.norm_val_le b w p x

@[simp, grind =]
theorem scaleToAmbientCLM_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ)
    (x : ScaleSpace b w p) :
    scaleToAmbientCLM b w p x = x.val := by
  rfl

/-- Canonical linear isometric equivalence `scaleZeroEquiv : ScaleSpace b w 0 ≃ₗᵢ[𝕜] H`. -/
noncomputable def scaleZeroEquiv (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    ScaleSpace b w 0 ≃ₗᵢ[𝕜] H where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' c x := ScaleSpace.val_smul c x
  invFun v := ⟨v, by rw [scaleSubmodule_zero]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖x.val‖ = ‖x‖
    have hnorm : ‖x‖ ^ 2 = ‖x.val‖ ^ 2 := by
      have hx : ‖x‖ ^ 2 = ∑' i, ‖b.repr x.val i‖ ^ 2 := by
        have hlp := lp.hasSum_norm (p := 2) (by norm_num) (ScaleSpace.toLpLinear b w 0 x)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, ScaleSpace.toLpLinear_apply, pow_zero,
          one_mul] at hlp
        rw [ScaleSpace.norm_def, hlp.tsum_eq]
      have hH := b.tsum_norm_sq_inner x.val
      simp only [b.repr_apply_apply] at hx
      rw [hx, hH]
    exact ((pow_left_inj₀ (norm_nonneg x) (norm_nonneg x.val) two_ne_zero).1 hnorm).symm

@[simp, grind =]
theorem scaleZeroEquiv_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (x : ScaleSpace b w 0) :
    scaleZeroEquiv b w x = x.val := by
  rfl

@[simp, grind =]
theorem scaleZeroEquiv_symm_val (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) :
    ((scaleZeroEquiv b w).symm v).val = v := by
  rfl

/-- If `w i → ∞` along `cofinite` and `p < q`, then `scaleIncl b hw hpq` is compact. -/
theorem isCompactOperator_scaleIncl (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p < q) (htend : Tendsto w cofinite atTop) :
    IsCompactOperator (scaleIncl b hw hpq.le) := by
  let e_p := scaleEquivLp b hw p
  let e_q := scaleEquivLp b hw q
  let μ : ι → 𝕜 := fun i ↦ (((w i) ^ (q - p) : ℝ)⁻¹ : 𝕜)
  have hμ_mem : Memℓp μ ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖((w i ^ (q - p) : ℝ) : 𝕜)⁻¹‖ ≤ 1
    rw [norm_inv, RCLike.norm_ofReal,
      abs_of_pos (pow_pos (lt_of_lt_of_le one_pos (hw i)) _)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hw i))
  let d : ℓ^∞(ι, 𝕜) := ⟨μ, hμ_mem⟩
  have hμ_zero : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    have hk : 1 ≤ q - p := Nat.sub_pos_of_lt hpq
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (q - p)) atTop atTop :=
      tendsto_pow_atTop (Nat.ne_zero_of_lt hk)
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hcomp : Tendsto (fun i ↦ ((w i) ^ (q - p))⁻¹) cofinite (𝓝 0) :=
      hinv.comp (hpow.comp htend)
    refine hcomp.congr' (Eventually.of_forall fun i ↦ ?_)
    change ((w i) ^ (q - p))⁻¹ = ‖((w i ^ (q - p) : ℝ) : 𝕜)⁻¹‖
    rw [norm_inv, RCLike.norm_ofReal,
      abs_of_pos (pow_pos (lt_of_lt_of_le one_pos (hw i)) _)]
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d hμ_zero
  have hfactor : scaleIncl b hw hpq.le =
      e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) d).comp e_q.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 x
    apply e_p.injective
    ext i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      lp.diagonalCLM_apply, e_p, e_q, d, μ, scaleEquivLp_apply, val_scaleIncl]
    have hsplit : q = (q - p) + p := (Nat.sub_add_cancel hpq.le).symm
    have hwpos : 0 < w i := lt_of_lt_of_le one_pos (hw i)
    have hne : ((w i) ^ (q - p) : 𝕜) ≠ 0 :=
      pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr hwpos.ne')
    calc (w i : 𝕜) ^ p * b.repr x.val i
        = (((w i) ^ (q - p) : ℝ)⁻¹ : 𝕜) *
            ((w i : 𝕜) ^ (q - p) * (w i : 𝕜) ^ p * b.repr x.val i) := by
          push_cast
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (((w i) ^ (q - p) : ℝ)⁻¹ : 𝕜) * ((w i : 𝕜) ^ q * b.repr x.val i) := by
          congr 2
          rw [← pow_add, ← hsplit]
  rw [hfactor]
  exact (hdiag.comp_clm e_q.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap

end ScaleMaps

end ScaleEquivAndAPI

end PaperLib.HilbertScale
