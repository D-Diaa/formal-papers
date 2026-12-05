/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.HilbertScale.Basic
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Nuclear

/-!
# Nuclear Fréchet Test Spaces for Countably Hilbertian Scales

The nuclear Fréchet test space `TestSpace b w` ($S = \bigcap_{p \in \mathbb{N}} S_p$) associated
to a real or complex Hilbert space `H` (`[RCLike 𝕜]`), an orthonormal Hilbert basis
`b : HilbertBasis ι 𝕜 H`, and weights `w : ι → ℝ`.

## Main definitions

- `PaperLib.HilbertScale.testSubmodule`, `PaperLib.HilbertScale.TestSpace`: the projective
  test submodule $\bigcap_{p \in \mathbb{N}} S_p \subseteq H$ and space `TestSpace b w`.
- `PaperLib.HilbertScale.TestSpace.toScale`, `PaperLib.HilbertScale.TestSpace.toScaleSeq`,
  `PaperLib.HilbertScale.TestSpace.seminorm`: scale projections $S \to S_p$, the diagonal sequence
  map $S \to \prod_{p \in \mathbb{N}} S_p$, and the generating scale seminorms $\|\cdot\|_p$.
- `PaperLib.HilbertScale.TestSpace.toScaleCLM`, `PaperLib.HilbertScale.TestSpace.toHilbertCLM`,
  `PaperLib.HilbertScale.TestSpace.basisVec`: continuous embeddings into $S_p$ and $H$, and
  ambient basis vectors $b_i \in S$.
- `PaperLib.HilbertScale.TestSpace.localCompletionEquivScale`: isometric identification of the
  local Banach completion `(seminorm b w p).LocalCompletion` with `ScaleSpace b w p`.

## Main results

- `PaperLib.HilbertScale.mem_testSubmodule_iff_rpow`: equivalence between membership in
  `testSubmodule b w` and arbitrary nonnegative real orders $p \in \mathbb{R}_{\ge 0}$ when
  `∀ i, 1 ≤ w i`.
- `PaperLib.HilbertScale.TestSpace.withSeminorms`,
  `PaperLib.HilbertScale.TestSpace.instCompleteSpace`,
  `PaperLib.HilbertScale.TestSpace.instIsFrechetSpace`,
  `PaperLib.HilbertScale.TestSpace.isFrechetSpace`: Fréchet locally convex structure on
  `TestSpace b w`.
- `PaperLib.HilbertScale.TestSpace.hasSum_repr`,
  `PaperLib.HilbertScale.TestSpace.eq_of_eq_basisVec`,
  `PaperLib.HilbertScale.TestSpace.denseRange_toScaleCLM`,
  `PaperLib.HilbertScale.TestSpace.denseRange_toHilbertCLM`: unconditional Schauder basis
  expansion, uniqueness of continuous linear maps on `basisVec`, and density of $S$ in $S_p$ and
  $H$.
- `PaperLib.HilbertScale.TestSpace.isNuclearSpace_of_one_step`,
  `PaperLib.HilbertScale.TestSpace.isNuclearSpace_of_two_step`,
  `PaperLib.HilbertScale.TestSpace.isNuclearSpace_of_summable`,
  `PaperLib.HilbertScale.TestSpace.isNuclearSpace`,
  `PaperLib.HilbertScale.TestSpace.not_isNuclearSpace_constOne`: positive nuclearity criteria and
  non-nuclearity for constant unit weights on infinite-dimensional Hilbert spaces, all proved on
  standard Lean axioms.

## References

- S. G. Krein and Yu. I. Petunin, *Scales of Banach Spaces*, Russian Math. Surveys **21** (1966),
  no. 2, 85–159.
- Yu. M. Berezanskiĭ, *Selfadjoint Operators in Spaces of Functions of Infinitely Many Variables*,
  Transl. Math. Monogr. **63**, Amer. Math. Soc., 1986.
- P. Kristensen, L. Mejlbo, and E. Thue Poulsen, *Tempered distributions in infinitely many
  dimensions*, Comm. Math. Phys. **1** (1965), 175–214.
- J. E. Roberts, *The Dirac bra and ket formalism*, J. Math. Phys. **7** (1966), 1097–1104.
- A. Pietsch, *Nuclear Locally Convex Spaces*, Springer, 1972.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I, Academic Press, 1972.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace PaperLib.HilbertScale

/-! ### 2. Test Space `TestSpace b w` -/

section TestSpaceDef

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `𝕜`-submodule `testSubmodule b w = ⨅ p : ℕ, scaleSubmodule b w p` of elements
lying in every scale space `ScaleSpace b w p`. -/
def testSubmodule (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) : Submodule 𝕜 H :=
  ⨅ p : ℕ, scaleSubmodule b w p

/-- Definitional unfolding of `testSubmodule`. -/
theorem testSubmodule_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    testSubmodule b w = ⨅ p : ℕ, scaleSubmodule b w p := by
  rfl

@[grind =]
theorem mem_testSubmodule_iff (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (x : H) :
    x ∈ testSubmodule b w ↔ ∀ p : ℕ, x ∈ scaleSubmodule b w p := by
  simp [testSubmodule_def]

/-- Characterization of `testSubmodule b w` by arbitrary real orders `p : ℝ≥0` when
`∀ i, 1 ≤ w i`. -/
theorem mem_testSubmodule_iff_rpow (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (x : H) :
    x ∈ testSubmodule b w ↔
      ∀ p : ℝ≥0, Summable fun i ↦ (w i) ^ (2 * (p : ℝ)) * ‖b.repr x i‖ ^ 2 := by
  rw [mem_testSubmodule_iff]
  constructor
  · intro hx p
    let n : ℕ := Nat.ceil (p : ℝ)
    have hn : Summable fun i ↦ (w i) ^ (2 * n) * ‖b.repr x i‖ ^ 2 :=
      (mem_scaleSubmodule_iff b w n x).mp (hx n)
    refine hn.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hw i]) _)
      (sq_nonneg _)) fun i ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.rpow_natCast (w i) (2 * n)]
    refine Real.rpow_le_rpow_of_exponent_le (hw i) ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil (p : ℝ)) (by norm_num)
  · intro hx n
    rw [mem_scaleSubmodule_iff]
    refine (hx n).congr fun i ↦ ?_
    rw [← Real.rpow_natCast (w i) (2 * n)]
    push_cast
    rfl

/-- The nuclear test space `TestSpace b w` ($S = \bigcap_{p \in \mathbb{N}} S_p$) associated to a
Hilbert basis `b : HilbertBasis ι 𝕜 H` and weights `w : ι → ℝ`. -/
@[ext]
structure TestSpace (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) where
  /-- The underlying vector in `H`. -/
  val : H
  /-- Proof that `val` lies in every scale level `scaleSubmodule b w p`. -/
  mem : val ∈ testSubmodule b w

end TestSpaceDef

namespace TestSpace

section AlgebraicInstances

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ}

instance instZero : Zero (TestSpace b w) where
  zero := ⟨0, (testSubmodule b w).zero_mem⟩

instance instAdd : Add (TestSpace b w) where
  add x y := ⟨x.val + y.val, (testSubmodule b w).add_mem x.mem y.mem⟩

instance instNeg : Neg (TestSpace b w) where
  neg x := ⟨-x.val, (testSubmodule b w).neg_mem x.mem⟩

instance instSub : Sub (TestSpace b w) where
  sub x y := ⟨x.val - y.val, (testSubmodule b w).sub_mem x.mem y.mem⟩

instance instInhabited : Inhabited (TestSpace b w) := ⟨0⟩

instance instAddCommGroup : AddCommGroup (TestSpace b w) where
  add_assoc x y z := TestSpace.ext (add_assoc x.val y.val z.val)
  zero_add x := TestSpace.ext (zero_add x.val)
  add_zero x := TestSpace.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val, (testSubmodule b w).nsmul_mem x.mem n⟩
  nsmul_zero x := TestSpace.ext (zero_nsmul x.val)
  nsmul_succ n x := TestSpace.ext (succ_nsmul x.val n)
  zsmul z x := ⟨z • x.val, zsmul_mem x.mem z⟩
  zsmul_zero' x := TestSpace.ext (zero_zsmul x.val)
  zsmul_succ' n x := TestSpace.ext (by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := TestSpace.ext (by
    change (Int.negSucc n : ℤ) • x.val = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel x := TestSpace.ext (neg_add_cancel x.val)
  add_comm x y := TestSpace.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := TestSpace.ext (sub_eq_add_neg x.val y.val)

instance instSMul {R : Type*} [DivisionSemiring R] [Module R 𝕜] :
    SMul R (TestSpace b w) where
  smul r x := ⟨(r • (1 : 𝕜)) • x.val, (testSubmodule b w).smul_mem (r • (1 : 𝕜)) x.mem⟩

instance instModule {R : Type*} [DivisionSemiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    Module R (TestSpace b w) where
  one_smul x := TestSpace.ext (by change (1 • (1 : 𝕜)) • x.val = x.val; simp)
  mul_smul r s x := TestSpace.ext (by
    change ((r * s) • (1 : 𝕜)) • x.val = (r • (1 : 𝕜)) • ((s • (1 : 𝕜)) • x.val)
    rw [mul_smul, ← smul_assoc (r • (1 : 𝕜)) (s • (1 : 𝕜)) x.val, smul_eq_mul,
      smul_mul_assoc, one_mul])
  smul_zero r := TestSpace.ext (by
    change (r • (1 : 𝕜)) • (0 : H) = 0
    simp)
  smul_add r x y := TestSpace.ext (by
    change (r • (1 : 𝕜)) • (x.val + y.val) = (r • (1 : 𝕜)) • x.val + (r • (1 : 𝕜)) • y.val
    rw [smul_add])
  add_smul r s x := TestSpace.ext (by
    change ((r + s) • (1 : 𝕜)) • x.val = (r • (1 : 𝕜)) • x.val + (s • (1 : 𝕜)) • x.val
    rw [add_smul, add_smul])
  zero_smul x := TestSpace.ext (by
    change ((0 : R) • (1 : 𝕜)) • x.val = 0
    simp)

instance instIsScalarTower {R₁ R₂ : Type*} [DivisionSemiring R₁] [DivisionSemiring R₂]
    [SMul R₁ R₂] [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] : IsScalarTower R₁ R₂ (TestSpace b w) where
  smul_assoc r₁ r₂ x := TestSpace.ext (by
    change ((r₁ • r₂) • (1 : 𝕜)) • x.val = (r₁ • (1 : 𝕜)) • ((r₂ • (1 : 𝕜)) • x.val)
    rw [smul_assoc r₁ r₂ (1 : 𝕜), ← smul_assoc (r₁ • (1 : 𝕜)) (r₂ • (1 : 𝕜)) x.val,
      smul_eq_mul, smul_mul_assoc, one_mul])

@[simp, grind =] theorem val_zero : (0 : TestSpace b w).val = 0 := by rfl

@[simp, grind =] theorem val_add (x y : TestSpace b w) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem val_neg (x : TestSpace b w) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem val_sub (x y : TestSpace b w) :
    (x - y).val = x.val - y.val := by rfl

theorem val_smul_of_scalar {R : Type*} [DivisionSemiring R] [Module R 𝕜]
    (r : R) (x : TestSpace b w) : (r • x).val = (r • (1 : 𝕜)) • x.val := by
  rfl

@[simp, grind =] theorem val_smul (c : 𝕜) (x : TestSpace b w) :
    (c • x).val = c • x.val := by
  rw [val_smul_of_scalar, smul_eq_mul, mul_one]

@[simp, grind =] theorem val_nsmul (n : ℕ) (x : TestSpace b w) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] theorem val_zsmul (z : ℤ) (x : TestSpace b w) :
    (z • x).val = z • x.val := by rfl

@[simp, grind =] theorem val_real_smul [Module ℝ H] [IsScalarTower ℝ 𝕜 H]
    (r : ℝ) (x : TestSpace b w) : (r • x).val = r • x.val := by
  rw [val_smul_of_scalar, smul_assoc, one_smul]

/-- Injectivity of the underlying-vector projection `TestSpace.val`. -/
theorem val_injective : Function.Injective (TestSpace.val (b := b) (w := w)) :=
  fun _ _ h ↦ TestSpace.ext h

@[simp, grind =]
theorem val_sum {κ : Type*} (s : Finset κ) (f : κ → TestSpace b w) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, val_add, ih]

/-- Canonical `𝕜`-linear map from `TestSpace b w` into `ScaleSpace b w p`. -/
def toScale (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    TestSpace b w →ₗ[𝕜] ScaleSpace b w p where
  toFun x := ⟨x.val, (mem_testSubmodule_iff b w x.val).mp x.mem p⟩
  map_add' _ _ := ScaleSpace.ext (by simp)
  map_smul' c x := ScaleSpace.ext (by simp)

@[simp, grind =]
theorem toScale_val (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : TestSpace b w) :
    (toScale b w p x).val = x.val := by
  rfl

/-- `TestSpace.toScale b w p` is injective. -/
theorem toScale_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    Function.Injective (toScale b w p) :=
  fun _ _ h ↦ TestSpace.ext (congr_arg (ScaleSpace.val (p := p)) h)

/-- Canonical `𝕜`-linear embedding `TestSpace b w →ₗ[𝕜] ∀ p : ℕ, ScaleSpace b w p`. -/
def toScaleSeq (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    TestSpace b w →ₗ[𝕜] ∀ p : ℕ, ScaleSpace b w p where
  toFun x p := toScale b w p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toScaleSeq_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (x : TestSpace b w) (p : ℕ) :
    toScaleSeq b w x p = toScale b w p x := by
  rfl

/-- `TestSpace.toScaleSeq b w` is injective. -/
theorem toScaleSeq_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    Function.Injective (toScaleSeq b w) :=
  fun _ _ h ↦ toScale_injective b w 0 (congr_fun h 0)

end AlgebraicInstances

section TopologyAndFrechet

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `p`-th Hilbert scale seminorm on `TestSpace b w`, pulled back from `ScaleSpace b w p`. -/
noncomputable def seminorm (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    Seminorm 𝕜 (TestSpace b w) :=
  (normSeminorm 𝕜 (ScaleSpace b w p)).comp (toScale b w p)

/-- Definitional unfolding of `TestSpace.seminorm`. -/
theorem seminorm_def (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    seminorm b w p = (normSeminorm 𝕜 (ScaleSpace b w p)).comp (toScale b w p) := by
  rfl

@[simp, grind =]
theorem seminorm_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : TestSpace b w) :
    seminorm b w p x = ‖toScale b w p x‖ := by
  rfl

/-- Squared series formula for `TestSpace.seminorm` when `∀ i, 1 ≤ w i`. -/
theorem seminorm_sq_eq_tsum (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ)
    (x : TestSpace b w) :
    (seminorm b w p x) ^ 2 = ∑' i, (w i) ^ (2 * p) * ‖b.repr x.val i‖ ^ 2 := by
  rw [seminorm_apply, ScaleSpace.norm_sq_eq hw, toScale_val]

/-- Monotonicity of the seminorms `TestSpace.seminorm b w` when `∀ i, 1 ≤ w i`. -/
theorem monotone_seminorm (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    Monotone (seminorm b w) := by
  intro p q hpq x
  change ‖toScale b w p x‖ ≤ ‖toScale b w q x‖
  have hle := norm_scaleIncl_le b hw hpq
  calc ‖toScale b w p x‖
      = ‖scaleIncl b hw hpq (toScale b w q x)‖ := by
        congr 1
        exact ScaleSpace.ext (by simp [val_scaleIncl])
    _ ≤ ‖scaleIncl b hw hpq‖ * ‖toScale b w q x‖ := (scaleIncl b hw hpq).le_opNorm _
    _ ≤ 1 * ‖toScale b w q x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖toScale b w q x‖ := one_mul _

/-- Uniform space structure on `TestSpace b w` induced by `toScaleSeq b w`. -/
noncomputable instance instUniformSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    UniformSpace (TestSpace b w) :=
  UniformSpace.comap (toScaleSeq b w) inferInstance

/-- `TestSpace b w` is a uniform additive group. -/
instance instIsUniformAddGroup {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    IsUniformAddGroup (TestSpace b w) :=
  IsUniformAddGroup.comap (toScaleSeq b w).toAddMonoidHom

/-- `TestSpace.toScaleSeq b w` is a uniform inducing map. -/
theorem isUniformInducing_toScaleSeq (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    IsUniformInducing (toScaleSeq b w) := ⟨rfl⟩

/-- The topology of `TestSpace b w` is generated by `TestSpace.seminorm b w`. -/
theorem withSeminorms (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    WithSeminorms (seminorm b w) := by
  have hpi : WithSeminorms (𝕜 := 𝕜) (E := ∀ p : ℕ, ScaleSpace b w p)
      (fun (q : Σ _p : ℕ, Unit) ↦
        ((fun p ↦ normSeminorm 𝕜 (ScaleSpace b w p)) q.1).comp
          (LinearMap.proj q.1 : (∀ p : ℕ, ScaleSpace b w p) →ₗ[𝕜] ScaleSpace b w q.1)) :=
    withSeminorms_pi fun p ↦ norm_withSeminorms 𝕜 (ScaleSpace b w p)
  have hpi' : WithSeminorms (𝕜 := 𝕜) (E := ∀ p : ℕ, ScaleSpace b w p)
      (fun p : ℕ ↦ (normSeminorm 𝕜 (ScaleSpace b w p)).comp (LinearMap.proj p)) :=
    hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm
  have hind := (toScaleSeq b w).withSeminorms_induced hpi'
  convert hind using 1
  ext p x
  rfl

instance instContinuousSMul {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    ContinuousSMul 𝕜 (TestSpace b w) :=
  (withSeminorms b w).continuousSMul

instance instContinuousSMulReal {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    ContinuousSMul ℝ (TestSpace b w) :=
  IsScalarTower.continuousSMul 𝕜

instance instLocallyConvexSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    LocallyConvexSpace ℝ (TestSpace b w) :=
  (withSeminorms b w).toLocallyConvexSpace

/-- Every scale seminorm `seminorm b w p` is continuous on `TestSpace b w`. -/
@[fun_prop]
theorem continuous_seminorm (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    Continuous (seminorm b w p) :=
  (withSeminorms b w).continuous_seminorm p

instance instT2Space {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} : T2Space (TestSpace b w) :=
  Topology.IsEmbedding.t2Space
    ⟨(isUniformInducing_toScaleSeq b w).isInducing, toScaleSeq_injective b w⟩

instance instCompleteSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    CompleteSpace (TestSpace b w) := by
  have hrange : Set.range (toScaleSeq b w) =
      ⋂ p : ℕ, {y : ∀ k : ℕ, ScaleSpace b w k |
        scaleToAmbientCLM b w p (y p) = scaleToAmbientCLM b w 0 (y 0)} := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, scaleToAmbientCLM_apply]
    constructor
    · rintro ⟨x, rfl⟩ p
      simp [toScaleSeq_apply, toScale_val]
    · intro hy
      refine ⟨⟨(y 0).val, (mem_testSubmodule_iff b w (y 0).val).mpr fun p ↦ ?_⟩, ?_⟩
      · rw [← hy p]
        exact (y p).mem
      · ext p
        simp only [toScaleSeq_apply, toScale_val]
        exact (hy p).symm
  have hclosed : IsClosed (Set.range (toScaleSeq b w)) := by
    rw [hrange]
    refine isClosed_iInter fun p ↦ isClosed_eq
      ((scaleToAmbientCLM b w p).continuous.comp (continuous_apply p))
      ((scaleToAmbientCLM b w 0).continuous.comp (continuous_apply 0))
  exact (completeSpace_iff_isComplete_range (isUniformInducing_toScaleSeq b w)).mpr
    hclosed.isComplete

/-- `TestSpace b w` is a Fréchet space over `𝕜`. -/
instance instIsFrechetSpace {b : HilbertBasis ι 𝕜 H} {w : ι → ℝ} :
    IsFrechetSpace 𝕜 (TestSpace b w) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms b w)

/-- `TestSpace b w` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    IsFrechetSpace 𝕜 (TestSpace b w) :=
  instIsFrechetSpace

end TopologyAndFrechet

section EmbeddingsAndBasis

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Continuous linear inclusion `TestSpace b w →L[𝕜] ScaleSpace b w p`. -/
noncomputable def toScaleCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    TestSpace b w →L[𝕜] ScaleSpace b w p where
  __ := toScale b w p
  cont := (withSeminorms b w).continuous_normedSpace_rng (ScaleSpace b w p) (toScale b w p)
    ⟨{p}, 1, fun x ↦ by simp⟩

@[simp, grind =]
theorem toScaleCLM_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : TestSpace b w) :
    toScaleCLM b w p x = toScale b w p x := by
  rfl

@[grind =]
theorem norm_toScaleCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (x : TestSpace b w) :
    ‖toScaleCLM b w p x‖ = seminorm b w p x := by
  rfl

/-- `TestSpace.toScaleCLM b w p` is injective. -/
theorem toScaleCLM_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    Function.Injective (toScaleCLM b w p) :=
  toScale_injective b w p

/-- Compatibility `scaleIncl b hw hpq ∘ toScaleCLM b w q = toScaleCLM b w p`. -/
@[simp]
theorem scaleIncl_comp_toScaleCLM (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) :
    (scaleIncl b hw hpq).comp (toScaleCLM b w q) = toScaleCLM b w p := by
  ext1 x
  apply ScaleSpace.ext
  rw [ContinuousLinearMap.comp_apply, val_scaleIncl, toScaleCLM_apply, toScaleCLM_apply,
    toScale_val, toScale_val]

/-- Canonical continuous linear inclusion `TestSpace b w →L[𝕜] H`. -/
noncomputable def toHilbertCLM (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    TestSpace b w →L[𝕜] H :=
  (scaleZeroEquiv b w).toContinuousLinearEquiv.toContinuousLinearMap.comp (toScaleCLM b w 0)

@[simp, grind =]
theorem toHilbertCLM_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (x : TestSpace b w) :
    toHilbertCLM b w x = x.val := by
  simp [toHilbertCLM]

/-- `TestSpace.toHilbertCLM b w` is injective. -/
theorem toHilbertCLM_injective (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    Function.Injective (toHilbertCLM b w) :=
  fun _ _ h ↦ TestSpace.ext (by simpa [toHilbertCLM_apply] using h)

/-- Basis vector `b i` viewed as an element of `TestSpace b w`. -/
noncomputable def basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (i : ι) : TestSpace b w :=
  ⟨b i, (mem_testSubmodule_iff b w (b i)).mpr fun p ↦ by
    simpa only [ScaleSpace.val_basisVec] using (ScaleSpace.basisVec b w p i).mem⟩

@[simp, grind =]
theorem val_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (i : ι) :
    (basisVec b w i).val = b i := by
  rfl

@[simp, grind =]
theorem toScale_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (i : ι) :
    toScale b w p (basisVec b w i) = ScaleSpace.basisVec b w p i := by
  exact ScaleSpace.ext (by simp)

@[grind =]
theorem toScaleCLM_basisVec (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) (i : ι) :
    toScaleCLM b w p (basisVec b w i) = ScaleSpace.basisVec b w p i := by
  exact toScale_basisVec b w p i

/-- Seminorm of a canonical basis vector: `seminorm b w p (basisVec b w i) = (w i) ^ p`
whenever `∀ j, 1 ≤ w j`. -/
theorem seminorm_basisVec (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ j, 1 ≤ w j) (p : ℕ)
    (i : ι) :
    seminorm b w p (basisVec b w i) = (w i) ^ p := by
  have hsq : (seminorm b w p (basisVec b w i)) ^ 2 = ((w i) ^ p) ^ 2 := by
    classical
    rw [seminorm_sq_eq_tsum b hw p, val_basisVec]
    have hsingle : ∀ j : ι, (w j) ^ (2 * p) * ‖b.repr (b i) j‖ ^ 2 =
        if j = i then ((w i) ^ p) ^ 2 else 0 := fun j ↦ by
      rw [b.repr_self, lp.single_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same, norm_one, one_pow, mul_one, ↓reduceIte]
        rw [mul_comm 2 p, pow_mul]
      · simp [hji]
    simp_rw [hsingle, tsum_ite_eq]
  have hnonneg : 0 ≤ (w i) ^ p := pow_nonneg (zero_le_one.trans (hw i)) p
  exact (pow_left_inj₀ (apply_nonneg _ _) hnonneg two_ne_zero).mp hsq

/-- Every element `x : TestSpace b w` has the unconditional expansion
`HasSum (fun i ↦ b.repr x.val i • basisVec b w i) x` in the Fréchet topology of `TestSpace b w`. -/
theorem hasSum_repr (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (x : TestSpace b w) :
    HasSum (fun i ↦ b.repr x.val i • basisVec b w i) x := by
  have hind := (isUniformInducing_toScaleSeq b w).isInducing
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, b.repr x.val i • basisVec b w i)
    atTop (𝓝 x)
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  intro p
  have hmap : (fun s : Finset ι ↦
      toScaleSeq b w (∑ i ∈ s, b.repr x.val i • basisVec b w i) p) =
      fun s : Finset ι ↦
        ∑ i ∈ s, b.repr (toScale b w p x).val i • ScaleSpace.basisVec b w p i := by
    funext s
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply]
    exact congrArg (b.repr x.val i • ·) (toScale_basisVec b w p i)
  change Tendsto (fun s : Finset ι ↦
      toScaleSeq b w (∑ i ∈ s, b.repr x.val i • basisVec b w i) p)
    atTop (𝓝 (toScaleSeq b w x p))
  rw [hmap]
  exact ScaleSpace.hasSum_repr b hw p (toScale b w p x)

/-- Continuous `𝕜`-linear maps out of `TestSpace b w` into a Hausdorff space are uniquely
determined by their values on `basisVec b w i` whenever `∀ i, 1 ≤ w i`. -/
theorem eq_of_eq_basisVec {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [T2Space F] (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {T₁ T₂ : TestSpace b w →L[𝕜] F}
    (h : ∀ i : ι, T₁ (basisVec b w i) = T₂ (basisVec b w i)) : T₁ = T₂ := by
  ext x
  have h₁ : HasSum (fun i ↦ b.repr x.val i • T₁ (basisVec b w i)) (T₁ x) := by
    have hmap := (hasSum_repr b hw x).map T₁ T₁.continuous
    simpa only [Function.comp_def, map_smul] using hmap
  have h₂ : HasSum (fun i ↦ b.repr x.val i • T₁ (basisVec b w i)) (T₂ x) := by
    have hmap := (hasSum_repr b hw x).map T₂ T₂.continuous
    simpa only [Function.comp_def, map_smul, h] using hmap
  exact h₁.unique h₂

/-- `TestSpace.toScaleCLM b w p` has dense range in `ScaleSpace b w p`. -/
theorem denseRange_toScaleCLM (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) : DenseRange (toScaleCLM b w p) := by
  intro y
  refine mem_closure_of_tendsto (ScaleSpace.hasSum_repr b hw p y) (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, b.repr y.val i • basisVec b w i, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  exact congrArg (b.repr y.val i • ·) (toScaleCLM_basisVec b w p i)

/-- `TestSpace.toHilbertCLM b w` has dense range in `H`. -/
theorem denseRange_toHilbertCLM (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    DenseRange (toHilbertCLM b w) := by
  have h : DenseRange (scaleZeroEquiv b w) := (scaleZeroEquiv b w).surjective.denseRange
  exact h.comp (denseRange_toScaleCLM b hw 0) (scaleZeroEquiv b w).continuous

end EmbeddingsAndBasis

section Nuclearity

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma seminorm_apply_le_one_mul (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ)
    (x : TestSpace b w) : ‖toScale b w p x‖ ≤ 1 * seminorm b w p x := by
  rw [one_mul, seminorm_apply]

/-- Canonical linear isometric equivalence identifying `(seminorm b w p).LocalCompletion` with
`ScaleSpace b w p` when `∀ i, 1 ≤ w i`. -/
noncomputable def localCompletionEquivScale (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ}
    (hw : ∀ i, 1 ≤ w i) (p : ℕ) :
    (seminorm b w p).LocalCompletion ≃ₗᵢ[𝕜] ScaleSpace b w p := by
  let f : (seminorm b w p).LocalCompletion →L[𝕜] ScaleSpace b w p :=
    (seminorm b w p).localCompletionLift (toScale b w p) 1 (seminorm_apply_le_one_mul b w p)
  have hf_norm : ∀ z, ‖f z‖ = ‖z‖ := fun z ↦ by
    induction z using (seminorm b w p).localCompletionInduction with
    | hclosed => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
    | ih x =>
      rw [Seminorm.localCompletionLift_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion,
        seminorm_apply]
  let f_li : (seminorm b w p).LocalCompletion →ₗᵢ[𝕜] ScaleSpace b w p :=
    { toLinearMap := f.toLinearMap, norm_map' := hf_norm }
  have hf_surj : Function.Surjective f_li := by
    have hclosed : IsClosed (Set.range f_li) := f_li.isometry.isClosedEmbedding.isClosed_range
    have hdense : DenseRange f_li := by
      refine (denseRange_toScaleCLM b hw p).mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(seminorm b w p).toLocalCompletion x,
        (seminorm b w p).localCompletionLift_apply_toLocalCompletion _ 1
          (seminorm_apply_le_one_mul b w p) x⟩
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]
  exact LinearIsometryEquiv.ofSurjective f_li hf_surj

/-- Evaluation of `localCompletionEquivScale` on `toLocalCompletion x`. -/
theorem localCompletionEquivScale_apply_toLocalCompletion (b : HilbertBasis ι 𝕜 H)
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ) (x : TestSpace b w) :
    localCompletionEquivScale b hw p ((seminorm b w p).toLocalCompletion x) = toScale b w p x :=
  (seminorm b w p).localCompletionLift_apply_toLocalCompletion (toScale b w p) 1
    (seminorm_apply_le_one_mul b w p) x

/-- **One-step nuclearity criterion for `TestSpace b w`**: if `∀ i, 1 ≤ w i` and for every
`p : ℕ` there exists `m ≥ p` with `Summable fun i ↦ ((w i) ^ (m - p))⁻¹`, then `TestSpace b w`
is a nuclear Fréchet space over `𝕜`. -/
theorem isNuclearSpace_of_one_step (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hstep : ∀ p : ℕ, ∃ m : ℕ, p ≤ m ∧ Summable fun i ↦ ((w i) ^ (m - p))⁻¹) :
    IsNuclearSpace 𝕜 (TestSpace b w) := by
  classical
  refine IsNuclearSpace.of_withSeminorms (withSeminorms b w) (monotone_seminorm b hw).directed_le
    fun p ↦ ?_
  obtain ⟨m, hpm, hsum⟩ := hstep p
  have hle : seminorm b w p ≤ (1 : ℝ≥0) • seminorm b w m := by
    rw [one_smul]
    exact monotone_seminorm b hw hpm
  refine ⟨m, 1, hle, ?_⟩
  let e_p := localCompletionEquivScale b hw p
  let e_m := localCompletionEquivScale b hw m
  have hfac : Seminorm.localLinking hle =
      e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((scaleIncl b hw hpm).comp
          e_m.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x
    induction x using (seminorm b w m).localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      simp only [Seminorm.localLinking_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        e_p, e_m, localCompletionEquivScale_apply_toLocalCompletion]
      apply e_p.injective
      rw [LinearIsometryEquiv.apply_symm_apply, localCompletionEquivScale_apply_toLocalCompletion]
      exact ScaleSpace.ext (by simp)
  rw [hfac]
  refine TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators ?_ _)
  let s_p := ScaleSpace.scaleBasis b hw p
  let s_m := ScaleSpace.scaleBasis b hw m
  let f : ι → StrongDual 𝕜 (ScaleSpace b w m) := fun i ↦
    InnerProductSpace.toDual 𝕜 (ScaleSpace b w m) (s_m i)
  let y : ι → ScaleSpace b w p := fun i ↦
    (((w i) ^ (m - p) : ℝ)⁻¹ : 𝕜) • (s_p i)
  have hfy_sum : Summable fun i ↦ ‖f i‖ * ‖y i‖ := by
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    have hf1 : ‖f i‖ = 1 := by
      simpa only [f, LinearIsometryEquiv.norm_map] using s_m.orthonormal.1 i
    have hy_norm : ‖y i‖ = ((w i) ^ (m - p))⁻¹ := by
      have hy0 : ‖s_p i‖ = 1 := s_p.orthonormal.1 i
      rw [norm_smul, hy0, mul_one, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (pow_pos (lt_of_lt_of_le one_pos (hw i)) _)]
    rw [hf1, one_mul, hy_norm]
  have hhas : ∀ x : ScaleSpace b w m,
      HasSum (fun i ↦ f i x • y i) (scaleIncl b hw hpm x) := fun x ↦ by
    have hs := ScaleSpace.hasSum_repr b hw p (scaleIncl b hw hpm x)
    refine hs.congr_fun fun i ↦ ?_
    have hfi : f i x = (w i : 𝕜) ^ m * b.repr x.val i := by
      have hbasis_i : s_m i = (((w i) ^ m : ℝ)⁻¹ : 𝕜) • ScaleSpace.basisVec b w m i :=
        ScaleSpace.scaleBasis_apply b hw m i
      have hrepr_i : b.repr (ScaleSpace.basisVec b w m i).val i = 1 := by
        rw [ScaleSpace.val_basisVec, b.repr_self, lp.single_apply, Pi.single_eq_same]
      have hterm :
          HasSum (fun j ↦ ((w j) ^ (2 * m) : 𝕜) *
              starRingEnd 𝕜 (b.repr (s_m i).val j) * b.repr x.val j)
            (⟪s_m i, x⟫_𝕜) :=
        ScaleSpace.hasSum_inner hw (s_m i) x
      have hsingle : ∀ j, ((w j) ^ (2 * m) : 𝕜) *
            starRingEnd 𝕜 (b.repr (s_m i).val j) * b.repr x.val j =
            if j = i then (w i : 𝕜) ^ m * b.repr x.val i else 0 := fun j ↦ by
        rw [hbasis_i, ScaleSpace.val_smul, ScaleSpace.val_basisVec, map_smul, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply]
        by_cases hji : j = i
        · subst hji
          simp only [Pi.single_eq_same, mul_one, map_inv₀, map_pow, RCLike.conj_ofReal,
            ↓reduceIte]
          have hpos : (w j : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw j)).ne'
          have hpow : (w j : 𝕜) ^ (2 * m) = (w j : 𝕜) ^ m * (w j : 𝕜) ^ m := by
            rw [two_mul, pow_add]
          rw [hpow]
          field_simp [hpos]
        · simp [hji]
      have hsum_single := hterm.congr_fun fun j ↦ (hsingle j).symm
      have hit :
          HasSum (fun j ↦ if j = i then (w i : 𝕜) ^ m * b.repr x.val i else 0)
            ((w i : 𝕜) ^ m * b.repr x.val i) :=
        hasSum_ite_eq i ((w i : 𝕜) ^ m * b.repr x.val i)
      simpa only [f, InnerProductSpace.toDual_apply_apply] using hsum_single.unique hit
    rw [hfi, show y i = (((w i) ^ (m - p) : ℝ)⁻¹ : 𝕜) • (s_p i) from rfl,
      show s_p i = (((w i) ^ p : ℝ)⁻¹ : 𝕜) • ScaleSpace.basisVec b w p i from
        ScaleSpace.scaleBasis_apply b hw p i,
      smul_smul, smul_smul, val_scaleIncl]
    congr 1
    have hpos : w i ≠ 0 := (lt_of_lt_of_le one_pos (hw i)).ne'
    have hm : m = p + (m - p) := (Nat.add_sub_cancel' hpm).symm
    have hpowm : (w i : 𝕜) ^ m = (w i : 𝕜) ^ p * (w i : 𝕜) ^ (m - p) := by
      conv_lhs => rw [hm, pow_add]
    push_cast
    rw [hpowm]
    field_simp [hpos]
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine (TauCeti.nuclearGauge_le_tsum_of_hasSum (f := f) (y := y) hhas).trans_lt ?_
  have hof : ENNReal.ofReal (∑' i : ι, ‖f i‖ * ‖y i‖) = ∑' i : ι, ‖f i‖ₑ * ‖y i‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hfy_sum]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [← hof]
  exact ENNReal.ofReal_lt_top

/-- **Two-step Hilbert–Schmidt nuclearity criterion for `TestSpace b w`**: if `∀ i, 1 ≤ w i` and
for every `p : ℕ` there exist `p ≤ k ≤ m` with `Summable fun i ↦ (w i) ^ (2 * ((p : ℝ) - k))`
and `Summable fun i ↦ (w i) ^ (2 * ((k : ℝ) - m))`, then `TestSpace b w` is a nuclear Fréchet
space over `𝕜`. -/
theorem isNuclearSpace_of_two_step (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hstep : ∀ p : ℕ, ∃ k m : ℕ, p ≤ k ∧ k ≤ m ∧
      (Summable fun i ↦ (w i) ^ (2 * ((p : ℝ) - k))) ∧
      (Summable fun i ↦ (w i) ^ (2 * ((k : ℝ) - m)))) :
    IsNuclearSpace 𝕜 (TestSpace b w) := by
  refine isNuclearSpace_of_one_step b hw fun p ↦ ?_
  obtain ⟨k, m, hpk, hkm, h1, h2⟩ := hstep p
  refine ⟨m, hpk.trans hkm, ?_⟩
  refine ((h1.add h2).mul_left (1 / 2)).of_nonneg_of_le
    (fun i ↦ inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hw i)) _)) fun i ↦ ?_
  have hwi : 0 < w i := zero_lt_one.trans_le (hw i)
  have htwo := two_mul_le_add_sq ((w i) ^ ((p : ℝ) - k)) ((w i) ^ ((k : ℝ) - m))
  have hmul :
      ((w i) ^ (m - p))⁻¹ = (w i) ^ ((p : ℝ) - k) * (w i) ^ ((k : ℝ) - m) := by
    rw [← Real.rpow_add hwi, ← Real.rpow_natCast (w i) (m - p), ← Real.rpow_neg hwi.le]
    congr 1
    rw [Nat.cast_sub (hpk.trans hkm)]
    ring
  have hsq1 : ((w i) ^ ((p : ℝ) - k)) ^ 2 = (w i) ^ (2 * ((p : ℝ) - k)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwi.le, Nat.cast_ofNat, mul_comm]
  have hsq2 : ((w i) ^ ((k : ℝ) - m)) ^ 2 = (w i) ^ (2 * ((k : ℝ) - m)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwi.le, Nat.cast_ofNat, mul_comm]
  rw [hsq1, hsq2] at htwo
  rw [hmul]
  linarith

/-- **Summable-weight nuclearity criterion for `TestSpace b w`**: if `∀ i, 1 ≤ w i` and there
exists `r : ℝ` with `0 < r` and `Summable fun i ↦ (w i) ^ (-r)`, then `TestSpace b w` is a
nuclear Fréchet space over `𝕜`. -/
theorem isNuclearSpace_of_summable (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hsum : ∃ r : ℝ, 0 < r ∧ Summable fun i ↦ (w i) ^ (-r)) :
    IsNuclearSpace 𝕜 (TestSpace b w) := by
  obtain ⟨r, _, hr⟩ := hsum
  let d : ℕ := Nat.ceil r + 1
  refine isNuclearSpace_of_one_step b hw fun p ↦ ⟨p + d, Nat.le_add_right p d, ?_⟩
  refine hr.of_nonneg_of_le
    (fun i ↦ inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hw i)) _)) fun i ↦ ?_
  have hwi : 0 < w i := zero_lt_one.trans_le (hw i)
  rw [Nat.add_sub_cancel_left, ← Real.rpow_natCast (w i) d, ← Real.rpow_neg hwi.le]
  refine Real.rpow_le_rpow_of_exponent_le (hw i) ?_
  have hc : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have hd : (d : ℝ) = (Nat.ceil r : ℝ) + 1 := by simp [d]
  linarith

/-- **Nuclearity of `TestSpace b w`**: if `∀ i, 1 ≤ w i` and there exists `r : ℕ` such that
`Summable fun i ↦ ((w i) ^ (2 * r))⁻¹`, then `TestSpace b w` is a nuclear Fréchet space over
`𝕜`. -/
theorem isNuclearSpace (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {r : ℕ} (hsum : Summable fun i ↦ ((w i) ^ (2 * r))⁻¹) :
    IsNuclearSpace 𝕜 (TestSpace b w) :=
  isNuclearSpace_of_one_step b hw fun p ↦ ⟨p + 2 * r, Nat.le_add_right p (2 * r), by
    simpa [Nat.add_sub_cancel_left] using hsum⟩

/-- For constant unit weights `w = 1` on an infinite-dimensional Hilbert space `H`,
`TestSpace b (fun _ ↦ (1 : ℝ))` is isomorphic to `H` and therefore not nuclear. -/
theorem not_isNuclearSpace_constOne (b : HilbertBasis ι 𝕜 H) (hinf : ¬ FiniteDimensional 𝕜 H) :
    ¬ IsNuclearSpace 𝕜 (TestSpace b (fun _ ↦ (1 : ℝ))) := by
  let w : ι → ℝ := fun _ ↦ 1
  have hw : ∀ i, 1 ≤ w i := fun _ ↦ le_rfl
  let invLM : H →ₗ[𝕜] TestSpace b w :=
    { toFun := fun v ↦ ⟨v, (mem_testSubmodule_iff b w v).mpr fun p ↦ by
        rw [mem_scaleSubmodule_iff]
        simpa [w, b.repr_apply_apply] using b.summable_norm_sq_inner v⟩
      map_add' := fun _ _ ↦ TestSpace.ext rfl
      map_smul' := fun _ _ ↦ TestSpace.ext (by simp) }
  have hinv_cont : Continuous invLM := by
    refine (norm_withSeminorms 𝕜 H).continuous_of_isBounded (withSeminorms b w) invLM fun p ↦ ?_
    refine ⟨{()}, 1, fun v ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul, coe_normSeminorm,
      seminorm_apply]
    have hnorm : ‖toScale b w p (invLM v)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [ScaleSpace.norm_sq_eq hw]
      simp only [toScale_val, invLM, LinearMap.coe_mk, AddHom.coe_mk, w, one_pow, one_mul,
        b.repr_apply_apply]
      exact b.tsum_norm_sq_inner v
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hnorm)
  let e : TestSpace b w ≃L[𝕜] H :=
    { toLinearEquiv :=
        { __ := (toHilbertCLM b w).toLinearMap
          invFun := invLM
          left_inv := fun x ↦ TestSpace.ext (by
            change (invLM (toHilbertCLM b w x)).val = x.val
            rw [toHilbertCLM_apply]
            rfl)
          right_inv := fun v ↦ toHilbertCLM_apply b w (invLM v) }
      continuous_toFun := (toHilbertCLM b w).continuous
      continuous_invFun := hinv_cont }
  intro hnuc
  have : IsNuclearSpace 𝕜 H := e.isNuclearSpace_iff.mp hnuc
  exact hinf IsNuclearSpace.finiteDimensional_of_normed

end Nuclearity

section Witnesses

example :
    Nontrivial (TestSpace (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
        (fun n : ℕ ↦ (n : ℝ) + 1)) ∧
      IsFrechetSpace ℂ
        (TestSpace (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
          (fun n : ℕ ↦ (n : ℝ) + 1)) ∧
      IsNuclearSpace ℂ
        (TestSpace (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
          (fun n : ℕ ↦ (n : ℝ) + 1)) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hw : ∀ n, 1 ≤ w n := fun n ↦ by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum : Summable fun n : ℕ ↦ ((w n) ^ (2 * 1))⁻¹ := by
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr hbase).congr fun n ↦ ?_
    simp [w, Nat.cast_add]
  refine ⟨⟨⟨basisVec b w 0, 0, fun h ↦ ?_⟩⟩, inferInstance, isNuclearSpace b hw hsum⟩
  have h0 := congrArg TestSpace.val h
  have hnorm : ‖b 0‖ = 1 := b.orthonormal.1 0
  rw [val_basisVec, val_zero] at h0
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

example :
    Nontrivial (TestSpace (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
        (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ¬ IsNuclearSpace ℂ
        (TestSpace (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
          (fun _ : ℕ ↦ (1 : ℝ))) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  let w : ℕ → ℝ := fun _ ↦ 1
  refine ⟨⟨⟨basisVec b w 0, 0, fun h ↦ ?_⟩⟩, not_isNuclearSpace_constOne b fun hfin ↦ ?_⟩
  · have h0 := congrArg TestSpace.val h
    have hnorm : ‖b 0‖ = 1 := b.orthonormal.1 0
    rw [val_basisVec, val_zero] at h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := hfin
    exact (not_isNuclearSpace_lp_two ℂ).2 IsNuclearSpace.of_finiteDimensional

end Witnesses

end TestSpace

end PaperLib.HilbertScale
