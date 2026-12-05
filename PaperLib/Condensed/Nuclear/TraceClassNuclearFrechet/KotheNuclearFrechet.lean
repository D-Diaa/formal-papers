/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Directed
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformFilterBasis
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Grothendieck–Pietsch Nuclearity for Köthe Echelon Fréchet Sequence Spaces

This module develops positive monotone Köthe sequence matrices (`KotheSequenceMatrix`), their
echelon spaces `λ^1(A)`, `λ^∞(A)`, and `λ^0(A)` (`KotheL1Space`, `KotheLInftySpace`,
`KotheC0Space`), Montel Heine–Borel compactness (`montelSpace_of_isNuclearSpace`) for canonical
nuclear locally convex spaces (`IsNuclearSpace`), nuclearity and projective nuclear gauge of
diagonal operators on `ℓ^1(ℕ, 𝕜)`, the Grothendieck–Pietsch nuclearity criterion via diagonal
factorization of local connecting maps (`localCompletionEquivLp1`,
`localLinking_conjugate_diagonal`, `nuclearGauge_localLinking_eq`,
`grothendieckPietsch_nuclear_criterion`), rapid-decay and holomorphic power-series models
(`rapidDecaySchwartzSeq_isNuclear`), and a canonical topological equivalence bridge to
`KotheSeqSpace` (`KotheL1Space.equivKotheSeqSpace`), all under standard Lean axioms.

## Main declarations

* `PaperLib.Condensed.NuclearLiquidSolid.KotheSequenceMatrix`, `.KotheL1Space`, `.KotheLInftySpace`,
  `.KotheC0Space`: positive monotone Köthe matrices over nonempty preorders and echelon spaces.
* `PaperLib.Condensed.NuclearLiquidSolid.montelSpace_of_isNuclearSpace`: Heine–Borel Montel
  compactness for complete polynormable `IsNuclearSpace` locally convex spaces.
* `PaperLib.Condensed.NuclearLiquidSolid.lpDiagonal_mem_nuclearOperators_iff`,
  `.nuclearGauge_lpDiagonal_eq`, `.grothendieckPietsch_nuclear_criterion`: exact diagonal nuclear
  gauge and Grothendieck–Pietsch criterion.
* `PaperLib.Condensed.NuclearLiquidSolid.KotheL1Space.equivKotheSeqSpace`,
  `.KotheSeqSpace_isNuclearSpace_iff`: canonical bridge to `KotheSeqSpace`.

## References

* P. Scholze, *Lectures on Condensed Mathematics* (2019), Appendix to Lecture 7.
* W. Rudin, *Functional Analysis*, 2nd ed. (1991), McGraw-Hill, ISBN `0-07-054236-8`, Chapter 1.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace PaperLib.Condensed.NuclearLiquidSolid

/-! ### Section 1: Positive monotone Köthe weight matrices -/

/-- A positive monotone Köthe sequence weight matrix indexed by a nonempty preorder `J`.
Each `entry j n > 0` weights the `n`-th coordinate in the `j`-th seminorm, monotonically in `j`. -/
@[ext]
structure KotheSequenceMatrix (J : Type*) [Preorder J] [Nonempty J] where
  /-- The weight `a_{j, n}` at seminorm index `j` and sequence coordinate `n`. -/
  entry : J → ℕ → ℝ
  /-- Every weight is strictly positive. -/
  pos : ∀ j n, 0 < entry j n
  /-- Weights increase monotonically in the seminorm index `j`. -/
  monotone : ∀ {j k} (_ : j ≤ k) (n : ℕ), entry j n ≤ entry k n

namespace KotheSequenceMatrix

variable {J : Type*} [Preorder J] [Nonempty J]

instance instCoeFun : CoeFun (KotheSequenceMatrix J) (fun _ ↦ J → ℕ → ℝ) := ⟨entry⟩

@[simp] theorem coe_mk (e : J → ℕ → ℝ) (hpos : ∀ j n, 0 < e j n)
    (hmono : ∀ {j k} (_ : j ≤ k) (n : ℕ), e j n ≤ e k n) (j : J) (n : ℕ) :
    (⟨e, hpos, hmono⟩ : KotheSequenceMatrix J) j n = e j n := by rfl

theorem entry_pos (A : KotheSequenceMatrix J) (j : J) (n : ℕ) : 0 < A.entry j n := A.pos j n

theorem entry_nonneg (A : KotheSequenceMatrix J) (j : J) (n : ℕ) : 0 ≤ A.entry j n := (A.pos j n).le

theorem entry_ne_zero (A : KotheSequenceMatrix J) (j : J) (n : ℕ) : A.entry j n ≠ 0 :=
    (A.pos j n).ne'

theorem entry_mono (A : KotheSequenceMatrix J) {j k : J} (h : j ≤ k) (n : ℕ) :
    A.entry j n ≤ A.entry k n := A.monotone h n

/-- Weight ratio `A.entry j n / A.entry k n` governing connecting maps from index `k` to `j`. -/
noncomputable def ratio (A : KotheSequenceMatrix J) (j k : J) (n : ℕ) : ℝ :=
  A.entry j n / A.entry k n

theorem ratio_def (A : KotheSequenceMatrix J) (j k : J) :
    A.ratio j k = fun n : ℕ ↦ A.entry j n / A.entry k n := by rfl

@[simp, grind =] theorem ratio_apply (A : KotheSequenceMatrix J) (j k : J) (n : ℕ) :
    A.ratio j k n = A.entry j n / A.entry k n := by rfl

theorem ratio_pos (A : KotheSequenceMatrix J) (j k : J) (n : ℕ) : 0 < A.ratio j k n :=
  div_pos (A.pos j n) (A.pos k n)

theorem ratio_nonneg (A : KotheSequenceMatrix J) (j k : J) (n : ℕ) : 0 ≤ A.ratio j k n :=
  (A.ratio_pos j k n).le

theorem ratio_le_one (A : KotheSequenceMatrix J) {j k : J} (h : j ≤ k) (n : ℕ) :
    A.ratio j k n ≤ 1 := (div_le_one (A.pos k n)).mpr (A.monotone h n)

theorem ratio_self (A : KotheSequenceMatrix J) (j : J) (n : ℕ) : A.ratio j j n = 1 :=
  div_self (A.entry_ne_zero j n)

theorem ratio_mul_entry (A : KotheSequenceMatrix J) (j k : J) (n : ℕ) :
    A.ratio j k n * A.entry k n = A.entry j n := div_mul_cancel₀ (A.entry j n) (A.entry_ne_zero k n)

theorem ratio_mul_ratio (A : KotheSequenceMatrix J) (j k m : J) (n : ℕ) :
    A.ratio j k n * A.ratio k m n = A.ratio j m n := by
  simp only [ratio_apply]; exact div_mul_div_cancel₀ (A.entry_ne_zero k n)

/-- The bounded `ℓ^∞` diagonal sequence formed by the ratios `A.ratio j k` for `j ≤ k`. -/
noncomputable def ratioLpInfty (𝕜 : Type*) [RCLike 𝕜] (A : KotheSequenceMatrix J)
    {j k : J} (hjk : j ≤ k) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨fun n ↦ ((A.ratio j k n : ℝ) : 𝕜), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    rw [RCLike.norm_ofReal, abs_of_nonneg (A.ratio_nonneg j k n)]; exact A.ratio_le_one hjk n⟩⟩

@[simp, grind =] theorem ratioLpInfty_apply (𝕜 : Type*) [RCLike 𝕜] (A : KotheSequenceMatrix J)
    {j k : J} (hjk : j ≤ k) (n : ℕ) : A.ratioLpInfty 𝕜 hjk n = ((A.ratio j k n : ℝ) : 𝕜) := by rfl

theorem norm_ratioLpInfty_le_one (𝕜 : Type*) [RCLike 𝕜] (A : KotheSequenceMatrix J)
    {j k : J} (hjk : j ≤ k) : ‖A.ratioLpInfty 𝕜 hjk‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun n ↦ by
    rw [ratioLpInfty_apply, RCLike.norm_ofReal, abs_of_nonneg (A.ratio_nonneg j k n)]
    exact A.ratio_le_one hjk n

/-- The Grothendieck–Pietsch nuclearity condition for a `KotheSequenceMatrix J`:
every weight row `k` is dominated by a higher row `m ≥ k` with summable ratio sequence. -/
def IsGrothendieckPietsch (A : KotheSequenceMatrix J) : Prop :=
  ∀ k : J, ∃ m : J, k ≤ m ∧ Summable (fun n : ℕ ↦ A.entry k n / A.entry m n)

theorem isGrothendieckPietsch_def (A : KotheSequenceMatrix J) : A.IsGrothendieckPietsch =
    (∀ k : J, ∃ m : J, k ≤ m ∧ Summable (fun n : ℕ ↦ A.entry k n / A.entry m n)) := by rfl

@[grind =] theorem isGrothendieckPietsch_iff (A : KotheSequenceMatrix J) :
    A.IsGrothendieckPietsch ↔
      ∀ k : J, ∃ m : J, k ≤ m ∧ Summable (fun n : ℕ ↦ A.entry k n / A.entry m n) := by rfl

end KotheSequenceMatrix

/-! ### Section 2: Köthe echelon spaces `λ^1(A)`, `λ^∞(A)`, and `λ^0(A)` -/

/-- The `ℓ^1`-Köthe echelon space `λ^1(A)` of sequences `x : ℕ → 𝕜` such that
`∑' n, ‖x n‖ * A.entry j n < ∞` for every seminorm index `j : J`. -/
structure KotheL1Space (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]
    (A : KotheSequenceMatrix J) where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Weighted `ℓ^1` summability at every index `j : J`. -/
  mem' : ∀ j : J, Summable (fun n : ℕ ↦ ‖toFun n‖ * A.entry j n)

/-- The `ℓ^∞`-Köthe echelon space `λ^∞(A)` of sequences `x : ℕ → 𝕜` such that
`sup_n ‖x n‖ * A.entry j n < ∞` for every seminorm index `j : J`. -/
structure KotheLInftySpace (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]
    (A : KotheSequenceMatrix J) where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Weighted boundedness at every index `j : J`. -/
  mem' : ∀ j : J, BddAbove (Set.range fun n : ℕ ↦ ‖toFun n‖ * A.entry j n)

private theorem closure_weighted_coord_eq {𝕜 J : Type*} [RCLike 𝕜] [Preorder J] [Nonempty J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : KotheSequenceMatrix J} {X : Type*} (f : X → ℕ → 𝕜)
    (emb : X → J → lp (fun _ : ℕ ↦ 𝕜) p) (hemb : ∀ x j n, emb x j n = (A.entry j n : 𝕜) * f x n)
    {u : J → lp (fun _ : ℕ ↦ 𝕜) p} (hu : u ∈ closure (Set.range emb)) (j₀ j : J) (n : ℕ) :
    u j n = (A.entry j n : 𝕜) * ((A.entry j₀ n : 𝕜)⁻¹ * u j₀ n) := by
  have hcl : IsClosed {v : J → lp (fun _ : ℕ ↦ 𝕜) p |
      v j n = (A.entry j n : 𝕜) * ((A.entry j₀ n : 𝕜)⁻¹ * v j₀ n)} :=
    isClosed_eq ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).continuous.comp (continuous_apply j))
      (continuous_const.mul (continuous_const.mul
        ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).continuous.comp (continuous_apply j₀))))
  refine hcl.closure_subset_iff.mpr ?_ hu; rintro _ ⟨x, rfl⟩
  change emb x j n = (A.entry j n : 𝕜) * ((A.entry j₀ n : 𝕜)⁻¹ * emb x j₀ n)
  rw [hemb x j n, hemb x j₀ n, inv_mul_cancel_left₀ (by exact_mod_cast A.entry_ne_zero j₀ n)]

private theorem weighted_t2Space {𝕜 J : Type*} [RCLike 𝕜] [Preorder J] [Nonempty J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : KotheSequenceMatrix J} {X : Type*} [TopologicalSpace X]
    (f : X → ℕ → 𝕜) (hf : Function.Injective f) (emb : X → J → lp (fun _ : ℕ ↦ 𝕜) p)
    (hind : Topology.IsInducing emb) (hemb : ∀ x j n, emb x j n = (A.entry j n : 𝕜) * f x n) :
    T2Space X := by
  refine Topology.IsEmbedding.t2Space (f := emb) ⟨hind, fun x y hxy ↦ hf <| funext fun n ↦ ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact mul_left_cancel₀ (a := (A.entry j₀ n : 𝕜)) (by exact_mod_cast A.entry_ne_zero j₀ n)
    (by rw [← hemb x j₀ n, ← hemb y j₀ n, hxy])

/-! #### Section 2.1: `KotheL1Space` (`λ^1(A)`) -/

namespace KotheL1Space

variable {𝕜 J : Type*} [RCLike 𝕜] [Preorder J] [Nonempty J] {A : KotheSequenceMatrix J}

instance instCoeFun : CoeFun (KotheL1Space 𝕜 A) (fun _ ↦ ℕ → 𝕜) := ⟨KotheL1Space.toFun⟩

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf) : ⇑(KotheL1Space.mk f hf : KotheL1Space 𝕜 A) = f := by rfl

@[ext] theorem ext {x y : KotheL1Space 𝕜 A} (h : ∀ n : ℕ, x n = y n) : x = y := by
  cases x; cases y; congr 1; exact funext h

theorem summable_weighted (x : KotheL1Space 𝕜 A) (j : J) :
    Summable (fun n : ℕ ↦ ‖x n‖ * A.entry j n) := x.mem' j

instance instZero : Zero (KotheL1Space 𝕜 A) := ⟨⟨0, fun _ ↦ by simp⟩⟩

instance instInhabited : Inhabited (KotheL1Space 𝕜 A) := ⟨0⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : KotheL1Space 𝕜 A) n = 0 := by rfl

instance instAdd : Add (KotheL1Space 𝕜 A) := ⟨fun x y ↦ ⟨x + y, fun j ↦ Summable.of_nonneg_of_le
  (fun n ↦ mul_nonneg (norm_nonneg _) (A.entry_nonneg j n)) (fun n ↦ (mul_le_mul_of_nonneg_right
    (norm_add_le _ _) (A.entry_nonneg j n)).trans_eq (add_mul _ _ _)) ((x.mem' j).add (y.mem' j))⟩⟩

@[simp, grind =] theorem coe_add (x y : KotheL1Space 𝕜 A) (n : ℕ) : (x + y) n = x n + y n := by rfl

instance instNeg : Neg (KotheL1Space 𝕜 A) :=
  ⟨fun x ↦ ⟨-x, fun j ↦ by simpa only [Pi.neg_apply, norm_neg] using x.mem' j⟩⟩

@[simp, grind =] theorem coe_neg (x : KotheL1Space 𝕜 A) (n : ℕ) : (-x) n = -x n := by rfl

instance instSub : Sub (KotheL1Space 𝕜 A) := ⟨fun x y ↦ ⟨x - y, fun j ↦ Summable.of_nonneg_of_le
  (fun n ↦ mul_nonneg (norm_nonneg _) (A.entry_nonneg j n)) (fun n ↦ (mul_le_mul_of_nonneg_right
    (norm_sub_le _ _) (A.entry_nonneg j n)).trans_eq (add_mul _ _ _)) ((x.mem' j).add (y.mem' j))⟩⟩

@[simp, grind =] theorem coe_sub (x y : KotheL1Space 𝕜 A) (n : ℕ) : (x - y) n = x n - y n := by rfl

instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    SMul R (KotheL1Space 𝕜 A) :=
  ⟨fun r x ↦ ⟨fun n ↦ r • x n, fun j ↦ ((x.mem' j).mul_left ‖r • (1 : 𝕜)‖).congr fun n ↦ by
    rw [show r • x n = (r • (1 : 𝕜)) * x n by rw [smul_mul_assoc, one_mul], norm_mul, mul_assoc]⟩⟩

@[simp, grind =] theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    (r : R) (x : KotheL1Space 𝕜 A) (n : ℕ) : (r • x) n = r • x n := by rfl

instance instAddCommGroup : AddCommGroup (KotheL1Space 𝕜 A) :=
  Function.Injective.addCommGroup (fun x : KotheL1Space 𝕜 A ↦ (x : ℕ → 𝕜))
    (fun _ _ h ↦ ext (congrFun h)) (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    Module R (KotheL1Space 𝕜 A) :=
  Function.Injective.module R ⟨⟨fun x : KotheL1Space 𝕜 A ↦ (x : ℕ → 𝕜), by rfl⟩, fun _ _ ↦ by rfl⟩
    (fun _ _ h ↦ ext (congrFun h)) (fun _ _ ↦ by rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜] [IsScalarTower R₂ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] : IsScalarTower R₁ R₂ (KotheL1Space 𝕜 A) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_assoc _ _ _

variable (𝕜 A) in
/-- Weighted `ℓ^1` embedding at index `j : J`. -/
noncomputable def toLp1 (j : J) : KotheL1Space 𝕜 A →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun x := ⟨fun n ↦ (A.entry j n : 𝕜) * x n,
    (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mpr <| (x.mem' j).congr fun n ↦ by
      simp only [ENNReal.toReal_one, Real.rpow_one, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (A.entry_nonneg j n), mul_comm]⟩
  map_add' _ _ := by ext n; exact mul_add _ _ _
  map_smul' _ _ := by
    ext n; simp only [coe_smul, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; ring

@[simp, grind =] theorem toLp1_apply (j : J) (x : KotheL1Space 𝕜 A) (n : ℕ) :
    toLp1 𝕜 A j x n = (A.entry j n : 𝕜) * x n := by rfl

variable (𝕜 A) in
/-- Product weight embedding `KotheL1Space 𝕜 A →ₗ[𝕜] (J → ℓ^1(ℕ, 𝕜))`. -/
noncomputable def toPiLp1 : KotheL1Space 𝕜 A →ₗ[𝕜] (J → lp (fun _ : ℕ ↦ 𝕜) 1) where
  toFun x j := toLp1 𝕜 A j x
  map_add' x y := funext fun j ↦ (toLp1 𝕜 A j).map_add x y
  map_smul' c x := funext fun j ↦ (toLp1 𝕜 A j).map_smul c x

@[simp, grind =] theorem toPiLp1_apply (x : KotheL1Space 𝕜 A) (j : J) :
    toPiLp1 𝕜 A x j = toLp1 𝕜 A j x := by rfl

noncomputable instance instUniformSpace : UniformSpace (KotheL1Space 𝕜 A) :=
  UniformSpace.comap (toPiLp1 𝕜 A) inferInstance

instance instIsUniformAddGroup : IsUniformAddGroup (KotheL1Space 𝕜 A) :=
  IsUniformAddGroup.comap (toPiLp1 𝕜 A).toAddMonoidHom

variable (𝕜 A) in
/-- The `j`-th generating `ℓ^1`-seminorm on `KotheL1Space 𝕜 A`. -/
noncomputable def seminorm (j : J) : Seminorm 𝕜 (KotheL1Space 𝕜 A) :=
  (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).comp (toLp1 𝕜 A j)

@[simp, grind =] theorem seminorm_apply (j : J) (x : KotheL1Space 𝕜 A) :
    seminorm 𝕜 A j x = ‖toLp1 𝕜 A j x‖ := by rfl

theorem seminorm_eq_tsum (j : J) (x : KotheL1Space 𝕜 A) :
    seminorm 𝕜 A j x = ∑' n : ℕ, ‖x n‖ * A.entry j n := by
  rw [seminorm_apply, ← (lp.hasSum_norm_one (toLp1 𝕜 A j x)).tsum_eq]; congr 1; ext n
  rw [toLp1_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.entry_nonneg j n), mul_comm]

theorem norm_mul_entry_le_seminorm (j : J) (x : KotheL1Space 𝕜 A) (n : ℕ) :
    ‖x n‖ * A.entry j n ≤ seminorm 𝕜 A j x := by
  rw [seminorm_eq_tsum]
  exact (x.mem' j).le_tsum n (fun m _ ↦ mul_nonneg (norm_nonneg _) (A.entry_nonneg j m))

variable (𝕜 A) in
theorem withSeminorms : WithSeminorms (seminorm 𝕜 A) := by
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : J ↦ lp (fun _ : ℕ ↦ 𝕜) 1)
    fun _ ↦ norm_withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
  convert (toPiLp1 𝕜 A).withSeminorms_induced (hpi.congr_equiv (Equiv.sigmaPUnit J).symm) using 1
  ext j x; simp [seminorm_apply, SeminormFamily.comp_apply, SeminormFamily.sigma]

variable (𝕜 A) in
theorem monotone_seminorm : Monotone (seminorm 𝕜 A) := fun _ _ hjk x ↦ by
  rw [seminorm_eq_tsum, seminorm_eq_tsum]
  exact (x.mem' _).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (A.monotone hjk n) (norm_nonneg _)) (x.mem' _)

instance instContinuousSMul : ContinuousSMul 𝕜 (KotheL1Space 𝕜 A) :=
  (withSeminorms 𝕜 A).continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (KotheL1Space 𝕜 A) :=
  IsScalarTower.continuousSMul 𝕜

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (KotheL1Space 𝕜 A) :=
  (withSeminorms 𝕜 A).toLocallyConvexSpace

instance instPolynormableSpace : PolynormableSpace 𝕜 (KotheL1Space 𝕜 A) :=
  (withSeminorms 𝕜 A).toPolynormableSpace

instance instT2Space : T2Space (KotheL1Space 𝕜 A) :=
  weighted_t2Space (A := A) (fun x : KotheL1Space 𝕜 A ↦ (x : ℕ → 𝕜))
    (fun _ _ h ↦ ext (congrFun h)) (toPiLp1 𝕜 A) ⟨rfl⟩ fun _ _ _ ↦ rfl

/-- Completeness of `KotheL1Space 𝕜 A` for arbitrary nonempty preorders `J`. -/
instance instCompleteSpace : CompleteSpace (KotheL1Space 𝕜 A) := by
  rw [completeSpace_iff_isComplete_range (f := toPiLp1 𝕜 A) ⟨rfl⟩]
  refine IsClosed.isComplete (isClosed_of_closure_subset fun u hu ↦ ?_)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hcoord := closure_weighted_coord_eq (A := A) (fun x : KotheL1Space 𝕜 A ↦ (x : ℕ → 𝕜))
    (toPiLp1 𝕜 A) (fun _ _ _ ↦ rfl) hu j₀
  refine ⟨⟨fun n ↦ (A.entry j₀ n : 𝕜)⁻¹ * u j₀ n, fun j ↦
    (lp.hasSum_norm_one (u j)).summable.congr fun n ↦ by
      rw [hcoord j n, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.entry_nonneg j n),
        mul_comm]⟩, ?_⟩
  ext j n; exact (hcoord j n).symm

instance instIsFrechetSpace [Countable J] : IsFrechetSpace 𝕜 (KotheL1Space 𝕜 A) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜 A)

variable (𝕜 A) in
/-- The `n`-th coordinate unit vector scaled by `c : 𝕜` in `KotheL1Space 𝕜 A`. -/
def single (n : ℕ) (c : 𝕜) : KotheL1Space 𝕜 A where
  toFun m := if m = n then c else 0
  mem' _ := summable_of_ne_finset_zero (s := {n}) fun _ hm ↦ by
    simp [Finset.mem_singleton.not.mp hm]

@[simp, grind =] theorem single_apply (n m : ℕ) (c : 𝕜) :
    single 𝕜 A n c m = if m = n then c else 0 := by rfl

theorem seminorm_single (j : J) (n : ℕ) (c : 𝕜) :
    seminorm 𝕜 A j (single 𝕜 A n c) = ‖c‖ * A.entry j n := by
  rw [seminorm_eq_tsum, tsum_eq_single n]; · simp
  · intro _ hm; simp [hm]

instance instNontrivial : Nontrivial (KotheL1Space 𝕜 A) :=
  ⟨⟨single 𝕜 A 0 1, 0, fun h ↦ by
    have := congrArg (fun x : KotheL1Space 𝕜 A ↦ x 0) h; simp at this⟩⟩

end KotheL1Space

/-! #### Section 2.2: `KotheLInftySpace` (`λ^∞(A)`) -/

namespace KotheLInftySpace

variable {𝕜 J : Type*} [RCLike 𝕜] [Preorder J] [Nonempty J] {A : KotheSequenceMatrix J}

instance instCoeFun : CoeFun (KotheLInftySpace 𝕜 A) (fun _ ↦ ℕ → 𝕜) := ⟨KotheLInftySpace.toFun⟩

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf) :
    ⇑(KotheLInftySpace.mk f hf : KotheLInftySpace 𝕜 A) = f := by rfl

@[ext] theorem ext {x y : KotheLInftySpace 𝕜 A} (h : ∀ n : ℕ, x n = y n) : x = y := by
  cases x; cases y; congr 1; exact funext h

instance instZero : Zero (KotheLInftySpace 𝕜 A) := ⟨⟨0, fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩⟩

instance instInhabited : Inhabited (KotheLInftySpace 𝕜 A) := ⟨0⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : KotheLInftySpace 𝕜 A) n = 0 := by rfl

instance instAdd : Add (KotheLInftySpace 𝕜 A) := ⟨fun x y ↦ ⟨x + y, fun j ↦ by
  obtain ⟨Cx, hCx⟩ := x.mem' j; obtain ⟨Cy, hCy⟩ := y.mem' j; refine ⟨Cx + Cy, ?_⟩
  rintro _ ⟨n, rfl⟩; exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (A.entry_nonneg j n)).trans_eq (add_mul _ _ _)).trans (add_le_add (hCx ⟨n, rfl⟩) (hCy ⟨n,
      rfl⟩))⟩⟩

@[simp, grind =] theorem coe_add (x y : KotheLInftySpace 𝕜 A) (n : ℕ) :
    (x + y) n = x n + y n := by rfl

instance instNeg : Neg (KotheLInftySpace 𝕜 A) :=
  ⟨fun x ↦ ⟨-x, fun j ↦ by simpa only [Pi.neg_apply, norm_neg] using x.mem' j⟩⟩

@[simp, grind =] theorem coe_neg (x : KotheLInftySpace 𝕜 A) (n : ℕ) : (-x) n = -x n := by rfl

instance instSub : Sub (KotheLInftySpace 𝕜 A) := ⟨fun x y ↦ ⟨x - y, fun j ↦ by
  obtain ⟨Cx, hCx⟩ := x.mem' j; obtain ⟨Cy, hCy⟩ := y.mem' j; refine ⟨Cx + Cy, ?_⟩
  rintro _ ⟨n, rfl⟩; exact ((mul_le_mul_of_nonneg_right (norm_sub_le _ _)
    (A.entry_nonneg j n)).trans_eq (add_mul _ _ _)).trans (add_le_add (hCx ⟨n, rfl⟩) (hCy ⟨n,
      rfl⟩))⟩⟩

@[simp, grind =] theorem coe_sub (x y : KotheLInftySpace 𝕜 A) (n : ℕ) :
    (x - y) n = x n - y n := by rfl

instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    SMul R (KotheLInftySpace 𝕜 A) := ⟨fun r x ↦ ⟨fun n ↦ r • x n, fun j ↦ by
  obtain ⟨C, hC⟩ := x.mem' j; refine ⟨‖r • (1 : 𝕜)‖ * C, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
  rw [show r • x n = (r • (1 : 𝕜)) * x n by rw [smul_mul_assoc, one_mul], norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _)⟩⟩

@[simp, grind =] theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    (r : R) (x : KotheLInftySpace 𝕜 A) (n : ℕ) : (r • x) n = r • x n := by rfl

instance instAddCommGroup : AddCommGroup (KotheLInftySpace 𝕜 A) :=
  Function.Injective.addCommGroup (fun x : KotheLInftySpace 𝕜 A ↦ (x : ℕ → 𝕜))
    (fun _ _ h ↦ ext (congrFun h)) (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    Module R (KotheLInftySpace 𝕜 A) :=
  Function.Injective.module R
    ⟨⟨fun x : KotheLInftySpace 𝕜 A ↦ (x : ℕ → 𝕜), by rfl⟩, fun _ _ ↦ by rfl⟩
    (fun _ _ h ↦ ext (congrFun h)) (fun _ _ ↦ by rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜] [IsScalarTower R₂ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] : IsScalarTower R₁ R₂ (KotheLInftySpace 𝕜 A) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_assoc _ _ _

variable (𝕜 A) in
/-- Weighted `ℓ^∞` embedding at index `j : J`. -/
noncomputable def toLpInfty (j : J) : KotheLInftySpace 𝕜 A →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toFun x := ⟨fun n ↦ (A.entry j n : 𝕜) * x n, by
    obtain ⟨C, hC⟩ := x.mem' j; refine memℓp_infty ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only; rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.entry_nonneg j n), mul_comm]
    exact hC ⟨n, rfl⟩⟩
  map_add' _ _ := by ext n; exact mul_add _ _ _
  map_smul' _ _ := by
    ext n; simp only [coe_smul, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; ring

@[simp, grind =] theorem toLpInfty_apply (j : J) (x : KotheLInftySpace 𝕜 A) (n : ℕ) :
    toLpInfty 𝕜 A j x n = (A.entry j n : 𝕜) * x n := by rfl

variable (𝕜 A) in
/-- Product weight embedding `KotheLInftySpace 𝕜 A →ₗ[𝕜] (J → ℓ^∞(ℕ, 𝕜))`. -/
noncomputable def toPiLpInfty : KotheLInftySpace 𝕜 A →ₗ[𝕜] (J → lp (fun _ : ℕ ↦ 𝕜) ∞) where
  toFun x j := toLpInfty 𝕜 A j x
  map_add' x y := funext fun j ↦ (toLpInfty 𝕜 A j).map_add x y
  map_smul' c x := funext fun j ↦ (toLpInfty 𝕜 A j).map_smul c x

@[simp, grind =] theorem toPiLpInfty_apply (x : KotheLInftySpace 𝕜 A) (j : J) :
    toPiLpInfty 𝕜 A x j = toLpInfty 𝕜 A j x := by rfl

noncomputable instance instUniformSpace : UniformSpace (KotheLInftySpace 𝕜 A) :=
  UniformSpace.comap (toPiLpInfty 𝕜 A) inferInstance

instance instIsUniformAddGroup : IsUniformAddGroup (KotheLInftySpace 𝕜 A) :=
  IsUniformAddGroup.comap (toPiLpInfty 𝕜 A).toAddMonoidHom

variable (𝕜 A) in
/-- The `j`-th generating `ℓ^∞`-seminorm on `KotheLInftySpace 𝕜 A`. -/
noncomputable def seminorm (j : J) : Seminorm 𝕜 (KotheLInftySpace 𝕜 A) :=
  (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)).comp (toLpInfty 𝕜 A j)

@[simp, grind =] theorem seminorm_apply (j : J) (x : KotheLInftySpace 𝕜 A) :
    seminorm 𝕜 A j x = ‖toLpInfty 𝕜 A j x‖ := by rfl

theorem seminorm_eq_iSup (j : J) (x : KotheLInftySpace 𝕜 A) :
    seminorm 𝕜 A j x = ⨆ n : ℕ, ‖x n‖ * A.entry j n := by
  rw [seminorm_apply, lp.norm_eq_ciSup]; congr 1; ext n
  rw [toLpInfty_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.entry_nonneg j n), mul_comm]

theorem norm_mul_entry_le_seminorm (j : J) (x : KotheLInftySpace 𝕜 A) (n : ℕ) :
    ‖x n‖ * A.entry j n ≤ seminorm 𝕜 A j x := by
  rw [seminorm_eq_iSup]; exact le_ciSup (x.mem' j) n

variable (𝕜 A) in
theorem withSeminorms : WithSeminorms (seminorm 𝕜 A) := by
  have hpi := (withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : J ↦ lp (fun _ : ℕ ↦ 𝕜) ∞)
    fun _ ↦ norm_withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)).congr_equiv (Equiv.sigmaPUnit J).symm
  convert (toPiLpInfty 𝕜 A).withSeminorms_induced hpi using 1
  ext j x; simp [seminorm_apply, SeminormFamily.comp_apply, SeminormFamily.sigma]

variable (𝕜 A) in
theorem monotone_seminorm : Monotone (seminorm 𝕜 A) := fun _ _ hjk x ↦ by
  rw [seminorm_eq_iSup, seminorm_eq_iSup]
  exact ciSup_mono (x.mem' _) fun n ↦ mul_le_mul_of_nonneg_left (A.monotone hjk n) (norm_nonneg _)

instance instContinuousSMul : ContinuousSMul 𝕜 (KotheLInftySpace 𝕜 A) :=
  (withSeminorms 𝕜 A).continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (KotheLInftySpace 𝕜 A) :=
  IsScalarTower.continuousSMul 𝕜

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (KotheLInftySpace 𝕜 A) :=
  (withSeminorms 𝕜 A).toLocallyConvexSpace

instance instPolynormableSpace : PolynormableSpace 𝕜 (KotheLInftySpace 𝕜 A) :=
  (withSeminorms 𝕜 A).toPolynormableSpace

instance instT2Space : T2Space (KotheLInftySpace 𝕜 A) :=
  weighted_t2Space (A := A) (fun x : KotheLInftySpace 𝕜 A ↦ (x : ℕ → 𝕜))
    (fun _ _ h ↦ ext (congrFun h)) (toPiLpInfty 𝕜 A) ⟨rfl⟩ fun _ _ _ ↦ rfl

/-- Completeness of `KotheLInftySpace 𝕜 A`. -/
instance instCompleteSpace : CompleteSpace (KotheLInftySpace 𝕜 A) := by
  rw [completeSpace_iff_isComplete_range (f := toPiLpInfty 𝕜 A) ⟨rfl⟩]
  refine IsClosed.isComplete (isClosed_of_closure_subset fun u hu ↦ ?_)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hcoord := closure_weighted_coord_eq (A := A) (fun x : KotheLInftySpace 𝕜 A ↦ (x : ℕ → 𝕜))
    (toPiLpInfty 𝕜 A) (fun _ _ _ ↦ rfl) hu j₀
  refine ⟨⟨fun n ↦ (A.entry j₀ n : 𝕜)⁻¹ * u j₀ n, fun j ↦ ⟨‖u j‖, by
    rintro _ ⟨n, rfl⟩
    have := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (u j) n
    rwa [hcoord j n, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.entry_nonneg j n),
      mul_comm] at this⟩⟩, ?_⟩
  ext j n; exact (hcoord j n).symm

instance instIsFrechetSpace [Countable J] : IsFrechetSpace 𝕜 (KotheLInftySpace 𝕜 A) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜 A)

end KotheLInftySpace

/-! #### Section 2.3: `KotheC0Space` (`λ^0(A)`) as closed subspace of `λ^∞(A)` -/

/-- The `c_0`-Köthe submodule `λ^0(A) ⊆ λ^∞(A)` of sequences with `‖x n‖ * A.entry j n → 0`. -/
def kotheC0Submodule (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]
    (A : KotheSequenceMatrix J) : Submodule 𝕜 (KotheLInftySpace 𝕜 A) where
  carrier := {x : KotheLInftySpace 𝕜 A |
    ∀ j : J, Tendsto (fun n : ℕ ↦ ‖x n‖ * A.entry j n) atTop (𝓝 0)}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy j :=
    squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (A.entry_nonneg j n))
      (fun n ↦ (mul_le_mul_of_nonneg_right (norm_add_le _ _) (A.entry_nonneg j n)).trans_eq
        (add_mul _ _ _)) (by simpa using (hx j).add (hy j))
  smul_mem' c {x} hx j := by
    have hr : ∀ n, ‖(c • x) n‖ * A.entry j n = ‖c‖ * (‖x n‖ * A.entry j n) := fun n ↦ by
      rw [KotheLInftySpace.coe_smul, smul_eq_mul, norm_mul, mul_assoc]
    simp_rw [hr]; simpa using (hx j).const_mul ‖c‖

/-- The `c_0`-Köthe echelon space `λ^0(A)`, realized as the closed subspace `kotheC0Submodule 𝕜 A`
of `KotheLInftySpace 𝕜 A`. -/
abbrev KotheC0Space (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]
    (A : KotheSequenceMatrix J) : Type _ :=
  kotheC0Submodule 𝕜 A

namespace KotheC0Space

variable {𝕜 J : Type*} [RCLike 𝕜] [Preorder J] [Nonempty J] {A : KotheSequenceMatrix J}

@[grind =] theorem mem_submodule_iff (x : KotheLInftySpace 𝕜 A) :
    x ∈ kotheC0Submodule 𝕜 A ↔
      ∀ j : J, Tendsto (fun n : ℕ ↦ ‖x n‖ * A.entry j n) atTop (𝓝 0) := by rfl

variable (𝕜 A) in
theorem isClosed_submodule : IsClosed (kotheC0Submodule 𝕜 A : Set (KotheLInftySpace 𝕜 A)) := by
  refine isClosed_of_closure_subset fun x hx j ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hnbhd : {y : KotheLInftySpace 𝕜 A | KotheLInftySpace.seminorm 𝕜 A j (y - x) < ε / 2} ∈ 𝓝 x :=
    ((((KotheLInftySpace.withSeminorms 𝕜 A).continuous_seminorm j).comp
      (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Iio).mem_nhds
      (by simp [half_pos hε])
  obtain ⟨y, hy_dist, hy_mem⟩ := mem_closure_iff_nhds.mp hx _ hnbhd
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp ((mem_submodule_iff y).mp hy_mem j) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (A.entry_nonneg j n))]
  have h1 : ‖x n - y n‖ * A.entry j n < ε / 2 :=
    ((by rw [KotheLInftySpace.coe_sub, norm_sub_rev] :
        ‖x n - y n‖ * A.entry j n = ‖(y - x) n‖ * A.entry j n).trans_le
      (KotheLInftySpace.norm_mul_entry_le_seminorm j (y - x) n)).trans_lt hy_dist
  have h2 : ‖y n‖ * A.entry j n < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (A.entry_nonneg j n)] using hN n hn
  calc ‖x n‖ * A.entry j n ≤ ‖x n - y n‖ * A.entry j n + ‖y n‖ * A.entry j n :=
        (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ _) (A.entry_nonneg j n)).trans_eq
          (add_mul _ _ _)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

variable (𝕜 A) in
/-- The `j`-th generating supremum seminorm on `KotheC0Space 𝕜 A`. -/
noncomputable def seminorm (j : J) : Seminorm 𝕜 (KotheC0Space 𝕜 A) :=
  (KotheLInftySpace.seminorm 𝕜 A j).comp (kotheC0Submodule 𝕜 A).subtype

@[simp, grind =] theorem seminorm_apply (j : J) (x : KotheC0Space 𝕜 A) :
    seminorm 𝕜 A j x = KotheLInftySpace.seminorm 𝕜 A j x.1 := by rfl

theorem seminorm_eq_iSup (j : J) (x : KotheC0Space 𝕜 A) :
    seminorm 𝕜 A j x = ⨆ n : ℕ, ‖x.1 n‖ * A.entry j n := KotheLInftySpace.seminorm_eq_iSup j x.1

variable (𝕜 A)
theorem withSeminorms : WithSeminorms (seminorm 𝕜 A) :=
  (kotheC0Submodule 𝕜 A).subtype.withSeminorms_induced (KotheLInftySpace.withSeminorms 𝕜 A)

theorem polynormableSpace : PolynormableSpace 𝕜 (KotheC0Space 𝕜 A) :=
  (withSeminorms 𝕜 A).toPolynormableSpace

theorem completeSpace : CompleteSpace (KotheC0Space 𝕜 A) :=
    (isClosed_submodule 𝕜 A).completeSpace_coe

theorem isFrechetSpace [Countable J] : IsFrechetSpace 𝕜 (KotheC0Space 𝕜 A) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_submodule 𝕜 A)

end KotheC0Space

/-! #### Section 2.4: Canonical inclusions between Köthe echelon spaces -/

section Inclusions

variable (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]

/-- Canonical continuous linear inclusion `λ^0(A) →L[𝕜] λ^∞(A)`. -/
noncomputable def kotheC0ToLInfty (A : KotheSequenceMatrix J) :
    KotheC0Space 𝕜 A →L[𝕜] KotheLInftySpace 𝕜 A := (kotheC0Submodule 𝕜 A).subtypeL

@[simp, grind =] theorem kotheC0ToLInfty_apply (A : KotheSequenceMatrix J)
    (x : KotheC0Space 𝕜 A) (n : ℕ) : kotheC0ToLInfty 𝕜 A x n = x.1 n := by rfl

/-- Canonical continuous linear inclusion `λ^1(A) →L[𝕜] λ^∞(A)`. -/
noncomputable def kotheL1ToLInfty (A : KotheSequenceMatrix J) :
    KotheL1Space 𝕜 A →L[𝕜] KotheLInftySpace 𝕜 A :=
  let toLin : KotheL1Space 𝕜 A →ₗ[𝕜] KotheLInftySpace 𝕜 A :=
    { toFun := fun x ↦ ⟨x, fun j ↦ ⟨KotheL1Space.seminorm 𝕜 A j x, by
        rintro _ ⟨n, rfl⟩; exact KotheL1Space.norm_mul_entry_le_seminorm j x n⟩⟩
      map_add' := fun _ _ ↦ KotheLInftySpace.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ KotheLInftySpace.ext fun _ ↦ rfl }
  { toLinearMap := toLin
    cont := (KotheL1Space.withSeminorms 𝕜 A).continuous_of_isBounded
      (KotheLInftySpace.withSeminorms 𝕜 A) toLin fun j ↦ ⟨{j}, 1, fun x ↦ by
        simp only [Finset.sup_singleton, Seminorm.comp_apply, one_smul]
        rw [KotheLInftySpace.seminorm_eq_iSup]
        exact ciSup_le fun n ↦ KotheL1Space.norm_mul_entry_le_seminorm j x n⟩ }

@[simp, grind =] theorem kotheL1ToLInfty_apply (A : KotheSequenceMatrix J)
    (x : KotheL1Space 𝕜 A) (n : ℕ) : kotheL1ToLInfty 𝕜 A x n = x n := by rfl

/-- Canonical continuous linear inclusion `λ^1(A) →L[𝕜] λ^0(A)`. -/
noncomputable def kotheL1ToC0 (A : KotheSequenceMatrix J) :
    KotheL1Space 𝕜 A →L[𝕜] KotheC0Space 𝕜 A :=
  (kotheL1ToLInfty 𝕜 A).codRestrict (kotheC0Submodule 𝕜 A) fun x ↦
    (KotheC0Space.mem_submodule_iff _).mpr fun j ↦ by
      rw [← Nat.cofinite_eq_atTop]; exact (x.mem' j).tendsto_cofinite_zero

@[simp, grind =] theorem kotheL1ToC0_apply (A : KotheSequenceMatrix J)
    (x : KotheL1Space 𝕜 A) (n : ℕ) : (kotheL1ToC0 𝕜 A x).1 n = x n := by rfl

end Inclusions

/-! ### Section 3: Montel compactness of nuclear locally convex spaces -/

section NuclearMontel

/-- Every complete polynormable nuclear locally convex space is a Montel space (Heine–Borel
compactness of closed von Neumann bounded subsets). -/
theorem montelSpace_of_isNuclearSpace (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [CompleteSpace E] [IsNuclearSpace 𝕜 E] :
    MontelSpace 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  ⟨fun _ hclosed hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hclosed hbdd⟩

end NuclearMontel

/-! ### Section 4: Nuclearity and projective nuclear gauge of diagonal operators on `ℓ^1` -/

section LpDiagonalNuclear

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem norm_lp_evalCLM_le_one (n : ℕ) : ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, lp.evalCLM_apply]; exact lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) x n

private theorem lpDiagonal_rankOne_norm_le (d : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    ‖d n • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n‖ *
      ‖lp.single (p := 1) (E := fun _ : ℕ ↦ 𝕜) n (1 : 𝕜)‖ ≤ ‖d n‖ := by
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one, norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_lp_evalCLM_le_one 𝕜 n)
    (norm_nonneg _)).trans_eq (mul_one _)

private theorem lpDiagonal_hasSum_rankOne (d : lp (fun _ : ℕ ↦ 𝕜) ∞) (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    HasSum (fun n ↦ (d n • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n) x •
      lp.single (p := 1) (E := fun _ : ℕ ↦ 𝕜) n (1 : 𝕜)) (lp.diagonalCLM (p := 1) d x) := by
  refine (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    (lp.diagonalCLM (p := 1) d x)).congr_fun fun n ↦ ?_
  ext m
  rw [lp.coeFn_smul, Pi.smul_apply, smul_apply, lp.evalCLM_apply, lp.single_apply, lp.single_apply,
    lp.diagonalCLM_apply, smul_eq_mul, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

private theorem lpDiagonal_sum_le_tsum (d : lp (fun _ : ℕ ↦ 𝕜) ∞)
    {f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)} {y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1}
    (hfx : Summable fun k ↦ ‖f k‖ * ‖y k‖)
    (hD : ∀ x, HasSum (fun k ↦ f k x • y k) (lp.diagonalCLM (p := 1) d x)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖d n‖ ≤ ∑' k, ‖f k‖ * ‖y k‖ := by
  have hsum_n : ∀ n : ℕ, Summable fun k ↦ ‖f k‖ * ‖y k n‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k ↦
      mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) (y k) n)
        (norm_nonneg _)) hfx
  have hbound : ∀ n : ℕ, ‖d n‖ ≤ ∑' k, ‖f k‖ * ‖y k n‖ := fun n ↦ by
    let e : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 n (1 : 𝕜)
    have he_norm : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one]
    have hcoord : HasSum (fun k ↦ f k e * y k n) (d n) := by
      have h := (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n).hasSum (hD e)
      rw [show (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n) (lp.diagonalCLM (p := 1) d e) = d n by
        simp [lp.evalCLM_apply, e]] at h
      exact h.congr_fun fun k ↦ by simp [lp.evalCLM_apply]
    refine le_of_tendsto hcoord.tendsto_sum_nat.norm (Filter.Eventually.of_forall fun M ↦ ?_)
    calc ‖∑ k ∈ Finset.range M, f k e * y k n‖
        ≤ ∑ k ∈ Finset.range M, ‖f k e * y k n‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range M, ‖f k‖ * ‖y k n‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            (by simpa [he_norm] using ContinuousLinearMap.le_opNorm (f k) e) (norm_nonneg _)
      _ ≤ ∑' k, ‖f k‖ * ‖y k n‖ := (hsum_n n).sum_le_tsum (Finset.range M) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum_s : Summable fun k ↦ ‖f k‖ * ∑ n ∈ s, ‖y k n‖ :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (sum_le_hasSum s (fun _ _ ↦ norm_nonneg _) (lp.hasSum_norm_one (y k))) (norm_nonneg _)) hfx
  calc ∑ n ∈ s, ‖d n‖ ≤ ∑ n ∈ s, ∑' k, ‖f k‖ * ‖y k n‖ := Finset.sum_le_sum fun n _ ↦ hbound n
    _ = ∑' k, ∑ n ∈ s, ‖f k‖ * ‖y k n‖ := (Summable.tsum_finsetSum fun n _ ↦ hsum_n n).symm
    _ = ∑' k, ‖f k‖ * ∑ n ∈ s, ‖y k n‖ := tsum_congr fun k ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑' k, ‖f k‖ * ‖y k‖ := hsum_s.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (sum_le_hasSum s (fun _ _ ↦ norm_nonneg _) (lp.hasSum_norm_one (y k))) (norm_nonneg _)) hfx

/-- **Nuclearity criterion for diagonal operators on `ℓ^1(ℕ, 𝕜)`**: a bounded diagonal operator
`lp.diagonalCLM (p := 1) d` is nuclear iff its diagonal entries are absolutely summable. -/
theorem lpDiagonal_mem_nuclearOperators_iff (d : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    lp.diagonalCLM (p := 1) d ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1) ↔
      Summable (fun n : ℕ ↦ ‖d n‖) :=
  ⟨fun hmem ↦ let ⟨_, _, hfx, hD⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hmem
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (lpDiagonal_sum_le_tsum 𝕜 d hfx hD),
  fun hsum ↦ TauCeti.mem_nuclearOperators_iff_exists_hasSum.mpr
    ⟨fun n ↦ d n • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n, fun n ↦ lp.single 1 n (1 : 𝕜),
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (lpDiagonal_rankOne_norm_le 𝕜 d) hsum, lpDiagonal_hasSum_rankOne 𝕜 d⟩⟩

/-- **Exact projective nuclear gauge of diagonal operators on `ℓ^1(ℕ, 𝕜)`**: when `d` is absolutely
summable, the nuclear gauge of `lp.diagonalCLM (p := 1) d` equals `∑' n, ‖d n‖`. -/
theorem nuclearGauge_lpDiagonal_eq (d : lp (fun _ : ℕ ↦ 𝕜) ∞)
    (hsum : Summable (fun n : ℕ ↦ ‖d n‖)) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1)
        (lp.diagonalCLM (p := 1) d) =
      ENNReal.ofReal (∑' n : ℕ, ‖d n‖) := by
  apply le_antisymm
  · refine (TauCeti.nuclearGauge_le_tsum_of_hasSum (𝕜 := 𝕜) (T := lp.diagonalCLM (p := 1) d)
      (f := fun n ↦ d n • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n)
      (y := fun n ↦ lp.single 1 n (1 : 𝕜)) (lpDiagonal_hasSum_rankOne 𝕜 d)).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (lpDiagonal_rankOne_norm_le 𝕜 d n)
  · rw [TauCeti.nuclearGauge_eq_iInf_tsum]
    refine le_iInf fun f ↦ le_iInf fun y ↦ le_iInf fun hD ↦ ?_
    by_cases htop : ∑' k, ‖f k‖ₑ * ‖y k‖ₑ = ⊤
    · rw [htop]; exact le_top
    · have heq : ∀ k, ‖f k‖ₑ * ‖y k‖ₑ = ENNReal.ofReal (‖f k‖ * ‖y k‖) := fun k ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      simp_rw [heq] at htop ⊢
      have hfx : Summable fun k ↦ ‖f k‖ * ‖y k‖ :=
        summable_of_sum_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (c := (∑' k, ENNReal.ofReal (‖f k‖ * ‖y k‖)).toReal) fun s ↦ by
            rw [← ENNReal.ofReal_le_iff_le_toReal htop,
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
            exact sum_le_tsum s
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hfx]
      exact ENNReal.ofReal_le_ofReal <| le_of_tendsto hsum.hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall fun N ↦ lpDiagonal_sum_le_tsum 𝕜 d hfx hD (Finset.range N))

end LpDiagonalNuclear

/-! ### Section 5: Local completions, diagonal factorization, and Grothendieck–Pietsch criterion -/

section GrothendieckPietsch

variable (𝕜 : Type*) [RCLike 𝕜] {J : Type*} [Preorder J] [Nonempty J]

/-- Canonical linear isometric identification of the `j`-th local Banach completion of
`KotheL1Space 𝕜 A` with `ℓ^1(ℕ, 𝕜)`. -/
noncomputable def KotheL1Space.localCompletionEquivLp1 (A : KotheSequenceMatrix J) (j : J) :
    (KotheL1Space.seminorm 𝕜 A j).LocalCompletion ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := by
  let p := KotheL1Space.seminorm 𝕜 A j
  let fwd : p.LocalCompletion →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    p.localCompletionLift (KotheL1Space.toLp1 𝕜 A j) 1 fun x ↦ by
      rw [one_mul, KotheL1Space.seminorm_apply]
  let fwdIso : p.LocalCompletion →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    ⟨fwd.toLinearMap, fun y ↦ p.localCompletionInduction y
      (isClosed_eq (continuous_norm.comp fwd.continuous) continuous_norm) fun x ↦ by
        change ‖fwd (p.toLocalCompletion x)‖ = ‖p.toLocalCompletion x‖
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion,
          Seminorm.norm_toLocalCompletion]; rfl⟩
  refine LinearIsometryEquiv.ofSurjective fwdIso fun z ↦
    fwdIso.isometry.isUniformInducing.isComplete_range.isClosed.mem_of_tendsto
      (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) z)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem (LinearMap.range fwdIso.toLinearMap)
        fun n _ ↦ ?_)
  refine ⟨p.toLocalCompletion (KotheL1Space.single 𝕜 A n ((A.entry j n : 𝕜)⁻¹ * z n)), ?_⟩
  change fwd (p.toLocalCompletion _) = lp.single 1 n (z n)
  rw [Seminorm.localCompletionLift_apply_toLocalCompletion]; ext m
  by_cases hmn : m = n
  · subst hmn; have hne : (A.entry j m : 𝕜) ≠ 0 := by exact_mod_cast A.entry_ne_zero j m
    simp [KotheL1Space.toLp1_apply, KotheL1Space.single_apply, mul_inv_cancel_left₀ hne]
  · simp [KotheL1Space.toLp1_apply, KotheL1Space.single_apply, hmn]

@[simp, grind =] theorem KotheL1Space.localCompletionEquivLp1_toLocalCompletion
    (A : KotheSequenceMatrix J) (j : J) (x : KotheL1Space 𝕜 A) :
    KotheL1Space.localCompletionEquivLp1 𝕜 A j
      ((KotheL1Space.seminorm 𝕜 A j).toLocalCompletion x) = KotheL1Space.toLp1 𝕜 A j x :=
  Seminorm.localCompletionLift_apply_toLocalCompletion _ _ _
    (fun z ↦ by rw [one_mul, KotheL1Space.seminorm_apply]) x

/-- **Conjugacy of local linking maps with `ℓ^1` diagonal operators**: under the canonical
isometries to `ℓ^1(ℕ, 𝕜)`, every connecting map `localLinkingOfLe` for `k ≤ m` is conjugate to
`lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm)`. -/
theorem KotheL1Space.localLinking_conjugate_diagonal (A : KotheSequenceMatrix J)
    {k m : J} (hkm : k ≤ m) :
    (KotheL1Space.localCompletionEquivLp1 𝕜 A k).toLinearIsometry.toContinuousLinearMap ∘L
        Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) =
      lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm) ∘L
        (KotheL1Space.localCompletionEquivLp1 𝕜 A m).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ (KotheL1Space.seminorm 𝕜 A m).localCompletionInduction y
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Seminorm.localLinkingOfLe_apply_toLocalCompletion,
    KotheL1Space.localCompletionEquivLp1_toLocalCompletion]
  ext n
  rw [KotheL1Space.toLp1_apply, lp.diagonalCLM_apply, KotheSequenceMatrix.ratioLpInfty_apply,
    KotheL1Space.toLp1_apply, ← mul_assoc,
    show ((A.ratio k m n : ℝ) : 𝕜) * (A.entry m n : 𝕜) = (A.entry k n : 𝕜) by
      exact_mod_cast A.ratio_mul_entry k m n]

private theorem localLinking_eq_conj_diagonal (A : KotheSequenceMatrix J) {k m : J} (hkm : k ≤ m) :
    Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) =
      (KotheL1Space.localCompletionEquivLp1 𝕜 A k).symm.toLinearIsometry.toContinuousLinearMap ∘L
        lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm) ∘L
        (KotheL1Space.localCompletionEquivLp1 𝕜 A m).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun y ↦ by
    simpa using congrArg (KotheL1Space.localCompletionEquivLp1 𝕜 A k).symm
      (DFunLike.congr_fun (KotheL1Space.localLinking_conjugate_diagonal 𝕜 A hkm) y)

private theorem diagonal_eq_conj_localLinking (A : KotheSequenceMatrix J) {k m : J} (hkm : k ≤ m) :
    lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm) =
      (KotheL1Space.localCompletionEquivLp1 𝕜 A k).toLinearIsometry.toContinuousLinearMap ∘L
        Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) ∘L
        (KotheL1Space.localCompletionEquivLp1 𝕜 A m).symm.toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun z ↦ by
    simpa using (DFunLike.congr_fun (KotheL1Space.localLinking_conjugate_diagonal 𝕜 A hkm)
      ((KotheL1Space.localCompletionEquivLp1 𝕜 A m).symm z)).symm

/-- **Nuclearity of a single connecting map**: for any `k ≤ m` in any preorder `J`, the local
linking map between the `m`-th and `k`-th completions of `KotheL1Space 𝕜 A` is nuclear iff
`n ↦ A.entry k n / A.entry m n` is summable. -/
theorem KotheL1Space.localLinking_mem_nuclearOperators_iff (A : KotheSequenceMatrix J)
    {k m : J} (hkm : k ≤ m) :
    Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) ∈
      TauCeti.nuclearOperators 𝕜 (KotheL1Space.seminorm 𝕜 A m).LocalCompletion
        (KotheL1Space.seminorm 𝕜 A k).LocalCompletion ↔
      Summable (fun n : ℕ ↦ A.entry k n / A.entry m n) := by
  have hiff : Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) ∈
      TauCeti.nuclearOperators 𝕜 _ _ ↔ lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm) ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    ⟨fun h ↦ by rw [diagonal_eq_conj_localLinking 𝕜 A hkm]
                exact TauCeti.comp_left_mem_nuclearOperators _
                  (TauCeti.comp_right_mem_nuclearOperators h _),
     fun h ↦ by rw [localLinking_eq_conj_diagonal 𝕜 A hkm]
                exact TauCeti.comp_left_mem_nuclearOperators _
                  (TauCeti.comp_right_mem_nuclearOperators h _)⟩
  rw [hiff, lpDiagonal_mem_nuclearOperators_iff]
  exact summable_congr fun n ↦ by
    rw [KotheSequenceMatrix.ratioLpInfty_apply, RCLike.norm_ofReal,
      abs_of_nonneg (A.ratio_nonneg k m n), KotheSequenceMatrix.ratio_apply]

private theorem nuclearGauge_conj_le {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [CompleteSpace F₂]
    (eL : F₁ ≃ₗᵢ[𝕜] F₂) (eR : E₂ ≃ₗᵢ[𝕜] E₁) (T : E₁ →L[𝕜] F₁) :
    TauCeti.nuclearGauge 𝕜 E₂ F₂ (eL.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        eR.toLinearIsometry.toContinuousLinearMap) ≤ TauCeti.nuclearGauge 𝕜 E₁ F₁ T := by
  have hL : ‖eL.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := (ofReal_norm _).symm.trans_le <|
    ENNReal.ofReal_le_one.mpr eL.toLinearIsometry.norm_toContinuousLinearMap_le
  have hR : ‖eR.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := (ofReal_norm _).symm.trans_le <|
    ENNReal.ofReal_le_one.mpr eR.toLinearIsometry.norm_toContinuousLinearMap_le
  calc TauCeti.nuclearGauge 𝕜 _ _ _
      ≤ ‖eL.toLinearIsometry.toContinuousLinearMap‖ₑ * TauCeti.nuclearGauge 𝕜 _ _ T *
          ‖eR.toLinearIsometry.toContinuousLinearMap‖ₑ := TauCeti.nuclearGauge_comp_comp_le _ T _
    _ ≤ 1 * TauCeti.nuclearGauge 𝕜 _ _ T * 1 := by gcongr
    _ = TauCeti.nuclearGauge 𝕜 _ _ T := by simp

/-- Exact projective nuclear gauge of a connecting map between local completions of
`KotheL1Space 𝕜 A`. -/
theorem KotheL1Space.nuclearGauge_localLinking_eq (A : KotheSequenceMatrix J)
    {k m : J} (hkm : k ≤ m) (hsum : Summable (fun n : ℕ ↦ A.entry k n / A.entry m n)) :
    TauCeti.nuclearGauge 𝕜 (KotheL1Space.seminorm 𝕜 A m).LocalCompletion
        (KotheL1Space.seminorm 𝕜 A k).LocalCompletion
        (Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm)) =
      ENNReal.ofReal (∑' n : ℕ, A.entry k n / A.entry m n) := by
  have hle1 : TauCeti.nuclearGauge 𝕜 _ _
      (Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm)) ≤
      TauCeti.nuclearGauge 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1)
        (lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm)) := by
    rw [localLinking_eq_conj_diagonal 𝕜 A hkm]
    exact nuclearGauge_conj_le 𝕜 (KotheL1Space.localCompletionEquivLp1 𝕜 A k).symm
      (KotheL1Space.localCompletionEquivLp1 𝕜 A m) _
  have hle2 : TauCeti.nuclearGauge 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1)
        (lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm)) ≤ TauCeti.nuclearGauge 𝕜 _ _
        (Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm)) := by
    rw [diagonal_eq_conj_localLinking 𝕜 A hkm]
    exact nuclearGauge_conj_le 𝕜 (KotheL1Space.localCompletionEquivLp1 𝕜 A k)
      (KotheL1Space.localCompletionEquivLp1 𝕜 A m).symm _
  have hnorm : ∀ n : ℕ, ‖A.ratioLpInfty 𝕜 hkm n‖ = A.entry k n / A.entry m n := fun n ↦ by
    rw [KotheSequenceMatrix.ratioLpInfty_apply, RCLike.norm_ofReal,
      abs_of_nonneg (A.ratio_nonneg k m n), KotheSequenceMatrix.ratio_apply]
  rw [le_antisymm hle1 hle2, nuclearGauge_lpDiagonal_eq 𝕜 (A.ratioLpInfty 𝕜 hkm)
    (hsum.congr fun n ↦ (hnorm n).symm)]
  exact congrArg ENNReal.ofReal (tsum_congr hnorm)

/-- **Preordered Grothendieck–Pietsch connecting-map equivalence**: `A.IsGrothendieckPietsch` holds
iff every index `k` admits `m ≥ k` with nuclear connecting map, iff every `k` admits `m ≥ k` with
nuclear ratio diagonal operator on `ℓ^1(ℕ, 𝕜)`. -/
theorem grothendieckPietsch_connecting_iff (A : KotheSequenceMatrix J) :
    (A.IsGrothendieckPietsch ↔ ∀ k : J, ∃ m : J, ∃ hkm : k ≤ m,
        Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) ∈
          TauCeti.nuclearOperators 𝕜 (KotheL1Space.seminorm 𝕜 A m).LocalCompletion
            (KotheL1Space.seminorm 𝕜 A k).LocalCompletion) ∧
    (A.IsGrothendieckPietsch ↔ ∀ k : J, ∃ m : J, ∃ hkm : k ≤ m,
        lp.diagonalCLM (p := 1) (A.ratioLpInfty 𝕜 hkm) ∈
          TauCeti.nuclearOperators 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) 1)) := by
  have hnorm : ∀ {k m : J} (hkm : k ≤ m) (n : ℕ),
      ‖A.ratioLpInfty 𝕜 hkm n‖ = A.entry k n / A.entry m n := fun hkm n ↦ by
    rw [KotheSequenceMatrix.ratioLpInfty_apply, RCLike.norm_ofReal,
      abs_of_nonneg (A.ratio_nonneg _ _ n), KotheSequenceMatrix.ratio_apply]
  exact ⟨⟨fun hgp k ↦ let ⟨m, hkm, h⟩ := hgp k
      ⟨m, hkm, (KotheL1Space.localLinking_mem_nuclearOperators_iff 𝕜 A hkm).mpr h⟩,
    fun h k ↦ let ⟨m, hkm, hn⟩ := h k
      ⟨m, hkm, (KotheL1Space.localLinking_mem_nuclearOperators_iff 𝕜 A hkm).mp hn⟩⟩,
    ⟨fun hgp k ↦ let ⟨m, hkm, h⟩ := hgp k
      ⟨m, hkm, (lpDiagonal_mem_nuclearOperators_iff 𝕜 _).mpr (h.congr fun n ↦ (hnorm hkm n).symm)⟩,
    fun h k ↦ let ⟨m, hkm, hd⟩ := h k
      ⟨m, hkm, ((lpDiagonal_mem_nuclearOperators_iff 𝕜 _).mp hd).congr (hnorm hkm)⟩⟩⟩

/-- **Coincidence `λ^1(A) ≃L[𝕜] λ^∞(A)` under Grothendieck–Pietsch summability**. -/
noncomputable def KotheL1Space.equivLInftyOfGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : KotheL1Space 𝕜 A ≃L[𝕜] KotheLInftySpace 𝕜 A :=
  have hpt : ∀ (x : KotheLInftySpace 𝕜 A) (k m : J) (n : ℕ),
      ‖x n‖ * A.entry k n ≤ KotheLInftySpace.seminorm 𝕜 A m x * (A.entry k n / A.entry m n) :=
    fun x k m n ↦ (by rw [mul_assoc, mul_div_cancel₀ _ (A.entry_ne_zero m n)] :
        ‖x n‖ * A.entry k n = (‖x n‖ * A.entry m n) * (A.entry k n / A.entry m n)).trans_le
      (mul_le_mul_of_nonneg_right (KotheLInftySpace.norm_mul_entry_le_seminorm m x n)
        (A.ratio_nonneg k m n))
  let invLin : KotheLInftySpace 𝕜 A →ₗ[𝕜] KotheL1Space 𝕜 A :=
    { toFun := fun x ↦ ⟨x, fun k ↦ let ⟨m, _, hsum⟩ := hgp k
        Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (A.entry_nonneg k n))
          (hpt x k m) (hsum.mul_left _)⟩
      map_add' := fun _ _ ↦ KotheL1Space.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ KotheL1Space.ext fun _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap (kotheL1ToLInfty 𝕜 A).toLinearMap invLin
      (LinearMap.ext fun _ ↦ KotheLInftySpace.ext fun _ ↦ rfl)
      (LinearMap.ext fun _ ↦ KotheL1Space.ext fun _ ↦ rfl)
    continuous_toFun := (kotheL1ToLInfty 𝕜 A).continuous
    continuous_invFun := (KotheLInftySpace.withSeminorms 𝕜 A).continuous_of_isBounded
      (KotheL1Space.withSeminorms 𝕜 A) invLin fun k ↦ by
      obtain ⟨m, _, hsum⟩ := hgp k
      refine ⟨{m}, ⟨∑' n : ℕ, A.entry k n / A.entry m n, tsum_nonneg fun n ↦ A.ratio_nonneg k m n⟩,
        fun x ↦ ?_⟩
      simp only [Finset.sup_singleton, Seminorm.comp_apply, KotheL1Space.seminorm_eq_tsum]
      exact (((invLin x).mem' k).tsum_le_tsum (hpt x k m) (hsum.mul_left _)).trans_eq
        (by rw [tsum_mul_left, mul_comm]; rfl) }

@[simp, grind =] theorem KotheL1Space.equivLInftyOfGrothendieckPietsch_apply
    {A : KotheSequenceMatrix J} (hgp : A.IsGrothendieckPietsch) (x : KotheL1Space 𝕜 A) (n : ℕ) :
    KotheL1Space.equivLInftyOfGrothendieckPietsch 𝕜 hgp x n = x n := by rfl

/-- **Coincidence `λ^1(A) ≃L[𝕜] λ^0(A)` under Grothendieck–Pietsch summability**. -/
noncomputable def KotheL1Space.equivC0OfGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : KotheL1Space 𝕜 A ≃L[𝕜] KotheC0Space 𝕜 A :=
  let invCLM : KotheC0Space 𝕜 A →L[𝕜] KotheL1Space 𝕜 A :=
    (KotheL1Space.equivLInftyOfGrothendieckPietsch 𝕜 hgp).symm.toContinuousLinearMap.comp
      (kotheC0ToLInfty 𝕜 A)
  { toLinearEquiv := LinearEquiv.ofLinearMap (kotheL1ToC0 𝕜 A).toLinearMap invCLM.toLinearMap
      (LinearMap.ext fun _ ↦ Subtype.ext (KotheLInftySpace.ext fun _ ↦ rfl))
      (LinearMap.ext fun _ ↦ KotheL1Space.ext fun _ ↦ rfl)
    continuous_toFun := (kotheL1ToC0 𝕜 A).continuous
    continuous_invFun := invCLM.continuous }

@[simp, grind =] theorem KotheL1Space.equivC0OfGrothendieckPietsch_apply
    {A : KotheSequenceMatrix J} (hgp : A.IsGrothendieckPietsch) (x : KotheL1Space 𝕜 A) (n : ℕ) :
    (KotheL1Space.equivC0OfGrothendieckPietsch 𝕜 hgp x).1 n = x n := by rfl

section DirectedNuclear

variable [IsDirected J (· ≤ ·)]

/-- **Nuclearity of `KotheL1Space 𝕜 A`** for any directed preorder `J`. -/
theorem KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A) := by
  refine IsNuclearSpace.of_withSeminorms (KotheL1Space.withSeminorms 𝕜 A)
    (KotheL1Space.monotone_seminorm 𝕜 A).directed_le fun k ↦ ?_
  obtain ⟨m, hkm, hsum⟩ := hgp k
  have hle : KotheL1Space.seminorm 𝕜 A k ≤ (1 : ℝ≥0) • KotheL1Space.seminorm 𝕜 A m := by
    rw [one_smul]; exact KotheL1Space.monotone_seminorm 𝕜 A hkm
  refine ⟨m, 1, hle, ?_⟩
  have heq : Seminorm.localLinking hle =
      Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) :=
    ContinuousLinearMap.ext fun y ↦ (KotheL1Space.seminorm 𝕜 A m).localCompletionInduction y
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun x ↦ by rw [Seminorm.localLinking_apply_toLocalCompletion,
        Seminorm.localLinkingOfLe_apply_toLocalCompletion]
  rw [heq]; exact (KotheL1Space.localLinking_mem_nuclearOperators_iff 𝕜 A hkm).mpr hsum

theorem KotheLInftySpace.isNuclearSpace_of_isGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : IsNuclearSpace 𝕜 (KotheLInftySpace 𝕜 A) :=
  have _ := KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hgp
  IsNuclearSpace.of_continuousLinearEquiv
    (KotheL1Space.equivLInftyOfGrothendieckPietsch 𝕜 hgp).symm

theorem KotheC0Space.isNuclearSpace_of_isGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : IsNuclearSpace 𝕜 (KotheC0Space 𝕜 A) :=
  have _ := KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hgp
  IsNuclearSpace.of_continuousLinearEquiv
    (KotheL1Space.equivC0OfGrothendieckPietsch 𝕜 hgp).symm

theorem KotheL1Space.montelSpace_of_isGrothendieckPietsch {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) : MontelSpace 𝕜 (KotheL1Space 𝕜 A) :=
  have _ := KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hgp
  montelSpace_of_isNuclearSpace 𝕜 (KotheL1Space 𝕜 A)

theorem KotheL1Space.isCompact_of_isClosed_isVonNBounded {A : KotheSequenceMatrix J}
    (hgp : A.IsGrothendieckPietsch) {K : Set (KotheL1Space 𝕜 A)} (hK_closed : IsClosed K)
    (hK_bdd : Bornology.IsVonNBounded 𝕜 K) : IsCompact K :=
  have _ := KotheL1Space.montelSpace_of_isGrothendieckPietsch 𝕜 hgp
  MontelSpace.isCompact_of_isClosed_of_isVonNBounded (𝕜 := 𝕜) hK_closed hK_bdd

private theorem isGrothendieckPietsch_of_isNuclearSpace {A : KotheSequenceMatrix J}
    (hnuc : IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A)) : A.IsGrothendieckPietsch := by
  classical
  intro k
  obtain ⟨q, hq, hle, hT⟩ := hnuc.exists_le_mem_nuclearOperators (KotheL1Space.seminorm 𝕜 A k)
    ((KotheL1Space.withSeminorms 𝕜 A).continuous_seminorm k)
  obtain ⟨s, C, _, hq_le⟩ := Seminorm.bound_of_continuous (KotheL1Space.withSeminorms 𝕜 A) q hq
  obtain ⟨m, hm⟩ := Directed.finset_le (directed_id (r := (· ≤ ·))) (insert k s)
  have hkm : k ≤ m := hm k (Finset.mem_insert_self k s)
  have hqm : q ≤ C • KotheL1Space.seminorm 𝕜 A m := fun x ↦ (hq_le x).trans <|
    mul_le_mul_of_nonneg_left (Finset.sup_le (fun j hj ↦
      KotheL1Space.monotone_seminorm 𝕜 A (hm j (Finset.mem_insert_of_mem hj))) x) C.coe_nonneg
  have hfac : Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) =
      (Seminorm.localLinkingOfLe hle).comp (Seminorm.localLinking hqm) :=
    ContinuousLinearMap.ext fun y ↦ (KotheL1Space.seminorm 𝕜 A m).localCompletionInduction y
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun x ↦ by simp only [ContinuousLinearMap.comp_apply,
        Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        Seminorm.localLinking_apply_toLocalCompletion]
  refine ⟨m, hkm, (KotheL1Space.localLinking_mem_nuclearOperators_iff 𝕜 A hkm).mp ?_⟩
  rw [hfac]; exact TauCeti.comp_right_mem_nuclearOperators hT _

/-- **Grothendieck–Pietsch nuclearity theorem**: for any positive monotone Köthe sequence matrix
`A : KotheSequenceMatrix J` over a directed preorder `J`:
1. `IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A)` iff `A.IsGrothendieckPietsch`;
2. `A.IsGrothendieckPietsch` iff every local linking map admits a nuclear refinement;
3. when nuclear, `λ^1(A)` and `λ^∞(A)` coincide coordinatewise. -/
theorem grothendieckPietsch_nuclear_criterion (A : KotheSequenceMatrix J) :
    (IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A) ↔
      ∀ k : J, ∃ m : J, k ≤ m ∧ Summable (fun n : ℕ ↦ A.entry k n / A.entry m n)) ∧
    ((∀ k : J, ∃ m : J, k ≤ m ∧ Summable (fun n : ℕ ↦ A.entry k n / A.entry m n)) ↔
      ∀ k : J, ∃ m : J, ∃ hkm : k ≤ m,
        Seminorm.localLinkingOfLe (KotheL1Space.monotone_seminorm 𝕜 A hkm) ∈
          TauCeti.nuclearOperators 𝕜 (KotheL1Space.seminorm 𝕜 A m).LocalCompletion
            (KotheL1Space.seminorm 𝕜 A k).LocalCompletion) ∧
    (IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A) → ∀ x : ℕ → 𝕜,
        (∀ k : J, Summable (fun n : ℕ ↦ ‖x n‖ * A.entry k n)) ↔
        (∀ k : J, BddAbove (Set.range fun n : ℕ ↦ ‖x n‖ * A.entry k n))) := by
  have hnuc_iff : IsNuclearSpace 𝕜 (KotheL1Space 𝕜 A) ↔ A.IsGrothendieckPietsch :=
    ⟨isGrothendieckPietsch_of_isNuclearSpace 𝕜,
      KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜⟩
  refine ⟨hnuc_iff, (grothendieckPietsch_connecting_iff 𝕜 A).1, fun hnuc x ↦ ?_⟩
  let e := KotheL1Space.equivLInftyOfGrothendieckPietsch 𝕜 (hnuc_iff.mp hnuc)
  exact ⟨fun hx k ↦ (e ⟨x, hx⟩).mem' k, fun hx k ↦ (e.symm ⟨x, hx⟩).mem' k⟩

end DirectedNuclear
end GrothendieckPietsch

/-! ### Section 6: Rapid-decay, holomorphic power-series models, witnesses, and counterexample -/

section ModelsAndWitnesses

/-- Polynomial rapid-decay Köthe weight matrix `a_{k, n} = (1 + n) ^ k`. -/
def rapidDecayMatrix : KotheSequenceMatrix ℕ where
  entry k n := ((1 : ℝ) + n) ^ k
  pos _ _ := by positivity
  monotone hkm n := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkm

@[simp, grind =] theorem rapidDecayMatrix_entry (k n : ℕ) :
    rapidDecayMatrix.entry k n = ((1 : ℝ) + n) ^ k := by rfl

theorem isGrothendieckPietsch_rapidDecayMatrix : rapidDecayMatrix.IsGrothendieckPietsch := by
  intro k; refine ⟨k + 2, Nat.le_add_right k 2, ?_⟩
  refine ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective).congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (1 : ℝ) + n := by positivity
  rw [rapidDecayMatrix_entry, rapidDecayMatrix_entry, pow_add, div_mul_eq_div_div,
    div_self (pow_ne_zero k hpos.ne'), one_div]; simp [add_comm (1 : ℝ)]

/-- Standard linear exponent sequence `n ↦ (n : ℝ)` for power-series Köthe spaces. -/
def natPowerExp : ℕ → ℝ := fun n ↦ (n : ℝ)

theorem natPowerExp_def : natPowerExp = fun n : ℕ ↦ (n : ℝ) := by rfl

@[simp, grind =] theorem natPowerExp_apply (n : ℕ) : natPowerExp n = (n : ℝ) := by rfl

/-- Finite-type exponential power-series Köthe weight matrix `exp(-max 0 (α n) / (k + 1))`
(holomorphic functions on the open unit disk when `α = natPowerExp`). -/
noncomputable def powerSeriesDiskMatrix (α : ℕ → ℝ) : KotheSequenceMatrix ℕ where
  entry k n := Real.exp (-max 0 (α n) / ((k : ℝ) + 1))
  pos _ _ := Real.exp_pos _
  monotone {k m} hkm n := by
    apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (le_max_left 0 (α n)) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hkm 1)

@[simp, grind =] theorem powerSeriesDiskMatrix_entry (α : ℕ → ℝ) (k n : ℕ) :
    (powerSeriesDiskMatrix α).entry k n = Real.exp (-max 0 (α n) / ((k : ℝ) + 1)) := by rfl

theorem isGrothendieckPietsch_powerSeriesDiskMatrix_nat :
    (powerSeriesDiskMatrix natPowerExp).IsGrothendieckPietsch := by
  intro k; refine ⟨k + 1, Nat.le_succ k, ?_⟩
  have hr1 : Real.exp (-1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) < 1 :=
    Real.exp_lt_one_iff.mpr <| div_neg_of_neg_of_pos (by norm_num) (by positivity)
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).congr fun n ↦ ?_
  rw [powerSeriesDiskMatrix_entry, powerSeriesDiskMatrix_entry, natPowerExp_apply,
    max_eq_right (Nat.cast_nonneg n), ← Real.exp_sub, ← Real.exp_nat_mul]
  congr 1; have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast; field_simp [hk1, hk2]; ring

/-- Infinite-type exponential power-series Köthe weight matrix `exp((k + 1) * max 0 (α n))`
(entire holomorphic functions when `α = natPowerExp`). -/
noncomputable def powerSeriesEntireMatrix (α : ℕ → ℝ) : KotheSequenceMatrix ℕ where
  entry k n := Real.exp (((k : ℝ) + 1) * max 0 (α n))
  pos _ _ := Real.exp_pos _
  monotone {k m} hkm n := Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hkm 1) (le_max_left 0 (α n))

@[simp, grind =] theorem powerSeriesEntireMatrix_entry (α : ℕ → ℝ) (k n : ℕ) :
    (powerSeriesEntireMatrix α).entry k n = Real.exp (((k : ℝ) + 1) * max 0 (α n)) := by rfl

theorem isGrothendieckPietsch_powerSeriesEntireMatrix_nat :
    (powerSeriesEntireMatrix natPowerExp).IsGrothendieckPietsch := by
  intro k; refine ⟨k + 1, Nat.le_succ k, ?_⟩
  refine (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).congr fun n ↦ ?_
  rw [powerSeriesEntireMatrix_entry, powerSeriesEntireMatrix_entry, natPowerExp_apply,
    max_eq_right (Nat.cast_nonneg n), ← Real.exp_sub, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- Constant unit Köthe weight matrix `a_{j, n} = 1` on any nonempty preorder `J`. -/
def constOneMatrix (J : Type*) [Preorder J] [Nonempty J] : KotheSequenceMatrix J where
  entry _ _ := 1
  pos _ _ := zero_lt_one
  monotone _ _ := le_rfl

@[simp, grind =] theorem constOneMatrix_entry {J : Type*} [Preorder J] [Nonempty J]
    (j : J) (n : ℕ) : (constOneMatrix J).entry j n = 1 := by rfl

theorem not_isGrothendieckPietsch_constOneMatrix (J : Type*) [Preorder J] [Nonempty J] :
    ¬ (constOneMatrix J).IsGrothendieckPietsch := by
  intro hgp; obtain ⟨j₀⟩ := ‹Nonempty J›; obtain ⟨m, _, hsum⟩ := hgp j₀
  have ht := (by simpa using hsum : Summable (fun _ : ℕ ↦ (1 : ℝ))).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- **Nuclearity and Montel/Heine–Borel compactness for rapid-decay and holomorphic power-series
spaces**: establishes nuclearity, Fréchet structure, Montel property, and Heine–Borel compactness
for `KotheL1Space 𝕜 rapidDecayMatrix`, `KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)`, and
`KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)`. -/
theorem rapidDecaySchwartzSeq_isNuclear (𝕜 : Type*) [RCLike 𝕜] :
    IsNuclearSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    IsFrechetSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    MontelSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    (∀ K : Set (KotheL1Space 𝕜 rapidDecayMatrix),
      IsClosed K → Bornology.IsVonNBounded 𝕜 K → IsCompact K) ∧
    IsNuclearSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
    IsFrechetSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
    MontelSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
    IsNuclearSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) ∧
    IsFrechetSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) ∧
    MontelSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) := by
  have hrd := isGrothendieckPietsch_rapidDecayMatrix
  have hdk := isGrothendieckPietsch_powerSeriesDiskMatrix_nat
  have hen := isGrothendieckPietsch_powerSeriesEntireMatrix_nat
  exact ⟨KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hrd, inferInstance,
    KotheL1Space.montelSpace_of_isGrothendieckPietsch 𝕜 hrd,
    fun _ hcl hbdd ↦ KotheL1Space.isCompact_of_isClosed_isVonNBounded 𝕜 hrd hcl hbdd,
    KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hdk, inferInstance,
    KotheL1Space.montelSpace_of_isGrothendieckPietsch 𝕜 hdk,
    KotheL1Space.isNuclearSpace_of_isGrothendieckPietsch 𝕜 hen, inferInstance,
    KotheL1Space.montelSpace_of_isGrothendieckPietsch 𝕜 hen⟩

/-- Non-degenerate positive witness: `KotheL1Space 𝕜 rapidDecayMatrix` is nontrivial, nuclear,
Fréchet, and Montel, and contains the strictly non-vanishing sequence `n ↦ 2⁻¹ ^ n`. -/
private theorem rapidDecayMatrix_positive_witness (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    IsFrechetSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    IsNuclearSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    MontelSpace 𝕜 (KotheL1Space 𝕜 rapidDecayMatrix) ∧
    ∃ x : KotheL1Space 𝕜 rapidDecayMatrix, ∀ n : ℕ, x n ≠ 0 := by
  have ⟨hnuc, hfr, hmon, _⟩ := rapidDecaySchwartzSeq_isNuclear 𝕜
  refine ⟨inferInstance, hfr, hnuc, hmon, ?_⟩
  let f : ℕ → 𝕜 := fun n ↦ ((2 : 𝕜)⁻¹) ^ n
  have hmem : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖f n‖ * rapidDecayMatrix.entry k n) := fun k ↦ by
    simp_rw [show ∀ n : ℕ, ‖f n‖ * rapidDecayMatrix.entry k n =
      ((n : ℝ) + 1) ^ k * ((2 : ℝ)⁻¹) ^ n from fun n ↦ by
        simp [f, norm_pow, norm_inv, rapidDecayMatrix_entry, add_comm (1 : ℝ), mul_comm]]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k) * ((3 : ℝ) / 4) ^ n) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_pow_const_mul_const_pow_of_lt_one k
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ((3 : ℝ) / 4) ^ n) atTop (𝓝 0) :=
      (by simpa using (h0.comp (tendsto_add_atTop_nat 1)).const_mul ((4 : ℝ) / 3) :
        Tendsto (fun n : ℕ ↦ ((4 : ℝ) / 3) * (((n + 1 : ℕ) : ℝ) ^ k * ((3 : ℝ) / 4) ^ (n + 1)))
          atTop (𝓝 0)).congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1) ^ k * ((2 : ℝ)⁻¹) ^ n
        = (((n : ℝ) + 1) ^ k * ((3 : ℝ) / 4) ^ n) * ((2 : ℝ) / 3) ^ n := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 * ((2 : ℝ) / 3) ^ n := mul_le_mul_of_nonneg_right hlt.le (by positivity)
      _ = ((2 : ℝ) / 3) ^ n := one_mul _
  exact ⟨⟨f, hmem⟩, fun n ↦ pow_ne_zero n (inv_ne_zero (by norm_num))⟩

/-- Non-degenerate positive witnesses for holomorphic power-series spaces on the disk and entire
plane: both are nontrivial nuclear Fréchet–Montel spaces. -/
private theorem powerSeries_positive_witnesses (𝕜 : Type*) [RCLike 𝕜] :
    (Nontrivial (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
      IsFrechetSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
      IsNuclearSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp)) ∧
      MontelSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesDiskMatrix natPowerExp))) ∧
    (Nontrivial (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) ∧
      IsFrechetSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) ∧
      IsNuclearSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp)) ∧
      MontelSpace 𝕜 (KotheL1Space 𝕜 (powerSeriesEntireMatrix natPowerExp))) :=
  let ⟨_, _, _, _, hd_nuc, hd_fr, hd_mon, he_nuc, he_fr, he_mon⟩ :=
    rapidDecaySchwartzSeq_isNuclear 𝕜
  ⟨⟨inferInstance, hd_fr, hd_nuc, hd_mon⟩, ⟨inferInstance, he_fr, he_nuc, he_mon⟩⟩

/-- Negative counterexample: `constOneMatrix ℕ` defines a nontrivial Fréchet space
`KotheL1Space 𝕜 (constOneMatrix ℕ) ≃L[𝕜] ℓ^1(ℕ, 𝕜)` failing Grothendieck–Pietsch and nuclearity. -/
theorem constOneMatrix_not_nuclear_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (KotheL1Space 𝕜 (constOneMatrix ℕ)) ∧
    IsFrechetSpace 𝕜 (KotheL1Space 𝕜 (constOneMatrix ℕ)) ∧
    ¬ (constOneMatrix ℕ).IsGrothendieckPietsch ∧
    ¬ IsNuclearSpace 𝕜 (KotheL1Space 𝕜 (constOneMatrix ℕ)) :=
  ⟨inferInstance, inferInstance, not_isGrothendieckPietsch_constOneMatrix ℕ, fun hnuc ↦
    not_isGrothendieckPietsch_constOneMatrix ℕ
      ((grothendieckPietsch_nuclear_criterion 𝕜 (constOneMatrix ℕ)).1.mp hnuc)⟩

/-- Canonical `KotheSeqSpace.ValidParams` induced by any `A : KotheSequenceMatrix ℕ`. -/
theorem KotheSequenceMatrix.toKotheSeqValidParams (A : KotheSequenceMatrix ℕ) :
    KotheSeqSpace.ValidParams (fun n k ↦ A.entry k n) 1 :=
  ⟨⟨fun _ _ ↦ (A.pos _ _).le, fun n _ _ h ↦ A.monotone h n, fun n ↦ ⟨0, A.pos 0 n⟩⟩,
    Or.inr le_rfl⟩

/-- Canonical topological linear equivalence `KotheL1Space 𝕜 A ≃L[𝕜] KotheSeqSpace 𝕜 A' 1`
for any matrix `A' : ℕ → ℕ → ℝ` matching `A : KotheSequenceMatrix ℕ` (`A' n k = A.entry k n`). -/
noncomputable def KotheL1Space.equivKotheSeqSpace (𝕜 : Type*) [RCLike 𝕜]
    (A : KotheSequenceMatrix ℕ) (A' : ℕ → ℕ → ℝ) (hA' : ∀ k n, A' n k = A.entry k n)
    [KotheSeqSpace.ValidParams A' 1] :
    KotheL1Space 𝕜 A ≃L[𝕜] KotheSeqSpace 𝕜 A' 1 :=
  let toLin : KotheL1Space 𝕜 A →ₗ[𝕜] KotheSeqSpace 𝕜 A' 1 :=
    { toFun := fun x ↦ ⟨x.toFun, (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr fun k ↦ by
        simpa [hA' k] using x.mem' k⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLin : KotheSeqSpace 𝕜 A' 1 →ₗ[𝕜] KotheL1Space 𝕜 A :=
    { toFun := fun y ↦ ⟨y.toFun, fun k ↦ by
        simpa [hA' k] using (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp y.mem k⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsem : ∀ (x : KotheL1Space 𝕜 A) (k : ℕ),
      KotheSeqSpace.seminorm 𝕜 A' 1 k (toLin x) = KotheL1Space.seminorm 𝕜 A k x := fun x k ↦ by
    rw [KotheSeqSpace.seminorm_eq_tsum le_rfl, KotheL1Space.seminorm_eq_tsum]
    simp [toLin, hA' k]
  { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin (by ext; rfl) (by ext; rfl)
    continuous_toFun := (KotheL1Space.withSeminorms 𝕜 A).continuous_of_isBounded
      (KotheSeqSpace.withSeminorms 𝕜 A' 1) toLin fun k ↦
      ⟨{k}, 1, fun x ↦ by
        simp only [Finset.sup_singleton, Seminorm.comp_apply, one_smul]
        exact le_of_eq (hsem x k)⟩
    continuous_invFun := (KotheSeqSpace.withSeminorms 𝕜 A' 1).continuous_of_isBounded
      (KotheL1Space.withSeminorms 𝕜 A) invLin fun k ↦
      ⟨{k}, 1, fun y ↦ by
        simp only [Finset.sup_singleton, Seminorm.comp_apply, one_smul]
        rw [← hsem (invLin y) k,
          show toLin (invLin y) = y from KotheSeqSpace.ext_of_forall fun _ ↦ rfl]⟩ }

/-- Coordinate evaluation of `KotheL1Space.equivKotheSeqSpace`. -/
@[simp, grind =] theorem KotheL1Space.equivKotheSeqSpace_apply (𝕜 : Type*) [RCLike 𝕜]
    (A : KotheSequenceMatrix ℕ) (A' : ℕ → ℕ → ℝ) (hA' : ∀ k n, A' n k = A.entry k n)
    [KotheSeqSpace.ValidParams A' 1] (x : KotheL1Space 𝕜 A) (n : ℕ) :
    KotheL1Space.equivKotheSeqSpace 𝕜 A A' hA' x n = x n := by rfl

/-- Coordinate evaluation of `(KotheL1Space.equivKotheSeqSpace).symm`. -/
@[simp, grind =] theorem KotheL1Space.equivKotheSeqSpace_symm_apply (𝕜 : Type*) [RCLike 𝕜]
    (A : KotheSequenceMatrix ℕ) (A' : ℕ → ℕ → ℝ) (hA' : ∀ k n, A' n k = A.entry k n)
    [KotheSeqSpace.ValidParams A' 1] (y : KotheSeqSpace 𝕜 A' 1) (n : ℕ) :
    (KotheL1Space.equivKotheSeqSpace 𝕜 A A' hA').symm y n = y n := by rfl

/-- Grothendieck–Pietsch nuclearity equivalence transferred to canonical `KotheSeqSpace`. -/
theorem KotheSeqSpace_isNuclearSpace_iff (𝕜 : Type*) [RCLike 𝕜]
    (A : KotheSequenceMatrix ℕ) (A' : ℕ → ℕ → ℝ) (hA' : ∀ k n, A' n k = A.entry k n)
    [KotheSeqSpace.ValidParams A' 1] :
    IsNuclearSpace 𝕜 (KotheSeqSpace 𝕜 A' 1) ↔ A.IsGrothendieckPietsch :=
  (ContinuousLinearEquiv.isNuclearSpace_iff
    (KotheL1Space.equivKotheSeqSpace 𝕜 A A' hA')).symm.trans
      (grothendieckPietsch_nuclear_criterion 𝕜 A).1

/-- Canonical `KotheSeqSpace` realization of `constOneMatrix` is not nuclear. -/
theorem KotheSeqSpace_constOne_not_isNuclearSpace (𝕜 : Type*) [RCLike 𝕜] :
    let _ : KotheSeqSpace.ValidParams (KotheSeqSpace.constOneMatrix ℕ) 1 :=
      KotheSeqSpace.validParams_constOne le_rfl
    ¬ IsNuclearSpace 𝕜 (KotheSeqSpace 𝕜 (KotheSeqSpace.constOneMatrix ℕ) 1) := by
  intro _
  rw [KotheSeqSpace_isNuclearSpace_iff 𝕜 (constOneMatrix ℕ)
    (KotheSeqSpace.constOneMatrix ℕ) (fun _ _ ↦ rfl)]
  exact not_isGrothendieckPietsch_constOneMatrix ℕ

end ModelsAndWitnesses

end PaperLib.Condensed.NuclearLiquidSolid
