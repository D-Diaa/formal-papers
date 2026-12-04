module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
public import PaperLib.Topology.Compactification.StoneCechQuotient
public import PaperLib.Topology.ContinuousMap.Cocompact.Basic
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Topology.Compactification.Basic
import PaperLib.Topology.Compactification.StoneCechChar
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.Maps.Proper
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint

/-!
# Evaluation Characters, Matrix Bridges, and Stone--Čech Quotient Interoperability for `C₀`

Developed under standard Lean axioms, this module bridges point-evaluation characters,
finite-support coordinate spans, matrix operators and `⋆`-algebras, Stone--Čech remainder ideals,
and proper supported quotients on `ZeroAtInftyContinuousMap`:
- §1: `evalCLM_norm_le_one_character`, `consLinearIsometryEquiv`, and `compLeft`/`congrLeft`.
- §2: `discreteSingleSpan`, `discreteC0_singleSpan_dense`, and explicit `ε`-approximation.
- §3: `matrixToZeroAtInftyCLM_linearIsometryEquiv`, `matrixC0LinearIsometryEquiv`,
  `matrixC0StarAlgEquiv`, norm equivalences, and `Matrix.toZeroAtInftySMulCLM`
  interoperability.
- §4: `c0_embedsIn_stoneCechRemainderIdeal` and
  `onePointPullback_range_eq_constOn_stoneCechRemainder`.
- §5: `isProperMap_quotientMk_of_isSupportedOn_finite` and `properMap_compLeft_stoneCechQuotient`.
- §6: Concrete non-vacuity witnesses on `ℕ`, `Fin 2` (`ℚ_[2]`, `ℝ`), `ℝ`, and `collapseSetoid`.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace Topology.ZeroAtInftyStoneCechInterop

/-! ### 1. Evaluation characters, `compLeft`, `congrLeft`, and `cons` bridges -/

section EvalCharacters

section EvalStar
variable (S A : Type*) {X : Type*} [TopologicalSpace X] [Semiring S] [TopologicalSpace A]
  [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A]
  [Module S A] [ContinuousConstSMul S A]

/-- Point evaluation at `x : X` on `C₀(X, A)` as a non-unital `⋆`-algebra homomorphism. -/
def evalNonUnitalStarAlgHom (x : X) : C₀(X, A) →⋆ₙₐ[S] A where
  toFun f := f x; map_smul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; map_mul' _ _ := rfl; map_star' _ := rfl

/-- Definitional unfolding of `evalNonUnitalStarAlgHom`. -/
theorem evalNonUnitalStarAlgHom_def (x : X) :
    evalNonUnitalStarAlgHom S A x =
      { toFun := fun f : C₀(X, A) ↦ f x, map_smul' := fun _ _ ↦ rfl, map_zero' := rfl,
        map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl } := (rfl)

end EvalStar

/-- Application of `evalNonUnitalStarAlgHom S A x` evaluates `f` at `x`. -/
@[simp] theorem evalNonUnitalStarAlgHom_apply {S A X : Type*} [TopologicalSpace X] [Semiring S]
    [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A] [StarAddMonoid A]
    [ContinuousStar A] [Module S A] [ContinuousConstSMul S A] (x : X) (f : C₀(X, A)) :
    evalNonUnitalStarAlgHom S A x f = f x := (rfl)

/-- Point evaluation `evalCLM 𝕜 x` is contractive on norms: `‖evalCLM 𝕜 x f‖ ≤ ‖f‖`. -/
theorem norm_evalCLM_apply_le {X 𝕜 E : Type*} [TopologicalSpace X] [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] (x : X) (f : C₀(X, E)) :
    ‖ZeroAtInftyContinuousMap.evalCLM 𝕜 x f‖ ≤ ‖f‖ := by
  simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using f.norm_coe_le_norm x

/-- The operator norm of `ZeroAtInftyContinuousMap.evalCLM 𝕜 x` is at most `1`. -/
theorem opNorm_evalCLM_le_one {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : X) :
    ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, E) →L[𝕜] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_evalCLM_apply_le x f

/-- On discrete `X` with nontrivial normed `E`, `evalCLM 𝕜 x` has operator norm `1`. -/
theorem opNorm_evalCLM_eq_one_of_discrete {X 𝕜 E : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] (x : X) :
    ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, E) →L[𝕜] E)‖ = 1 := by
  classical
  refine le_antisymm (opNorm_evalCLM_le_one x) ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hle := ContinuousLinearMap.le_opNorm
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, E) →L[𝕜] E) (ZeroAtInftyContinuousMap.single x e)
  simp only [ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.single_eq_same,
    ZeroAtInftyContinuousMap.norm_single] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (norm_pos_iff.mpr he)

/-- On locally compact Hausdorff `X` over `[RCLike 𝕜]`, `evalCLM 𝕜 x` has operator norm `1`. -/
theorem opNorm_evalCLM_eq_one_of_locallyCompact {X 𝕜 : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜] (x : X) :
    ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, 𝕜) →L[𝕜] 𝕜)‖ = 1 := by
  refine le_antisymm (opNorm_evalCLM_le_one x) ?_
  obtain ⟨u, hux, hu_norm⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := 𝕜) x
  have hle := ContinuousLinearMap.le_opNorm
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, 𝕜) →L[𝕜] 𝕜) u
  simp only [ZeroAtInftyContinuousMap.evalCLM_apply, hux, norm_one] at hle
  exact hle.trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hu_norm)

/-- Point evaluation `evalCLM 𝕜 x` commutes with multiplication on `C₀(X, A)`. -/
theorem evalCLM_mul {X 𝕜 A : Type*} [TopologicalSpace X] [Semiring 𝕜]
    [NonUnitalSeminormedRing A] [Module 𝕜 A] [ContinuousConstSMul 𝕜 A] (x : X) (f g : C₀(X, A)) :
    ZeroAtInftyContinuousMap.evalCLM 𝕜 x (f * g) =
      ZeroAtInftyContinuousMap.evalCLM 𝕜 x f * ZeroAtInftyContinuousMap.evalCLM 𝕜 x g := by
  simp [ZeroAtInftyContinuousMap.evalCLM_apply]

/-- **Character property of point evaluation**: `evalCLM 𝕜 x` has norm `≤ 1` and is
multiplicative. -/
theorem evalCLM_norm_le_one_character {X 𝕜 A : Type*} [TopologicalSpace X]
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] (x : X) :
    ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, A) →L[𝕜] A)‖ ≤ 1 ∧
      ∀ f g : C₀(X, A), ZeroAtInftyContinuousMap.evalCLM 𝕜 x (f * g) =
        ZeroAtInftyContinuousMap.evalCLM 𝕜 x f * ZeroAtInftyContinuousMap.evalCLM 𝕜 x g :=
  ⟨opNorm_evalCLM_le_one x, fun f g ↦ evalCLM_mul x f g⟩

/-- Point evaluation `evalCLM 𝕜 x` commutes with `star`. -/
theorem evalCLM_star {X 𝕜 E : Type*} [TopologicalSpace X] [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [StarAddMonoid E]
    [ContinuousStar E] (x : X) (f : C₀(X, E)) :
    ZeroAtInftyContinuousMap.evalCLM 𝕜 x (star f) =
      star (ZeroAtInftyContinuousMap.evalCLM 𝕜 x f) := by
  simp [ZeroAtInftyContinuousMap.evalCLM_apply]

/-- Point evaluation intertwines `ZeroAtInftyContinuousMap.compLeft u hu` with `u`. -/
@[simp] theorem evalCLM_comp_compLeft {X 𝕜 E F : Type*} [TopologicalSpace X] [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [SeminormedAddCommGroup F]
    [Module 𝕜 F] [ContinuousConstSMul 𝕜 F] (x : X) (u : E →L[𝕜] F)
    (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖) :
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 x).comp (ZeroAtInftyContinuousMap.compLeft u hu) =
      u.comp (ZeroAtInftyContinuousMap.evalCLM 𝕜 x) := by ext f; simp

/-- Point evaluation intertwines `ZeroAtInftyContinuousMap.congrLeft` via `e.symm`. -/
@[simp] theorem evalCLM_comp_congrLeft {α β 𝕜 E : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (e : α ≃ₜ β) (y : β) :
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 y).comp
        (ZeroAtInftyContinuousMap.congrLeft 𝕜 E e : C₀(α, E) →L[𝕜] C₀(β, E)) =
      ZeroAtInftyContinuousMap.evalCLM 𝕜 (e.symm y) := by ext f; simp

section ConsBridges
variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [ContinuousConstSMul 𝕜 E]

/-- `evalCLM 𝕜 0` on `cons b f` equals `b`. -/
theorem evalCLM_cons_zero (b : E) (f : C₀(ℕ, E)) :
    ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ) (ZeroAtInftyContinuousMap.cons b f) = b := by simp

/-- `evalCLM 𝕜 (n + 1)` on `cons b f` equals `evalCLM 𝕜 n f`. -/
theorem evalCLM_cons_succ (b : E) (f : C₀(ℕ, E)) (n : ℕ) :
    ZeroAtInftyContinuousMap.evalCLM 𝕜 (n + 1) (ZeroAtInftyContinuousMap.cons b f) =
      ZeroAtInftyContinuousMap.evalCLM 𝕜 n f := by simp

/-- `ZeroAtInftyContinuousMap.compLeft` commutes with prepending an entry via `cons`. -/
@[simp] theorem compLeft_cons [SeminormedAddCommGroup F] [Module 𝕜 F] [ContinuousConstSMul 𝕜 F]
    (u : E →L[𝕜] F) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖) (b : E) (f : C₀(ℕ, E)) :
    ZeroAtInftyContinuousMap.compLeft u hu (ZeroAtInftyContinuousMap.cons b f) =
      ZeroAtInftyContinuousMap.cons (u b) (ZeroAtInftyContinuousMap.compLeft u hu f) := by
  ext n; cases n <;> simp

end ConsBridges

/-- Prepending a coordinate identifies `E × C₀(ℕ, E)` isometrically with `C₀(ℕ, E)`. -/
def consLinearIsometryEquiv (R E : Type*) [Semiring R] [SeminormedAddCommGroup E] [Module R E]
    [ContinuousConstSMul R E] : E × C₀(ℕ, E) ≃ₗᵢ[R] C₀(ℕ, E) where
  toFun p := ZeroAtInftyContinuousMap.cons p.1 p.2
  invFun f := (f 0, ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1))
    (f.tendsto_cofinite.comp Nat.succ_injective.tendsto_cofinite))
  left_inv p := Prod.ext (by simp) (by ext n; simp)
  right_inv f := by ext n; cases n <;> simp
  map_add' p q := ZeroAtInftyContinuousMap.cons_add p.1 q.1 p.2 q.2
  map_smul' r p := ZeroAtInftyContinuousMap.cons_smul r p.1 p.2
  norm_map' p := by
    change ‖ZeroAtInftyContinuousMap.cons p.1 p.2‖ = ‖p‖
    rw [ZeroAtInftyContinuousMap.norm_cons, Prod.norm_def]

/-- Definitional unfolding of `consLinearIsometryEquiv`. -/
theorem consLinearIsometryEquiv_def (R E : Type*) [Semiring R] [SeminormedAddCommGroup E]
    [Module R E] [ContinuousConstSMul R E] (p : E × C₀(ℕ, E)) :
    consLinearIsometryEquiv R E p = ZeroAtInftyContinuousMap.cons p.1 p.2 := (rfl)

section ConsAPI
variable {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]
  [ContinuousConstSMul R E]

/-- Applying `consLinearIsometryEquiv R E` to `(b, f)` yields `cons b f`. -/
@[simp] theorem consLinearIsometryEquiv_apply (b : E) (f : C₀(ℕ, E)) :
    consLinearIsometryEquiv R E (b, f) = ZeroAtInftyContinuousMap.cons b f := (rfl)

/-- The first component of `(consLinearIsometryEquiv R E).symm f` is `f 0`. -/
@[simp] theorem consLinearIsometryEquiv_symm_fst (f : C₀(ℕ, E)) :
    ((consLinearIsometryEquiv R E).symm f).1 = f 0 := (rfl)

/-- The second component of `(consLinearIsometryEquiv R E).symm f` is the shifted tail of `f`. -/
@[simp] theorem consLinearIsometryEquiv_symm_snd_apply (f : C₀(ℕ, E)) (n : ℕ) :
    ((consLinearIsometryEquiv R E).symm f).2 n = f (n + 1) := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f (k + 1)) _ n = f (n + 1); simp

end ConsAPI

/-- Norm bridge between `ZeroAtInftyContinuousMap.cons` and the product norm on `E × C₀(ℕ, E)`. -/
theorem norm_cons_eq_prod_norm {E : Type*} [SeminormedAddCommGroup E] (b : E) (f : C₀(ℕ, E)) :
    ‖ZeroAtInftyContinuousMap.cons b f‖ = ‖(b, f)‖ := by
  rw [ZeroAtInftyContinuousMap.norm_cons, Prod.norm_def]

end EvalCharacters

/-! ### 2. Finite-support submodule and density of coordinate vectors in `C₀(I, E)` -/

section DiscreteSingleSpan

section SpanAPI
variable (R I E : Type*) [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]
  [Semiring R] [SeminormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E]

/-- The `R`-submodule of `C₀(I, E)` spanned by `{ZeroAtInftyContinuousMap.single i e}`. -/
def discreteSingleSpan : Submodule R C₀(I, E) :=
  Submodule.span R {f : C₀(I, E) | ∃ i e, f = ZeroAtInftyContinuousMap.single i e}

/-- Definitional unfolding of `discreteSingleSpan`. -/
theorem discreteSingleSpan_def :
    discreteSingleSpan R I E =
      Submodule.span R {f : C₀(I, E) | ∃ i e, f = ZeroAtInftyContinuousMap.single i e} := (rfl)

/-- The underlying set of `discreteSingleSpan R I E` is the finitely supported functions. -/
theorem coe_discreteSingleSpan :
    (discreteSingleSpan R I E : Set C₀(I, E)) = {f : C₀(I, E) | (Function.support f).Finite} := by
  ext f
  let S : Submodule R C₀(I, E) :=
    { carrier := {g : C₀(I, E) | (Function.support g).Finite}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ (ha.union hb).subset fun x hx ↦ by
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
        exact hx (by simp [hnot.1, hnot.2])
      smul_mem' := fun c _ ha ↦ ha.subset fun x hx h0 ↦ hx (by simp [h0]) }
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hle : discreteSingleSpan R I E ≤ S := Submodule.span_le.mpr fun _ ⟨i, e, h⟩ ↦ h ▸
      (Set.finite_singleton i).subset fun j hj ↦ by
        by_contra hne; exact hj (ZeroAtInftyContinuousMap.single_eq_of_ne hne e)
    exact hle hf
  · have hsum : f = ∑ i ∈ hf.toFinset, ZeroAtInftyContinuousMap.single i (f i) := by
      ext j; rw [ZeroAtInftyContinuousMap.sum_single_apply]
      split_ifs with hj
      · rfl
      · simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hj
    rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, f i, rfl⟩

/-- **Density of coordinate spans**: `discreteSingleSpan R I E` is dense in `C₀(I, E)`. -/
theorem discreteC0_singleSpan_dense : Dense (discreteSingleSpan R I E : Set C₀(I, E)) := by
  rw [coe_discreteSingleSpan]; exact ZeroAtInftyContinuousMap.dense_setOf_finite_support

/-- The topological closure of `discreteSingleSpan R I E` in `C₀(I, E)` is `⊤`. -/
@[simp] theorem topologicalClosure_discreteSingleSpan_eq_top :
    (discreteSingleSpan R I E).topologicalClosure = ⊤ := by
  rw [SetLike.ext_iff]; intro f; simp only [Submodule.mem_top, iff_true]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    (discreteC0_singleSpan_dense R I E).closure_eq]
  exact Set.mem_univ f

end SpanAPI

section SpanMem
variable {I E : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]
  [SeminormedAddCommGroup E]

/-- Every coordinate vector `ZeroAtInftyContinuousMap.single i e` lies in `discreteSingleSpan`. -/
theorem single_mem_discreteSingleSpan (R : Type*) [Semiring R] [Module R E]
    [ContinuousConstSMul R E] (i : I) (e : E) :
    ZeroAtInftyContinuousMap.single i e ∈ discreteSingleSpan R I E :=
  Submodule.subset_span ⟨i, e, rfl⟩

/-- `f : C₀(I, E)` belongs to `discreteSingleSpan R I E` iff `Function.support f` is finite. -/
@[simp] theorem mem_discreteSingleSpan_iff_finite_support {R : Type*} [Semiring R] [Module R E]
    [ContinuousConstSMul R E] {f : C₀(I, E)} :
    f ∈ discreteSingleSpan R I E ↔ (Function.support f).Finite := by
  rw [← SetLike.mem_coe, coe_discreteSingleSpan]; rfl

/-- Finitely supported `g : I → E` defines an element of `discreteSingleSpan R I E`. -/
theorem mkOfDiscrete_mem_discreteSingleSpan_of_finite_support (R : Type*) [Semiring R] [Module R E]
    [ContinuousConstSMul R E] (g : I → E) (hg_fin : (Function.support g).Finite) :
    ZeroAtInftyContinuousMap.mkOfDiscrete g (tendsto_const_nhds.congr' <|
      (Filter.eventually_cofinite.2 hg_fin).mono fun _ hi ↦ by
        simpa only [Function.mem_support, not_not] using Eq.symm hi) ∈
      discreteSingleSpan R I E := by
  rw [mem_discreteSingleSpan_iff_finite_support, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  exact hg_fin

/-- Tail bound: if `‖f i‖ ≤ δ` for all `i ∉ s`, then `‖f - ∑ i ∈ s, single i (f i)‖ ≤ δ`. -/
theorem norm_sub_sum_single_le_of_forall_norm_le {f : C₀(I, E)} {s : Finset I} {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ i ∉ s, ‖f i‖ ≤ δ) :
    ‖f - ∑ i ∈ s, ZeroAtInftyContinuousMap.single i (f i)‖ ≤ δ := by
  refine (ZeroAtInftyContinuousMap.norm_le hδ).2 fun j ↦ ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.sum_single_apply]
  split_ifs with hj
  · simpa only [sub_self, norm_zero] using hδ
  · simpa only [sub_zero] using hs j hj

/-- Explicit finite-sum `ε`-approximation in `C₀(I, E)`. -/
theorem exists_finset_norm_sub_sum_single_lt (f : C₀(I, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ‖f - ∑ i ∈ s, ZeroAtInftyContinuousMap.single i (f i)‖ < ε := by
  have hfin : {i : I | ¬‖f i‖ < ε / 2}.Finite := Filter.eventually_cofinite.1
    (NormedAddGroup.tendsto_nhds_zero.1 f.tendsto_cofinite _ (half_pos hε))
  refine ⟨hfin.toFinset, (norm_sub_sum_single_le_of_forall_norm_le (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)⟩
  intro i hi; by_contra hlt; push Not at hlt; exact hi (hfin.mem_toFinset.2 (not_lt.2 hlt.le))

end SpanMem

end DiscreteSingleSpan

/-! ### 3. Matrix bridges, `LinearIsometryEquiv`, `StarAlgEquiv`, and `toZeroAtInftySMulCLM` -/

section MatrixBridges

namespace MatrixElementwiseNorm
open scoped Matrix.Norms.Elementwise

/-- Scoped elementwise `SeminormedAddCommGroup` on `C₀(X, Matrix m n E)`. -/
@[expose, instance_reducible]
noncomputable def instSeminormedAddCommGroupZeroAtInftyMatrix
    {m n X E : Type*} [Fintype m] [Fintype n] [TopologicalSpace X] [SeminormedAddCommGroup E] :
    SeminormedAddCommGroup C₀(X, Matrix m n E) :=
  @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix m n E) _
    Matrix.seminormedAddCommGroup

/-- Scoped elementwise `Module` structure on `C₀(X, Matrix m n E)`. -/
@[expose, instance_reducible]
noncomputable def instModuleZeroAtInftyMatrix
    {m n X 𝕜 E : Type*} [Fintype m] [Fintype n] [TopologicalSpace X] [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] :
    @Module 𝕜 C₀(X, Matrix m n E) _
      (@instSeminormedAddCommGroupZeroAtInftyMatrix m n X E _ _ _ _).toAddCommMonoid where
  smul c f := c • f
  one_smul f := by ext x i j; exact one_smul 𝕜 (f x i j)
  mul_smul r s f := by ext x i j; exact mul_smul r s (f x i j)
  smul_zero r := by ext x i j; exact smul_zero r
  smul_add r f g := by ext x i j; exact smul_add r (f x i j) (g x i j)
  add_smul r s f := by ext x i j; exact add_smul r s (f x i j)
  zero_smul f := by ext x i j; exact zero_smul 𝕜 (f x i j)

attribute [scoped instance]
  instSeminormedAddCommGroupZeroAtInftyMatrix
  instModuleZeroAtInftyMatrix

end MatrixElementwiseNorm

section MatrixElementwise
open scoped Matrix.Norms.Elementwise MatrixElementwiseNorm

/-- Linear isometry equivalence `Matrix I J 𝕜 ≃ₗᵢ[𝕜] (C₀(J, 𝕜) →L[𝕜] C₀(I, 𝕜))` for finite
discrete `I, J` over a complete ultrametric nontrivially normed field `𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixToZeroAtInftyCLM_linearIsometryEquiv (I J 𝕜 : Type*) [TopologicalSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace J] [DiscreteTopology J] [Fintype J]
    [DecidableEq J] [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜] :
    Matrix I J 𝕜 ≃ₗᵢ[𝕜] (C₀(J, 𝕜) →L[𝕜] C₀(I, 𝕜)) where
  toFun A := A.toZeroAtInftyCLM
    (fun _ ↦ by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot)
    ⟨‖A‖, fun _ _ ↦ Matrix.norm_apply_le_norm A⟩
  invFun u := u.matrixCoeff
  left_inv A := ContinuousLinearMap.matrixCoeff_toZeroAtInftyCLM A _ _
  right_inv u := ContinuousLinearMap.toZeroAtInftyCLM_matrixCoeff u
  map_add' _ _ := ContinuousLinearMap.matrixCoeff_injective (by simp)
  map_smul' _ _ := ContinuousLinearMap.matrixCoeff_injective (by simp)
  norm_map' A := by
    change ‖A.toZeroAtInftyCLM _ _‖ = ‖A‖
    rw [ContinuousLinearMap.opNorm_eq_iSup_norm_matrixCoeff,
      ContinuousLinearMap.matrixCoeff_toZeroAtInftyCLM]
    refine le_antisymm (Real.iSup_le (fun _ ↦ Matrix.norm_apply_le_norm A) (norm_nonneg A))
      ((Matrix.norm_le_iff (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).2 fun i j ↦ ?_)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun p : I × J ↦ ‖A p.1 p.2‖)) (i, j)

section FiniteUltraCLM
variable {I J 𝕜 : Type*} [TopologicalSpace I] [DiscreteTopology I] [Fintype I]
  [TopologicalSpace J] [DiscreteTopology J] [Fintype J] [NontriviallyNormedField 𝕜]
  [IsUltrametricDist 𝕜] [CompleteSpace 𝕜]

/-- Forward evaluation of `matrixToZeroAtInftyCLM_linearIsometryEquiv` equals `toZeroAtInftyCLM`.
-/
@[simp] theorem matrixToZeroAtInftyCLM_linearIsometryEquiv_apply [DecidableEq J]
    (A : Matrix I J 𝕜) (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0))
    (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C) :
    matrixToZeroAtInftyCLM_linearIsometryEquiv I J 𝕜 A = A.toZeroAtInftyCLM hcol hbdd :=
  ContinuousLinearMap.matrixCoeff_injective (by simp [matrixToZeroAtInftyCLM_linearIsometryEquiv])

/-- Inverse of `matrixToZeroAtInftyCLM_linearIsometryEquiv` is `ContinuousLinearMap.matrixCoeff`. -/
@[simp] theorem matrixToZeroAtInftyCLM_linearIsometryEquiv_symm_apply [DecidableEq J]
    (u : C₀(J, 𝕜) →L[𝕜] C₀(I, 𝕜)) :
    (matrixToZeroAtInftyCLM_linearIsometryEquiv I J 𝕜).symm u = u.matrixCoeff := (rfl)

/-- Operator norm of `A.toZeroAtInftyCLM` equals elementwise sup norm `‖A‖` for finite `I, J`. -/
theorem norm_toZeroAtInftyCLM_of_fintype (A : Matrix I J 𝕜)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C) :
    ‖A.toZeroAtInftyCLM hcol hbdd‖ = ‖A‖ := by
  classical
  simpa only [← matrixToZeroAtInftyCLM_linearIsometryEquiv_apply A hcol hbdd] using
    (matrixToZeroAtInftyCLM_linearIsometryEquiv I J 𝕜).norm_map A

end FiniteUltraCLM

/-- Linear isometry `Matrix m n C₀(X, E) ≃ₗᵢ[𝕜] C₀(X, Matrix m n E)` under the elementwise norm
(archimedean or non-archimedean). -/
noncomputable def matrixC0LinearIsometryEquiv (m n X 𝕜 E : Type*) [Fintype m] [Fintype n]
    [TopologicalSpace X] [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] :
    Matrix m n C₀(X, E) ≃ₗᵢ[𝕜] C₀(X, Matrix m n E) where
  toFun A :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ A i j x
      continuous_toFun := continuous_matrix fun i j ↦ map_continuous (A i j)
      zero_at_infty' := tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
        zero_at_infty (A i j) }
  invFun F := Matrix.of fun i j ↦
    { toFun := fun x ↦ F x i j
      continuous_toFun := (map_continuous F).matrix_elem i j
      zero_at_infty' := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (zero_at_infty F) i)) j }
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' A := by
    let F : C₀(X, Matrix m n E) :=
      { toFun := fun x ↦ Matrix.of fun i j ↦ A i j x
        continuous_toFun := continuous_matrix fun i j ↦ map_continuous (A i j)
        zero_at_infty' := tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
          zero_at_infty (A i j) }
    refine le_antisymm ?_ ?_
    · refine (@ZeroAtInftyContinuousMap.norm_le X (Matrix m n E) _
        Matrix.seminormedAddCommGroup F _ (norm_nonneg A)).2 fun x ↦
        (Matrix.norm_le_iff (norm_nonneg A)).2 fun i j ↦
          (ZeroAtInftyContinuousMap.norm_coe_le_norm (A i j) x).trans (Matrix.norm_apply_le_norm A)
    · refine (Matrix.norm_le_iff (norm_nonneg F)).2 fun i j ↦
        (ZeroAtInftyContinuousMap.norm_le (norm_nonneg F)).2 fun x ↦ ?_
      change ‖F x i j‖ ≤ ‖F‖
      exact (Matrix.norm_apply_le_norm (F x)).trans
        (@ZeroAtInftyContinuousMap.norm_coe_le_norm X (Matrix m n E) _
          Matrix.seminormedAddCommGroup F x)

section MatrixC0API
variable {m n X 𝕜 E : Type*} [Fintype m] [Fintype n] [TopologicalSpace X] [Semiring 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- Entrywise evaluation of `matrixC0LinearIsometryEquiv`. -/
@[simp] theorem matrixC0LinearIsometryEquiv_apply (A : Matrix m n C₀(X, E)) (x : X)
    (i : m) (j : n) : matrixC0LinearIsometryEquiv m n X 𝕜 E A x i j = A i j x := (rfl)

/-- Evaluation of `(matrixC0LinearIsometryEquiv ...).symm`. -/
@[simp] theorem matrixC0LinearIsometryEquiv_symm_apply (F : C₀(X, Matrix m n E))
    (i : m) (j : n) (x : X) :
    (matrixC0LinearIsometryEquiv m n X 𝕜 E).symm F i j x = F x i j := (rfl)

end MatrixC0API

end MatrixElementwise

/-- Square matrix `C₀` `⋆`-algebra isomorphism `Matrix n n C₀(X, A) ≃⋆ₐ[𝕜] C₀(X, Matrix n n A)`. -/
def matrixC0StarAlgEquiv (n X 𝕜 A : Type*) [Fintype n] [TopologicalSpace X] [Semiring 𝕜]
    [TopologicalSpace A] [NonUnitalSemiring A] [IsTopologicalSemiring A] [StarRing A]
    [ContinuousStar A] [Module 𝕜 A] [ContinuousConstSMul 𝕜 A] :
    Matrix n n C₀(X, A) ≃⋆ₐ[𝕜] C₀(X, Matrix n n A) where
  toFun M :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ M i j x
      continuous_toFun := continuous_matrix fun i j ↦ map_continuous (M i j)
      zero_at_infty' := tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
        zero_at_infty (M i j) }
  invFun F := Matrix.of fun i j ↦
    { toFun := fun x ↦ F x i j
      continuous_toFun := (map_continuous F).matrix_elem i j
      zero_at_infty' := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (zero_at_infty F) i)) j }
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_mul' M N := by
    ext x i k
    change (M * N) i k x = (Matrix.of (fun r c ↦ M r c x) * Matrix.of (fun r c ↦ N r c x)) i k
    simp [Matrix.mul_apply]
  map_star' M := by
    ext x i j
    change (star M) i j x = (star (Matrix.of (fun r c ↦ M r c x))) i j
    simp [Matrix.star_apply]

section StarAlgAPI
variable {n X 𝕜 A : Type*} [Fintype n] [TopologicalSpace X] [Semiring 𝕜] [TopologicalSpace A]
  [NonUnitalSemiring A] [IsTopologicalSemiring A] [StarRing A] [ContinuousStar A] [Module 𝕜 A]
  [ContinuousConstSMul 𝕜 A]

/-- Entrywise evaluation of `matrixC0StarAlgEquiv`. -/
@[simp] theorem matrixC0StarAlgEquiv_apply (M : Matrix n n C₀(X, A)) (x : X) (i j : n) :
    matrixC0StarAlgEquiv n X 𝕜 A M x i j = M i j x := (rfl)

/-- Evaluation of `(matrixC0StarAlgEquiv ...).symm`. -/
@[simp] theorem matrixC0StarAlgEquiv_symm_apply (F : C₀(X, Matrix n n A)) (i j : n) (x : X) :
    (matrixC0StarAlgEquiv n X 𝕜 A).symm F i j x = F x i j := (rfl)

end StarAlgAPI

section NormEquivalence

/-- Under `Matrix.Norms.Elementwise`, `matrixC0StarAlgEquiv` is norm-preserving. -/
theorem norm_matrixC0StarAlgEquiv {n X 𝕜 A : Type*} [Fintype n] [TopologicalSpace X] [Semiring 𝕜]
    [NonUnitalNormedRing A] [StarRing A] [ContinuousStar A] [Module 𝕜 A] [ContinuousConstSMul 𝕜 A]
    (M : Matrix n n C₀(X, A)) :
    let hElem : SeminormedAddCommGroup C₀(X, Matrix n n A) :=
      @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix n n A) _
        Matrix.seminormedAddCommGroup
    open scoped Matrix.Norms.Elementwise in
    @Norm.norm _ hElem.toNorm (matrixC0StarAlgEquiv n X 𝕜 A M) = ‖M‖ := by
  open scoped Matrix.Norms.Elementwise MatrixElementwiseNorm in
  exact (matrixC0LinearIsometryEquiv n n X 𝕜 A).norm_map M

/-- The elementwise matrix norm is bounded above by `Matrix.Norms.Operator`. -/
theorem elementwise_norm_le_linftyOp_norm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) :
    (open scoped Matrix.Norms.Elementwise in ‖A‖) ≤
      (open scoped Matrix.Norms.Operator in ‖A‖) := by
  have hnonneg : 0 ≤ (open scoped Matrix.Norms.Operator in ‖A‖) := by
    open scoped Matrix.Norms.Operator in exact norm_nonneg A
  open scoped Matrix.Norms.Elementwise in
  refine (Matrix.norm_le_iff hnonneg).2 fun i j ↦ ?_
  open scoped Matrix.Norms.Operator in exact Matrix.norm_apply_le_linfty_opNorm A i j

/-- The `L∞` operator norm is bounded above by `card n` times the elementwise sup norm. -/
theorem linftyOp_norm_le_card_mul_elementwise_norm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) :
    (open scoped Matrix.Norms.Operator in ‖A‖) ≤
      (Fintype.card n : ℝ) * (open scoped Matrix.Norms.Elementwise in ‖A‖) := by
  have hdef : (open scoped Matrix.Norms.Operator in ‖A‖) =
      ((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖A i j‖₊ : NNReal) := by
    open scoped Matrix.Norms.Operator in exact Matrix.linfty_opNorm_def A
  rw [hdef]
  have hle : ((Finset.univ : Finset m).sup fun i : m ↦ ∑ j : n, ‖A i j‖₊ : NNReal) ≤
      (Fintype.card n : NNReal) * (open scoped Matrix.Norms.Elementwise in ‖A‖₊) := by
    open scoped Matrix.Norms.Elementwise in
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      ∑ j : n, ‖A i j‖₊ ≤ ∑ _ : n, ‖A‖₊ :=
        Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_nnNorm A
      _ = (Fintype.card n : NNReal) * ‖A‖₊ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : (open scoped Matrix.Norms.Elementwise in ((‖A‖₊ : NNReal) : ℝ)) =
      (open scoped Matrix.Norms.Elementwise in ‖A‖) := by
    open scoped Matrix.Norms.Elementwise in exact coe_nnNorm A
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, hnn] using NNReal.coe_le_coe.2 hle

/-- Two-sided norm equivalence between elementwise and `L∞`-operator norms on `Matrix m n C₀`. -/
theorem elementwise_linftyOp_norm_equiv_matrixC0 {m n X E : Type*} [Fintype m] [Fintype n]
    [TopologicalSpace X] [SeminormedAddCommGroup E] (A : Matrix m n C₀(X, E)) :
    (open scoped Matrix.Norms.Elementwise in ‖A‖) ≤
        (open scoped Matrix.Norms.Operator in ‖A‖) ∧
      (open scoped Matrix.Norms.Operator in ‖A‖) ≤
        (Fintype.card n : ℝ) * (open scoped Matrix.Norms.Elementwise in ‖A‖) :=
  ⟨elementwise_norm_le_linftyOp_norm A, linftyOp_norm_le_card_mul_elementwise_norm A⟩

/-- Two-sided norm equivalence between elementwise and `L∞`-operator norms on `C₀(X, Matrix)`. -/
theorem elementwise_linftyOp_norm_equiv_c0Matrix {m n X E : Type*} [Fintype m] [Fintype n]
    [TopologicalSpace X] [SeminormedAddCommGroup E] (F : C₀(X, Matrix m n E)) :
    let hElem : SeminormedAddCommGroup C₀(X, Matrix m n E) :=
      @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix m n E) _
        Matrix.seminormedAddCommGroup
    let hOp : SeminormedAddCommGroup C₀(X, Matrix m n E) :=
      @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix m n E) _
        Matrix.linftyOpSeminormedAddCommGroup
    @Norm.norm _ hElem.toNorm F ≤ @Norm.norm _ hOp.toNorm F ∧
      @Norm.norm _ hOp.toNorm F ≤ (Fintype.card n : ℝ) * @Norm.norm _ hElem.toNorm F := by
  let hElemM : SeminormedAddCommGroup (Matrix m n E) := Matrix.seminormedAddCommGroup
  let hOpM : SeminormedAddCommGroup (Matrix m n E) := Matrix.linftyOpSeminormedAddCommGroup
  let hElem : SeminormedAddCommGroup C₀(X, Matrix m n E) :=
    @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix m n E) _ hElemM
  let hOp : SeminormedAddCommGroup C₀(X, Matrix m n E) :=
    @ZeroAtInftyContinuousMap.instSeminormedAddCommGroup X (Matrix m n E) _ hOpM
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ @Norm.norm _ hOp.toNorm F := @norm_nonneg _ hOp.toSeminormedAddGroup F
    exact (@ZeroAtInftyContinuousMap.norm_le X (Matrix m n E) _ hElemM F _ hnonneg).2 fun x ↦
      (elementwise_norm_le_linftyOp_norm (F x)).trans
        (@ZeroAtInftyContinuousMap.norm_coe_le_norm X (Matrix m n E) _ hOpM F x)
  · have hnonneg : 0 ≤ (Fintype.card n : ℝ) * @Norm.norm _ hElem.toNorm F :=
      mul_nonneg (Nat.cast_nonneg _) (@norm_nonneg _ hElem.toSeminormedAddGroup F)
    refine (@ZeroAtInftyContinuousMap.norm_le X (Matrix m n E) _ hOpM F _ hnonneg).2 fun x ↦ ?_
    exact (linftyOp_norm_le_card_mul_elementwise_norm (F x)).trans <| mul_le_mul_of_nonneg_left
      (@ZeroAtInftyContinuousMap.norm_coe_le_norm X (Matrix m n E) _ hElemM F x)
      (Nat.cast_nonneg _)

end NormEquivalence

section SMulCLMInterop

section SMulEval
variable {I J R E S : Type*} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
  [DiscreteTopology J] [SeminormedRing R] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
  [IsUltrametricDist E] [CompleteSpace E] [Semiring S] [Module S E] [ContinuousConstSMul S E]
  [SMulCommClass R S E]

/-- Coordinatewise `evalCLM` of `Matrix.toZeroAtInftySMulCLM` has sum
`∑' j, A i j • evalCLM S j x`. -/
theorem hasSum_evalCLM_toZeroAtInftySMulCLM (A : Matrix I J R)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C)
    (x : C₀(J, E)) (i : I) :
    HasSum (fun j ↦ A i j • ZeroAtInftyContinuousMap.evalCLM S j x)
      (ZeroAtInftyContinuousMap.evalCLM S i (A.toZeroAtInftySMulCLM S hcol hbdd x)) := by
  simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using
    A.hasSum_toZeroAtInftySMulCLM_apply S hcol hbdd x i

/-- Interoperability between `evalCLM` and `Matrix.toZeroAtInftySMulCLM`. -/
theorem evalCLM_toZeroAtInftySMulCLM (A : Matrix I J R)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C)
    (x : C₀(J, E)) (i : I) :
    ZeroAtInftyContinuousMap.evalCLM S i (A.toZeroAtInftySMulCLM S hcol hbdd x) =
      ∑' j, A i j • ZeroAtInftyContinuousMap.evalCLM S j x := by
  simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using
    A.toZeroAtInftySMulCLM_apply S hcol hbdd x i

/-- Finite-domain interoperability between `evalCLM` and `Matrix.toZeroAtInftySMulCLM`. -/
theorem evalCLM_toZeroAtInftySMulCLM_fintype [Fintype J] (A : Matrix I J R)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C)
    (x : C₀(J, E)) (i : I) :
    ZeroAtInftyContinuousMap.evalCLM S i (A.toZeroAtInftySMulCLM S hcol hbdd x) =
      ∑ j : J, A i j • ZeroAtInftyContinuousMap.evalCLM S j x := by
  rw [evalCLM_toZeroAtInftySMulCLM, tsum_fintype]

end SMulEval

/-- `ZeroAtInftyContinuousMap.compLeft` commutes with `Matrix.toZeroAtInftySMulCLM` when `u`
commutes with the `R`-action. -/
theorem compLeft_toZeroAtInftySMulCLM_of_smul {I J R S E F : Type*} [TopologicalSpace I]
    [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J] [SeminormedRing R]
    [Semiring S] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] [IsUltrametricDist E]
    [CompleteSpace E] [Module S E] [ContinuousConstSMul S E] [SMulCommClass R S E]
    [NormedAddCommGroup F] [Module R F] [IsBoundedSMul R F] [IsUltrametricDist F]
    [CompleteSpace F] [Module S F] [ContinuousConstSMul S F] [SMulCommClass R S F]
    (A : Matrix I J R) (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0))
    (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C) (u : E →L[S] F) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖)
    (hu_smul : ∀ (r : R) (e : E), u (r • e) = r • u e) :
    (ZeroAtInftyContinuousMap.compLeft u hu).comp (A.toZeroAtInftySMulCLM S hcol hbdd) =
      (A.toZeroAtInftySMulCLM S hcol hbdd).comp (ZeroAtInftyContinuousMap.compLeft u hu) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.compLeft_apply]
  have h1 : HasSum (fun j ↦ A i j • u (x j)) (u (A.toZeroAtInftySMulCLM S hcol hbdd x i)) := by
    simpa only [hu_smul] using (A.hasSum_toZeroAtInftySMulCLM_apply S hcol hbdd x i).mapL u
  have h2 := A.hasSum_toZeroAtInftySMulCLM_apply S hcol hbdd
    (ZeroAtInftyContinuousMap.compLeft u hu x) i
  simp_rw [ZeroAtInftyContinuousMap.compLeft_apply] at h2
  exact h1.unique h2

section CommSMul
variable {I J R E F : Type*} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
  [DiscreteTopology J] [SeminormedCommRing R] [NormedAddCommGroup E] [Module R E]
  [IsBoundedSMul R E] [IsUltrametricDist E] [CompleteSpace E] [NormedAddCommGroup F]
  [Module R F] [IsBoundedSMul R F] [IsUltrametricDist F] [CompleteSpace F]

/-- Over commutative `R`, `compLeft u hu` commutes with `toZeroAtInftySMulCLM R`. -/
theorem compLeft_toZeroAtInftySMulCLM (A : Matrix I J R)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C)
    (u : E →L[R] F) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖) :
    (ZeroAtInftyContinuousMap.compLeft u hu).comp (A.toZeroAtInftySMulCLM R hcol hbdd) =
      (A.toZeroAtInftySMulCLM R hcol hbdd).comp (ZeroAtInftyContinuousMap.compLeft u hu) :=
  compLeft_toZeroAtInftySMulCLM_of_smul A hcol hbdd u hu fun r e ↦ u.map_smul r e

/-- Pointwise interoperability of `compLeft`, `toZeroAtInftySMulCLM`, and `evalCLM`. -/
theorem evalCLM_compLeft_toZeroAtInftySMulCLM (A : Matrix I J R)
    (hcol : ∀ j, Tendsto (fun i ↦ A i j) cofinite (𝓝 0)) (hbdd : ∃ C, ∀ i j, ‖A i j‖ ≤ C)
    (u : E →L[R] F) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖) (x : C₀(J, E)) (i : I) :
    ZeroAtInftyContinuousMap.evalCLM R i
        (ZeroAtInftyContinuousMap.compLeft u hu (A.toZeroAtInftySMulCLM R hcol hbdd x)) =
      ∑' j, A i j • u (ZeroAtInftyContinuousMap.evalCLM R j x) := by
  have hEq := congrArg (fun φ : C₀(J, E) →L[R] C₀(I, F) ↦ (φ x) i)
    (compLeft_toZeroAtInftySMulCLM A hcol hbdd u hu)
  simp only [ContinuousLinearMap.comp_apply] at hEq
  rw [ZeroAtInftyContinuousMap.evalCLM_apply, hEq, A.toZeroAtInftySMulCLM_apply R]
  simp only [ZeroAtInftyContinuousMap.compLeft_apply, ZeroAtInftyContinuousMap.evalCLM_apply]

end CommSMul

end SMulCLMInterop

end MatrixBridges

/-! ### 4. Stone--Čech remainder ideal, `stoneCechToOnePoint`, and one-point pullback -/

section StoneCechRemainder

open OnePoint

/-- The Stone--Čech remainder `X^* := βX \ η_X(X)` of a topological space `X`. -/
def stoneCechRemainder (X : Type*) [TopologicalSpace X] : Set (StoneCech X) :=
  (Set.range (stoneCechUnit : X → StoneCech X))ᶜ

/-- Definitional unfolding of `stoneCechRemainder`. -/
theorem stoneCechRemainder_def (X : Type*) [TopologicalSpace X] :
    stoneCechRemainder X = (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := (rfl)

/-- Membership characterization for `stoneCechRemainder`. -/
@[simp] theorem mem_stoneCechRemainder_iff {X : Type*} [TopologicalSpace X] {z : StoneCech X} :
    z ∈ stoneCechRemainder X ↔ z ∉ Set.range (stoneCechUnit : X → StoneCech X) := Iff.rfl

/-- `stoneCechUnit x` never lies in `stoneCechRemainder X`. -/
theorem stoneCechUnit_notMem_stoneCechRemainder {X : Type*} [TopologicalSpace X] (x : X) :
    stoneCechUnit x ∉ stoneCechRemainder X := not_not.mpr (Set.mem_range_self x)

private lemma t35Space_of_weaklyLocallyCompact_t2 {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] : T35Space X :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.t35Space

/-- When `X` is weakly locally compact Hausdorff, `stoneCechRemainder X` is closed in `βX`. -/
theorem isClosed_stoneCechRemainder {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] : IsClosed (stoneCechRemainder X) := by
  have : T35Space X := t35Space_of_weaklyLocallyCompact_t2
  rw [stoneCechRemainder_def, isClosed_compl_iff]
  exact TopologicalSpace.isHausdorffCompactification_stoneCechUnit
    |>.isOpen_range_of_weaklyLocallyCompactSpace

/-- On a compact Hausdorff space `X`, `stoneCechRemainder X` is empty. -/
theorem stoneCechRemainder_eq_empty_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : stoneCechRemainder X = ∅ := by
  have : T35Space X := t35Space_of_weaklyLocallyCompact_t2
  exact TopologicalSpace.isHausdorffCompactification_stoneCechUnit
    |>.remainder_eq_empty_of_compactSpace

/-- On noncompact weakly locally compact Hausdorff `X`, `stoneCechRemainder X` is nonempty. -/
theorem nonempty_stoneCechRemainder_of_noncompact {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    (stoneCechRemainder X).Nonempty := by
  have : T35Space X := t35Space_of_weaklyLocallyCompact_t2
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, stoneCechRemainder_def, Set.compl_empty_iff] at hemp
  have hcomp : IsCompact (Set.univ : Set X) :=
    isEmbedding_stoneCechUnit.isCompact_iff.mpr (by rw [Set.image_univ, hemp]; exact isCompact_univ)
  exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcomp)

/-- Canonical continuous map `StoneCech X → OnePoint X` extending `(↑) : X → OnePoint X`. -/
noncomputable def stoneCechToOnePoint (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] : C(StoneCech X, OnePoint X) :=
  ⟨stoneCechExtend OnePoint.continuous_coe, continuous_stoneCechExtend OnePoint.continuous_coe⟩

/-- Definitional unfolding of `stoneCechToOnePoint`. -/
theorem stoneCechToOnePoint_def (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] :
    stoneCechToOnePoint X =
      ⟨stoneCechExtend OnePoint.continuous_coe,
        continuous_stoneCechExtend OnePoint.continuous_coe⟩ := (rfl)

section StoneCechMaps
variable {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space X]

/-- `stoneCechToOnePoint X` maps `stoneCechUnit x` to `(x : OnePoint X)`. -/
@[simp] theorem stoneCechToOnePoint_stoneCechUnit (x : X) :
    stoneCechToOnePoint X (stoneCechUnit x) = (x : OnePoint X) :=
  stoneCechExtend_stoneCechUnit OnePoint.continuous_coe x

/-- `stoneCechToOnePoint X z = (x : OnePoint X)` iff `z = stoneCechUnit x`. -/
@[simp] theorem stoneCechToOnePoint_eq_coe_iff {z : StoneCech X} {x : X} :
    stoneCechToOnePoint X z = (x : OnePoint X) ↔ z = stoneCechUnit x := by
  have : T35Space X := t35Space_of_weaklyLocallyCompact_t2
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ stoneCechToOnePoint_stoneCechUnit x⟩
  by_contra hne
  obtain ⟨V, W, hV, hW, hzV, hxW, hdisj⟩ := t2_separation hne
  rcases mem_nhds_iff.mp (continuous_stoneCechUnit.continuousAt (hW.mem_nhds hxW)) with
    ⟨U, hUW, hU_open, hxU⟩
  obtain ⟨_, ⟨⟨hx'V, hx'U⟩, x', rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty
    (V ∩ stoneCechToOnePoint X ⁻¹' ((↑) '' U))
    (hV.inter ((OnePoint.isOpen_image_coe.mpr hU_open).preimage (stoneCechToOnePoint X).continuous))
    ⟨z, hzV, by simpa only [Set.mem_preimage, h] using Set.mem_image_of_mem _ hxU⟩
  rw [Set.mem_preimage, stoneCechToOnePoint_stoneCechUnit] at hx'U
  rcases hx'U with ⟨y, hyU, hyx'⟩
  exact Set.disjoint_left.mp hdisj hx'V (hUW (OnePoint.coe_injective hyx' ▸ hyU))

/-- `stoneCechToOnePoint X z = ∞` iff `z ∈ stoneCechRemainder X`. -/
@[simp] theorem stoneCechToOnePoint_eq_infty_iff {z : StoneCech X} :
    stoneCechToOnePoint X z = ∞ ↔ z ∈ stoneCechRemainder X := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro h ⟨x, rfl⟩
    rw [stoneCechToOnePoint_stoneCechUnit] at h; exact OnePoint.coe_ne_infty x h
  · cases hp : stoneCechToOnePoint X z using OnePoint.rec with
    | infty => rfl
    | coe x => exact (hz ⟨x, (stoneCechToOnePoint_eq_coe_iff.mp hp).symm⟩).elim

/-- Any point of `stoneCechRemainder X` is mapped to `∞` by `stoneCechToOnePoint X`. -/
theorem stoneCechToOnePoint_of_mem_stoneCechRemainder {z : StoneCech X}
    (hz : z ∈ stoneCechRemainder X) : stoneCechToOnePoint X z = ∞ :=
  stoneCechToOnePoint_eq_infty_iff.mpr hz

/-- For noncompact weakly locally compact Hausdorff `X`, `stoneCechToOnePoint X` is surjective. -/
theorem surjective_stoneCechToOnePoint [NoncompactSpace X] :
    Function.Surjective (stoneCechToOnePoint X) := fun p ↦ by
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨z, hz⟩ := nonempty_stoneCechRemainder_of_noncompact (X := X)
    exact ⟨z, stoneCechToOnePoint_of_mem_stoneCechRemainder hz⟩
  | coe x => exact ⟨stoneCechUnit x, stoneCechToOnePoint_stoneCechUnit x⟩

/-- For noncompact weakly locally compact Hausdorff `X`, `stoneCechToOnePoint X` is a quotient map.
-/
theorem isQuotientMap_stoneCechToOnePoint [NoncompactSpace X] :
    Topology.IsQuotientMap (stoneCechToOnePoint X) :=
  .of_surjective_continuous surjective_stoneCechToOnePoint (stoneCechToOnePoint X).continuous

section C0Extension
variable {E : Type*} [TopologicalSpace E]

/-- Canonical extension of `f : C₀(X, E)` to `C(StoneCech X, E)` via `OnePoint X`. -/
noncomputable def c0ToStoneCech [Zero E] (f : C₀(X, E)) : C(StoneCech X, E) :=
  (OnePoint.continuousMapMk f.toContinuousMap 0 (by
    rw [coclosedCompact_eq_cocompact]; exact zero_at_infty f)).comp (stoneCechToOnePoint X)

/-- Definitional unfolding of `c0ToStoneCech`. -/
theorem c0ToStoneCech_def [Zero E] (f : C₀(X, E)) :
    c0ToStoneCech f = (OnePoint.continuousMapMk f.toContinuousMap 0 (by
      rw [coclosedCompact_eq_cocompact]; exact zero_at_infty f)).comp (stoneCechToOnePoint X) :=
  (rfl)

/-- On `stoneCechUnit x`, `c0ToStoneCech f` agrees with `f x`. -/
@[simp] theorem c0ToStoneCech_stoneCechUnit [Zero E] (f : C₀(X, E)) (x : X) :
    c0ToStoneCech f (stoneCechUnit x) = f x := by
  change f.toOnePoint (stoneCechToOnePoint X (stoneCechUnit x)) = f x; simp

/-- On `stoneCechRemainder X`, `c0ToStoneCech f` vanishes identically. -/
@[simp] theorem c0ToStoneCech_of_mem_stoneCechRemainder [Zero E] (f : C₀(X, E)) {z : StoneCech X}
    (hz : z ∈ stoneCechRemainder X) : c0ToStoneCech f z = 0 := by
  change f.toOnePoint (stoneCechToOnePoint X z) = 0
  simp [stoneCechToOnePoint_of_mem_stoneCechRemainder hz]

@[simp] theorem c0ToStoneCech_zero [Zero E] : c0ToStoneCech (0 : C₀(X, E)) = 0 := by
  ext z; change (0 : C₀(X, E)).toOnePoint (stoneCechToOnePoint X z) = 0; simp

@[simp] theorem c0ToStoneCech_add [AddZeroClass E] [ContinuousAdd E] (f g : C₀(X, E)) :
    c0ToStoneCech (f + g) = c0ToStoneCech f + c0ToStoneCech g := by
  ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
  · obtain ⟨x, rfl⟩ := hz; simp
  · simp [hz]

@[simp] theorem c0ToStoneCech_smul {S : Type*} [Zero E] [SMulZeroClass S E]
    [ContinuousConstSMul S E] (s : S) (f : C₀(X, E)) :
    c0ToStoneCech (s • f) = s • c0ToStoneCech f := by
  ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
  · obtain ⟨x, rfl⟩ := hz; simp
  · simp [hz]

@[simp] theorem c0ToStoneCech_mul [MulZeroClass E] [ContinuousMul E] (f g : C₀(X, E)) :
    c0ToStoneCech (f * g) = c0ToStoneCech f * c0ToStoneCech g := by
  ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
  · obtain ⟨x, rfl⟩ := hz; simp
  · simp [hz]

@[simp] theorem c0ToStoneCech_star [AddMonoid E] [StarAddMonoid E] [ContinuousStar E]
    (f : C₀(X, E)) : c0ToStoneCech (star f) = star (c0ToStoneCech f) := by
  ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
  · obtain ⟨x, rfl⟩ := hz; simp
  · simp [hz]

/-- `c0ToStoneCech` is injective. -/
theorem c0ToStoneCech_injective [Zero E] :
    Function.Injective (c0ToStoneCech : C₀(X, E) → C(StoneCech X, E)) := fun f g h ↦ by
  ext x; simpa only [c0ToStoneCech_stoneCechUnit] using DFunLike.congr_fun h (stoneCechUnit x)

end C0Extension

/-- `c0ToStoneCech` is an isometry for any pseudometric codomain `E`. -/
theorem isometry_c0ToStoneCech {E : Type*} [PseudoMetricSpace E] [Zero E] :
    Isometry (c0ToStoneCech : C₀(X, E) → C(StoneCech X, E)) :=
  Isometry.of_dist_eq fun f g ↦ by
    have hf : c0ToStoneCech f = f.toOnePoint.comp (stoneCechToOnePoint X) := rfl
    have hg : c0ToStoneCech g = g.toOnePoint.comp (stoneCechToOnePoint X) := rfl
    refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun z ↦ ?_) ?_
    · rw [hf, hg]
      exact (ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint)
        (stoneCechToOnePoint X z)).trans
        (ZeroAtInftyContinuousMap.isometry_toOnePoint.dist_eq f g).le
    · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦ by
        simpa only [ZeroAtInftyContinuousMap.toBCF_apply, c0ToStoneCech_stoneCechUnit] using
          ContinuousMap.dist_apply_le_dist (f := c0ToStoneCech f) (g := c0ToStoneCech g)
            (stoneCechUnit x)

/-- `c0ToStoneCech` preserves the supremum norm. -/
@[simp] theorem norm_c0ToStoneCech {E : Type*} [SeminormedAddCommGroup E] (f : C₀(X, E)) :
    ‖c0ToStoneCech f‖ = ‖f‖ :=
  isometry_c0ToStoneCech.norm_map_of_map_zero c0ToStoneCech_zero f

end StoneCechMaps

/-- The ideal/set of continuous functions on `StoneCech X` vanishing on `stoneCechRemainder X`. -/
def stoneCechRemainderIdealSet (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] [Zero E] :
    Set C(StoneCech X, E) :=
  {g : C(StoneCech X, E) | ∀ z ∈ stoneCechRemainder X, g z = 0}

/-- Definitional unfolding of `stoneCechRemainderIdealSet`. -/
theorem stoneCechRemainderIdealSet_def (X E : Type*) [TopologicalSpace X] [TopologicalSpace E]
    [Zero E] :
    stoneCechRemainderIdealSet X E =
      {g : C(StoneCech X, E) | ∀ z ∈ stoneCechRemainder X, g z = 0} := (rfl)

/-- Membership characterization for `stoneCechRemainderIdealSet`. -/
@[simp] theorem mem_stoneCechRemainderIdealSet_iff {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Zero E] {g : C(StoneCech X, E)} :
    g ∈ stoneCechRemainderIdealSet X E ↔ ∀ z ∈ stoneCechRemainder X, g z = 0 := Iff.rfl

private lemma tendsto_cocompact_comp_stoneCechUnit_of_mem {X E : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] [TopologicalSpace E] [Zero E]
    {g : C(StoneCech X, E)} (hg : g ∈ stoneCechRemainderIdealSet X E) :
    Tendsto (fun x : X ↦ g (stoneCechUnit x)) (cocompact X) (𝓝 0) := by
  have : T35Space X := t35Space_of_weaklyLocallyCompact_t2
  rw [tendsto_nhds]; intro U hU h0U
  have hK₀_compact : IsCompact (g ⁻¹' U)ᶜ := (hU.preimage g.continuous).isClosed_compl.isCompact
  have hK₀_sub : (g ⁻¹' U)ᶜ ⊆ Set.range (stoneCechUnit : X → StoneCech X) := fun z hz ↦ by
    by_contra hnot; exact hz (by simpa only [Set.mem_preimage, hg z hnot] using h0U)
  have hK_compact : IsCompact (stoneCechUnit ⁻¹' (g ⁻¹' U)ᶜ) :=
    isEmbedding_stoneCechUnit.isCompact_iff.mpr
      ((Set.image_preimage_eq_iff.mpr hK₀_sub).symm ▸ hK₀_compact)
  refine mem_cocompact.mpr ⟨_, hK_compact, fun x hxK ↦ ?_⟩
  by_contra hnx; exact hxK hnx

/-- The image of `c0ToStoneCech` in `C(StoneCech X, E)` is `stoneCechRemainderIdealSet X E`. -/
theorem range_c0ToStoneCech {X E : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [T2Space X] [TopologicalSpace E] [Zero E] :
    Set.range (c0ToStoneCech : C₀(X, E) → C(StoneCech X, E)) = stoneCechRemainderIdealSet X E := by
  ext g; refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩ z hz; exact c0ToStoneCech_of_mem_stoneCechRemainder f hz
  · let f : C₀(X, E) :=
      { toFun := fun x ↦ g (stoneCechUnit x)
        continuous_toFun := g.continuous.comp continuous_stoneCechUnit
        zero_at_infty' := tendsto_cocompact_comp_stoneCechUnit_of_mem hg }
    refine ⟨f, ?_⟩
    ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
    · obtain ⟨x, rfl⟩ := hz; exact c0ToStoneCech_stoneCechUnit f x
    · exact (c0ToStoneCech_of_mem_stoneCechRemainder f hz).trans (hg z hz).symm

/-- **`C₀` embeds isometrically into the Stone--Čech remainder ideal**. -/
theorem c0_embedsIn_stoneCechRemainderIdeal {X E : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] [PseudoMetricSpace E] [Zero E] :
    Isometry (c0ToStoneCech : C₀(X, E) → C(StoneCech X, E)) ∧
      Set.range (c0ToStoneCech : C₀(X, E) → C(StoneCech X, E)) =
        stoneCechRemainderIdealSet X E :=
  ⟨isometry_c0ToStoneCech, range_c0ToStoneCech⟩

/-- `𝕜`-submodule of `C(StoneCech X, E)` of functions vanishing on `stoneCechRemainder X`. -/
def stoneCechRemainderSubmodule (𝕜 X E : Type*) [TopologicalSpace X] [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] : Submodule 𝕜 C(StoneCech X, E) where
  carrier := stoneCechRemainderIdealSet X E
  zero_mem' _ _ := rfl
  add_mem' ha hb z hz := by simp [ha z hz, hb z hz]
  smul_mem' c _ ha z hz := by simp [ha z hz]

/-- Membership in `stoneCechRemainderSubmodule` means vanishing on `stoneCechRemainder X`. -/
@[simp] theorem mem_stoneCechRemainderSubmodule_iff {𝕜 X E : Type*} [TopologicalSpace X]
    [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] {g : C(StoneCech X, E)} :
    g ∈ stoneCechRemainderSubmodule 𝕜 X E ↔ ∀ z ∈ stoneCechRemainder X, g z = 0 := Iff.rfl

/-- Underlying set of `stoneCechRemainderSubmodule`. -/
@[simp] theorem coe_stoneCechRemainderSubmodule (𝕜 X E : Type*) [TopologicalSpace X] [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] :
    (stoneCechRemainderSubmodule 𝕜 X E : Set C(StoneCech X, E)) =
      stoneCechRemainderIdealSet X E := (rfl)

/-- Linear isometry equivalence `C₀(X, E) ≃ₗᵢ[𝕜] stoneCechRemainderSubmodule 𝕜 X E`. -/
noncomputable def c0EquivStoneCechRemainderSubmodule (𝕜 X E : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] :
    C₀(X, E) ≃ₗᵢ[𝕜] stoneCechRemainderSubmodule 𝕜 X E where
  toFun f := ⟨c0ToStoneCech f, fun _ hz ↦ c0ToStoneCech_of_mem_stoneCechRemainder f hz⟩
  invFun g :=
    { toFun := fun x ↦ g.1 (stoneCechUnit x)
      continuous_toFun := g.1.continuous.comp continuous_stoneCechUnit
      zero_at_infty' := tendsto_cocompact_comp_stoneCechUnit_of_mem g.2 }
  left_inv f := by ext x; exact c0ToStoneCech_stoneCechUnit f x
  right_inv g := by
    ext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
    · obtain ⟨x, rfl⟩ := hz; exact c0ToStoneCech_stoneCechUnit _ x
    · exact (c0ToStoneCech_of_mem_stoneCechRemainder _ hz).trans (g.2 z hz).symm
  map_add' f₁ f₂ := Subtype.ext (c0ToStoneCech_add f₁ f₂)
  map_smul' c f := Subtype.ext (c0ToStoneCech_smul c f)
  norm_map' f := norm_c0ToStoneCech f

section C0EquivAPI
variable {𝕜 X E : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space X]
  [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- Coercing `c0EquivStoneCechRemainderSubmodule 𝕜 X E f` gives `c0ToStoneCech f`. -/
@[simp] theorem coe_c0EquivStoneCechRemainderSubmodule_apply (f : C₀(X, E)) :
    (c0EquivStoneCechRemainderSubmodule 𝕜 X E f : C(StoneCech X, E)) = c0ToStoneCech f := (rfl)

/-- Evaluating `(c0EquivStoneCechRemainderSubmodule 𝕜 X E).symm g` at `x` yields
`g.1 (stoneCechUnit x)`. -/
@[simp] theorem c0EquivStoneCechRemainderSubmodule_symm_apply
    (g : stoneCechRemainderSubmodule 𝕜 X E) (x : X) :
    (c0EquivStoneCechRemainderSubmodule 𝕜 X E).symm g x = g.1 (stoneCechUnit x) := (rfl)

end C0EquivAPI

/-- **One-point pullback characterization**: for noncompact weakly locally compact Hausdorff `X`,
pullbacks of `C(OnePoint X, E)` along `stoneCechToOnePoint X` are the functions in
`C(StoneCech X, E)` constant on `stoneCechRemainder X`. -/
theorem onePointPullback_range_eq_constOn_stoneCechRemainder (X E : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] [TopologicalSpace E] :
    Set.range (fun h : C(OnePoint X, E) ↦ h.comp (stoneCechToOnePoint X)) =
      {g : C(StoneCech X, E) | ∃ c : E, ∀ z ∈ stoneCechRemainder X, g z = c} := by
  ext g; refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩; refine ⟨h ∞, fun z hz ↦ ?_⟩
    simp only [ContinuousMap.comp_apply, stoneCechToOnePoint_of_mem_stoneCechRemainder hz]
  · rintro ⟨c, hc⟩
    let h₀ : OnePoint X → E := fun p ↦ p.elim c (fun x ↦ g (stoneCechUnit x))
    have hcomp : h₀ ∘ stoneCechToOnePoint X = g := by
      funext z; by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
      · obtain ⟨x, rfl⟩ := hz; simp [h₀]
      · simp [h₀, stoneCechToOnePoint_of_mem_stoneCechRemainder hz, hc z hz]
    have hcont : Continuous h₀ := by
      rw [(isQuotientMap_stoneCechToOnePoint (X := X)).continuous_iff, hcomp]; exact g.continuous
    exact ⟨⟨h₀, hcont⟩, by ext z; exact congrFun hcomp z⟩

end StoneCechRemainder

/-! ### 5. Proper quotients supported on closed discrete sets and Stone--Čech interoperability -/

section ProperQuotientBridge

/-- **Properness of finite-class quotients supported on closed discrete sets**. -/
theorem isProperMap_quotientMk_of_isSupportedOn_finite {X : Type*} [TopologicalSpace X]
    {s : Setoid X} {V : Set X} (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V)
    (hs : s.IsSupportedOn V) (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite) :
    IsProperMap (Quotient.mk s) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_quotient_mk',
    TopologicalSpace.isClosedMap_quotientMk_of_isSupportedOn hV_closed hV_disc hs, fun y ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
  by_cases hx₀ : x₀ ∈ V
  · let i₀ : Quotient (s.comap (Subtype.val : V → X)) := Quotient.mk _ ⟨x₀, hx₀⟩
    have hpre : Quotient.mk s ⁻¹' {Quotient.mk s x₀} =
        TopologicalSpace.quotientClassSet s V i₀ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff,
        TopologicalSpace.mem_quotientClassSet_iff]
      refine ⟨fun h ↦ ?_, fun ⟨_, hq⟩ ↦
        @Quotient.sound X s _ _ (@Quotient.exact _ (s.comap Subtype.val) _ _ hq)⟩
      by_cases hxx₀ : x = x₀
      · exact ⟨hxx₀ ▸ hx₀, by subst hxx₀; rfl⟩
      · have hxV : x ∈ V := (hs (@Quotient.exact _ s _ _ h) hxx₀).1
        exact ⟨hxV, @Quotient.sound _ (s.comap Subtype.val) ⟨x, hxV⟩ ⟨x₀, hx₀⟩
          (@Quotient.exact _ s _ _ h)⟩
    rw [hpre]; exact (hfin i₀).isCompact
  · have hpre : Quotient.mk s ⁻¹' {Quotient.mk s x₀} = {x₀} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [eq_comm, hs.mk_eq_mk_iff_of_notMem hx₀, eq_comm]
    rw [hpre]; exact isCompact_singleton

/-- A quotient of a weakly locally compact space by a proper quotient map inherits
`WeaklyLocallyCompactSpace` (theorem, not an instance). -/
theorem weaklyLocallyCompactSpace_quotient_of_isProperMap {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {s : Setoid X} (hq : IsProperMap (Quotient.mk s)) :
    WeaklyLocallyCompactSpace (Quotient s) :=
  hq.weaklyLocallyCompactSpace Quotient.mk_surjective

private lemma quotient_wlc_of_supported {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {s : Setoid X} {V : Set X} (hV_closed : IsClosed V)
    (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)
    (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite) :
    WeaklyLocallyCompactSpace (Quotient s) :=
  weaklyLocallyCompactSpace_quotient_of_isProperMap
    (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin)

section QuotientMapAPI
variable {X : Type*} [TopologicalSpace X] {s : Setoid X} {V : Set X} (hV_closed : IsClosed V)
  (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)
  (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite)

/-- The quotient map `Quotient.mk s` bundled as a `CocompactMap`. -/
def quotientCocompactMap : CocompactMap X (Quotient s) :=
  (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin).toCocompactMap

/-- Definitional unfolding of `quotientCocompactMap`. -/
theorem quotientCocompactMap_def :
    quotientCocompactMap hV_closed hV_disc hs hfin =
      (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin).toCocompactMap :=
  (rfl)

/-- Coercing `quotientCocompactMap` to a function recovers `Quotient.mk s`. -/
@[simp] theorem coe_quotientCocompactMap :
    (quotientCocompactMap hV_closed hV_disc hs hfin : X → Quotient s) = Quotient.mk s := (rfl)

/-- Pointwise evaluation of `quotientCocompactMap` equals `Quotient.mk s x`. -/
@[simp] theorem quotientCocompactMap_apply (x : X) :
    quotientCocompactMap hV_closed hV_disc hs hfin x = Quotient.mk s x := (rfl)

/-- Pulling back `f : C₀(Quotient s, E)` along `quotientCocompactMap` preserves its norm. -/
theorem norm_comp_quotientCocompactMap {E : Type*} [SeminormedAddCommGroup E]
    (f : C₀(Quotient s, E)) :
    ‖f.comp (quotientCocompactMap hV_closed hV_disc hs hfin)‖ = ‖f‖ :=
  ZeroAtInftyContinuousMap.norm_comp_of_surjective f Quotient.mk_surjective

end QuotientMapAPI

private lemma isClosed_subset_of_isClosed_discrete {X : Type*} [TopologicalSpace X] {V A : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hAV : A ⊆ V) : IsClosed A := by
  have hcl : IsClosed ((Subtype.val : V → X) '' ((Subtype.val : V → X) ⁻¹' A)) :=
    hV_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  rwa [Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hAV)] at hcl

/-- `TopologicalSpace.stoneCechQuotientMap s` preserves `stoneCechRemainder` when `s` is
supported on a closed discrete subset `V` with finite classes in `V`. -/
theorem stoneCechQuotientMap_mem_stoneCechRemainder_iff {X : Type*} [TopologicalSpace X]
    [T4Space X] {s : Setoid X} {V : Set X} (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V)
    (hs : s.IsSupportedOn V) (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite)
    {z : StoneCech X} :
    TopologicalSpace.stoneCechQuotientMap s z ∈ stoneCechRemainder (Quotient s) ↔
      z ∈ stoneCechRemainder X := by
  refine ⟨fun hz hzx ↦ ?_, fun hz hq ↦ ?_⟩
  · rcases hzx with ⟨x, rfl⟩
    exact hz ⟨Quotient.mk s x, (TopologicalSpace.stoneCechQuotientMap_stoneCechUnit s x).symm⟩
  · rcases hq with ⟨y, hy⟩; obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
    have hEq : TopologicalSpace.stoneCechQuotientMap s z =
        TopologicalSpace.stoneCechQuotientMap s (stoneCechUnit x₀) :=
      hy.symm.trans (TopologicalSpace.stoneCechQuotientMap_stoneCechUnit s x₀).symm
    rcases (TopologicalSpace.stoneCechQuotientMap_eq_iff hV_closed hV_disc hs).mp hEq with
      rfl | ⟨U, hzU, hx₀U⟩
    · exact hz ⟨x₀, rfl⟩
    · have hx₀V : x₀ ∈ V := by
        by_contra hnot
        have hdisj := TopologicalSpace.disjoint_closure_stoneCechUnit_image_of_disjoint
          (isClosed_singleton (x := x₀)) hV_closed (Set.disjoint_singleton_left.mpr hnot)
        exact Set.disjoint_left.mp hdisj (subset_closure ⟨x₀, rfl, rfl⟩)
          (TopologicalSpace.stoneCechQuotientClass_subset_closure s V U hx₀U)
      let i₀ : Quotient (s.comap (Subtype.val : V → X)) := Quotient.mk _ ⟨x₀, hx₀V⟩
      have hi₀_mem : ({i₀} : Set _) ∈ U := by
        by_contra hnot
        have hcompl : ({i₀}ᶜ : Set _) ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
        let Z : Set X := ⋃ i ∈ ({i₀}ᶜ : Set _), TopologicalSpace.quotientClassSet s V i
        have hZ_closed : IsClosed Z := isClosed_subset_of_isClosed_discrete hV_closed hV_disc
          (Set.iUnion₂_subset fun i _ ↦ TopologicalSpace.quotientClassSet_subset s V i)
        have hx₀Z : x₀ ∉ Z := by
          simp only [Z, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
            TopologicalSpace.mem_quotientClassSet_iff]
          rintro ⟨i, hi, _, hq⟩; exact hi hq.symm
        have hmem_cl := TopologicalSpace.mem_stoneCechQuotientClass_iff.mp hx₀U ({i₀}ᶜ) hcompl
        have himg : (⋃ i ∈ ({i₀}ᶜ : Set _),
            stoneCechUnit '' TopologicalSpace.quotientClassSet s V i) = stoneCechUnit '' Z := by
          simp only [Z, Set.image_iUnion]
        rw [himg] at hmem_cl
        have hdisj := TopologicalSpace.disjoint_closure_stoneCechUnit_image_of_disjoint
          (isClosed_singleton (x := x₀)) hZ_closed (Set.disjoint_singleton_left.mpr hx₀Z)
        exact Set.disjoint_left.mp hdisj (subset_closure ⟨x₀, rfl, rfl⟩) hmem_cl
      have hz_cl := TopologicalSpace.mem_stoneCechQuotientClass_iff.mp hzU {i₀} hi₀_mem
      have himg : (⋃ i ∈ ({i₀} : Set _),
          stoneCechUnit '' TopologicalSpace.quotientClassSet s V i) =
          stoneCechUnit '' TopologicalSpace.quotientClassSet s V i₀ := by simp
      rw [himg, ((hfin i₀).image stoneCechUnit).isClosed.closure_eq] at hz_cl
      exact hz (Set.image_subset_range _ _ hz_cl)

/-- Precomposing with `quotientCocompactMap` turns `c0ToStoneCech` into pullback along
`TopologicalSpace.stoneCechQuotientMap s`. -/
theorem c0ToStoneCech_comp_quotient {X E : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T4Space X] {s : Setoid X} {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)
    (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite) [TopologicalSpace E] [Zero E]
    (f : C₀(Quotient s, E)) (z : StoneCech X) :
    have : T4Space (Quotient s) :=
      TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
    have : WeaklyLocallyCompactSpace (Quotient s) :=
      weaklyLocallyCompactSpace_quotient_of_isProperMap
        (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin)
    c0ToStoneCech (f.comp (quotientCocompactMap hV_closed hV_disc hs hfin)) z =
      c0ToStoneCech f (TopologicalSpace.stoneCechQuotientMap s z) := by
  have := TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
  have := quotient_wlc_of_supported hV_closed hV_disc hs hfin
  by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
  · obtain ⟨x, rfl⟩ := hz; simp [TopologicalSpace.stoneCechQuotientMap_stoneCechUnit]
  · have hz' : TopologicalSpace.stoneCechQuotientMap s z ∈ stoneCechRemainder (Quotient s) :=
      (stoneCechQuotientMap_mem_stoneCechRemainder_iff hV_closed hV_disc hs hfin).mpr hz
    rw [c0ToStoneCech_of_mem_stoneCechRemainder _ hz]
    exact (c0ToStoneCech_of_mem_stoneCechRemainder f hz').symm

/-- **Proper quotient / Stone--Čech / `compLeft` interoperability**. -/
theorem properMap_compLeft_stoneCechQuotient {X 𝕜 E F : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T4Space X] {s : Setoid X} {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)
    (hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite) [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [SeminormedAddCommGroup F]
    [Module 𝕜 F] [ContinuousConstSMul 𝕜 F] (u : E →L[𝕜] F) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖)
    (f : C₀(Quotient s, E)) :
    have : T4Space (Quotient s) :=
      TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
    have : WeaklyLocallyCompactSpace (Quotient s) :=
      weaklyLocallyCompactSpace_quotient_of_isProperMap
        (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin)
    let q : CocompactMap X (Quotient s) :=
      (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin).toCocompactMap
    (ZeroAtInftyContinuousMap.compLeft u hu f).comp q =
        ZeroAtInftyContinuousMap.compLeft u hu (f.comp q) ∧
      (∀ z : StoneCech X,
        c0ToStoneCech ((ZeroAtInftyContinuousMap.compLeft u hu f).comp q) z =
          u (c0ToStoneCech f (TopologicalSpace.stoneCechQuotientMap s z))) ∧
      (∀ (U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))) (z₁ z₂ : StoneCech X),
        z₁ ∈ TopologicalSpace.stoneCechQuotientClass s V U →
        z₂ ∈ TopologicalSpace.stoneCechQuotientClass s V U →
        c0ToStoneCech (f.comp q) z₁ = c0ToStoneCech (f.comp q) z₂) := by
  have := TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
  have := quotient_wlc_of_supported hV_closed hV_disc hs hfin
  let q : CocompactMap X (Quotient s) :=
    (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin).toCocompactMap
  refine ⟨?_, fun z ↦ ?_, fun U z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · ext x; simp [ZeroAtInftyContinuousMap.compLeft_apply]
  · by_cases hz : z ∈ Set.range (stoneCechUnit : X → StoneCech X)
    · obtain ⟨x, rfl⟩ := hz
      simp [TopologicalSpace.stoneCechQuotientMap_stoneCechUnit,
        ZeroAtInftyContinuousMap.compLeft_apply]
    · have hz' : TopologicalSpace.stoneCechQuotientMap s z ∈ stoneCechRemainder (Quotient s) :=
        (stoneCechQuotientMap_mem_stoneCechRemainder_iff hV_closed hV_disc hs hfin).mpr hz
      rw [c0ToStoneCech_of_mem_stoneCechRemainder _ hz,
        c0ToStoneCech_of_mem_stoneCechRemainder f hz', map_zero]
  · have hmap : TopologicalSpace.stoneCechQuotientMap s z₁ =
        TopologicalSpace.stoneCechQuotientMap s z₂ :=
      (TopologicalSpace.stoneCechQuotientMap_eq_iff hV_closed hV_disc hs).mpr (Or.inr ⟨U, hz₁, hz₂⟩)
    change c0ToStoneCech (f.comp (quotientCocompactMap hV_closed hV_disc hs hfin)) z₁ =
      c0ToStoneCech (f.comp (quotientCocompactMap hV_closed hV_disc hs hfin)) z₂
    rw [c0ToStoneCech_comp_quotient hV_closed hV_disc hs hfin f z₁,
      c0ToStoneCech_comp_quotient hV_closed hV_disc hs hfin f z₂, hmap]

end ProperQuotientBridge

/-! ### 6. Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℕ`: point evaluation at `0` on `C₀(ℕ, ℝ)` has operator norm `1`. -/
theorem evalCLM_opNorm_eq_one_nat :
    ‖(ZeroAtInftyContinuousMap.evalCLM ℝ (0 : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ)‖ = 1 :=
  opNorm_evalCLM_eq_one_of_discrete (0 : ℕ)

/-- Non-vacuity witness on `ℕ`: `n ↦ (n + 1)⁻¹` lies outside `discreteSingleSpan ℝ ℕ ℝ`. -/
theorem exists_notMem_discreteSingleSpan_nat :
    ∃ f : C₀(ℕ, ℝ), f ∉ discreteSingleSpan ℝ ℕ ℝ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ s : Finset ℕ, ‖f - ∑ i ∈ s, ZeroAtInftyContinuousMap.single i (f i)‖ < ε := by
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
  let f : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete _ htend
  refine ⟨f, fun hf ↦ ?_, fun _ hε ↦ exists_finset_norm_sub_sum_single_lt f hε⟩
  have hfin := mem_discreteSingleSpan_iff_finite_support.mp hf
  have huniv : Function.support f = Set.univ := by ext n; simp [f, Nat.cast_add_one_ne_zero]
  exact Set.infinite_univ (huniv ▸ hfin)

/-- Non-vacuity witness on `Fin 2` over `ℚ_[2]` for `matrixToZeroAtInftyCLM_linearIsometryEquiv`. -/
theorem matrixToZeroAtInftyCLM_padic_fin_two_witness :
    open scoped Matrix.Norms.Elementwise in
    ∃ (𝕜 : Type) (_ : NontriviallyNormedField 𝕜) (_ : IsUltrametricDist 𝕜) (_ : CompleteSpace 𝕜)
      (A : Matrix (Fin 2) (Fin 2) 𝕜),
      A ≠ 0 ∧ ‖matrixToZeroAtInftyCLM_linearIsometryEquiv (Fin 2) (Fin 2) 𝕜 A‖ = ‖A‖ ∧
        (matrixToZeroAtInftyCLM_linearIsometryEquiv (Fin 2) (Fin 2) 𝕜).symm
          (matrixToZeroAtInftyCLM_linearIsometryEquiv (Fin 2) (Fin 2) 𝕜 A) = A := by
  open scoped Matrix.Norms.Elementwise in
  let A : Matrix (Fin 2) (Fin 2) ℚ_[2] := Matrix.of ![![1, 2], ![0, 4]]
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, A, ?_,
    (matrixToZeroAtInftyCLM_linearIsometryEquiv (Fin 2) (Fin 2) ℚ_[2]).norm_map A,
    (matrixToZeroAtInftyCLM_linearIsometryEquiv (Fin 2) (Fin 2) ℚ_[2]).left_inv A⟩
  intro h0; have h00 : A 0 0 = 0 := congrFun (congrFun h0 0) 0; simp [A] at h00

/-- Sharpness witness on `Fin 2` over `ℝ` for the elementwise/`L∞`-operator norm equivalence. -/
theorem linftyOpNorm_eq_card_mul_elementwise_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧
      (open scoped Matrix.Norms.Elementwise in ‖A‖) = 1 ∧
      (open scoped Matrix.Norms.Operator in ‖A‖) =
        (Fintype.card (Fin 2) : ℝ) * (open scoped Matrix.Norms.Elementwise in ‖A‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have h1 : (open scoped Matrix.Norms.Elementwise in ‖A‖) = 1 := by
    open scoped Matrix.Norms.Elementwise in
    rw [Matrix.norm_eq_sup_sup_nnNorm]; simp [A, Finset.sup_const Finset.univ_nonempty]
  have h2 : (open scoped Matrix.Norms.Operator in ‖A‖) = 2 := by
    open scoped Matrix.Norms.Operator in
    rw [Matrix.linfty_opNorm_def]; simp [A, Finset.sup_const Finset.univ_nonempty]
  refine ⟨A, fun h0 ↦ one_ne_zero (congrFun (congrFun h0 0) 0), h1, ?_⟩
  rw [h1, h2]; norm_num

/-- Non-vacuity witness on `Fin 2` and `ℝ` for `matrixC0StarAlgEquiv` and
`matrixC0LinearIsometryEquiv`. -/
theorem matrixC0_fin_two_real_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) C₀(ℝ, ℝ), M ≠ 0 ∧
      (open scoped Matrix.Norms.Elementwise MatrixElementwiseNorm in
        ‖matrixC0LinearIsometryEquiv (Fin 2) (Fin 2) ℝ ℝ ℝ M‖ = ‖M‖) ∧
      (matrixC0StarAlgEquiv (Fin 2) ℝ ℝ ℝ (M * M) : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) =
        matrixC0StarAlgEquiv (Fin 2) ℝ ℝ ℝ M * matrixC0StarAlgEquiv (Fin 2) ℝ ℝ ℝ M := by
  let f := ZeroAtInftyContinuousMap.invOneAddSq
  let M : Matrix (Fin 2) (Fin 2) C₀(ℝ, ℝ) := Matrix.of ![![f, 0], ![0, 0]]
  refine ⟨M, ?_, ?_, map_mul (matrixC0StarAlgEquiv (Fin 2) ℝ ℝ ℝ) M M⟩
  · intro h0
    have h00 : M 0 0 (0 : ℝ) = 0 := congrArg (fun g : C₀(ℝ, ℝ) ↦ g 0) (congrFun (congrFun h0 0) 0)
    have hf0 : f 0 = 1 := by simp [f, ZeroAtInftyContinuousMap.invOneAddSq_apply]
    exact one_ne_zero (hf0.symm.trans h00)
  · open scoped Matrix.Norms.Elementwise MatrixElementwiseNorm in
    exact (matrixC0LinearIsometryEquiv (Fin 2) (Fin 2) ℝ ℝ ℝ).norm_map M

/-- Non-vacuity witness on `ℝ` for `c0_embedsIn_stoneCechRemainderIdeal` and
`onePointPullback_range_eq_constOn_stoneCechRemainder`. -/
theorem c0ToStoneCech_real_witness :
    ∃ f : C₀(ℝ, ℝ), (stoneCechRemainder ℝ).Nonempty ∧
      c0ToStoneCech f (stoneCechUnit (0 : ℝ)) = 1 ∧
      (∀ z ∈ stoneCechRemainder ℝ, c0ToStoneCech f z = 0) ∧
      (ContinuousMap.const (StoneCech ℝ) (1 : ℝ) - c0ToStoneCech f) ∈
        Set.range (fun h : C(OnePoint ℝ, ℝ) ↦ h.comp (stoneCechToOnePoint ℝ)) := by
  let f := ZeroAtInftyContinuousMap.invOneAddSq
  refine ⟨f, nonempty_stoneCechRemainder_of_noncompact (X := ℝ), ?_, ?_, ?_⟩
  · simp [f, ZeroAtInftyContinuousMap.invOneAddSq_apply]
  · intro z hz; exact c0ToStoneCech_of_mem_stoneCechRemainder f hz
  · rw [onePointPullback_range_eq_constOn_stoneCechRemainder]
    exact ⟨1, fun z hz ↦ by simp [c0ToStoneCech_of_mem_stoneCechRemainder f hz]⟩

/-- Concrete witness on `collapseSetoid {0, 1}` over `ℕ` demonstrating
`isProperMap_quotientMk_of_isSupportedOn_finite`,
`weaklyLocallyCompactSpace_quotient_of_isProperMap`, and `properMap_compLeft_stoneCechQuotient`. -/
theorem properMap_compLeft_stoneCechQuotient_collapseNat_witness :
    let V : Set ℕ := {0, 1}
    let s : Setoid ℕ := TopologicalSpace.collapseSetoid V
    let hV_closed : IsClosed V := isClosed_discrete V
    let hV_disc : DiscreteTopology V := inferInstance
    let hs : s.IsSupportedOn V := TopologicalSpace.isSupportedOn_collapseSetoid V
    let hfin : ∀ i, (TopologicalSpace.quotientClassSet s V i).Finite := fun i ↦
      ({0, 1} : Set ℕ).toFinite.subset (TopologicalSpace.quotientClassSet_subset s V i)
    Quotient.mk s 0 = Quotient.mk s 1 ∧ Quotient.mk s 0 ≠ Quotient.mk s 2 ∧
      IsProperMap (Quotient.mk s) ∧ WeaklyLocallyCompactSpace (Quotient s) ∧
      ∃ (u : ℝ →L[ℝ] ℝ) (hu : ∃ C, ∀ e, ‖u e‖ ≤ C * ‖e‖) (f : C₀(Quotient s, ℝ)),
        have : T4Space (Quotient s) :=
          TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
        have : WeaklyLocallyCompactSpace (Quotient s) :=
          weaklyLocallyCompactSpace_quotient_of_isProperMap
            (isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin)
        let q : CocompactMap ℕ (Quotient s) :=
          (isProperMap_quotientMk_of_isSupportedOn_finite
            hV_closed hV_disc hs hfin).toCocompactMap
        c0ToStoneCech (f.comp q) (stoneCechUnit 0) = 1 ∧
          c0ToStoneCech (f.comp q) (stoneCechUnit 1) = 1 ∧
          c0ToStoneCech ((ZeroAtInftyContinuousMap.compLeft u hu f).comp q)
            (stoneCechUnit 0) = 2 := by
  intro V s hV_closed hV_disc hs hfin
  have h01 : Quotient.mk s 0 = Quotient.mk s 1 :=
    Quotient.sound (Or.inr ⟨by simp [V], by simp [V]⟩)
  have h02 : Quotient.mk s 0 ≠ Quotient.mk s 2 := fun h ↦ by
    rcases (TopologicalSpace.collapseSetoid_iff).mp (Quotient.exact h) with heq | ⟨_, h2⟩
    · exact absurd heq (by decide)
    · simp [V] at h2
  have hprop := isProperMap_quotientMk_of_isSupportedOn_finite hV_closed hV_disc hs hfin
  have hwlc := weaklyLocallyCompactSpace_quotient_of_isProperMap hprop
  have hT4 := TopologicalSpace.t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
  have hdiscQ : DiscreteTopology (Quotient s) :=
    discreteTopology_iff_forall_isOpen.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  let gNat : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else ((n + 1 : ℕ) : ℝ)⁻¹
  have hg_resp : ∀ a b : ℕ, s a b → gNat a = gNat b := fun a b hab ↦ by
    rcases (TopologicalSpace.collapseSetoid_iff).mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · have ha1 : a ≤ 1 := by rcases ha with rfl | rfl <;> decide
      have hb1 : b ≤ 1 := by rcases hb with rfl | rfl <;> decide
      simp [gNat, ha1, hb1]
  let gQ : Quotient s → ℝ := Quotient.lift gNat hg_resp
  have hgQ_tend : Tendsto gQ cofinite (𝓝 0) := fun U hU ↦ eventually_cofinite.2 <| by
    have htend : Tendsto gNat cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      have h0 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
      exact h0.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
        have hn1 : ¬ n ≤ 1 := by omega
        simp [gNat, hn1])
    refine ((eventually_cofinite.1 (htend hU)).image (Quotient.mk s)).subset fun y hy ↦ ?_
    obtain ⟨n, rfl⟩ := Quotient.exists_rep y; exact ⟨n, hy, rfl⟩
  let f : C₀(Quotient s, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete gQ hgQ_tend
  let u : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hu : ∃ C, ∀ e : ℝ, ‖u e‖ ≤ C * ‖e‖ := ⟨2, fun e ↦ by
    simp only [u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    norm_num⟩
  refine ⟨h01, h02, hprop, hwlc, u, hu, f, ?_⟩
  have hmain := properMap_compLeft_stoneCechQuotient hV_closed hV_disc hs hfin u hu f
  have hf0 : f (Quotient.mk s 0) = 1 := by simp [f, gQ, gNat]
  have hf1 : f (Quotient.mk s 1) = 1 := by simp [f, gQ, gNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [c0ToStoneCech_stoneCechUnit, ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun,
      Function.comp_apply, IsProperMap.toCocompactMap_apply, hf0]
  · rw [c0ToStoneCech_stoneCechUnit, ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun,
      Function.comp_apply, IsProperMap.toCocompactMap_apply, hf1]
  · rw [hmain.2.1 (stoneCechUnit 0), TopologicalSpace.stoneCechQuotientMap_stoneCechUnit,
      c0ToStoneCech_stoneCechUnit, hf0]
    norm_num [u]

end Witnesses

end Topology.ZeroAtInftyStoneCechInterop
