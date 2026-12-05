/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.Normed.Operator.LinearPMap.RelativeBound

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FinCases

/-!
# Operator Graph Domains, Automatic Relative Boundedness, and Complex Polarization

Theory of the Euclidean $L^2$ graph norm on domains of unbounded partial linear operators
`LinearPMap.GraphDomain`, characterizing operator closedness via completeness of the graph domain,
establishing closed-graph automatic relative boundedness for closable operators whose domain
contains that of a closed operator, extending the Hellinger–Toeplitz theorem to everywhere-defined
formally self-adjoint partial linear maps, proving complex polarization symmetry for operators with
real quadratic form on complex inner product spaces (together with a two-dimensional real
sharpness counterexample), and proving bounded invertibility at zero for strictly lower-bounded
self-adjoint operators.

## Main declarations

* `LinearPMap.GraphDomain`, `LinearPMap.GraphDomain.toGraphProdLp`,
  `LinearPMap.GraphDomain.norm_sq_eq`, `LinearPMap.GraphDomain.norm_eq_sqrt`,
  `LinearPMap.GraphDomain.norm_le_add_norm`, `LinearPMap.GraphDomain.add_norm_le_sqrt_two_mul_norm`:
  the Euclidean $L^2$ graph-normed domain of `T : E →ₗ.[𝕜] F` and its norm equivalence with
  `x ↦ ‖x‖ + ‖T x‖`.
* `LinearPMap.IsClosed.completeSpace_graphDomain`,
  `LinearPMap.isClosed_of_completeSpace_graphDomain`,
  `LinearPMap.isClosed_iff_completeSpace_graphDomain`: characterization of closed unbounded
  operators via Banach/Hilbert completeness of `T.GraphDomain`.
* `LinearPMap.IsClosable.continuous_graphDomainMap_of_isClosed`,
  `LinearPMap.IsClosable.exists_isRelativelyBounded_of_isClosed`,
  `IsSelfAdjoint.exists_isRelativelyBounded_of_isFormalAdjoint`: closed-graph relative boundedness
  criterion when `A.domain ≤ B.domain`.
* `LinearPMap.IsFormalAdjoint.continuous_of_domain_eq_top`,
  `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_domain_eq_top`: Hellinger–Toeplitz theorem for
  everywhere-defined symmetric partial linear maps.
* `LinearPMap.isFormalAdjoint_of_im_inner_eq_zero`,
  `LinearPMap.HasRealLowerBound`, `LinearPMap.hasRealLowerBound_iff`,
  `LinearPMap.HasRealLowerBound.isFormalAdjoint`,
  `LinearPMap.exists_isNonnegative_not_isFormalAdjoint_real`: symmetry from real expectation values
  over `ℂ` and failure over `ℝ`.
* `LinearPMap.HasLowerBound.norm_le_norm_apply`,
  `LinearPMap.HasLowerBound.zero_mem_resolventSet`,
  `LinearPMap.HasLowerBound.norm_resolvent_zero_le`: invertibility at `0` and `γ⁻¹` inverse-norm
  bound for self-adjoint operators bounded below by `γ > 0`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Sections III.5 and VIII.1–VIII.2.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter IV, §1.1, and
  Chapter V, §4.1.
* H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators*, Springer (1987),
  Proposition 1.3.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap
open TauCeti

namespace LinearPMap

/-! ### Euclidean $L^2$ graph domain and graph norm -/

section GraphDomainNormed

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The domain of a partial linear map `T : E →ₗ.[𝕜] F` equipped with the Euclidean $L^2$ graph
norm `‖x‖_T = √(‖x‖ ^ 2 + ‖T x‖ ^ 2)`. -/
@[ext]
structure GraphDomain (T : E →ₗ.[𝕜] F) where
  /-- The underlying vector in `T.domain`. -/
  val : T.domain

namespace GraphDomain

variable {T : E →ₗ.[𝕜] F}

/-- Coercion from `T.GraphDomain` to the ambient domain space `E`. -/
def toAmbient (x : T.GraphDomain) : E := x.val

@[simp]
theorem toAmbient_mk (x : T.domain) : (⟨x⟩ : T.GraphDomain).toAmbient = (x : E) := (rfl)

/-- The graph pair `(x, T x)` in the $L^2$ product `WithLp 2 (E × F)`. -/
def toProdLp (x : T.GraphDomain) : WithLp 2 (E × F) :=
  WithLp.toLp 2 ((x.val : E), T x.val)

@[simp]
theorem toProdLp_fst (x : T.GraphDomain) : (x.toProdLp).fst = (x.val : E) := (rfl)

@[simp]
theorem toProdLp_snd (x : T.GraphDomain) : (x.toProdLp).snd = T x.val := (rfl)

theorem toProdLp_injective : Function.Injective (toProdLp (T := T)) := by
  intro x y h
  have h1 : (x.val : E) = (y.val : E) := congrArg WithLp.fst h
  exact GraphDomain.ext (Subtype.ext h1)

instance instZero : Zero T.GraphDomain := ⟨⟨0⟩⟩

instance instAdd : Add T.GraphDomain := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg : Neg T.GraphDomain := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub : Sub T.GraphDomain := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMulNat : SMul ℕ T.GraphDomain := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMulInt : SMul ℤ T.GraphDomain := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMul : SMul 𝕜 T.GraphDomain := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp] theorem val_zero : (0 : T.GraphDomain).val = 0 := (rfl)

@[simp] theorem val_add (x y : T.GraphDomain) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : T.GraphDomain) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : T.GraphDomain) : (x - y).val = x.val - y.val := (rfl)

@[simp] theorem val_smul (c : 𝕜) (x : T.GraphDomain) : (c • x).val = c • x.val := (rfl)

@[simp]
theorem toProdLp_zero : (0 : T.GraphDomain).toProdLp = 0 := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [toProdLp]

@[simp]
theorem toProdLp_add (x y : T.GraphDomain) :
    (x + y).toProdLp = x.toProdLp + y.toProdLp := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [toProdLp, map_add]

@[simp]
theorem toProdLp_neg (x : T.GraphDomain) : (-x).toProdLp = -x.toProdLp := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [toProdLp, map_neg]

@[simp]
theorem toProdLp_sub (x y : T.GraphDomain) :
    (x - y).toProdLp = x.toProdLp - y.toProdLp := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [toProdLp, map_sub]

@[simp]
theorem toProdLp_smul (c : 𝕜) (x : T.GraphDomain) :
    (c • x).toProdLp = c • x.toProdLp := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [toProdLp, map_smul]

/-- `T.GraphDomain` is an additive commutative group. -/
instance instAddCommGroup : AddCommGroup T.GraphDomain :=
  Function.Injective.addCommGroup
    (fun x : T.GraphDomain ↦ x.val) (fun _ _ h ↦ GraphDomain.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `T.GraphDomain` is a `𝕜`-module. -/
instance instModule : Module 𝕜 T.GraphDomain :=
  Function.Injective.module 𝕜
    ⟨⟨fun x : T.GraphDomain ↦ x.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ GraphDomain.ext h) (fun _ _ ↦ rfl)

/-- Normed group structure induced via `toProdLp` into `WithLp 2 (E × F)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup T.GraphDomain :=
  NormedAddCommGroup.induced T.GraphDomain (WithLp 2 (E × F))
    ({ toFun := toProdLp
       map_zero' := toProdLp_zero
       map_add' := toProdLp_add } : T.GraphDomain →+ WithLp 2 (E × F))
    toProdLp_injective

theorem norm_eq_toProdLp (x : T.GraphDomain) : ‖x‖ = ‖x.toProdLp‖ := (rfl)

/-- Normed `𝕜`-space structure on `T.GraphDomain`. -/
instance instNormedSpace : NormedSpace 𝕜 T.GraphDomain where
  norm_smul_le c x := by
    rw [norm_eq_toProdLp, norm_eq_toProdLp, toProdLp_smul, norm_smul]

/-- The squared graph norm equals `‖x‖ ^ 2 + ‖T x‖ ^ 2`. -/
theorem norm_sq_eq (x : T.GraphDomain) :
    ‖x‖ ^ 2 = ‖(x.val : E)‖ ^ 2 + ‖T x.val‖ ^ 2 := by
  simpa [norm_eq_toProdLp, toProdLp_fst, toProdLp_snd] using
    WithLp.prod_norm_sq_eq_of_L2 x.toProdLp

/-- Explicit formula `‖x‖ = √(‖x‖ ^ 2 + ‖T x‖ ^ 2)` for the Euclidean graph norm. -/
theorem norm_eq_sqrt (x : T.GraphDomain) :
    ‖x‖ = Real.sqrt (‖(x.val : E)‖ ^ 2 + ‖T x.val‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq]

/-- The ambient norm is bounded by the graph norm. -/
theorem norm_val_le (x : T.GraphDomain) : ‖(x.val : E)‖ ≤ ‖x‖ := by
  rw [norm_eq_sqrt]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg ‖T x.val‖]

/-- The operator output norm `‖T x‖` is bounded by the graph norm. -/
theorem norm_apply_le (x : T.GraphDomain) : ‖T x.val‖ ≤ ‖x‖ := by
  rw [norm_eq_sqrt]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg ‖(x.val : E)‖]

/-- Lower half of the graph-norm equivalence `‖x‖_T ≤ ‖x‖ + ‖T x‖`. -/
theorem norm_le_add_norm (x : T.GraphDomain) :
    ‖x‖ ≤ ‖(x.val : E)‖ + ‖T x.val‖ := by
  have hnonneg : 0 ≤ ‖(x.val : E)‖ + ‖T x.val‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [norm_eq_sqrt]
  refine Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
  have hmul : 0 ≤ 2 * (‖(x.val : E)‖ * ‖T x.val‖) := by positivity
  nlinarith

/-- Upper half of the graph-norm equivalence `‖x‖ + ‖T x‖ ≤ √2 * ‖x‖_T`. -/
theorem add_norm_le_sqrt_two_mul_norm (x : T.GraphDomain) :
    ‖(x.val : E)‖ + ‖T x.val‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have hsq : (‖(x.val : E)‖ + ‖T x.val‖) ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_eq]
    nlinarith [sq_nonneg (‖(x.val : E)‖ - ‖T x.val‖)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Continuous linear inclusion `T.GraphDomain →L[𝕜] E`. -/
def fstCLM (T : E →ₗ.[𝕜] F) : T.GraphDomain →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x : T.GraphDomain ↦ (x.val : E)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x : T.GraphDomain ↦ by simpa using norm_val_le x)

@[simp]
theorem fstCLM_apply (x : T.GraphDomain) : fstCLM T x = (x.val : E) := (rfl)

/-- The operator `T` becomes a continuous linear map on its `GraphDomain` with norm `≤ 1`. -/
def applyCLM (T : E →ₗ.[𝕜] F) : T.GraphDomain →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun x : T.GraphDomain ↦ T x.val
      map_add' := fun (x y : T.GraphDomain) ↦ T.map_add x.val y.val
      map_smul' := fun c (x : T.GraphDomain) ↦ T.map_smul c x.val }
    1 (fun x : T.GraphDomain ↦ by simpa using norm_apply_le x)

@[simp]
theorem applyCLM_apply (x : T.GraphDomain) : applyCLM T x = T x.val := (rfl)

/-- The graph of `T` transported as a `𝕜`-submodule of `WithLp 2 (E × F)`. -/
def graphSubmoduleLp (T : E →ₗ.[𝕜] F) : Submodule 𝕜 (WithLp 2 (E × F)) :=
  T.graph.comap (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap

@[simp]
theorem mem_graphSubmoduleLp_iff {T : E →ₗ.[𝕜] F} {p : WithLp 2 (E × F)} :
    p ∈ graphSubmoduleLp T ↔ (p.fst, p.snd) ∈ T.graph := Iff.rfl

/-- Linear isometric equivalence between `T.GraphDomain` and the graph submodule inside
`WithLp 2 (E × F)`. -/
def toGraphProdLp (T : E →ₗ.[𝕜] F) : T.GraphDomain ≃ₗᵢ[𝕜] graphSubmoduleLp T where
  toFun x := ⟨x.toProdLp, (T.image_iff x.val.2).mp rfl⟩
  invFun p := ⟨⟨p.1.fst, T.mem_domain_of_mem_graph p.2⟩⟩
  left_inv x := GraphDomain.ext (Subtype.ext rfl)
  right_inv p := by
    rcases p with ⟨p, hp⟩
    have hx : p.fst ∈ T.domain := T.mem_domain_of_mem_graph hp
    have hy : p.snd = T ⟨p.fst, hx⟩ := (T.image_iff hx).mpr hp
    apply Subtype.ext
    exact WithLp.ofLp_injective 2 (Prod.ext rfl hy.symm)
  map_add' x y := Subtype.ext (toProdLp_add x y)
  map_smul' c x := Subtype.ext (toProdLp_smul c x)
  norm_map' _ := rfl

@[simp]
theorem coe_toGraphProdLp (x : T.GraphDomain) :
    ((toGraphProdLp T x : graphSubmoduleLp T) : WithLp 2 (E × F)) = x.toProdLp := (rfl)

end GraphDomain

/-! ### Completeness of `GraphDomain` vs. operator closedness -/

theorem isClosed_graphSubmoduleLp_iff (T : E →ₗ.[𝕜] F) :
    _root_.IsClosed (GraphDomain.graphSubmoduleLp T : Set (WithLp 2 (E × F))) ↔ T.IsClosed := by
  have hpre : (GraphDomain.graphSubmoduleLp T : Set (WithLp 2 (E × F))) =
      (WithLp.homeomorphProd 2 E F) ⁻¹' (T.graph : Set (E × F)) := by
    ext p
    simp [GraphDomain.mem_graphSubmoduleLp_iff, ← Homeomorph.coe_toEquiv]
  rw [hpre, (WithLp.homeomorphProd 2 E F).isClosed_preimage, LinearPMap.IsClosed]

/-- If `T` is closed on complete normed spaces `E` and `F`, then `T.GraphDomain` is complete. -/
theorem IsClosed.completeSpace_graphDomain [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (hT : T.IsClosed) : CompleteSpace T.GraphDomain := by
  have hcl : _root_.IsClosed (GraphDomain.graphSubmoduleLp T : Set (WithLp 2 (E × F))) :=
    (isClosed_graphSubmoduleLp_iff T).mpr hT
  have : CompleteSpace (GraphDomain.graphSubmoduleLp T) := hcl.completeSpace_coe
  exact (GraphDomain.toGraphProdLp T).toIsometryEquiv.completeSpace

/-- If `T.GraphDomain` is complete, then `T` is a closed operator. -/
theorem isClosed_of_completeSpace_graphDomain {T : E →ₗ.[𝕜] F}
    (hcomp : CompleteSpace T.GraphDomain) : T.IsClosed := by
  have : CompleteSpace T.GraphDomain := hcomp
  have hsub : CompleteSpace (GraphDomain.graphSubmoduleLp T) :=
    (GraphDomain.toGraphProdLp T).symm.toIsometryEquiv.completeSpace
  have hcl : _root_.IsClosed (GraphDomain.graphSubmoduleLp T : Set (WithLp 2 (E × F))) :=
    IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp hsub)
  exact (isClosed_graphSubmoduleLp_iff T).mp hcl

/-- An unbounded operator between Banach spaces is closed if and only if its graph-normed domain
`T.GraphDomain` is a Banach space. -/
theorem isClosed_iff_completeSpace_graphDomain [CompleteSpace E] [CompleteSpace F]
    (T : E →ₗ.[𝕜] F) : T.IsClosed ↔ CompleteSpace T.GraphDomain :=
  ⟨IsClosed.completeSpace_graphDomain, isClosed_of_completeSpace_graphDomain⟩

end GraphDomainNormed

section GraphDomainHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace GraphDomain

/-- Inner product space structure on `T.GraphDomain` when `E` and `F` are inner product spaces,
making `‖x‖ ^ 2 = ‖x‖ ^ 2 + ‖T x‖ ^ 2` come from `⟪x, y⟫ + ⟪T x, T y⟫`. -/
instance instInnerProductSpace (T : E →ₗ.[𝕜] F) : InnerProductSpace 𝕜 T.GraphDomain where
  inner x y := ⟪(x.val : E), (y.val : E)⟫_𝕜 + ⟪T x.val, T y.val⟫_𝕜
  norm_sq_eq_re_inner x := by
    rw [norm_sq_eq, _root_.map_add RCLike.re, norm_sq_eq_re_inner (𝕜 := 𝕜),
      norm_sq_eq_re_inner (𝕜 := 𝕜)]
  conj_inner_symm x y := by
    rw [_root_.map_add (starRingEnd 𝕜), inner_conj_symm, inner_conj_symm]
  add_left x y z := by
    simp only [val_add, Submodule.coe_add, map_add, inner_add_left]
    ring
  smul_left x y c := by
    simp only [val_smul, Submodule.coe_smul_of_tower, map_smul, inner_smul_left]
    ring

@[simp]
theorem inner_eq {T : E →ₗ.[𝕜] F} (x y : T.GraphDomain) :
    ⟪x, y⟫_𝕜 = ⟪(x.val : E), (y.val : E)⟫_𝕜 + ⟪T x.val, T y.val⟫_𝕜 := (rfl)

end GraphDomain

end GraphDomainHilbert

/-! ### Closed-graph automatic relative boundedness -/

section AutomaticRelativeBound

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Restriction of `B : E →ₗ.[𝕜] G` to the `GraphDomain` of `A : E →ₗ.[𝕜] F` when
`A.domain ≤ B.domain`. -/
def graphDomainMap {A : E →ₗ.[𝕜] F} {B : E →ₗ.[𝕜] G} (hAB : A.domain ≤ B.domain) :
    A.GraphDomain →ₗ[𝕜] G where
  toFun x := B ⟨(x.val : E), hAB x.val.2⟩
  map_add' x y := B.map_add ⟨(x.val : E), hAB x.val.2⟩ ⟨(y.val : E), hAB y.val.2⟩
  map_smul' c x := B.map_smul c ⟨(x.val : E), hAB x.val.2⟩

@[simp]
theorem graphDomainMap_apply {A : E →ₗ.[𝕜] F} {B : E →ₗ.[𝕜] G} (hAB : A.domain ≤ B.domain)
    (x : A.GraphDomain) : graphDomainMap hAB x = B ⟨(x.val : E), hAB x.val.2⟩ := (rfl)

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- If `A` is closed, `B` is closable, and `A.domain ≤ B.domain`, then `B` acts continuously on
`A.GraphDomain`. -/
theorem IsClosable.continuous_graphDomainMap_of_isClosed {A : E →ₗ.[𝕜] F} {B : E →ₗ.[𝕜] G}
    (hB : B.IsClosable) (hA : A.IsClosed) (hAB : A.domain ≤ B.domain) :
    Continuous (graphDomainMap hAB) := by
  have : CompleteSpace A.GraphDomain := hA.completeSpace_graphDomain
  refine (graphDomainMap hAB).continuous_of_seq_closed_graph fun u x y hu hBu ↦ ?_
  have huE : Filter.Tendsto (fun n ↦ ((u n).val : E)) Filter.atTop (nhds (x.val : E)) :=
    (GraphDomain.fstCLM A).continuous.tendsto x |>.comp hu
  have hmem : ∀ n : ℕ, (((u n).val : E), graphDomainMap hAB (u n)) ∈ B.closure.graph := by
    intro n
    have h1 : (((u n).val : E), B ⟨((u n).val : E), hAB (u n).val.2⟩) ∈ B.graph :=
      (B.image_iff (hAB (u n).val.2)).mp rfl
    exact le_graph_of_le B.le_closure h1
  have hcl : _root_.IsClosed (B.closure.graph : Set (E × G)) := hB.closure_isClosed
  have hlim : (((x.val : E), y) : E × G) ∈ (B.closure.graph : Set (E × G)) :=
    hcl.mem_of_tendsto (huE.prodMk_nhds hBu) (Filter.Eventually.of_forall hmem)
  have hxmem : (((x.val : E), graphDomainMap hAB x) : E × G) ∈ B.closure.graph :=
    le_graph_of_le B.le_closure ((B.image_iff (hAB x.val.2)).mp rfl)
  have hdiff : ((0 : E), y - graphDomainMap hAB x) ∈ B.closure.graph := by
    simpa using B.closure.graph.sub_mem hlim hxmem
  exact sub_eq_zero.mp (B.closure.graph_fst_eq_zero_snd hdiff rfl)

/-- **Closed-Graph Relative Boundedness Theorem.** If `A : E →ₗ.[𝕜] F` is closed, `B : E →ₗ.[𝕜] G`
is closable, and `A.domain ≤ B.domain` on Banach spaces, then `B` is `A`-bounded. -/
theorem IsClosable.exists_isRelativelyBounded_of_isClosed {A : E →ₗ.[𝕜] F} {B : E →ₗ.[𝕜] G}
    (hB : B.IsClosable) (hA : A.IsClosed) (hAB : A.domain ≤ B.domain) :
    ∃ a ≥ 0, ∃ b ≥ 0, B.IsRelativelyBounded A a b := by
  let L : A.GraphDomain →L[𝕜] G :=
    ⟨graphDomainMap hAB, hB.continuous_graphDomainMap_of_isClosed hA hAB⟩
  refine ⟨‖L‖, norm_nonneg L, ‖L‖, norm_nonneg L, hAB, fun x ↦ ?_⟩
  let xG : A.GraphDomain := ⟨x⟩
  calc
    ‖B ⟨(x : E), hAB x.2⟩‖ = ‖L xG‖ := rfl
    _ ≤ ‖L‖ * ‖xG‖ := L.le_opNorm xG
    _ ≤ ‖L‖ * (‖(x : E)‖ + ‖A x‖) :=
      mul_le_mul_of_nonneg_left (GraphDomain.norm_le_add_norm xG) (norm_nonneg L)
    _ = ‖L‖ * ‖(x : E)‖ + ‖L‖ * ‖A x‖ := mul_add ‖L‖ _ _

end AutomaticRelativeBound

/-! ### Hilbert-space corollaries: Hellinger–Toeplitz, relative bounds, polarization, inverse -/

section HilbertCorollaries

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Symmetric Relative Boundedness Corollary** (Cycon–Froese–Kirsch–Simon Proposition 1.3):
if `A` is self-adjoint, `B` is densely defined and symmetric, and `A.domain ≤ B.domain`, then `B`
is `A`-bounded. -/
theorem _root_.IsSelfAdjoint.exists_isRelativelyBounded_of_isFormalAdjoint [CompleteSpace H]
    {A B : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) (hB_dense : Dense (B.domain : Set H))
    (hB_sym : B.IsFormalAdjoint B) (hAB : A.domain ≤ B.domain) :
    ∃ a ≥ 0, ∃ b ≥ 0, B.IsRelativelyBounded A a b :=
  (hB_sym.isClosable hB_dense).exists_isRelativelyBounded_of_isClosed hA.isClosed hAB

/-- Total linear map extracted from a partial linear map with `T.domain = ⊤`. -/
def toTotalLinearMap (T : H →ₗ.[𝕜] H) (hdom : T.domain = ⊤) : H →ₗ[𝕜] H where
  toFun x := T ⟨x, hdom.symm ▸ Submodule.mem_top⟩
  map_add' x y := T.map_add ⟨x, hdom.symm ▸ Submodule.mem_top⟩ ⟨y, hdom.symm ▸ Submodule.mem_top⟩
  map_smul' c x := T.map_smul c ⟨x, hdom.symm ▸ Submodule.mem_top⟩

@[simp]
theorem toTotalLinearMap_apply (T : H →ₗ.[𝕜] H) (hdom : T.domain = ⊤) (x : H) :
    T.toTotalLinearMap hdom x = T ⟨x, hdom.symm ▸ Submodule.mem_top⟩ := (rfl)

theorem IsFormalAdjoint.isSymmetric_toTotalLinearMap {T : H →ₗ.[𝕜] H}
    (hT : T.IsFormalAdjoint T) (hdom : T.domain = ⊤) :
    (T.toTotalLinearMap hdom).IsSymmetric := by
  intro x y
  exact hT ⟨x, hdom.symm ▸ Submodule.mem_top⟩ ⟨y, hdom.symm ▸ Submodule.mem_top⟩

/-- **Hellinger–Toeplitz Theorem for Partial Linear Maps**: an everywhere-defined symmetric partial
linear map on a Hilbert space is continuous on `H`. -/
theorem IsFormalAdjoint.continuous_of_domain_eq_top [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hT : T.IsFormalAdjoint T) (hdom : T.domain = ⊤) :
    Continuous (T.toTotalLinearMap hdom) :=
  (hT.isSymmetric_toTotalLinearMap hdom).continuous

/-- Every everywhere-defined symmetric partial linear map on a Hilbert space is self-adjoint. -/
theorem IsFormalAdjoint.isSelfAdjoint_of_domain_eq_top [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hT : T.IsFormalAdjoint T) (hdom : T.domain = ⊤) :
    IsSelfAdjoint T := by
  have hd : Dense (T.domain : Set H) := by
    rw [hdom]
    exact dense_univ
  have hadj_top : T†.domain = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [mem_adjoint_domain_iff]
    have hcontT : Continuous T.toFun := by
      have hc := hT.continuous_of_domain_eq_top hdom
      have heq : (T.toFun : T.domain → H) = (T.toTotalLinearMap hdom) ∘ Subtype.val := by
        ext x
        rfl
      rw [heq]
      exact hc.comp continuous_subtype_val
    exact continuous_const.inner hcontT
  have hle : T ≤ T† := hT.le_adjoint hd
  refine LinearPMap.dExt (hadj_top.trans hdom.symm) fun x y hxy ↦ ?_
  exact (hle.2 hxy.symm).symm

/-- Lower-norm estimate `γ * ‖x‖ ≤ ‖A x‖` for an operator with lower bound `γ : ℝ`. -/
theorem HasLowerBound.norm_le_norm_apply {A : H →ₗ.[𝕜] H} {γ : ℝ}
    (hA : A.HasLowerBound γ) (x : A.domain) :
    γ * ‖(x : H)‖ ≤ ‖A x‖ := by
  by_cases hx : ‖(x : H)‖ = 0
  · simp [hx]
  · have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have h1 : γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), A x⟫_𝕜 := hA.le_re_inner x
    have h2 : RCLike.re ⟪(x : H), A x⟫_𝕜 ≤ ‖(x : H)‖ * ‖A x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm (x : H) (A x))
    have h3 : (γ * ‖(x : H)‖) * ‖(x : H)‖ ≤ ‖A x‖ * ‖(x : H)‖ := by
      nlinarith
    exact le_of_mul_le_mul_right h3 hxpos

/-- A self-adjoint operator bounded below by `γ > 0` has `0` in its resolvent set. -/
theorem HasLowerBound.zero_mem_resolventSet [CompleteSpace H] {A : H →ₗ.[𝕜] H} {γ : ℝ}
    (hγ : 0 < γ) (hlow : A.HasLowerBound γ) (hA : IsSelfAdjoint A) :
    (0 : 𝕜) ∈ A.resolventSet := by
  refine hA.mem_resolventSet_of_norm_le hγ fun x ↦ ?_
  simpa using hlow.norm_le_norm_apply x

/-- If `A` is self-adjoint and bounded below by `γ > 0`, its inverse `A.resolvent 0` (note
`(0 - A)⁻¹ = -A⁻¹`) has operator norm bounded by `γ⁻¹`. -/
theorem HasLowerBound.norm_resolvent_zero_le [CompleteSpace H] {A : H →ₗ.[𝕜] H} {γ : ℝ}
    (hγ : 0 < γ) (hlow : A.HasLowerBound γ) (hA : IsSelfAdjoint A) :
    ‖A.resolvent 0‖ ≤ γ⁻¹ := by
  refine hA.norm_resolvent_le_of_norm_le hγ fun x ↦ ?_
  simpa using hlow.norm_le_norm_apply x

end HilbertCorollaries

/-! ### Complex polarization for positive / real-expectation operators -/

section ComplexPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Complex Polarization Symmetry**: on a complex inner product space, any partial linear
operator `T` whose quadratic form `⟪x, T x⟫_ℂ` is real-valued on `T.domain` is symmetric
(`T.IsFormalAdjoint T`). -/
theorem isFormalAdjoint_of_im_inner_eq_zero {T : H →ₗ.[ℂ] H}
    (hreal : ∀ x : T.domain, (⟪(x : H), T x⟫_ℂ).im = 0) :
    T.IsFormalAdjoint T := by
  have hself (z : T.domain) : ⟪T z, (z : H)⟫_ℂ = ⟪(z : H), T z⟫_ℂ := by
    rw [← inner_conj_symm (T z) (z : H)]
    exact Complex.conj_eq_iff_im.mpr (hreal z)
  intro x y
  have hpolL : 4 * ⟪T x, (y : H)⟫_ℂ =
      ⟪T (x + y), ((x + y : T.domain) : H)⟫_ℂ -
      ⟪T (x - y), ((x - y : T.domain) : H)⟫_ℂ -
      Complex.I * ⟪T (x + Complex.I • y), ((x + Complex.I • y : T.domain) : H)⟫_ℂ +
      Complex.I * ⟪T (x - Complex.I • y), ((x - Complex.I • y : T.domain) : H)⟫_ℂ := by
    simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul_of_tower, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hpolR : 4 * ⟪(x : H), T y⟫_ℂ =
      ⟪((x + y : T.domain) : H), T (x + y)⟫_ℂ -
      ⟪((x - y : T.domain) : H), T (x - y)⟫_ℂ -
      Complex.I * ⟪((x + Complex.I • y : T.domain) : H), T (x + Complex.I • y)⟫_ℂ +
      Complex.I * ⟪((x - Complex.I • y : T.domain) : H), T (x - Complex.I • y)⟫_ℂ := by
    simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul_of_tower, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h4 : 4 * ⟪T x, (y : H)⟫_ℂ = 4 * ⟪(x : H), T y⟫_ℂ := by
    rw [hpolL, hpolR, hself (x + y), hself (x - y),
      hself (x + Complex.I • y), hself (x - Complex.I • y)]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- Real-valued lower semiboundedness `T ≥ γ` on a complex inner product space: for every
`x ∈ T.domain`, `⟪x, T x⟫_ℂ` has zero imaginary part and real part at least `γ * ‖x‖ ^ 2`. -/
def HasRealLowerBound (T : H →ₗ.[ℂ] H) (γ : ℝ) : Prop :=
  T.HasLowerBound γ ∧ ∀ x : T.domain, (⟪(x : H), T x⟫_ℂ).im = 0

theorem hasRealLowerBound_def (T : H →ₗ.[ℂ] H) (γ : ℝ) :
    T.HasRealLowerBound γ ↔
      T.HasLowerBound γ ∧ ∀ x : T.domain, (⟪(x : H), T x⟫_ℂ).im = 0 := Iff.rfl

@[simp]
theorem hasRealLowerBound_iff (T : H →ₗ.[ℂ] H) (γ : ℝ) :
    T.HasRealLowerBound γ ↔
      (∀ x : T.domain, γ * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), T x⟫_ℂ).re) ∧
        ∀ x : T.domain, (⟪(x : H), T x⟫_ℂ).im = 0 := by
  rw [hasRealLowerBound_def, hasLowerBound_def]
  rfl

/-- Every partial linear operator on a complex inner product space satisfying
`T.HasRealLowerBound γ` is symmetric (`T.IsFormalAdjoint T`). -/
theorem HasRealLowerBound.isFormalAdjoint {T : H →ₗ.[ℂ] H} {γ : ℝ}
    (hT : T.HasRealLowerBound γ) : T.IsFormalAdjoint T :=
  isFormalAdjoint_of_im_inner_eq_zero hT.2

/-- Every symmetric partial linear operator bounded below by `γ` on a complex inner product space
satisfies `T.HasRealLowerBound γ`. -/
theorem IsFormalAdjoint.hasRealLowerBound_of_hasLowerBound {T : H →ₗ.[ℂ] H} {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hlow : T.HasLowerBound γ) : T.HasRealLowerBound γ :=
  ⟨hlow, fun x ↦ hsym.im_inner_self_apply x⟩

/-- The zero partial linear map on `H` satisfies `HasRealLowerBound 0`. -/
theorem hasRealLowerBound_zero : (0 : H →ₗ.[ℂ] H).HasRealLowerBound 0 :=
  ⟨by simp [hasLowerBound_def], fun x ↦ by simp⟩

/-- On `ℂ`, multiplication by `Complex.I` fails `HasRealLowerBound γ` for every `γ : ℝ`. -/
theorem not_hasRealLowerBound_smul_I_id (γ : ℝ) :
    ¬ ((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).HasRealLowerBound γ := by
  intro h
  have him := h.2 ⟨(1 : ℂ), Submodule.mem_top⟩
  simp at him

end ComplexPolarization

/-! ### Sharpness over `ℝ`: real nonnegativity does not imply symmetry -/

section RealSharpness

/-- On the two-dimensional real Hilbert space `EuclideanSpace ℝ (Fin 2)`, the `π / 2` rotation
`(x₀, x₁) ↦ (-x₁, x₀)` has identically zero (hence real and nonnegative) quadratic form
`⟪x, J x⟫_ℝ = 0`, yet fails to be symmetric (`¬ J.IsFormalAdjoint J`). -/
theorem exists_isNonnegative_not_isFormalAdjoint_real :
    ∃ J : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2),
      J.domain = ⊤ ∧ J.IsNonnegative ∧ ¬ J.IsFormalAdjoint J := by
  let Jlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[-x 1, x 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp [PiLp.add_apply]; ring
        · simp [PiLp.add_apply]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [PiLp.smul_apply] }
  refine ⟨Jlin.toPMap ⊤, rfl, ?_, ?_⟩
  · rw [isNonnegative_iff_real]
    intro x
    have horth : ⟪(x : EuclideanSpace ℝ (Fin 2)), (Jlin.toPMap ⊤) x⟫_ℝ = 0 := by
      change ⟪(x : EuclideanSpace ℝ (Fin 2)), Jlin (x : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [Jlin]
      ring
    linarith
  · intro hsym
    let e₀ : (Jlin.toPMap ⊤).domain := ⟨!₂[(1 : ℝ), 0], Submodule.mem_top⟩
    let e₁ : (Jlin.toPMap ⊤).domain := ⟨!₂[(0 : ℝ), 1], Submodule.mem_top⟩
    have h := hsym e₀ e₁
    change ⟪Jlin e₀.1, e₁.1⟫_ℝ = ⟪e₀.1, Jlin e₁.1⟫_ℝ at h
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp [Jlin, e₀, e₁] at h
    linarith

end RealSharpness

end LinearPMap
