/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact

/-!
# Rectangular Compact Operators and Creation–Annihilation Isometries on Hilbert `C*`-Modules

This module develops rectangular finite-rank and compact operators `𝓕_A(E, F)` and `𝓚_A(E, F)`
between Hilbert `C*`-modules (`CStarModule A E` and `CStarModule A F`), proves the exact self
rank-one operator norm identity `‖θ_{x, x}‖ = ‖x‖ ^ 2`, and constructs for any right Hilbert
`B`-module `E` (`CStarModule Bᵐᵒᵖ E`) the creation map `rightCreation B x : B → E` (`b ↦ x · b`)
and its adjoint annihilation map `leftInnerMap B x : E → B` (`y ↦ ⟨x, y⟩_B`), culminating in the
canonical `ℂ`-linear and conjugate-linear isometric equivalences `E ≃ₗᵢ[ℂ] 𝓚_B(B, E)` and
`E ≃ₗᵢ⋆[ℂ] 𝓚_B(E, B)` when `E` is complete. All results are proved sorry-free under standard Lean
axioms.

## Main definitions

* `PaperLib.CStarModule.AdjointableMap.finiteRankSubmodule` and
  `PaperLib.CStarModule.AdjointableMap.compactSubmodule`: rectangular finite-rank and closed
  compact submodules inside `CStarModule.AdjointableMap A E F`.
* `PaperLib.CStarModule.rightCreation` and `PaperLib.CStarModule.leftInnerMap`: bundled adjointable
  creation and annihilation operators between the right self-module `B` and any right Hilbert
  `B`-module `E`.
* `PaperLib.CStarModule.rightCreationLinearIsometryEquiv` and
  `PaperLib.CStarModule.leftInnerMapLinearIsometryEquiv`: canonical isometric identifications
  `E ≃ₗᵢ[ℂ] 𝓚_B(B, E)` and `E ≃ₗᵢ⋆[ℂ] 𝓚_B(E, B)` for complete right Hilbert `B`-modules.

## Main results

* `PaperLib.CStarModule.AdjointableMap.symm_mem_compactSubmodule_iff`,
  `PaperLib.CStarModule.AdjointableMap.comp_mem_compactSubmodule_left`,
  `PaperLib.CStarModule.AdjointableMap.comp_mem_compactSubmodule_right`,
  `PaperLib.CStarModule.AdjointableMap.mem_compactSubmodule_self_iff`, and
  `PaperLib.CStarModule.AdjointableMap.norm_rankOne_self`: adjoint symmetry, left/right composition
  absorption, compatibility with `CStarModule.AdjointableEnd.compactIdeal`, and exact norm
  `‖rankOne A x x‖ = ‖x‖ ^ 2`.
* `PaperLib.CStarModule.norm_rightCreation`, `PaperLib.CStarModule.norm_leftInnerMap`,
  `PaperLib.CStarModule.leftInnerMap_comp_rightCreation`, and
  `PaperLib.CStarModule.rightCreation_comp_leftInnerMap`: exact norms `‖rightCreation B x‖ = ‖x‖`
  and `‖leftInnerMap B x‖ = ‖x‖` and composition identities with
  `CStarModule.AdjointableEnd.leftMulHom` and `CStarModule.AdjointableMap.rankOne`.
* `PaperLib.CStarModule.tendsto_op_smul_approximateUnit`,
  `PaperLib.CStarModule.rightCreation_mem_compactSubmodule`,
  `PaperLib.CStarModule.leftInnerMap_mem_compactSubmodule`,
  `PaperLib.CStarModule.setRange_rightCreation_eq_compactSubmodule`, and
  `PaperLib.CStarModule.setRange_leftInnerMap_eq_compactSubmodule`: approximate-unit convergence
  `x · e → x`, compactness, and range identifications, together with infinite-dimensional
  `ℓ²(ℕ, ℂ)` benchmarks.

## References

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/cbo9780511526206.
* I. Raeburn and D. P. Williams, *Morita Equivalence and Continuous-Trace C*-Algebras*,
  Math. Surveys Monogr. 60, Amer. Math. Soc., 1998, doi:10.1090/surv/060.
* L. G. Brown, P. Green, and M. A. Rieffel, *Stable isomorphism and strong Morita equivalence of
  C*-algebras*, Pacific J. Math. 71 (1977), 349–363, doi:10.2140/pjm.1977.71.349.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open MulOpposite Filter Topology

namespace PaperLib.CStarModule

open _root_.CStarModule

namespace AdjointableMap

open _root_.CStarModule.AdjointableMap

/-! ### Algebraic and Continuity Helpers on `AdjointableMap` -/

section AlgebraicHelpers
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

@[simp, grind =] lemma symm_zero : (0 : _root_.CStarModule.AdjointableMap A E F).symm = 0 :=
  ext fun _ ↦ rfl

@[simp, grind =] lemma symm_add (T S : _root_.CStarModule.AdjointableMap A E F) :
    (T + S).symm = T.symm + S.symm := ext fun _ ↦ rfl

@[simp, grind =] lemma symm_neg (T : _root_.CStarModule.AdjointableMap A E F) :
    (-T).symm = -T.symm :=
  ext fun _ ↦ rfl

@[simp, grind =] lemma symm_sub (T S : _root_.CStarModule.AdjointableMap A E F) :
    (T - S).symm = T.symm - S.symm := ext fun _ ↦ rfl

@[simp, grind =] lemma symm_smul (c : ℂ) (T : _root_.CStarModule.AdjointableMap A E F) :
    (c • T).symm = star c • T.symm := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_zero (S : _root_.CStarModule.AdjointableMap A F G) :
    S.comp (0 : _root_.CStarModule.AdjointableMap A E F) = 0 := ext fun _ ↦ map_zero S

@[simp, grind =] lemma zero_comp (T : _root_.CStarModule.AdjointableMap A E F) :
    (0 : _root_.CStarModule.AdjointableMap A F G).comp T = 0 := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_add (S : _root_.CStarModule.AdjointableMap A F G)
    (T₁ T₂ : _root_.CStarModule.AdjointableMap A E F) :
    S.comp (T₁ + T₂) = S.comp T₁ + S.comp T₂ := ext fun _ ↦ map_add S _ _

@[simp, grind =] lemma add_comp (S₁ S₂ : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (S₁ + S₂).comp T = S₁.comp T + S₂.comp T := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_neg (S : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    S.comp (-T) = -S.comp T := ext fun _ ↦ map_neg S _

@[simp, grind =] lemma neg_comp (S : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (-S).comp T = -S.comp T := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_sub (S : _root_.CStarModule.AdjointableMap A F G)
    (T₁ T₂ : _root_.CStarModule.AdjointableMap A E F) :
    S.comp (T₁ - T₂) = S.comp T₁ - S.comp T₂ := ext fun _ ↦ map_sub S _ _

@[simp, grind =] lemma sub_comp (S₁ S₂ : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (S₁ - S₂).comp T = S₁.comp T - S₂.comp T := ext fun _ ↦ rfl

@[simp, grind =] lemma comp_smul (S : _root_.CStarModule.AdjointableMap A F G) (c : ℂ)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    S.comp (c • T) = c • S.comp T := ext fun _ ↦ map_smul S c _

@[simp, grind =] lemma smul_comp (c : ℂ) (S : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (c • S).comp T = c • S.comp T := ext fun _ ↦ rfl

private noncomputable def compLeftCLM (S : _root_.CStarModule.AdjointableMap A F G) :
    _root_.CStarModule.AdjointableMap A E F →L[ℂ] _root_.CStarModule.AdjointableMap A E G :=
  LinearMap.mkContinuous
    { toFun := S.comp
      map_add' := comp_add S
      map_smul' := comp_smul S }
    ‖S‖ (norm_comp_le S)

private lemma isometry_symm [StarOrderedRing A] :
    Isometry (symm : _root_.CStarModule.AdjointableMap A E F →
      _root_.CStarModule.AdjointableMap A F E) :=
  Isometry.of_dist_eq fun T S ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← symm_sub, norm_symm]

end AlgebraicHelpers

/-! ### Rectangular Finite-Rank and Compact Submodules -/

section CompactSubmoduleDefs
variable (A E F : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Complex linear span `𝓕_A(E, F)` of generalized rank-one operators `θ_{ξ, η}` inside
`AdjointableMap A E F`. -/
noncomputable def finiteRankSubmodule : Submodule ℂ (_root_.CStarModule.AdjointableMap A E F) :=
  Submodule.span ℂ (Set.range fun p : F × E ↦ rankOne A p.1 p.2)

lemma finiteRankSubmodule_def :
    finiteRankSubmodule A E F =
      Submodule.span ℂ (Set.range fun p : F × E ↦ rankOne A p.1 p.2) := by
  rw [finiteRankSubmodule]

/-- The closed complex linear subspace `𝓚_A(E, F) := closure(𝓕_A(E, F))` of rectangular compact
Hilbert `C*`-module operators inside `AdjointableMap A E F`. -/
noncomputable def compactSubmodule : Submodule ℂ (_root_.CStarModule.AdjointableMap A E F) :=
  (finiteRankSubmodule A E F).topologicalClosure

lemma compactSubmodule_def :
    compactSubmodule A E F = (finiteRankSubmodule A E F).topologicalClosure := by
  rw [compactSubmodule]

/-- `compactSubmodule A E F` is closed in the operator norm topology. -/
instance isClosed_compactSubmodule :
    IsClosed (compactSubmodule A E F : Set (_root_.CStarModule.AdjointableMap A E F)) :=
  (finiteRankSubmodule A E F).isClosed_topologicalClosure

@[simp, grind =] lemma coe_compactSubmodule :
    (compactSubmodule A E F : Set (_root_.CStarModule.AdjointableMap A E F)) =
      closure (finiteRankSubmodule A E F) := by
  rw [compactSubmodule_def, Submodule.topologicalClosure_coe]

end CompactSubmoduleDefs

section CompactSubmoduleAPI
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

lemma mem_compactSubmodule_iff {T : _root_.CStarModule.AdjointableMap A E F} :
    T ∈ compactSubmodule A E F ↔
      T ∈ closure (finiteRankSubmodule A E F : Set (_root_.CStarModule.AdjointableMap A E F)) :=
  Iff.rfl

/-- Every generalized rank-one operator `θ_{ξ, η}` belongs to `finiteRankSubmodule A E F`. -/
lemma rankOne_mem_finiteRankSubmodule (ξ : F) (η : E) :
    rankOne A ξ η ∈ finiteRankSubmodule A E F :=
  Submodule.subset_span ⟨(ξ, η), rfl⟩

/-- Every generalized rank-one operator `θ_{ξ, η}` belongs to `compactSubmodule A E F`. -/
theorem rankOne_mem_compactSubmodule (ξ : F) (η : E) :
    rankOne A ξ η ∈ compactSubmodule A E F :=
  mem_compactSubmodule_iff.mpr (subset_closure (rankOne_mem_finiteRankSubmodule ξ η))

/-- Every rectangular finite-rank Hilbert `C*`-module operator is compact. -/
lemma finiteRankSubmodule_le_compactSubmodule :
    finiteRankSubmodule A E F ≤ compactSubmodule A E F :=
  (finiteRankSubmodule A E F).le_topologicalClosure

private lemma symm_mem_finiteRankSubmodule {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : T ∈ finiteRankSubmodule A E F) : T.symm ∈ finiteRankSubmodule A F E := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [symm_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [symm_smul]; exact Submodule.smul_mem _ (star c) hx) hT
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  rw [symm_rankOne]
  exact rankOne_mem_finiteRankSubmodule η ξ

@[simp, grind =] lemma symm_mem_finiteRankSubmodule_iff
    {T : _root_.CStarModule.AdjointableMap A E F} :
    T.symm ∈ finiteRankSubmodule A F E ↔ T ∈ finiteRankSubmodule A E F :=
  ⟨fun h ↦ by simpa using symm_mem_finiteRankSubmodule h, symm_mem_finiteRankSubmodule⟩

private lemma symm_mem_compactSubmodule {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : T ∈ compactSubmodule A E F) : T.symm ∈ compactSubmodule A F E := by
  rw [mem_compactSubmodule_iff] at hT ⊢
  exact map_mem_closure isometry_symm.continuous hT fun _ hK ↦ symm_mem_finiteRankSubmodule hK

/-- Taking the bundled adjoint `symm` preserves rectangular compact Hilbert `C*`-module
operators. -/
@[simp, grind =] theorem symm_mem_compactSubmodule_iff
    {T : _root_.CStarModule.AdjointableMap A E F} :
    T.symm ∈ compactSubmodule A F E ↔ T ∈ compactSubmodule A E F :=
  ⟨fun h ↦ by simpa using symm_mem_compactSubmodule h, symm_mem_compactSubmodule⟩

/-- Left composition with any adjointable map preserves rectangular finite-rank operators. -/
lemma comp_mem_finiteRankSubmodule_left (S : _root_.CStarModule.AdjointableMap A F G)
    {K : _root_.CStarModule.AdjointableMap A E F}
    (hK : K ∈ finiteRankSubmodule A E F) : S.comp K ∈ finiteRankSubmodule A E G := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [comp_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [comp_smul]; exact Submodule.smul_mem _ c hx) hK
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  rw [comp_rankOne]
  exact rankOne_mem_finiteRankSubmodule (S ξ) η

/-- Right composition with any adjointable map preserves rectangular finite-rank operators. -/
lemma comp_mem_finiteRankSubmodule_right {K : _root_.CStarModule.AdjointableMap A F G}
    (hK : K ∈ finiteRankSubmodule A F G) (T : _root_.CStarModule.AdjointableMap A E F) :
    K.comp T ∈ finiteRankSubmodule A E G := by
  rw [← symm_mem_finiteRankSubmodule_iff, symm_comp]
  exact comp_mem_finiteRankSubmodule_left T.symm (symm_mem_finiteRankSubmodule hK)

/-- Left composition with any adjointable map preserves rectangular compact operators. -/
theorem comp_mem_compactSubmodule_left (S : _root_.CStarModule.AdjointableMap A F G)
    {K : _root_.CStarModule.AdjointableMap A E F}
    (hK : K ∈ compactSubmodule A E F) : S.comp K ∈ compactSubmodule A E G := by
  rw [mem_compactSubmodule_iff] at hK ⊢
  exact map_mem_closure (compLeftCLM (E := E) S).continuous hK
    fun _ hL ↦ comp_mem_finiteRankSubmodule_left S hL

/-- Right composition with any adjointable map preserves rectangular compact operators. -/
theorem comp_mem_compactSubmodule_right {K : _root_.CStarModule.AdjointableMap A F G}
    (hK : K ∈ compactSubmodule A F G) (T : _root_.CStarModule.AdjointableMap A E F) :
    K.comp T ∈ compactSubmodule A E G := by
  rw [← symm_mem_compactSubmodule_iff, symm_comp]
  exact comp_mem_compactSubmodule_left T.symm (symm_mem_compactSubmodule hK)

variable (A E) in
/-- On a single Hilbert `C*`-module `E`, `AdjointableMap.finiteRankSubmodule A E E` coincides
with `AdjointableEnd.finiteRankSubmodule A E`. -/
lemma finiteRankSubmodule_self_eq :
    finiteRankSubmodule A E E = _root_.CStarModule.AdjointableEnd.finiteRankSubmodule A E := by
  rw [finiteRankSubmodule_def, _root_.CStarModule.AdjointableEnd.finiteRankSubmodule]

/-- On a single Hilbert `C*`-module `E`, membership in `AdjointableMap.compactSubmodule A E E`
coincides with membership in the closed two-sided ideal `AdjointableEnd.compactIdeal A E`. -/
@[simp, grind =] theorem mem_compactSubmodule_self_iff
    {T : _root_.CStarModule.AdjointableEnd A E} :
    T ∈ compactSubmodule A E E ↔ T ∈ _root_.CStarModule.AdjointableEnd.compactIdeal A E := by
  rw [mem_compactSubmodule_iff, finiteRankSubmodule_self_eq,
    _root_.CStarModule.AdjointableEnd.mem_compactIdeal_iff]

/-- Exact operator norm formula `‖θ_{x, x}‖ = ‖x‖ ^ 2` for self rank-one operators on a Hilbert
`C*`-module. -/
@[simp, grind =] theorem norm_rankOne_self (x : E) : ‖rankOne A x x‖ = ‖x‖ ^ 2 := by
  refine le_antisymm ((norm_rankOne_le x x).trans_eq (sq ‖x‖).symm) ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h4 : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖rankOne A x x‖ := by
      calc ‖x‖ ^ 2 * ‖x‖ ^ 2
          = ‖⟪x, x⟫_A‖ * ‖⟪x, x⟫_A‖ := by rw [norm_sq_eq A]
        _ = ‖⟪x, x⟫_A * star ⟪x, x⟫_A‖ := (CStarRing.norm_self_mul_star (x := ⟪x, x⟫_A)).symm
        _ = ‖⟪x, x⟫_A * ⟪x, x⟫_A‖ := by rw [star_inner]
        _ = ‖⟪x, rankOne A x x x⟫_A‖ := by rw [rankOne_apply, inner_op_smul_right]
        _ ≤ ‖x‖ * ‖rankOne A x x x‖ := norm_inner_le E
        _ ≤ ‖x‖ * (‖rankOne A x x‖ * ‖x‖) := by gcongr; exact (rankOne A x x).le_opNorm x
        _ = ‖x‖ ^ 2 * ‖rankOne A x x‖ := by ring
    exact le_of_mul_le_mul_left h4 hxpos

end CompactSubmoduleAPI

end AdjointableMap

/-! ### Creation and Annihilation Maps on Right Hilbert `B`-Modules -/

section CreationDefs
variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- The right creation operator `R_x : B → E` (`b ↦ op b • x`) on a right Hilbert `B`-module `E`,
bundled as an `AdjointableMap Bᵐᵒᵖ B E` with adjoint `y ↦ unop (inner Bᵐᵒᵖ x y)`. -/
noncomputable def rightCreation (x : E) : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := fun b ↦ op b • x
      map_add' := fun b₁ b₂ ↦ by rw [op_add, add_op_smul]
      map_smul' := fun c b ↦ by rw [op_smul, RingHom.id_apply, complex_smul_op_smul] }
    ‖x‖ fun b ↦ norm_right_smul_le b x
  adjoint := LinearMap.mkContinuous
    { toFun := fun y ↦ unop (inner Bᵐᵒᵖ x y)
      map_add' := fun y₁ y₂ ↦ by rw [_root_.CStarModule.inner_add_right, unop_add]
      map_smul' := fun c y ↦ by rw [inner_smul_right_complex, RingHom.id_apply, unop_smul] }
    ‖x‖ fun y ↦ (MulOpposite.norm_unop (inner Bᵐᵒᵖ x y)).trans_le (norm_inner_le E)
  inner_map_left' b y := by
    apply unop_injective
    change unop (inner Bᵐᵒᵖ (op b • x) y) = unop (inner Bᵐᵒᵖ b (unop (inner Bᵐᵒᵖ x y)))
    rw [inner_op_smul_left, unop_mul, unop_star, unop_op, unop_inner_mulOpposite]

/-- The annihilation (left inner product) operator `⟨x, ·⟩_B : E → B`
(`y ↦ unop (inner Bᵐᵒᵖ x y)`) on a right Hilbert `B`-module `E`, bundled as
`(rightCreation B x).symm : AdjointableMap Bᵐᵒᵖ E B` with adjoint `b ↦ op b • x`. -/
noncomputable def leftInnerMap (x : E) : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B :=
  (rightCreation B x).symm

end CreationDefs

section CreationAPI
variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

lemma rightCreation_def (x : E) : ⇑(rightCreation B x) = fun b : B ↦ op b • x := by
  ext b
  rfl

lemma leftInnerMap_def (x : E) : leftInnerMap B x = (rightCreation B x).symm := by
  rw [leftInnerMap]

@[simp, grind =] lemma rightCreation_apply (x : E) (b : B) : rightCreation B x b = op b • x := by
  exact congrFun (rightCreation_def x) b

@[simp, grind =] lemma leftInnerMap_apply (x y : E) :
    leftInnerMap B x y = unop (inner Bᵐᵒᵖ x y) := by
  rw [leftInnerMap_def]
  rfl

@[simp, grind =] lemma symm_rightCreation (x : E) :
    (rightCreation B x).symm = leftInnerMap B x :=
  (leftInnerMap_def x).symm

@[simp, grind =] lemma symm_leftInnerMap (x : E) :
    (leftInnerMap B x).symm = rightCreation B x := by
  rw [leftInnerMap_def, _root_.CStarModule.AdjointableMap.symm_symm]

@[simp, grind =] lemma adjoint_rightCreation_apply (x y : E) :
    (rightCreation B x).adjoint y = unop (inner Bᵐᵒᵖ x y) := by
  exact leftInnerMap_apply x y

@[simp, grind =] lemma adjoint_leftInnerMap_apply (x : E) (b : B) :
    (leftInnerMap B x).adjoint b = op b • x := by
  rw [leftInnerMap_def]
  exact rightCreation_apply x b

@[simp, grind =] lemma rightCreation_zero : rightCreation B (0 : E) = 0 :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

@[simp, grind =] lemma rightCreation_add (x y : E) :
    rightCreation B (x + y) = rightCreation B x + rightCreation B y :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ op_smul_add _ _ _

@[simp, grind =] lemma rightCreation_neg (x : E) :
    rightCreation B (-x) = -rightCreation B x :=
  eq_neg_of_add_eq_zero_left <| by rw [← rightCreation_add, neg_add_cancel, rightCreation_zero]

@[simp, grind =] lemma rightCreation_sub (x y : E) :
    rightCreation B (x - y) = rightCreation B x - rightCreation B y := by
  rw [sub_eq_add_neg, rightCreation_add, rightCreation_neg, sub_eq_add_neg]

@[simp, grind =] lemma rightCreation_smul (c : ℂ) (x : E) :
    rightCreation B (c • x) = c • rightCreation B x :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ op_smul_comm_complex _ _ _

@[simp, grind =] lemma leftInnerMap_zero : leftInnerMap B (0 : E) = 0 :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

@[simp, grind =] lemma leftInnerMap_add (x y : E) :
    leftInnerMap B (x + y) = leftInnerMap B x + leftInnerMap B y :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

@[simp, grind =] lemma leftInnerMap_neg (x : E) :
    leftInnerMap B (-x) = -leftInnerMap B x :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

@[simp, grind =] lemma leftInnerMap_sub (x y : E) :
    leftInnerMap B (x - y) = leftInnerMap B x - leftInnerMap B y :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

@[simp, grind =] lemma leftInnerMap_smul (c : ℂ) (x : E) :
    leftInnerMap B (c • x) = star c • leftInnerMap B x :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ by simp

/-- The annihilation operator `leftInnerMap B x` has operator norm equal to `‖x‖`. -/
@[simp, grind =] theorem norm_leftInnerMap (x : E) : ‖leftInnerMap B x‖ = ‖x‖ := by
  refine le_antisymm
    (_root_.CStarModule.AdjointableMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_) ?_
  · rw [leftInnerMap_apply, MulOpposite.norm_unop]
    exact norm_inner_le E
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : ‖x‖ * ‖x‖ ≤ ‖leftInnerMap B x‖ * ‖x‖ := by
        calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
          _ = ‖inner Bᵐᵒᵖ x x‖ := norm_sq_eq Bᵐᵒᵖ
          _ = ‖leftInnerMap B x x‖ := by rw [leftInnerMap_apply, MulOpposite.norm_unop]
          _ ≤ ‖leftInnerMap B x‖ * ‖x‖ := (leftInnerMap B x).le_opNorm x
      exact le_of_mul_le_mul_right hsq hxpos

/-- The creation operator `rightCreation B x` has operator norm equal to `‖x‖`. -/
@[simp, grind =] theorem norm_rightCreation (x : E) : ‖rightCreation B x‖ = ‖x‖ := by
  rw [← (rightCreation B x).norm_symm, symm_rightCreation, norm_leftInnerMap]

variable (B E) in
/-- `rightCreation B : E → AdjointableMap Bᵐᵒᵖ B E` is an isometry. -/
theorem isometry_rightCreation :
    Isometry (rightCreation B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← rightCreation_sub, norm_rightCreation]

variable (B E) in
/-- `leftInnerMap B : E → AdjointableMap Bᵐᵒᵖ E B` is an isometry. -/
theorem isometry_leftInnerMap :
    Isometry (leftInnerMap B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← leftInnerMap_sub, norm_leftInnerMap]

/-- Right `B`-module equivariance of `rightCreation`: `R_{x · b} = R_x ∘ L_b`. -/
theorem rightCreation_op_smul (b : B) (x : E) :
    rightCreation B (op b • x) =
      (rightCreation B x).comp (_root_.CStarModule.AdjointableEnd.leftMulHom b) :=
  _root_.CStarModule.AdjointableMap.ext fun z ↦ by
    rw [rightCreation_apply, _root_.CStarModule.AdjointableMap.comp_apply,
      _root_.CStarModule.AdjointableEnd.leftMulHom_apply, rightCreation_apply, ← mul_op_smul,
      ← op_mul]

/-- Right `B`-module anti-equivariance of `leftInnerMap`: `⟨x · b, ·⟩_B = L_{b*} ∘ ⟨x, ·⟩_B`. -/
theorem leftInnerMap_op_smul (b : B) (x : E) :
    leftInnerMap B (op b • x) =
      (_root_.CStarModule.AdjointableEnd.leftMulHom (star b)).comp (leftInnerMap B x) :=
  _root_.CStarModule.AdjointableMap.ext fun y ↦ by
    rw [leftInnerMap_apply, _root_.CStarModule.AdjointableMap.comp_apply,
      _root_.CStarModule.AdjointableEnd.leftMulHom_apply, leftInnerMap_apply, inner_op_smul_left,
      unop_mul, unop_star, unop_op]

/-- Inner-product composition identity `⟨x, ·⟩_B ∘ R_y = L_{⟨x, y⟩_B}`. -/
@[simp, grind =] theorem leftInnerMap_comp_rightCreation (x y : E) :
    (leftInnerMap B x).comp (rightCreation B y) =
      _root_.CStarModule.AdjointableEnd.leftMulHom (unop (inner Bᵐᵒᵖ x y)) :=
  _root_.CStarModule.AdjointableMap.ext fun b ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, rightCreation_apply, leftInnerMap_apply,
      inner_op_smul_right, unop_mul, unop_op, _root_.CStarModule.AdjointableEnd.leftMulHom_apply]

/-- Outer-product composition identity `R_x ∘ ⟨y, ·⟩_B = θ_{x, y}`. -/
@[simp, grind =] theorem rightCreation_comp_leftInnerMap (x y : E) :
    (rightCreation B x).comp (leftInnerMap B y) =
      _root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y :=
  _root_.CStarModule.AdjointableMap.ext fun z ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, leftInnerMap_apply, rightCreation_apply,
      op_unop, _root_.CStarModule.AdjointableMap.rankOne_apply]

/-- Post-composition of `rightCreation B x` with any adjointable map `T : E → F` equals
`rightCreation B (T x)`. -/
theorem comp_rightCreation (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E F) (x : E) :
    T.comp (rightCreation B x) = rightCreation B (T x) :=
  _root_.CStarModule.AdjointableMap.ext fun b ↦ T.map_right_smul b x

/-- Pre-composition of `leftInnerMap B x` with any adjointable map `T : E → F` equals
`leftInnerMap B (T.symm x)`. -/
theorem leftInnerMap_comp (x : F) (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E F) :
    (leftInnerMap B x).comp T = leftInnerMap B (T.symm x) :=
  _root_.CStarModule.AdjointableMap.ext fun y ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, leftInnerMap_apply, leftInnerMap_apply,
      T.inner_map_right, _root_.CStarModule.AdjointableMap.symm_apply]

/-- Every generalized rank-one operator `θ_{x, b} : B → E` equals `rightCreation B (x · b*)`. -/
theorem rankOne_self_right_eq_rightCreation (x : E) (b : B) :
    _root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x b = rightCreation B (op (star b) • x) :=
  _root_.CStarModule.AdjointableMap.ext fun z ↦ by
    rw [_root_.CStarModule.AdjointableMap.rankOne_apply, inner_mulOpposite, rightCreation_apply,
      ← mul_op_smul, ← op_mul]

/-- Every generalized rank-one operator `θ_{b, x} : E → B` equals `leftInnerMap B (x · b*)`. -/
theorem rankOne_self_left_eq_leftInnerMap (b : B) (x : E) :
    _root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ b x = leftInnerMap B (op (star b) • x) := by
  rw [← _root_.CStarModule.AdjointableMap.symm_rankOne, rankOne_self_right_eq_rightCreation,
    symm_rightCreation]

/-! ### Approximate Unit Convergence, Compactness, and Isometric Equivalences -/

/-- Along the canonical increasing approximate unit of `B`, the right action `op e • x` converges
in norm to `x` for every vector `x` in any right Hilbert `B`-module `E`. -/
theorem tendsto_op_smul_approximateUnit (x : E) :
    Tendsto (fun e : B ↦ op e • x) (CStarAlgebra.approximateUnit B) (𝓝 x) := by
  have hl := CStarAlgebra.increasingApproximateUnit B
  let c : B := unop (inner Bᵐᵒᵖ x x)
  have hident (e : B) : unop (inner Bᵐᵒᵖ (op e • x - x) (op e • x - x)) =
      star e * (c * e - c) - (c * e - c) := by
    rw [_root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right,
      _root_.CStarModule.inner_sub_right, inner_op_smul_right,
      inner_op_smul_left, inner_op_smul_right, unop_sub, unop_sub, unop_sub, unop_mul, unop_mul,
      unop_mul, unop_star, unop_op, mul_assoc, ← mul_sub]
  have hsq : Tendsto (fun e : B ↦ ‖op e • x - x‖ ^ 2)
      (CStarAlgebra.approximateUnit B) (𝓝 0) := by
    refine squeeze_zero' (g := fun e : B ↦ 2 * ‖c * e - c‖)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [hl.eventually_norm] with e he
      calc ‖op e • x - x‖ ^ 2
          = ‖inner Bᵐᵒᵖ (op e • x - x) (op e • x - x)‖ := norm_sq_eq Bᵐᵒᵖ
        _ = ‖unop (inner Bᵐᵒᵖ (op e • x - x) (op e • x - x))‖ := (MulOpposite.norm_unop _).symm
        _ = ‖star e * (c * e - c) - (c * e - c)‖ := by rw [hident]
        _ ≤ ‖star e * (c * e - c)‖ + ‖c * e - c‖ := norm_sub_le _ _
        _ ≤ ‖star e‖ * ‖c * e - c‖ + ‖c * e - c‖ := by gcongr; exact norm_mul_le _ _
        _ = (‖e‖ + 1) * ‖c * e - c‖ := by rw [norm_star]; ring
        _ ≤ 2 * ‖c * e - c‖ := by
            have h0 : 0 ≤ ‖c * e - c‖ := norm_nonneg _
            nlinarith
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_left c)).const_mul 2
  have hnorm : Tendsto (fun e : B ↦ ‖op e • x - x‖)
      (CStarAlgebra.approximateUnit B) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun e ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Every right creation map `rightCreation B x` is a rectangular compact Hilbert `B`-module
operator (`rightCreation B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ B E`). -/
theorem rightCreation_mem_compactSubmodule (x : E) :
    rightCreation B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ B E := by
  rw [AdjointableMap.mem_compactSubmodule_iff]
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  have hsmul : Tendsto (fun e : B ↦ op (star e) • x)
      (CStarAlgebra.approximateUnit B) (𝓝 x) := by
    refine (tendsto_op_smul_approximateUnit x).congr' ?_
    filter_upwards [hl.eventually_star_eq] with e he
    rw [he]
  have hlim : Tendsto (fun e : B ↦ rightCreation B (op (star e) • x))
      (CStarAlgebra.approximateUnit B) (𝓝 (rightCreation B x)) :=
    ((isometry_rightCreation B E).continuous.tendsto x).comp hsmul
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun e ↦ ?_)
  rw [← rankOne_self_right_eq_rightCreation]
  exact AdjointableMap.rankOne_mem_finiteRankSubmodule x e

/-- Every annihilation map `leftInnerMap B x` is a rectangular compact Hilbert `B`-module
operator (`leftInnerMap B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ E B`). -/
theorem leftInnerMap_mem_compactSubmodule (x : E) :
    leftInnerMap B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ E B := by
  rw [← symm_rightCreation, AdjointableMap.symm_mem_compactSubmodule_iff]
  exact rightCreation_mem_compactSubmodule x

section CompleteSpace
variable [CompleteSpace E]

/-- When `E` is complete, the range of `rightCreation B : E → AdjointableMap Bᵐᵒᵖ B E` equals
`AdjointableMap.compactSubmodule Bᵐᵒᵖ B E`. -/
theorem setRange_rightCreation_eq_compactSubmodule :
    Set.range (rightCreation B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) =
      AdjointableMap.compactSubmodule Bᵐᵒᵖ B E := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact rightCreation_mem_compactSubmodule x
  · rw [AdjointableMap.coe_compactSubmodule]
    refine closure_minimal ?_ (isometry_rightCreation B E).isClosedEmbedding.isClosed_range
    intro K hK
    refine Submodule.span_induction ?_ ⟨0, rightCreation_zero⟩
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [rightCreation_add, hx₁, hx₂]⟩)
      (fun c _ _ ⟨x₁, hx₁⟩ ↦ ⟨c • x₁, by rw [rightCreation_smul, hx₁]⟩) hK
    rintro _ ⟨⟨x, b⟩, rfl⟩
    exact ⟨op (star b) • x, (rankOne_self_right_eq_rightCreation x b).symm⟩

/-- When `E` is complete, the range of `leftInnerMap B : E → AdjointableMap Bᵐᵒᵖ E B` equals
`AdjointableMap.compactSubmodule Bᵐᵒᵖ E B`. -/
theorem setRange_leftInnerMap_eq_compactSubmodule :
    Set.range (leftInnerMap B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) =
      AdjointableMap.compactSubmodule Bᵐᵒᵖ E B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact leftInnerMap_mem_compactSubmodule x
  · rw [AdjointableMap.coe_compactSubmodule]
    refine closure_minimal ?_ (isometry_leftInnerMap B E).isClosedEmbedding.isClosed_range
    intro K hK
    refine Submodule.span_induction ?_ ⟨0, leftInnerMap_zero⟩
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [leftInnerMap_add, hx₁, hx₂]⟩)
      (fun c _ _ ⟨x₁, hx₁⟩ ↦ ⟨star c • x₁, by rw [leftInnerMap_smul, star_star, hx₁]⟩) hK
    rintro _ ⟨⟨b, x⟩, rfl⟩
    exact ⟨op (star b) • x, (rankOne_self_left_eq_leftInnerMap b x).symm⟩

variable (B E) in
/-- Canonical `ℂ`-linear isometric equivalence `E ≃ₗᵢ[ℂ] 𝓚_B(B, E)` sending `x : E` to
`rightCreation B x` for any complete right Hilbert `B`-module `E`. -/
noncomputable def rightCreationLinearIsometryEquiv :
    E ≃ₗᵢ[ℂ] AdjointableMap.compactSubmodule Bᵐᵒᵖ B E :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun x ↦ ⟨rightCreation B x, rightCreation_mem_compactSubmodule x⟩
      map_add' := fun x y ↦ Subtype.ext (rightCreation_add x y)
      map_smul' := fun c x ↦ Subtype.ext (rightCreation_smul c x)
      norm_map' := fun x ↦ norm_rightCreation x }
    fun T ↦ by
      have hT : (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) ∈
          Set.range (rightCreation B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) := by
        rw [setRange_rightCreation_eq_compactSubmodule]
        exact T.2
      obtain ⟨x, hx⟩ := hT
      exact ⟨x, Subtype.ext hx⟩

variable (B E) in
/-- Canonical `ℂ`-conjugate-linear isometric equivalence `E ≃ₗᵢ⋆[ℂ] 𝓚_B(E, B)` sending `x : E` to
`leftInnerMap B x` for any complete right Hilbert `B`-module `E`. -/
noncomputable def leftInnerMapLinearIsometryEquiv :
    E ≃ₗᵢ⋆[ℂ] AdjointableMap.compactSubmodule Bᵐᵒᵖ E B :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun x ↦ ⟨leftInnerMap B x, leftInnerMap_mem_compactSubmodule x⟩
      map_add' := fun x y ↦ Subtype.ext (leftInnerMap_add x y)
      map_smul' := fun c x ↦ Subtype.ext (leftInnerMap_smul c x)
      norm_map' := fun x ↦ norm_leftInnerMap x }
    fun T ↦ by
      have hT : (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) ∈
          Set.range (leftInnerMap B : E → _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) := by
        rw [setRange_leftInnerMap_eq_compactSubmodule]
        exact T.2
      obtain ⟨x, hx⟩ := hT
      exact ⟨x, Subtype.ext hx⟩

@[simp, grind =] lemma rightCreationLinearIsometryEquiv_apply (x : E) :
    (rightCreationLinearIsometryEquiv B E x : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) =
      rightCreation B x := by
  rw [rightCreationLinearIsometryEquiv]
  rfl

@[simp, grind =] lemma rightCreation_rightCreationLinearIsometryEquiv_symm
    (T : AdjointableMap.compactSubmodule Bᵐᵒᵖ B E) :
    rightCreation B ((rightCreationLinearIsometryEquiv B E).symm T) =
      (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) :=
  congrArg Subtype.val ((rightCreationLinearIsometryEquiv B E).apply_symm_apply T)

@[simp, grind =] lemma rightCreationLinearIsometryEquiv_symm_apply (x : E)
    (hx : rightCreation B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ B E) :
    (rightCreationLinearIsometryEquiv B E).symm ⟨rightCreation B x, hx⟩ = x :=
  (rightCreationLinearIsometryEquiv B E).symm_apply_eq.mpr (Subtype.ext rfl)

@[simp, grind =] lemma leftInnerMapLinearIsometryEquiv_apply (x : E) :
    (leftInnerMapLinearIsometryEquiv B E x : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) =
      leftInnerMap B x := by
  rw [leftInnerMapLinearIsometryEquiv]
  rfl

@[simp, grind =] lemma leftInnerMap_leftInnerMapLinearIsometryEquiv_symm
    (T : AdjointableMap.compactSubmodule Bᵐᵒᵖ E B) :
    leftInnerMap B ((leftInnerMapLinearIsometryEquiv B E).symm T) =
      (T : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) :=
  congrArg Subtype.val ((leftInnerMapLinearIsometryEquiv B E).apply_symm_apply T)

@[simp, grind =] lemma leftInnerMapLinearIsometryEquiv_symm_apply (x : E)
    (hx : leftInnerMap B x ∈ AdjointableMap.compactSubmodule Bᵐᵒᵖ E B) :
    (leftInnerMapLinearIsometryEquiv B E).symm ⟨leftInnerMap B x, hx⟩ = x :=
  (leftInnerMapLinearIsometryEquiv B E).symm_apply_eq.mpr (Subtype.ext rfl)

end CompleteSpace

end CreationAPI

/-! ### Concrete Infinite-Dimensional Benchmarks on `ℓ²(ℕ, ℂ)` -/

section LpBenchmark

open scoped _root_.CStarModule

/-- Every `ℓ²` space `lp E 2` of complex inner product spaces carrying a central bounded `ℂᵐᵒᵖ`
action is canonically a right Hilbert `ℂ`-module (`CStarModule ℂᵐᵒᵖ (lp E 2)`) with
`⟨x, y⟩_ℂ = ⟪x, y⟫_ℂ`. -/
noncomputable scoped instance instCStarModuleComplexMulOppositeLp
    {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, Module ℂᵐᵒᵖ (E i)] [∀ i, IsBoundedSMul ℂᵐᵒᵖ (E i)] [∀ i, IsCentralScalar ℂ (E i)] :
    CStarModule ℂᵐᵒᵖ (lp E 2) where
  inner x y := op ⟪x, y⟫_ℂ
  inner_add_right := by simp [_root_.CStarModule.inner_add_right]
  inner_self_nonneg {x} := op_nonneg.mpr (_root_.CStarModule.inner_self_nonneg (A := ℂ))
  inner_self := by simp
  inner_op_smul_right {a x y} := by
    rw [← op_unop a, op_smul_eq_smul (unop a) y, inner_smul_right_complex, smul_eq_mul, mul_comm,
      op_mul]
  inner_smul_right_complex {z x y} := by rw [inner_smul_right_complex, op_smul]
  star_inner x y := by rw [← unop_inj, unop_star, unop_op, unop_op, star_inner]
  norm_eq_sqrt_norm_inner_self x := by
    rw [MulOpposite.norm_op]
    exact _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := ℂ) x

/-- Benchmark on `ℓ²(ℕ, ℂ)`: the creation operator associated to the unit basis vector `e₀` has
unit operator norm. -/
@[grind =] theorem norm_rightCreation_lpNatBasisZero :
    ‖rightCreation ℂ _root_.CStarModule.AdjointableEnd.lpNatBasisZero‖ = 1 := by
  rw [norm_rightCreation, _root_.CStarModule.AdjointableEnd.norm_lpNatBasisZero]

/-- Benchmark on `ℓ²(ℕ, ℂ)`: the annihilation operator associated to the unit basis vector `e₀`
has unit operator norm. -/
@[grind =] theorem norm_leftInnerMap_lpNatBasisZero :
    ‖leftInnerMap ℂ _root_.CStarModule.AdjointableEnd.lpNatBasisZero‖ = 1 := by
  rw [norm_leftInnerMap, _root_.CStarModule.AdjointableEnd.norm_lpNatBasisZero]

/-- Benchmark on `ℓ²(ℕ, ℂ)`: the self rank-one projection `θ_{e₀, e₀}` has unit operator norm. -/
@[grind =] theorem norm_rankOne_lpNatBasisZero_self :
    ‖_root_.CStarModule.AdjointableMap.rankOne ℂ
      _root_.CStarModule.AdjointableEnd.lpNatBasisZero
      _root_.CStarModule.AdjointableEnd.lpNatBasisZero‖ = 1 := by
  rw [AdjointableMap.norm_rankOne_self, _root_.CStarModule.AdjointableEnd.norm_lpNatBasisZero,
    one_pow]

/-- Non-tautology witness for `AdjointableMap.compactSubmodule`: on `ℓ²(ℕ, ℂ)`, the identity
operator does not belong to `compactSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem id_notMem_compactSubmodule_lp_nat :
    (_root_.CStarModule.AdjointableMap.id :
      _root_.CStarModule.AdjointableMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)) ∉
      AdjointableMap.compactSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [AdjointableMap.mem_compactSubmodule_self_iff]
  exact _root_.CStarModule.AdjointableEnd.one_notMem_compactIdeal_lp_nat

end LpBenchmark

end PaperLib.CStarModule
