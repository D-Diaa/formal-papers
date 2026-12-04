/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CStarModule.Submodule
public import Mathlib.Algebra.Star.StarProjection

/-!
# Orthogonal Projections onto Complemented Submodules in Hilbert `C*`-Modules

This module constructs the canonical adjointable star projection `CStarModule.starProjection` onto
any orthogonally complemented submodule `W` of a complete Hilbert `C*`-module (`CStarModule A E`),
develops its `IsStarProjection` and uniqueness API, and proves invertible-image complementation and
projection intertwining.

## Main declarations

* `CStarModule.existsUnique_add_of_isOrthogonallyComplemented`: unique orthogonal decomposition
  `x = m + (x - m)` with `m ∈ W` and `x - m ∈ orthogonal A (W : Set E)`.
* `CStarModule.starProjection`: the bundled adjointable projection `AdjointableEnd A E` onto an
  orthogonally complemented submodule `W`.
* `CStarModule.isStarProjection_starProjection`, `CStarModule.starProjection_eq_self_iff`,
  `CStarModule.starProjection_eq_zero_iff`, `CStarModule.range_starProjection`,
  `CStarModule.ker_starProjection`, `CStarModule.norm_starProjection_le`,
  `CStarModule.starProjection_eq_of_isStarProjection_range_eq`: `⋆`-projection algebra,
  range/kernel identification, contractivity, and uniqueness.
* `CStarModule.one_sub_starProjection`, `CStarModule.starProjection_bot`,
  `CStarModule.starProjection_top`, `CStarModule.starProjection_mul_of_le`,
  `CStarModule.isOrthogonallyComplemented_range_of_isStarProjection`: lattice and complement
  identities.
* `CStarModule.isOrthogonallyComplemented_map_of_isUnit` and
  `CStarModule.starProjection_mul_star_mul_starProjection_map`: orthogonal complementation of
  `T(W)` when `T` is invertible with `(star T * T)(W) ⊆ W`, and the projection intertwining
  identity `P_W * star T * P_{T W} = P_W * star T`.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra

namespace CStarModule

open PaperLib.CStarModule

section UniqueDecomp

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Every vector `x : E` admits a unique decomposition `x = m + (x - m)` with `m ∈ W` and
`x - m ∈ orthogonal A (W : Set E)` whenever `W` is orthogonally complemented. -/
theorem existsUnique_add_of_isOrthogonallyComplemented {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    ∃! m : E, m ∈ W ∧ x - m ∈ orthogonal A (W : Set E) := by
  obtain ⟨m, hm, n, hn, rfl⟩ := isOrthogonallyComplemented_iff_forall_exists_add.mp hW x
  refine ⟨m, ⟨hm, by simpa using hn⟩, fun m' ⟨hm', hn'⟩ ↦ ?_⟩
  have hmemW : m' - m ∈ W := W.sub_mem hm' hm
  have hmemO : m' - m ∈ orthogonal A (W : Set E) := by
    have heq : m' - m = (m + n - m) - (m + n - m') := by abel
    rw [heq]
    refine (orthogonal A (W : Set E)).sub_mem ?_ hn'
    simpa using hn
  have h0 : m' - m = 0 :=
    Submodule.disjoint_def.mp (disjoint_orthogonal A W) (m' - m) hmemW hmemO
  exact sub_eq_zero.mp h0

private noncomputable def starProjectionFun (W : Submodule ℂ E)
    (hW : IsOrthogonallyComplemented A W) (x : E) : E :=
  Classical.choose (existsUnique_add_of_isOrthogonallyComplemented hW x)

private lemma starProjectionFun_mem {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    starProjectionFun W hW x ∈ W :=
  (Classical.choose_spec (existsUnique_add_of_isOrthogonallyComplemented hW x)).1.1

private lemma sub_starProjectionFun_mem_orthogonal {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    x - starProjectionFun W hW x ∈ orthogonal A (W : Set E) :=
  (Classical.choose_spec (existsUnique_add_of_isOrthogonallyComplemented hW x)).1.2

private lemma starProjectionFun_isAdjointPair {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    IsAdjointPair A (starProjectionFun W hW) (starProjectionFun W hW) := by
  intro x y
  let p := starProjectionFun W hW
  have hy : y = p y + (y - p y) := (add_sub_cancel (p y) y).symm
  have hx : x = p x + (x - p x) := (add_sub_cancel (p x) x).symm
  have hR : ⟪p x, y - p y⟫_A = 0 :=
    (mem_orthogonal_iff.mp (sub_starProjectionFun_mem_orthogonal hW y))
      (p x) (starProjectionFun_mem hW x)
  have hL : ⟪x - p x, p y⟫_A = 0 :=
    (mem_orthogonal_iff'.mp (sub_starProjectionFun_mem_orthogonal hW x))
      (p y) (starProjectionFun_mem hW y)
  calc
    ⟪p x, y⟫_A = ⟪p x, p y + (y - p y)⟫_A := by nth_rw 1 [hy]
    _ = ⟪p x, p y⟫_A + ⟪p x, y - p y⟫_A := inner_add_right
    _ = ⟪p x, p y⟫_A := by rw [hR, add_zero]
    _ = ⟪p x, p y⟫_A + ⟪x - p x, p y⟫_A := by rw [hL, add_zero]
    _ = ⟪p x + (x - p x), p y⟫_A := inner_add_left.symm
    _ = ⟪x, p y⟫_A := by nth_rw 1 [← hx]

end UniqueDecomp

section ProjectionDef

variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- The bundled adjointable orthogonal star projection `AdjointableEnd A E` onto an
orthogonally complemented submodule `W` of a complete Hilbert `C*`-module `E`. -/
noncomputable def starProjection (W : Submodule ℂ E)
    (hW : IsOrthogonallyComplemented A W) : AdjointableEnd A E :=
  AdjointableMap.ofIsAdjointPair (starProjectionFun W hW) (starProjectionFun W hW)
    (starProjectionFun_isAdjointPair hW)

end ProjectionDef

section ProjectionAPI

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Every value `starProjection A W hW x` lies in `W`. -/
lemma starProjection_mem {W : Submodule ℂ E} (hW : IsOrthogonallyComplemented A W)
    (x : E) : starProjection A W hW x ∈ W :=
  starProjectionFun_mem hW x

/-- Every residual `x - starProjection A W hW x` lies in `orthogonal A (W : Set E)`. -/
lemma sub_starProjection_mem_orthogonal {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    x - starProjection A W hW x ∈ orthogonal A (W : Set E) :=
  sub_starProjectionFun_mem_orthogonal hW x

/-- Uniqueness characterization of `starProjection A W hW x`: any `m ∈ W` with
`x - m ∈ orthogonal A (W : Set E)` equals `starProjection A W hW x`. -/
theorem eq_starProjection_of_mem_of_sub_mem {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {x m : E}
    (hm : m ∈ W) (hn : x - m ∈ orthogonal A (W : Set E)) :
    m = starProjection A W hW x := by
  have hun := (Classical.choose_spec (existsUnique_add_of_isOrthogonallyComplemented hW x)).2
  exact hun m ⟨hm, hn⟩

/-- `starProjection A W hW` is self-adjoint in `AdjointableEnd A E`. -/
theorem isSelfAdjoint_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    IsSelfAdjoint (starProjection A W hW) :=
  AdjointableMap.ext fun _ ↦ rfl

@[simp, grind =] lemma star_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    star (starProjection A W hW) = starProjection A W hW :=
  isSelfAdjoint_starProjection hW

@[simp, grind =] lemma symm_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    (starProjection A W hW).symm = starProjection A W hW :=
  isSelfAdjoint_starProjection hW

@[simp, grind =] lemma adjoint_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    (starProjection A W hW).adjoint = (starProjection A W hW).toContinuousLinearMap :=
  congrArg AdjointableMap.toContinuousLinearMap (star_starProjection hW)

/-- Pointwise idempotence of `starProjection A W hW`. -/
@[simp, grind =] lemma starProjection_apply_self {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    starProjection A W hW (starProjection A W hW x) =
      starProjection A W hW x := by
  symm
  refine eq_starProjection_of_mem_of_sub_mem hW (starProjection_mem hW x) ?_
  rw [sub_self]
  exact (orthogonal A (W : Set E)).zero_mem

/-- Algebraic idempotence `P * P = P` for `starProjection A W hW`. -/
@[simp, grind =] lemma starProjection_mul_self {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    starProjection A W hW * starProjection A W hW = starProjection A W hW :=
  AdjointableMap.ext (starProjection_apply_self hW)

/-- Composition idempotence `P.comp P = P` for `starProjection A W hW`. -/
@[simp, grind =] lemma starProjection_comp_self {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    (starProjection A W hW).comp (starProjection A W hW) =
      starProjection A W hW :=
  starProjection_mul_self hW

/-- Every `starProjection A W hW` is a star projection in `AdjointableEnd A E`. -/
theorem isStarProjection_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    IsStarProjection (starProjection A W hW) :=
  ⟨starProjection_mul_self hW, star_starProjection hW⟩

/-- Fixed-point characterization: `starProjection A W hW x = x` if and only if `x ∈ W`. -/
theorem starProjection_eq_self_iff {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {x : E} :
    starProjection A W hW x = x ↔ x ∈ W := by
  refine ⟨fun h ↦ h ▸ starProjection_mem hW x, fun hx ↦ ?_⟩
  symm
  refine eq_starProjection_of_mem_of_sub_mem hW hx ?_
  rw [sub_self]
  exact (orthogonal A (W : Set E)).zero_mem

/-- `starProjection A W hW` fixes every vector in `W`. -/
lemma starProjection_eq_self_of_mem {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {x : E} (hx : x ∈ W) :
    starProjection A W hW x = x :=
  (starProjection_eq_self_iff hW).mpr hx

/-- Kernel characterization: `starProjection A W hW x = 0` if and only if
`x ∈ orthogonal A (W : Set E)`. -/
theorem starProjection_eq_zero_iff {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {x : E} :
    starProjection A W hW x = 0 ↔ x ∈ orthogonal A (W : Set E) := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hmem := sub_starProjection_mem_orthogonal hW x
    simpa [h] using hmem
  · symm
    refine eq_starProjection_of_mem_of_sub_mem hW W.zero_mem ?_
    simpa using hx

/-- `starProjection A W hW` annihilates every vector in `orthogonal A (W : Set E)`. -/
lemma starProjection_eq_zero_of_mem_orthogonal {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {x : E} (hx : x ∈ orthogonal A (W : Set E)) :
    starProjection A W hW x = 0 :=
  (starProjection_eq_zero_iff hW).mpr hx

/-- The range of `starProjection A W hW` equals `W`. -/
@[simp, grind =] theorem range_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    AdjointableMap.range (starProjection A W hW) = W := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact starProjection_mem hW y,
    fun hx ↦ ⟨x, starProjection_eq_self_of_mem hW hx⟩⟩

/-- The kernel of `starProjection A W hW` equals `orthogonal A (W : Set E)`. -/
@[simp, grind =] theorem ker_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    AdjointableMap.ker (starProjection A W hW) = orthogonal A (W : Set E) := by
  ext x
  exact starProjection_eq_zero_iff hW

/-- Inner-product absorption on the left: `⟪P x, y⟫_A = ⟪P x, P y⟫_A`. -/
theorem inner_starProjection_left {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x y : E) :
    ⟪starProjection A W hW x, y⟫_A =
      ⟪starProjection A W hW x, starProjection A W hW y⟫_A := by
  calc
    ⟪starProjection A W hW x, y⟫_A
      = ⟪x, (starProjection A W hW).adjoint y⟫_A :=
        (starProjection A W hW).inner_map_left x y
    _ = ⟪x, starProjection A W hW y⟫_A := by
        rw [adjoint_starProjection, AdjointableMap.toContinuousLinearMap_apply]
    _ = ⟪x, starProjection A W hW (starProjection A W hW y)⟫_A := by
        rw [starProjection_apply_self]
    _ = ⟪x, (starProjection A W hW).adjoint (starProjection A W hW y)⟫_A := by
        rw [adjoint_starProjection, AdjointableMap.toContinuousLinearMap_apply]
    _ = ⟪starProjection A W hW x, starProjection A W hW y⟫_A :=
        ((starProjection A W hW).inner_map_left x (starProjection A W hW y)).symm

/-- Inner-product absorption on the right: `⟪x, P y⟫_A = ⟪P x, P y⟫_A`. -/
theorem inner_starProjection_right {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x y : E) :
    ⟪x, starProjection A W hW y⟫_A =
      ⟪starProjection A W hW x, starProjection A W hW y⟫_A := by
  calc
    ⟪x, starProjection A W hW y⟫_A
      = ⟪(starProjection A W hW).adjoint x, y⟫_A :=
        (starProjection A W hW).inner_map_right x y
    _ = ⟪starProjection A W hW x, y⟫_A := by
        rw [adjoint_starProjection, AdjointableMap.toContinuousLinearMap_apply]
    _ = ⟪starProjection A W hW x, starProjection A W hW y⟫_A :=
        inner_starProjection_left hW x y

/-- Pythagorean `A`-inner-product bound `⟪P x, P x⟫_A ≤ ⟪x, x⟫_A`. -/
theorem inner_starProjection_self_le {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    ⟪starProjection A W hW x, starProjection A W hW x⟫_A ≤ ⟪x, x⟫_A := by
  have horth : ⟪starProjection A W hW x, x - starProjection A W hW x⟫_A = 0 :=
    (mem_orthogonal_iff.mp (sub_starProjection_mem_orthogonal hW x))
      (starProjection A W hW x) (starProjection_mem hW x)
  have hle := inner_self_le_inner_add_of_mem_orthogonal horth
  simpa [add_sub_cancel] using hle

/-- Pointwise norm contractivity `‖starProjection A W hW x‖ ≤ ‖x‖`. -/
theorem norm_starProjection_apply_le {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) (x : E) :
    ‖starProjection A W hW x‖ ≤ ‖x‖ := by
  have horth : ⟪starProjection A W hW x, x - starProjection A W hW x⟫_A = 0 :=
    (mem_orthogonal_iff.mp (sub_starProjection_mem_orthogonal hW x))
      (starProjection A W hW x) (starProjection_mem hW x)
  have hle := norm_le_norm_add_of_mem_orthogonal horth
  simpa [add_sub_cancel] using hle

/-- Operator norm contractivity `‖starProjection A W hW‖ ≤ 1`. -/
theorem norm_starProjection_le {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    ‖starProjection A W hW‖ ≤ 1 :=
  (starProjection A W hW).opNorm_le_bound zero_le_one fun x ↦ by
    simpa [one_mul] using norm_starProjection_apply_le hW x

/-- Uniqueness of the orthogonal projection: any `IsStarProjection P` with `P.range = W` equals
`starProjection A W hW`. -/
theorem starProjection_eq_of_isStarProjection_range_eq {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {P : AdjointableEnd A E}
    (hP : IsStarProjection P) (hPW : AdjointableMap.range P = W) :
    P = starProjection A W hW := by
  refine AdjointableMap.ext fun x ↦ ?_
  refine eq_starProjection_of_mem_of_sub_mem hW ?_ ?_
  · rw [← hPW]
    exact AdjointableMap.mem_range_self P x
  · rw [mem_orthogonal_iff, ← hPW]
    rintro _ ⟨z, rfl⟩
    have hP_adj : P.adjoint = P.toContinuousLinearMap :=
      congrArg AdjointableMap.toContinuousLinearMap hP.isSelfAdjoint.star_eq
    have hPP : P (P x) = P x :=
      congrArg (fun Q : AdjointableEnd A E ↦ Q x) hP.isIdempotentElem
    change ⟪P z, x - P x⟫_A = 0
    rw [P.inner_map_left, hP_adj]
    change ⟪z, P (x - P x)⟫_A = 0
    rw [map_sub, hPP, sub_self, inner_zero_right]

/-- The complementary projection `1 - P_W` is the star projection onto `Wᗮ`. -/
theorem one_sub_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) :
    1 - starProjection A W hW =
      starProjection A (orthogonal A (W : Set E)) hW.orthogonal := by
  refine starProjection_eq_of_isStarProjection_range_eq hW.orthogonal
    (isStarProjection_starProjection hW).one_sub ?_
  ext x
  simp only [AdjointableMap.mem_range, AdjointableMap.sub_apply', AdjointableMap.one_apply]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact sub_starProjection_mem_orthogonal hW y
  · rw [starProjection_eq_zero_of_mem_orthogonal hW hx, sub_zero]

/-- Inclusion absorption on the left: if `W₁ ≤ W₂`, then `P_{W₂} * P_{W₁} = P_{W₁}`. -/
theorem starProjection_mul_of_le {W₁ W₂ : Submodule ℂ E}
    (hW₁ : IsOrthogonallyComplemented A W₁) (hW₂ : IsOrthogonallyComplemented A W₂)
    (hle : W₁ ≤ W₂) :
    starProjection A W₂ hW₂ * starProjection A W₁ hW₁ =
      starProjection A W₁ hW₁ :=
  AdjointableMap.ext fun x ↦
    starProjection_eq_self_of_mem hW₂ (hle (starProjection_mem hW₁ x))

/-- Inclusion absorption on the right: if `W₁ ≤ W₂`, then `P_{W₁} * P_{W₂} = P_{W₁}`. -/
theorem mul_starProjection_of_le {W₁ W₂ : Submodule ℂ E}
    (hW₁ : IsOrthogonallyComplemented A W₁) (hW₂ : IsOrthogonallyComplemented A W₂)
    (hle : W₁ ≤ W₂) :
    starProjection A W₁ hW₁ * starProjection A W₂ hW₂ =
      starProjection A W₁ hW₁ := by
  have hst := congrArg star (starProjection_mul_of_le hW₁ hW₂ hle)
  simpa [star_mul, star_starProjection] using hst

end ProjectionAPI

section StarProjectionRange

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The range of any `IsStarProjection` in `AdjointableEnd A E` is orthogonally complemented. -/
theorem isOrthogonallyComplemented_range_of_isStarProjection {P : AdjointableEnd A E}
    (hP : IsStarProjection P) : IsOrthogonallyComplemented A (AdjointableMap.range P) := by
  rw [isOrthogonallyComplemented_iff_forall_exists_add]
  refine fun x ↦ ⟨P x, AdjointableMap.mem_range_self P x, x - P x, ?_, add_sub_cancel _ _⟩
  rw [mem_orthogonal_iff]
  rintro _ ⟨y, rfl⟩
  have hP_adj : P.adjoint = P.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hP.isSelfAdjoint.star_eq
  have hPP : P (P x) = P x :=
    congrArg (fun Q : AdjointableEnd A E ↦ Q x) hP.isIdempotentElem
  change ⟪P y, x - P x⟫_A = 0
  rw [P.inner_map_left, hP_adj]
  change ⟪y, P (x - P x)⟫_A = 0
  rw [map_sub, hPP, sub_self, inner_zero_right]

end StarProjectionRange

section BotTop

variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- The orthogonal star projection onto `⊥` is `0`. -/
theorem starProjection_bot :
    starProjection A (⊥ : Submodule ℂ E) (isOrthogonallyComplemented_bot (A := A)) = 0 :=
  (starProjection_eq_of_isStarProjection_range_eq
    (isOrthogonallyComplemented_bot (A := A)) (IsStarProjection.zero _)
    AdjointableMap.range_zero).symm

/-- The orthogonal star projection onto `⊤` is `1`. -/
theorem starProjection_top :
    starProjection A (⊤ : Submodule ℂ E) (isOrthogonallyComplemented_top (A := A)) = 1 :=
  (starProjection_eq_of_isStarProjection_range_eq
    (isOrthogonallyComplemented_top (A := A)) (IsStarProjection.one _)
    AdjointableEnd.range_one).symm

end BotTop

section InvertibleImage

section InvertibleComplementation

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- If `W` is orthogonally complemented in `E` and `T : AdjointableEnd A E` is invertible with
`(star T * T) w ∈ W` for every `w ∈ W`, then `T(W)` is orthogonally complemented in `E`. -/
theorem isOrthogonallyComplemented_map_of_isUnit {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {T : AdjointableEnd A E} (hT : IsUnit T)
    (hinv : ∀ w ∈ W, (star T * T) w ∈ W) :
    IsOrthogonallyComplemented A (W.map T.toContinuousLinearMap.toLinearMap) := by
  rw [isOrthogonallyComplemented_iff_forall_exists_add]
  intro x
  let Tinv : AdjointableEnd A E := ↑hT.unit⁻¹
  have hT_Tinv : T * Tinv = 1 := hT.unit.mul_inv
  obtain ⟨m, hm, n, hn, hmn⟩ :=
    isOrthogonallyComplemented_iff_forall_exists_add.mp hW (Tinv x)
  refine ⟨T m, ⟨m, hm, rfl⟩, T n, ?_, ?_⟩
  · rw [mem_orthogonal_iff]
    rintro _ ⟨w, hw, rfl⟩
    change ⟪T w, T n⟫_A = 0
    rw [T.inner_map_right]
    change ⟪(star T * T) w, n⟫_A = 0
    exact (mem_orthogonal_iff.mp hn) ((star T * T) w) (hinv w hw)
  · calc
      T m + T n = T (m + n) := (map_add T m n).symm
      _ = T (Tinv x) := by rw [hmn]
      _ = (T * Tinv) x := rfl
      _ = x := by rw [hT_Tinv, AdjointableMap.one_apply]

end InvertibleComplementation

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Projection intertwining identity: whenever both `W` and `T(W)` are orthogonally complemented,
`P_W * star T * P_{T W} = P_W * star T`. -/
theorem starProjection_mul_star_mul_starProjection_map {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {T : AdjointableEnd A E}
    (hTW : IsOrthogonallyComplemented A (W.map T.toContinuousLinearMap.toLinearMap)) :
    starProjection A W hW * star T *
        starProjection A (W.map T.toContinuousLinearMap.toLinearMap) hTW =
      starProjection A W hW * star T := by
  let PW := starProjection A W hW
  let PTW := starProjection A (W.map T.toContinuousLinearMap.toLinearMap) hTW
  refine AdjointableMap.ext fun x ↦ ?_
  change PW ((star T) (PTW x)) = PW ((star T) x)
  symm
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine starProjection_eq_zero_of_mem_orthogonal hW ?_
  rw [mem_orthogonal_iff]
  intro w hw
  rw [AdjointableMap.star_apply, ← T.inner_map_left]
  exact (mem_orthogonal_iff.mp (sub_starProjection_mem_orthogonal hTW x))
    (T w) ⟨w, hw, rfl⟩

/-- Adjoint projection intertwining identity: whenever both `W` and `T(W)` are orthogonally
complemented, `P_{T W} * T * P_W = T * P_W`. -/
theorem starProjection_map_mul_mul_starProjection {W : Submodule ℂ E}
    (hW : IsOrthogonallyComplemented A W) {T : AdjointableEnd A E}
    (hTW : IsOrthogonallyComplemented A (W.map T.toContinuousLinearMap.toLinearMap)) :
    starProjection A (W.map T.toContinuousLinearMap.toLinearMap) hTW * T *
        starProjection A W hW =
      T * starProjection A W hW := by
  have hst := congrArg star (starProjection_mul_star_mul_starProjection_map hW hTW)
  simpa [mul_assoc, star_mul, star_starProjection] using hst

end InvertibleImage

section ConcreteWitnesses

/-- Concrete positive witness on the nontrivial 2D Hilbert space `WithCStarModule ℂ (ℂ × ℂ)`:
there exist a proper nontrivial orthogonally complemented submodule `W` (`W ≠ ⊥`, `W ≠ ⊤`) and an
invertible non-identity operator `T` preserving `W` under `star T * T` such that `T(W)` is
orthogonally complemented and `P_W * star T * P_{T W} = P_W * star T`. -/
theorem starProjection_prod_first_intertwining :
    ∃ (W : Submodule ℂ (WithCStarModule ℂ (ℂ × ℂ)))
      (T : AdjointableEnd ℂ (WithCStarModule ℂ (ℂ × ℂ)))
      (hW : IsOrthogonallyComplemented ℂ W)
      (hTW : IsOrthogonallyComplemented ℂ (W.map T.toContinuousLinearMap.toLinearMap)),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ T ≠ 1 ∧ IsUnit T ∧
        starProjection ℂ W hW * star T *
            starProjection ℂ (W.map T.toContinuousLinearMap.toLinearMap) hTW =
          starProjection ℂ W hW * star T := by
  let e := WithCStarModule.equiv ℂ (ℂ × ℂ)
  let W : Submodule ℂ (WithCStarModule ℂ (ℂ × ℂ)) :=
    { carrier := {x | (e x).2 = 0}
      add_mem' := fun {x y} hx hy ↦ by
        change (e x).2 + (e y).2 = 0
        rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * (e x).2 = 0
        rw [hx, mul_zero] }
  have hW : IsOrthogonallyComplemented ℂ W := by
    rw [isOrthogonallyComplemented_iff_forall_exists_add]
    intro x
    refine ⟨e.symm ((e x).1, 0), rfl, e.symm (0, (e x).2), ?_, ?_⟩
    · rw [mem_orthogonal_iff]
      intro y hy
      have hy2 : y.2 = 0 := hy
      rw [WithCStarModule.prod_inner]
      change (0 : ℂ) * star y.1 + (e x).2 * star y.2 = 0
      simp [hy2]
    · apply e.injective
      ext <;> simp [e]
  let Tfun : WithCStarModule ℂ (ℂ × ℂ) → WithCStarModule ℂ (ℂ × ℂ) := fun x ↦
    e.symm (2 * (e x).1, 3 * (e x).2)
  let T : AdjointableEnd ℂ (WithCStarModule ℂ (ℂ × ℂ)) :=
    AdjointableMap.ofIsAdjointPair Tfun Tfun fun x y ↦ by
      simp only [Tfun, WithCStarModule.prod_inner]
      change (e y).1 * star (2 * (e x).1) + (e y).2 * star (3 * (e x).2) =
        2 * (e y).1 * star (e x).1 + 3 * (e y).2 * star (e x).2
      simp only [star_mul, Complex.star_def, map_ofNat]
      ring
  have hT : IsUnit T := by
    let TinvFun : WithCStarModule ℂ (ℂ × ℂ) → WithCStarModule ℂ (ℂ × ℂ) := fun x ↦
      e.symm (2⁻¹ * (e x).1, 3⁻¹ * (e x).2)
    let Tinv : AdjointableEnd ℂ (WithCStarModule ℂ (ℂ × ℂ)) :=
      AdjointableMap.ofIsAdjointPair TinvFun TinvFun fun x y ↦ by
        simp only [TinvFun, WithCStarModule.prod_inner]
        change (e y).1 * star (2⁻¹ * (e x).1) + (e y).2 * star (3⁻¹ * (e x).2) =
          2⁻¹ * (e y).1 * star (e x).1 + 3⁻¹ * (e y).2 * star (e x).2
        simp only [star_mul, Complex.star_def, map_inv₀, map_ofNat]
        ring
    refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
    · ext x
      apply e.injective
      ext
      · change 2 * (2⁻¹ * (e x).1) = (e x).1; ring
      · change 3 * (3⁻¹ * (e x).2) = (e x).2; ring
    · ext x
      apply e.injective
      ext
      · change 2⁻¹ * (2 * (e x).1) = (e x).1; ring
      · change 3⁻¹ * (3 * (e x).2) = (e x).2; ring
  have hTW : IsOrthogonallyComplemented ℂ (W.map T.toContinuousLinearMap.toLinearMap) :=
    isOrthogonallyComplemented_map_of_isUnit hW hT fun w hw ↦ by
      have hw2 : (e w).2 = 0 := hw
      change 3 * (3 * (e w).2) = 0
      rw [hw2, mul_zero, mul_zero]
  refine ⟨W, T, hW, hTW, ?_, ?_, ?_, hT, starProjection_mul_star_mul_starProjection_map hW hTW⟩
  · intro hbot
    have hmem : e.symm (1, 0) ∈ W := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun x ↦ (e x).1) hmem
    simp [e] at h1
  · intro htop
    have hmem : e.symm (0, 1) ∈ W := by rw [htop]; trivial
    have h1 : (1 : ℂ) = 0 := hmem
    exact one_ne_zero h1
  · intro h1
    have hx := congrArg
      (fun f : AdjointableEnd ℂ (WithCStarModule ℂ (ℂ × ℂ)) ↦ (e (f (e.symm (1, 0)))).1) h1
    change (2 : ℂ) * 1 = 1 at hx
    norm_num at hx

/-- Sharpness witness (failure without orthogonal complementation): no adjointable star projection
in `C([0, 1], ℂ)` can have range equal to Wegge-Olsen's closed submodule `{f | f 0 = 0}`. -/
theorem not_exists_isStarProjection_range_eq_unitIntervalZeroSubmodule :
    ¬ ∃ P : AdjointableEnd C(unitInterval, ℂ) C(unitInterval, ℂ),
      IsStarProjection P ∧ AdjointableMap.range P = unitIntervalZeroSubmodule := by
  rintro ⟨P, hP, hPrng⟩
  have hcomp := isOrthogonallyComplemented_range_of_isStarProjection hP
  rw [hPrng] at hcomp
  exact not_isOrthogonallyComplemented_unitIntervalZeroSubmodule hcomp

end ConcreteWitnesses

end CStarModule
