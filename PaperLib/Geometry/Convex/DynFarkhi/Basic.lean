/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.MinkowskiNorm

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Gauge Convexification Distance, Two-Point Variance Bound, and the Symmetric Dyn–Farkhi Conjecture

This module develops the Minkowski-gauge point-to-set distance `PaperLib.Convex.gaugeInfDist` and
the gauge convexification functional `PaperLib.Convex.gaugeHullDist` measuring the $K$-Hausdorff
distance from a subset $S \subseteq E$ to its convex hull $\mathrm{conv}(S)$:
$$d^{(K)}(x, S) = \inf_{s \in S} \mathrm{gauge}_K(x - s), \qquad
  d^{(K)}(S) = \sup_{x \in \mathrm{conv}(S)} d^{(K)}(x, S).$$
When $K$ is the closed unit ball of a real normed space, $d^{(K)}(S)$ coincides with the metric
Hausdorff distance $d_H(S, \mathrm{conv}(S))$. It also formalizes the symmetric planar Dyn–Farkhi
conjecture (`PaperLib.Convex.symmetricPlanarDynFarkhiConjecture`), the two-point Euclidean
parallelogram variance bound, and exact two-point sharpness of the constant $1 / 2$. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Convex.gaugeInfDist`: point-to-set distance from `x` to `S` in the Minkowski gauge of
  `K`.
* `PaperLib.Convex.gaugeHullDist`: gauge convexification distance of `S` with respect to `K`.
* `PaperLib.Convex.symmetricPlanarDynFarkhiConjecture`: the symmetric planar Dyn–Farkhi
  conjecture in `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.Convex.isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq`: equivalence between
  `Convex.IsCenteredSymmetricConvexBody K` and `Convex.IsConvexBody K ∧ -K = K` in finite
  dimensions.
* `PaperLib.Convex.abs_gaugeInfDist_sub_le`, `PaperLib.Convex.continuous_gaugeInfDist`,
  `PaperLib.Convex.exists_mem_gaugeInfDist_eq`,
  `PaperLib.Convex.exists_mem_convexHull_gaugeInfDist_eq`,
  `PaperLib.Convex.gaugeHullDist_eq_zero_iff_convex`,
  `PaperLib.Convex.gaugeHullDist_pos_iff_not_convex`: regularity, attainment, and convexity
  characterization of `gaugeHullDist`.
* `PaperLib.Convex.gaugeHullDist_vadd`, `PaperLib.Convex.gaugeHullDist_neg`,
  `PaperLib.Convex.gaugeHullDist_smul`, `PaperLib.Convex.gaugeHullDist_image_linearEquiv`,
  `PaperLib.Convex.gaugeHullDist_closedBall_one_eq_hausdorffDist`,
  `PaperLib.Convex.gaugeHullDist_pair`: affine/linear equivariance, metric Hausdorff bridge, and
  the exact two-point formula.
* `PaperLib.Convex.gaugeHullDist_add_le_of_convex_left`,
  `PaperLib.Convex.gaugeHullDist_add_le_of_convex_right`,
  `PaperLib.Convex.exists_mem_pair_add_pair_norm_sub_sq_le`,
  `PaperLib.Convex.gaugeHullDist_closedBall_add_pair_sq_le`,
  `PaperLib.Convex.hausdorffDist_add_pair_convexHull_sq_le`: one-sided sumset bounds and the
  two-point Euclidean Dyn–Farkhi variance inequality.
* `PaperLib.Convex.gaugeHullDist_half_add_self_pair`,
  `PaperLib.Convex.hausdorffDist_half_add_self_pair`,
  `PaperLib.Convex.not_forall_gaugeHullDist_half_add_self_le_of_lt_half`,
  `PaperLib.Convex.not_forall_hausdorffDist_half_add_self_le_of_lt_half`: exact two-point identity
  and sharpness of the constant `1 / 2`.

## References

* R. M. Starr, *Quasi-Equilibria in Markets with Non-Convex Preferences*, Econometrica 37 (1969),
  25–38, `doi:10.2307/1909201`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* N. Dyn and E. Farkhi, *Set-valued approximations with Minkowski averages* / convexification by
  Minkowski averages (2004).
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139003858`.
* M. Fradelizi, M. Madiman, A. Marsiglietti, and A. Zvavitch, *The convexification effect of
  Minkowski summation*, EMS Surveys in Mathematical Sciences 5 (2018), 1–64,
  `doi:10.4171/emss/26`.
* M. Meyer, *Norm rigidity and equality cases for the Dyn–Farkhi inequality* (2026).

## Tags

convexification, Minkowski gauge, Hausdorff distance, Dyn–Farkhi inequality
-/

public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Convex

open _root_.Convex

/-! ### Centered symmetric convex body bridge -/

section CenteredSymmetricBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A centered symmetric convex body satisfies `-K = K`. -/
theorem IsCenteredSymmetricConvexBody.neg_eq {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) : -K = K :=
  Set.ext fun _ ↦ hK.neg_mem_iff

/-- In finite dimension, a centered symmetric convex body is a full-dimensional convex body. -/
theorem IsCenteredSymmetricConvexBody.isConvexBody [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) : IsConvexBody K :=
  isConvexBody_iff.mpr
    ⟨hK.convex, isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded, ⟨0, hK.zero_mem_interior⟩⟩

/-- In a finite-dimensional real normed space, a subset `K` is a centered symmetric convex body if
and only if `K` is a full-dimensional convex body satisfying `-K = K`. -/
theorem isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq [FiniteDimensional ℝ E]
    {K : Set E} : IsCenteredSymmetricConvexBody K ↔ IsConvexBody K ∧ -K = K := by
  refine ⟨fun hK ↦ ⟨IsCenteredSymmetricConvexBody.isConvexBody hK,
    IsCenteredSymmetricConvexBody.neg_eq hK⟩, fun ⟨hB, hsym⟩ ↦ ?_⟩
  rw [isCenteredSymmetricConvexBody_iff]
  refine ⟨hB.convex, hB.isClosed, hB.isBounded, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hB.nonempty_interior
    have hnp : -p ∈ interior K := by
      have hp' : -p ∈ (Homeomorph.neg E) '' interior K := ⟨p, hp, rfl⟩
      have heq : (Homeomorph.neg E) '' K = K := by
        ext z; simp only [Homeomorph.coe_neg, image_neg_eq_neg, hsym]
      rwa [(Homeomorph.neg E).image_interior, heq] at hp'
    have hmid := hB.convex.interior hp hnp (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa [smul_neg] using hmid
  · have hnx : -x ∈ -K := neg_mem_neg.mpr hx
    rwa [hsym] at hnx

end CenteredSymmetricBridge

/-! ### Gauge point-to-set distance and convexification functional -/

private lemma add_singleton_eq_vadd {E : Type*} [AddCommMonoid E] (S : Set E) (c : E) :
    S + {c} = c +ᵥ S := by
  ext y; simp only [add_singleton, mem_image, mem_vadd_set, vadd_eq_add]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [add_comm]

private lemma smul_add_smul_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : ℝ} (huv : u + v = 1) (a b : E) : (u • a + v • b) - a = v • (b - a) := by
  calc (u • a + v • b) - a = (u • a + v • b) - (u + v) • a := by rw [huv, one_smul]
    _ = v • (b - a) := by module

private lemma smul_add_smul_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : ℝ} (huv : u + v = 1) (a b : E) : (u • a + v • b) - b = (-u) • (b - a) := by
  calc (u • a + v • b) - b = (u • a + v • b) - (u + v) • b := by rw [huv, one_smul]
    _ = (-u) • (b - a) := by module

section AlgebraicAPI

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Point-to-set distance from `x` to `S` measured in the Minkowski gauge of `K`:
`sInf ((fun s ↦ gauge K (x - s)) '' S)`. -/
@[expose] noncomputable def gaugeInfDist (K S : Set E) (x : E) : ℝ :=
  sInf ((fun s ↦ gauge K (x - s)) '' S)

/-- Gauge convexification distance of `S` with respect to `K`: the supremum of `gaugeInfDist K S`
over `convexHull ℝ S`. -/
@[expose] noncomputable def gaugeHullDist (K S : Set E) : ℝ :=
  sSup (gaugeInfDist K S '' convexHull ℝ S)

theorem gaugeInfDist_def (K S : Set E) (x : E) :
    gaugeInfDist K S x = sInf ((fun s ↦ gauge K (x - s)) '' S) := rfl

theorem gaugeHullDist_def (K S : Set E) :
    gaugeHullDist K S = sSup (gaugeInfDist K S '' convexHull ℝ S) := rfl

private lemma bddBelow_image_gauge_sub (K S : Set E) (x : E) :
    BddBelow ((fun s ↦ gauge K (x - s)) '' S) :=
  ⟨0, by rintro _ ⟨s, -, rfl⟩; exact gauge_nonneg _⟩

@[simp, grind =] theorem gaugeInfDist_empty (K : Set E) (x : E) : gaugeInfDist K ∅ x = 0 := by
  simp [gaugeInfDist_def]

@[simp, grind =] theorem gaugeHullDist_empty (K : Set E) : gaugeHullDist K ∅ = 0 := by
  simp [gaugeHullDist_def]

@[simp, grind =] theorem gaugeInfDist_singleton (K : Set E) (a x : E) :
    gaugeInfDist K {a} x = gauge K (x - a) := by simp [gaugeInfDist_def]

@[simp, grind =] theorem gaugeHullDist_singleton (K : Set E) (a : E) : gaugeHullDist K {a} = 0 := by
  simp [gaugeHullDist_def]

/-- `gaugeInfDist K S x` is always nonnegative. -/
theorem gaugeInfDist_nonneg (K S : Set E) (x : E) : 0 ≤ gaugeInfDist K S x :=
  Real.sInf_nonneg (by rintro _ ⟨s, -, rfl⟩; exact gauge_nonneg _)

/-- `gaugeHullDist K S` is always nonnegative. -/
theorem gaugeHullDist_nonneg (K S : Set E) : 0 ≤ gaugeHullDist K S :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact gaugeInfDist_nonneg K S x)

/-- Upper bound on `gaugeInfDist K S x` from any witness `s ∈ S`. -/
theorem gaugeInfDist_le_of_mem {K S : Set E} {x s : E} (hs : s ∈ S) :
    gaugeInfDist K S x ≤ gauge K (x - s) :=
  csInf_le (bddBelow_image_gauge_sub K S x) ⟨s, hs, rfl⟩

/-- `gaugeInfDist K S x` vanishes whenever `x ∈ S`. -/
theorem gaugeInfDist_eq_zero_of_mem {K S : Set E} {x : E} (hx : x ∈ S) :
    gaugeInfDist K S x = 0 :=
  le_antisymm ((gaugeInfDist_le_of_mem hx).trans (by simp)) (gaugeInfDist_nonneg K S x)

/-- Greatest-lower-bound characterization of `gaugeInfDist K S x` on a nonempty set `S`. -/
theorem le_gaugeInfDist_iff {K S : Set E} (hS : S.Nonempty) {x : E} {r : ℝ} :
    r ≤ gaugeInfDist K S x ↔ ∀ s ∈ S, r ≤ gauge K (x - s) := by
  rw [gaugeInfDist_def, le_csInf_iff (bddBelow_image_gauge_sub K S x) (hS.image _)]
  exact ⟨fun h s hs ↦ h _ ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; exact h s hs⟩

/-- Antitonicity of `gaugeInfDist K · x` with respect to set inclusion on nonempty sets. -/
theorem gaugeInfDist_le_gaugeInfDist_of_subset {K S₁ S₂ : Set E} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) (x : E) : gaugeInfDist K S₂ x ≤ gaugeInfDist K S₁ x :=
  (le_gaugeInfDist_iff hS₁).mpr fun _ hs ↦ gaugeInfDist_le_of_mem (hsub hs)

/-! #### Equivariance and transformations -/

@[simp, grind =]
theorem gaugeInfDist_vadd (K : Set E) (c : E) (S : Set E) (x : E) :
    gaugeInfDist K (c +ᵥ S) x = gaugeInfDist K S (x - c) := by
  rw [gaugeInfDist_def, gaugeInfDist_def, ← image_vadd, image_image]
  simp_rw [vadd_eq_add, sub_add_eq_sub_sub]

@[simp, grind =]
theorem gaugeHullDist_vadd (K : Set E) (c : E) (S : Set E) :
    gaugeHullDist K (c +ᵥ S) = gaugeHullDist K S := by
  rw [gaugeHullDist_def, gaugeHullDist_def, convexHull_vadd]
  simp_rw [gaugeInfDist_vadd]
  rw [← image_vadd, image_image]
  simp_rw [vadd_eq_add, add_sub_cancel_left]

private lemma neg_eq_of_balanced {K : Set E} (hbal : Balanced ℝ K) : -K = K := by
  ext y; exact ⟨fun hy ↦ by simpa using hbal (-1 : ℝ) (by norm_num) ⟨-y, hy, rfl⟩,
    fun hy ↦ by simpa using hbal (-1 : ℝ) (by norm_num) ⟨y, hy, rfl⟩⟩

/-- Translation of `S` on the right by `{c}` shifts `gaugeInfDist` by `-c`. -/
theorem gaugeInfDist_add_singleton (K S : Set E) (c x : E) :
    gaugeInfDist K (S + {c}) x = gaugeInfDist K S (x - c) := by
  rw [add_singleton_eq_vadd, gaugeInfDist_vadd]

/-- Right translation by `{c}` preserves `gaugeHullDist`. -/
theorem gaugeHullDist_add_singleton (K S : Set E) (c : E) :
    gaugeHullDist K (S + {c}) = gaugeHullDist K S := by
  rw [add_singleton_eq_vadd, gaugeHullDist_vadd]

/-- Left translation by `{c}` shifts `gaugeInfDist` by `-c`. -/
theorem gaugeInfDist_singleton_add (K S : Set E) (c x : E) :
    gaugeInfDist K ({c} + S) x = gaugeInfDist K S (x - c) := by
  rw [add_comm, gaugeInfDist_add_singleton]

/-- Left translation by `{c}` preserves `gaugeHullDist`. -/
theorem gaugeHullDist_singleton_add (K S : Set E) (c : E) :
    gaugeHullDist K ({c} + S) = gaugeHullDist K S := by
  rw [add_comm, gaugeHullDist_add_singleton]

/-- When `-K = K`, negating `S` reflects `gaugeInfDist K (-S) x = gaugeInfDist K S (-x)`. -/
theorem gaugeInfDist_neg {K : Set E} (hsym : -K = K) (S : Set E) (x : E) :
    gaugeInfDist K (-S) x = gaugeInfDist K S (-x) := by
  rw [gaugeInfDist_def, gaugeInfDist_def, ← image_neg_eq_neg, image_image]
  refine congrArg sInf (image_congr fun s _ ↦ ?_)
  have h1 : x - -s = -(-x - s) := by abel
  rw [h1, ← gauge_neg_set_eq_gauge_neg, hsym]

/-- When `-K = K`, negation preserves `gaugeHullDist`. -/
theorem gaugeHullDist_neg {K : Set E} (hsym : -K = K) (S : Set E) :
    gaugeHullDist K (-S) = gaugeHullDist K S := by
  rw [gaugeHullDist_def, gaugeHullDist_def, convexHull_neg]
  simp_rw [gaugeInfDist_neg hsym]
  rw [← image_neg_eq_neg, image_image]
  simp_rw [neg_neg]

/-- Nonnegative scalar homogeneity of `gaugeInfDist`. -/
theorem gaugeInfDist_smul_of_nonneg {K S : Set E} {r : ℝ} (hr : 0 ≤ r) (x : E) :
    gaugeInfDist K (r • S) (r • x) = r * gaugeInfDist K S x := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [zero_smul_set hSne, ← singleton_zero, zero_smul, gaugeInfDist_singleton, sub_self,
      gauge_zero, zero_mul]
  · rw [gaugeInfDist_def, gaugeInfDist_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hrpos.le,
      ← image_smul, image_image, ← image_smul, image_image]
    simp_rw [← smul_sub, gauge_smul_of_nonneg hrpos.le]

/-- Nonnegative scalar homogeneity of `gaugeHullDist`. -/
theorem gaugeHullDist_smul_of_nonneg {K S : Set E} {r : ℝ} (hr : 0 ≤ r) :
    gaugeHullDist K (r • S) = r * gaugeHullDist K S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [zero_smul_set hSne, ← singleton_zero, gaugeHullDist_singleton, zero_mul]
  · rw [gaugeHullDist_def, gaugeHullDist_def, convexHull_smul, ← smul_eq_mul,
      ← Real.sSup_smul_of_nonneg hrpos.le,
      ← image_smul (a := r) (t := convexHull ℝ S), image_image,
      ← image_smul (a := r) (t := gaugeInfDist K S '' convexHull ℝ S), image_image]
    simp_rw [gaugeInfDist_smul_of_nonneg hrpos.le, smul_eq_mul]

/-- Absolute scalar homogeneity of `gaugeInfDist` when `K` is balanced. -/
theorem gaugeInfDist_smul {K S : Set E} (hbal : Balanced ℝ K) (r : ℝ) (x : E) :
    gaugeInfDist K (r • S) (r • x) = |r| * gaugeInfDist K S x := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, gaugeInfDist_smul_of_nonneg hr]
  · have hset : r • S = (-r) • (-S) := by ext y; simp [mem_smul_set]
    have hpt : r • x = (-r) • (-x) := by simp
    rw [abs_of_neg hr, hset, hpt, gaugeInfDist_smul_of_nonneg (neg_pos.mpr hr).le,
      gaugeInfDist_neg (neg_eq_of_balanced hbal), neg_neg]

/-- Absolute scalar homogeneity of `gaugeHullDist` when `K` is balanced. -/
theorem gaugeHullDist_smul {K S : Set E} (hbal : Balanced ℝ K) (r : ℝ) :
    gaugeHullDist K (r • S) = |r| * gaugeHullDist K S := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, gaugeHullDist_smul_of_nonneg hr]
  · have hset : r • S = (-r) • (-S) := by ext y; simp [mem_smul_set]
    rw [abs_of_neg hr, hset, gaugeHullDist_smul_of_nonneg (neg_pos.mpr hr).le,
      gaugeHullDist_neg (neg_eq_of_balanced hbal)]

/-- Invariance of the Minkowski gauge under linear equivalences. -/
theorem gauge_image_linearEquiv (T : E ≃ₗ[ℝ] F) (K : Set E) (x : E) :
    gauge (T '' K) (T x) = gauge K x := by
  rw [gauge_def', gauge_def']
  congr 1; ext r
  exact and_congr_right fun _ ↦
    ⟨fun ⟨y, hy, h⟩ ↦ T.injective (h.trans (map_smul T r⁻¹ x).symm) ▸ hy,
      fun hx ↦ ⟨r⁻¹ • x, hx, map_smul T r⁻¹ x⟩⟩

/-- Invariance of `gaugeInfDist` under linear equivalences. -/
@[simp, grind =]
theorem gaugeInfDist_image_linearEquiv (T : E ≃ₗ[ℝ] F) (K S : Set E) (x : E) :
    gaugeInfDist (T '' K) (T '' S) (T x) = gaugeInfDist K S x := by
  rw [gaugeInfDist_def, gaugeInfDist_def, image_image]
  simp_rw [← map_sub, gauge_image_linearEquiv]

/-- Invariance of `gaugeHullDist` under linear equivalences. -/
@[simp, grind =]
theorem gaugeHullDist_image_linearEquiv (T : E ≃ₗ[ℝ] F) (K S : Set E) :
    gaugeHullDist (T '' K) (T '' S) = gaugeHullDist K S := by
  have hconv : T '' convexHull ℝ S = convexHull ℝ (T '' S) := T.toLinearMap.image_convexHull S
  rw [gaugeHullDist_def, gaugeHullDist_def, ← hconv, image_image]
  simp_rw [gaugeInfDist_image_linearEquiv]

/-- Pointwise right-sumset bound: translating `y` and `A` by `b ∈ B` cannot increase
`gaugeInfDist`. -/
theorem gaugeInfDist_add_le_right {K A B : Set E} (hAne : A.Nonempty) (y : E) {b : E}
    (hb : b ∈ B) : gaugeInfDist K (A + B) (y + b) ≤ gaugeInfDist K A y := by
  refine le_csInf (hAne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  calc gaugeInfDist K (A + B) (y + b) ≤ gauge K (y + b - (a + b)) :=
        gaugeInfDist_le_of_mem (add_mem_add ha hb)
    _ = gauge K (y - a) := by rw [add_sub_add_right_eq_sub]

/-- Pointwise left-sumset bound: translating `z` and `B` by `a ∈ A` cannot increase
`gaugeInfDist`. -/
theorem gaugeInfDist_add_le_left {K A B : Set E} (hBne : B.Nonempty) {a : E} (ha : a ∈ A)
    (z : E) : gaugeInfDist K (A + B) (a + z) ≤ gaugeInfDist K B z := by
  rw [add_comm A B, add_comm a z]
  exact gaugeInfDist_add_le_right hBne z ha

/-- A two-point set `{a, b}` in a real vector space is convex if and only if `a = b`. -/
theorem convex_pair_iff {a b : E} : Convex ℝ ({a, b} : Set E) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmid : (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b ∈ ({a, b} : Set E) :=
      h (mem_insert a _) (mem_insert_of_mem a (mem_singleton b))
        (by norm_num) (by norm_num) (by norm_num)
    rcases mem_insert_iff.mp hmid with ha | hb
    · have hzero : (2⁻¹ : ℝ) • (b - a) = 0 := by
        calc (2⁻¹ : ℝ) • (b - a) = ((2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b) - a := by module
          _ = 0 := sub_eq_zero.mpr ha
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))).symm
    · have hzero : (2⁻¹ : ℝ) • (a - b) = 0 := by
        calc (2⁻¹ : ℝ) • (a - b) = ((2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b) - b := by module
          _ = 0 := sub_eq_zero.mpr (mem_singleton_iff.mp hb)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  · rw [h, pair_eq_singleton]; exact convex_singleton b

/-- Any pair of distinct points `{a, b}` in a real vector space is nonconvex. -/
theorem not_convex_pair_of_ne {a b : E} (hab : a ≠ b) : ¬ Convex ℝ ({a, b} : Set E) :=
  mt convex_pair_iff.mp hab

end AlgebraicAPI

/-! ### Normed-space regularity, attainment, closed-ball bridge, and two-point formula -/

section NormedAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge-Lipschitz bound for `gaugeInfDist K S` when `K` is a centered symmetric convex body and
`S` is nonempty. -/
theorem abs_gaugeInfDist_sub_le {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hS : S.Nonempty) (x y : E) :
    |gaugeInfDist K S x - gaugeInfDist K S y| ≤ gauge K (x - y) := by
  have haux : ∀ u v : E, gaugeInfDist K S u - gauge K (u - v) ≤ gaugeInfDist K S v := by
    intro u v
    refine (le_gaugeInfDist_iff hS).mpr fun s hs ↦ ?_
    have htri : gauge K (u - s) ≤ gauge K (u - v) + gauge K (v - s) := by
      simpa [sub_add_sub_cancel] using hK.gauge_add_le (u - v) (v - s)
    linarith [gaugeInfDist_le_of_mem (K := K) (x := u) hs]
  rw [abs_sub_le_iff]
  refine ⟨by linarith [haux x y], ?_⟩
  have hyx := haux y x
  rw [show y - x = -(x - y) by abel, hK.gauge_neg] at hyx
  linarith

/-- Continuity of `gaugeInfDist K S` for any centered symmetric convex body `K` and set `S`. -/
@[continuity, fun_prop]
theorem continuous_gaugeInfDist {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (S : Set E) :
    Continuous (gaugeInfDist K S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [show gaugeInfDist K (∅ : Set E) = fun _ ↦ 0 from funext (gaugeInfDist_empty K)]
    exact continuous_const
  obtain ⟨_, C, -, hC_pos, hle⟩ := hK.exists_gauge_equiv_norm
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal C hC_pos.le, dist_eq_norm]
  exact (abs_gaugeInfDist_sub_le hK hS x y).trans (hle (x - y)).2

/-- On a nonempty compact set `S`, the infimum defining `gaugeInfDist K S x` is attained at some
point `s ∈ S`. -/
theorem exists_mem_gaugeInfDist_eq {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSne : S.Nonempty) (hSc : IsCompact S) (x : E) :
    ∃ s ∈ S, gauge K (x - s) = gaugeInfDist K S x := by
  have hcont : Continuous (fun s : E ↦ gauge K (x - s)) :=
    (continuous_gauge hK.convex hK.mem_nhds_zero).comp (continuous_const.sub continuous_id)
  obtain ⟨s, hs, hmin⟩ := hSc.exists_isMinOn hSne hcont.continuousOn
  refine ⟨s, hs, le_antisymm (le_of_not_gt fun hlt ↦ ?_) (gaugeInfDist_le_of_mem hs)⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hSne.image _) hlt
  exact not_le_of_gt hlt' (hmin ht)

/-- For any bounded set `S` and centered symmetric convex body `K`, the image of `convexHull ℝ S`
under `gaugeInfDist K S` is bounded above. -/
theorem bddAbove_image_gaugeInfDist_convexHull {K S : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hSb : Bornology.IsBounded S) :
    BddAbove (gaugeInfDist K S '' convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  obtain ⟨_, C, -, hC_pos, hle⟩ := hK.exists_gauge_equiv_norm
  obtain ⟨R, hR⟩ := (isBounded_convexHull.mpr hSb).subset_closedBall s₀
  refine ⟨C * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdist : ‖x - s₀‖ ≤ max R 0 :=
    (dist_eq_norm x s₀ ▸ mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
  calc gaugeInfDist K S x ≤ gauge K (x - s₀) := gaugeInfDist_le_of_mem hs₀
    _ ≤ C * ‖x - s₀‖ := (hle (x - s₀)).2
    _ ≤ C * max R 0 := mul_le_mul_of_nonneg_left hdist hC_pos.le

/-- Any point `x ∈ convexHull ℝ S` of a bounded set `S` satisfies
`gaugeInfDist K S x ≤ gaugeHullDist K S`. -/
theorem gaugeInfDist_le_gaugeHullDist {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSb : Bornology.IsBounded S) {x : E} (hx : x ∈ convexHull ℝ S) :
    gaugeInfDist K S x ≤ gaugeHullDist K S :=
  le_csSup (bddAbove_image_gaugeInfDist_convexHull hK hSb) (mem_image_of_mem _ hx)

/-- Least-upper-bound characterization of `gaugeHullDist K S ≤ C` for `0 ≤ C` and bounded `S`. -/
theorem gaugeHullDist_le_iff {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSb : Bornology.IsBounded S) {C : ℝ} (hC : 0 ≤ C) :
    gaugeHullDist K S ≤ C ↔ ∀ x ∈ convexHull ℝ S, gaugeInfDist K S x ≤ C :=
  ⟨fun h _ hx ↦ (gaugeInfDist_le_gaugeHullDist hK hSb hx).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC⟩

/-- Least-upper-bound characterization of `gaugeHullDist K S ≤ C` on a nonempty bounded set `S` for
arbitrary `C : ℝ`. -/
theorem gaugeHullDist_le_iff_of_nonempty {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSne : S.Nonempty) (hSb : Bornology.IsBounded S) {C : ℝ} :
    gaugeHullDist K S ≤ C ↔ ∀ x ∈ convexHull ℝ S, gaugeInfDist K S x ≤ C := by
  rw [gaugeHullDist_def,
    csSup_le_iff (bddAbove_image_gaugeInfDist_convexHull hK hSb) (hSne.convexHull.image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- In finite dimension, for any nonempty compact set `S`, the supremum defining
`gaugeHullDist K S` is attained at some `x ∈ convexHull ℝ S`. -/
theorem exists_mem_convexHull_gaugeInfDist_eq [FiniteDimensional ℝ E] {K S : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hSne : S.Nonempty) (hSc : IsCompact S) :
    ∃ x ∈ convexHull ℝ S, gaugeInfDist K S x = gaugeHullDist K S := by
  obtain ⟨x, hx, hmax⟩ := (hSc.convexHull (𝕜 := ℝ)).exists_isMaxOn hSne.convexHull
    (continuous_gaugeInfDist hK S).continuousOn
  refine ⟨x, hx, le_antisymm (gaugeInfDist_le_gaugeHullDist hK hSc.isBounded hx) ?_⟩
  exact (gaugeHullDist_le_iff hK hSc.isBounded (gaugeInfDist_nonneg K S x)).mpr fun y hy ↦ hmax hy

/-- For any compact set `S` and `x ∈ convexHull ℝ S`, there exists `s ∈ S` within gauge distance
`gaugeHullDist K S` of `x`. -/
theorem exists_mem_gauge_le_gaugeHullDist {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSc : IsCompact S) {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ s ∈ S, gauge K (x - s) ≤ gaugeHullDist K S := by
  have hSne : S.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨x, hx⟩
  obtain ⟨s, hs, hgs⟩ := exists_mem_gaugeInfDist_eq hK hSne hSc x
  exact ⟨s, hs, hgs.le.trans (gaugeInfDist_le_gaugeHullDist hK hSc.isBounded hx)⟩

/-- A compact set `S` is convex if and only if `gaugeHullDist K S = 0`. -/
theorem gaugeHullDist_eq_zero_iff_convex {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSc : IsCompact S) : gaugeHullDist K S = 0 ↔ Convex ℝ S := by
  refine ⟨fun h0 ↦ ?_, fun hconv ↦ ?_⟩
  · suffices convexHull ℝ S ⊆ S from
      Subset.antisymm this (subset_convexHull ℝ S) ▸ convex_convexHull ℝ S
    intro x hx
    obtain ⟨s, hs, hle⟩ := exists_mem_gauge_le_gaugeHullDist hK hSc hx
    have hgz : gauge K (x - s) = 0 :=
      le_antisymm (hle.trans h0.le) (gauge_nonneg _)
    rwa [sub_eq_zero.mp (hK.gauge_eq_zero_iff.mp hgz)]
  · refine le_antisymm ?_ (gaugeHullDist_nonneg K S)
    rw [gaugeHullDist_le_iff hK hSc.isBounded le_rfl, hconv.convexHull_eq]
    exact fun x hx ↦ (gaugeInfDist_eq_zero_of_mem hx).le

/-- A compact set `S` is nonconvex if and only if `0 < gaugeHullDist K S`. -/
theorem gaugeHullDist_pos_iff_not_convex {K S : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (hSc : IsCompact S) : 0 < gaugeHullDist K S ↔ ¬ Convex ℝ S := by
  rw [← gaugeHullDist_eq_zero_iff_convex hK hSc]
  exact (gaugeHullDist_nonneg K S).lt_iff_ne'

/-! #### Closed unit ball bridge -/

/-- The Minkowski gauge of the closed unit ball `Metric.closedBall (0 : E) 1` equals the ambient
norm. -/
theorem gauge_closedBall_one (x : E) : gauge (Metric.closedBall (0 : E) 1) x = ‖x‖ := by
  simp

/-- For the closed unit ball, `gaugeInfDist` agrees with `Metric.infDist`. -/
theorem gaugeInfDist_closedBall_one_eq_infDist (S : Set E) (x : E) :
    gaugeInfDist (Metric.closedBall (0 : E) 1) S x = Metric.infDist x S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rw [gaugeInfDist_def]
  simp_rw [gauge_closedBall_one, ← dist_eq_norm]
  exact (Metric.isGLB_infDist hS).csInf_eq (hS.image _)

/-- For any bounded set `S`, `gaugeHullDist` with respect to `Metric.closedBall (0 : E) 1` equals
the metric Hausdorff distance `Metric.hausdorffDist S (convexHull ℝ S)`. -/
theorem gaugeHullDist_closedBall_one_eq_hausdorffDist {S : Set E} (hSb : Bornology.IsBounded S) :
    gaugeHullDist (Metric.closedBall (0 : E) 1) S = Metric.hausdorffDist S (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hK : IsCenteredSymmetricConvexBody (Metric.closedBall (0 : E) 1) :=
    isCenteredSymmetricConvexBody_closedBall zero_lt_one
  refine le_antisymm ?_ ?_
  · rw [gaugeHullDist_le_iff hK hSb Metric.hausdorffDist_nonneg]
    intro x hx
    rw [gaugeInfDist_closedBall_one_eq_infDist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hx
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne.convexHull hSne
        (isBounded_convexHull.mpr hSb) hSb)
  · refine Metric.hausdorffDist_le_of_infDist (gaugeHullDist_nonneg _ _)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ S hx)]
      exact gaugeHullDist_nonneg _ _
    · rw [← gaugeInfDist_closedBall_one_eq_infDist]
      exact gaugeInfDist_le_gaugeHullDist hK hSb hx

/-! #### Exact two-point formula -/

/-- Exact two-point formula: for any centered symmetric convex body `K` and points `a, b : E`,
`gaugeHullDist K {a, b} = 2⁻¹ * gauge K (a - b)`. -/
theorem gaugeHullDist_pair {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (a b : E) :
    gaugeHullDist K {a, b} = 2⁻¹ * gauge K (a - b) := by
  have hSb : Bornology.IsBounded ({a, b} : Set E) := (Set.toFinite {a, b}).isCompact.isBounded
  refine le_antisymm ?_ ?_
  · rw [gaugeHullDist_le_iff hK hSb (mul_nonneg (by norm_num) (gauge_nonneg _))]
    intro x hx
    rw [convexHull_pair] at hx
    rcases hx with ⟨u, v, hu, hv, huv, rfl⟩
    have hxa : gauge K ((u • a + v • b) - a) = v * gauge K (a - b) := by
      rw [smul_add_smul_sub_left huv, ← neg_sub a b, smul_neg, hK.gauge_neg, hK.gauge_smul,
        abs_of_nonneg hv]
    have hxb : gauge K ((u • a + v • b) - b) = u * gauge K (a - b) := by
      rw [smul_add_smul_sub_right huv, ← neg_sub a b, neg_smul, smul_neg, neg_neg, hK.gauge_smul,
        abs_of_nonneg hu]
    rcases le_total v (2⁻¹ : ℝ) with hv_le | hv_ge
    · calc gaugeInfDist K {a, b} (u • a + v • b)
          ≤ gauge K ((u • a + v • b) - a) := gaugeInfDist_le_of_mem (mem_insert a _)
        _ = v * gauge K (a - b) := hxa
        _ ≤ 2⁻¹ * gauge K (a - b) := mul_le_mul_of_nonneg_right hv_le (gauge_nonneg _)
    · have hu_le : u ≤ 2⁻¹ := by linarith
      calc gaugeInfDist K {a, b} (u • a + v • b)
          ≤ gauge K ((u • a + v • b) - b) :=
            gaugeInfDist_le_of_mem (mem_insert_of_mem a (mem_singleton b))
        _ = u * gauge K (a - b) := hxb
        _ ≤ 2⁻¹ * gauge K (a - b) := mul_le_mul_of_nonneg_right hu_le (gauge_nonneg _)
  · let m : E := (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b
    have hm : m ∈ convexHull ℝ ({a, b} : Set E) := by
      rw [convexHull_pair]
      exact ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    refine le_trans ?_ (gaugeInfDist_le_gaugeHullDist hK hSb hm)
    rw [le_gaugeInfDist_iff (insert_nonempty a {b})]
    intro s hs
    rcases mem_insert_iff.mp hs with hsa | hs
    · rw [hsa]
      have hsub : m - a = (-2⁻¹ : ℝ) • (a - b) := by dsimp [m]; module
      rw [hsub, hK.gauge_smul]; norm_num
    · rw [mem_singleton_iff.mp hs]
      have hsub : m - b = (2⁻¹ : ℝ) • (a - b) := by dsimp [m]; module
      rw [hsub, hK.gauge_smul]; norm_num

/-- Metric Hausdorff distance between `{a, b}` and `convexHull ℝ {a, b}` equals `2⁻¹ * ‖a - b‖`. -/
theorem hausdorffDist_pair_convexHull (a b : E) :
    Metric.hausdorffDist ({a, b} : Set E) (convexHull ℝ ({a, b} : Set E)) = 2⁻¹ * ‖a - b‖ := by
  rw [← gaugeHullDist_closedBall_one_eq_hausdorffDist (Set.toFinite {a, b}).isCompact.isBounded,
    gaugeHullDist_pair (isCenteredSymmetricConvexBody_closedBall zero_lt_one),
    gauge_closedBall_one]

/-! #### One-sided sumset bounds -/

/-- One-sided right sumset bound: for bounded `A` and any `x ∈ convexHull ℝ A + B`,
`gaugeInfDist K (A + B) x ≤ gaugeHullDist K A`. -/
theorem gaugeInfDist_add_le_of_mem_convexHull_add_right {K A B : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hAb : Bornology.IsBounded A)
    {x : E} (hx : x ∈ convexHull ℝ A + B) :
    gaugeInfDist K (A + B) x ≤ gaugeHullDist K A := by
  rcases hx with ⟨y, hy, b, hb, rfl⟩
  exact (gaugeInfDist_add_le_right ((convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy⟩) y hb).trans
    (gaugeInfDist_le_gaugeHullDist hK hAb hy)

/-- One-sided left sumset bound: for bounded `B` and any `x ∈ A + convexHull ℝ B`,
`gaugeInfDist K (A + B) x ≤ gaugeHullDist K B`. -/
theorem gaugeInfDist_add_le_of_mem_add_convexHull_left {K A B : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hBb : Bornology.IsBounded B)
    {x : E} (hx : x ∈ A + convexHull ℝ B) :
    gaugeInfDist K (A + B) x ≤ gaugeHullDist K B := by
  rw [add_comm A B]; rw [add_comm] at hx
  exact gaugeInfDist_add_le_of_mem_convexHull_add_right hK hBb hx

/-- Adding a convex set on the left cannot increase `gaugeHullDist` of a bounded set `B`. -/
theorem gaugeHullDist_add_le_of_convex_left {K A B : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hAc : Convex ℝ A) (hBb : Bornology.IsBounded B) :
    gaugeHullDist K (A + B) ≤ gaugeHullDist K B := by
  refine Real.sSup_le ?_ (gaugeHullDist_nonneg K B)
  rintro _ ⟨x, hx, rfl⟩
  rw [convexHull_add, hAc.convexHull_eq] at hx
  exact gaugeInfDist_add_le_of_mem_add_convexHull_left hK hBb hx

/-- Adding a convex set on the right cannot increase `gaugeHullDist` of a bounded set `A`. -/
theorem gaugeHullDist_add_le_of_convex_right {K A B : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hAb : Bornology.IsBounded A) (hBc : Convex ℝ B) :
    gaugeHullDist K (A + B) ≤ gaugeHullDist K A := by
  rw [add_comm A B]
  exact gaugeHullDist_add_le_of_convex_left hK hBc hAb

end NormedAPI

/-! ### Two-point Euclidean variance bound -/

section TwoPointEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_smul_add_smul_sq (c d : ℝ) (u v : E) :
    ‖c • u + d • v‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 + 2 * c * d * ⟪u, v⟫ + d ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial]
  ring

private lemma exists_le_of_four_weighted_sum_le {w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ B : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1)
    (hle : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄ ≤ B) :
    x₁ ≤ B ∨ x₂ ≤ B ∨ x₃ ≤ B ∨ x₄ ≤ B := by
  by_contra! hgt
  rcases hgt with ⟨h₁, h₂, h₃, h₄⟩
  have hpos : 0 < w₁ ∨ 0 < w₂ ∨ 0 < w₃ ∨ 0 < w₄ := by
    by_contra! hle0; linarith
  have hstrict : B < w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄ := by
    have hB : B = w₁ * B + w₂ * B + w₃ * B + w₄ * B := by
      calc B = (w₁ + w₂ + w₃ + w₄) * B := by rw [hsum, one_mul]
        _ = w₁ * B + w₂ * B + w₃ * B + w₄ * B := by ring
    rw [hB]
    rcases hpos with hw | hw | hw | hw
    · linarith [mul_lt_mul_of_pos_left h₁ hw, mul_le_mul_of_nonneg_left h₂.le hw₂,
        mul_le_mul_of_nonneg_left h₃.le hw₃, mul_le_mul_of_nonneg_left h₄.le hw₄]
    · linarith [mul_le_mul_of_nonneg_left h₁.le hw₁, mul_lt_mul_of_pos_left h₂ hw,
        mul_le_mul_of_nonneg_left h₃.le hw₃, mul_le_mul_of_nonneg_left h₄.le hw₄]
    · linarith [mul_le_mul_of_nonneg_left h₁.le hw₁, mul_le_mul_of_nonneg_left h₂.le hw₂,
        mul_lt_mul_of_pos_left h₃ hw, mul_le_mul_of_nonneg_left h₄.le hw₄]
    · linarith [mul_le_mul_of_nonneg_left h₁.le hw₁, mul_le_mul_of_nonneg_left h₂.le hw₂,
        mul_le_mul_of_nonneg_left h₃.le hw₃, mul_lt_mul_of_pos_left h₄ hw]
  linarith

/-- Four-corner variance bound: for any `x ∈ convexHull ℝ ({a₁, a₂} + {b₁, b₂})` in a real inner
product space, at least one of the four sumset corners `aᵢ + bⱼ` satisfies
`‖x - z‖ ^ 2 ≤ (2⁻¹ * ‖a₁ - a₂‖) ^ 2 + (2⁻¹ * ‖b₁ - b₂‖) ^ 2`. -/
theorem exists_mem_pair_add_pair_norm_sub_sq_le {a₁ a₂ b₁ b₂ x : E}
    (hx : x ∈ convexHull ℝ (({a₁, a₂} : Set E) + {b₁, b₂})) :
    ∃ z ∈ ({a₁, a₂} : Set E) + {b₁, b₂},
      ‖x - z‖ ^ 2 ≤ (2⁻¹ * ‖a₁ - a₂‖) ^ 2 + (2⁻¹ * ‖b₁ - b₂‖) ^ 2 := by
  -- Step 1: Decompose `x` as a sum of convex combinations `(s₁•a₁ + s₂•a₂) + (t₁•b₁ + t₂•b₂)`.
  rw [convexHull_add, convexHull_pair, convexHull_pair] at hx
  rcases hx with ⟨p, ⟨s₁, s₂, hs₁, hs₂, hs, rfl⟩, q, ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩, rfl⟩
  set da : E := a₂ - a₁
  set db : E := b₂ - b₁
  set B : ℝ := (2⁻¹ * ‖a₁ - a₂‖) ^ 2 + (2⁻¹ * ‖b₁ - b₂‖) ^ 2
  have hda : ‖da‖ = ‖a₁ - a₂‖ := norm_sub_rev a₂ a₁
  have hdb : ‖db‖ = ‖b₁ - b₂‖ := norm_sub_rev b₂ b₁
  have hp1 : (s₁ • a₁ + s₂ • a₂) - a₁ = s₂ • da := smul_add_smul_sub_left hs a₁ a₂
  have hp2 : (s₁ • a₁ + s₂ • a₂) - a₂ = (-s₁) • da := smul_add_smul_sub_right hs a₁ a₂
  have hq1 : (t₁ • b₁ + t₂ • b₂) - b₁ = t₂ • db := smul_add_smul_sub_left ht b₁ b₂
  have hq2 : (t₁ • b₁ + t₂ • b₂) - b₂ = (-t₁) • db := smul_add_smul_sub_right ht b₁ b₂
  have hd11 : ((s₁ • a₁ + s₂ • a₂) + (t₁ • b₁ + t₂ • b₂)) - (a₁ + b₁) = s₂ • da + t₂ • db := by
    rw [add_sub_add_comm, hp1, hq1]
  have hd12 : ((s₁ • a₁ + s₂ • a₂) + (t₁ • b₁ + t₂ • b₂)) - (a₁ + b₂) =
      s₂ • da + (-t₁) • db := by rw [add_sub_add_comm, hp1, hq2]
  have hd21 : ((s₁ • a₁ + s₂ • a₂) + (t₁ • b₁ + t₂ • b₂)) - (a₂ + b₁) =
      (-s₁) • da + t₂ • db := by rw [add_sub_add_comm, hp2, hq1]
  have hd22 : ((s₁ • a₁ + s₂ • a₂) + (t₁ • b₁ + t₂ • b₂)) - (a₂ + b₂) =
      (-s₁) • da + (-t₁) • db := by rw [add_sub_add_comm, hp2, hq2]
  -- Step 2: Cancel inner-product cross terms in the `sᵢ * tⱼ`-weighted average of corner distances.
  let x₀ : E := (s₁ • a₁ + s₂ • a₂) + (t₁ • b₁ + t₂ • b₂)
  set n11 : ℝ := ‖x₀ - (a₁ + b₁)‖ ^ 2
  set n12 : ℝ := ‖x₀ - (a₁ + b₂)‖ ^ 2
  set n21 : ℝ := ‖x₀ - (a₂ + b₁)‖ ^ 2
  set n22 : ℝ := ‖x₀ - (a₂ + b₂)‖ ^ 2
  have havg :
      (s₁ * t₁) * n11 + (s₁ * t₂) * n12 + (s₂ * t₁) * n21 + (s₂ * t₂) * n22 =
        s₁ * s₂ * ‖a₁ - a₂‖ ^ 2 + t₁ * t₂ * ‖b₁ - b₂‖ ^ 2 := by
    have hid :
        (s₁ * t₁) * n11 + (s₁ * t₂) * n12 + (s₂ * t₁) * n21 + (s₂ * t₂) * n22 =
          s₁ * s₂ * ((s₁ + s₂) * (t₁ + t₂)) * ‖da‖ ^ 2 +
            t₁ * t₂ * ((s₁ + s₂) * (t₁ + t₂)) * ‖db‖ ^ 2 := by
      simp only [n11, n12, n21, n22, x₀, hd11, hd12, hd21, hd22, norm_smul_add_smul_sq]
      ring
    rw [hid, hs, ht, mul_one, mul_one, mul_one, hda, hdb]
  have hs_prod : s₁ * s₂ ≤ 4⁻¹ := by nlinarith [sq_nonneg (s₁ - s₂)]
  have ht_prod : t₁ * t₂ ≤ 4⁻¹ := by nlinarith [sq_nonneg (t₁ - t₂)]
  have havg_le :
      (s₁ * t₁) * n11 + (s₁ * t₂) * n12 + (s₂ * t₁) * n21 + (s₂ * t₂) * n22 ≤ B := by
    rw [havg]
    have hB : B = 4⁻¹ * ‖a₁ - a₂‖ ^ 2 + 4⁻¹ * ‖b₁ - b₂‖ ^ 2 := by dsimp [B]; ring
    rw [hB]
    exact add_le_add (mul_le_mul_of_nonneg_right hs_prod (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ht_prod (sq_nonneg _))
  -- Step 3: Select a corner achieving at most the weighted average `B`.
  have hw_sum : s₁ * t₁ + s₁ * t₂ + s₂ * t₁ + s₂ * t₂ = 1 := by
    calc s₁ * t₁ + s₁ * t₂ + s₂ * t₁ + s₂ * t₂ = (s₁ + s₂) * (t₁ + t₂) := by ring
      _ = 1 := by rw [hs, ht, mul_one]
  rcases exists_le_of_four_weighted_sum_le (mul_nonneg hs₁ ht₁) (mul_nonneg hs₁ ht₂)
      (mul_nonneg hs₂ ht₁) (mul_nonneg hs₂ ht₂) hw_sum havg_le with h | h | h | h
  · exact ⟨a₁ + b₁, add_mem_add (mem_insert a₁ _) (mem_insert b₁ _), h⟩
  · exact ⟨a₁ + b₂, add_mem_add (mem_insert a₁ _) (mem_insert_of_mem b₁ (mem_singleton b₂)), h⟩
  · exact ⟨a₂ + b₁, add_mem_add (mem_insert_of_mem a₁ (mem_singleton a₂)) (mem_insert b₁ _), h⟩
  · exact ⟨a₂ + b₂, add_mem_add (mem_insert_of_mem a₁ (mem_singleton a₂))
      (mem_insert_of_mem b₁ (mem_singleton b₂)), h⟩

/-- Two-point Euclidean Dyn–Farkhi inequality for `gaugeHullDist`: in any real inner product space,
`gaugeHullDist B (A + B') ^ 2 ≤ gaugeHullDist B A ^ 2 + gaugeHullDist B B' ^ 2` for two-point sets
`A = {a₁, a₂}` and `B' = {b₁, b₂}`. -/
theorem gaugeHullDist_closedBall_add_pair_sq_le (a₁ a₂ b₁ b₂ : E) :
    gaugeHullDist (Metric.closedBall (0 : E) 1) (({a₁, a₂} : Set E) + {b₁, b₂}) ^ 2 ≤
      gaugeHullDist (Metric.closedBall (0 : E) 1) {a₁, a₂} ^ 2 +
        gaugeHullDist (Metric.closedBall (0 : E) 1) {b₁, b₂} ^ 2 := by
  set B₀ : Set E := Metric.closedBall (0 : E) 1
  have hB₀ : IsCenteredSymmetricConvexBody B₀ :=
    isCenteredSymmetricConvexBody_closedBall zero_lt_one
  have hbdd : Bornology.IsBounded (({a₁, a₂} : Set E) + {b₁, b₂}) :=
    ((Set.toFinite {a₁, a₂}).add (Set.toFinite {b₁, b₂})).isCompact.isBounded
  set R2 : ℝ := (2⁻¹ * ‖a₁ - a₂‖) ^ 2 + (2⁻¹ * ‖b₁ - b₂‖) ^ 2
  have hR2_nn : 0 ≤ R2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle : gaugeHullDist B₀ (({a₁, a₂} : Set E) + {b₁, b₂}) ≤ Real.sqrt R2 := by
    rw [gaugeHullDist_le_iff hB₀ hbdd (Real.sqrt_nonneg R2)]
    intro x hx
    obtain ⟨z, hz, hxz⟩ := exists_mem_pair_add_pair_norm_sub_sq_le hx
    calc gaugeInfDist B₀ (({a₁, a₂} : Set E) + {b₁, b₂}) x
        ≤ gauge B₀ (x - z) := gaugeInfDist_le_of_mem hz
      _ = ‖x - z‖ := gauge_closedBall_one (x - z)
      _ ≤ Real.sqrt R2 := Real.le_sqrt_of_sq_le hxz
  have hsq := pow_le_pow_left₀ (gaugeHullDist_nonneg B₀ _) hle 2
  rw [Real.sq_sqrt hR2_nn] at hsq
  rwa [gaugeHullDist_pair hB₀ a₁ a₂, gaugeHullDist_pair hB₀ b₁ b₂,
    gauge_closedBall_one, gauge_closedBall_one]

/-- Metric Hausdorff-distance form of the two-point Euclidean Dyn–Farkhi inequality. -/
theorem hausdorffDist_add_pair_convexHull_sq_le (a₁ a₂ b₁ b₂ : E) :
    Metric.hausdorffDist (({a₁, a₂} : Set E) + {b₁, b₂})
        (convexHull ℝ (({a₁, a₂} : Set E) + {b₁, b₂})) ^ 2 ≤
      Metric.hausdorffDist ({a₁, a₂} : Set E) (convexHull ℝ ({a₁, a₂} : Set E)) ^ 2 +
        Metric.hausdorffDist ({b₁, b₂} : Set E) (convexHull ℝ ({b₁, b₂} : Set E)) ^ 2 := by
  rw [← gaugeHullDist_closedBall_one_eq_hausdorffDist
      ((Set.toFinite {a₁, a₂}).add (Set.toFinite {b₁, b₂})).isCompact.isBounded,
    ← gaugeHullDist_closedBall_one_eq_hausdorffDist (Set.toFinite {a₁, a₂}).isCompact.isBounded,
    ← gaugeHullDist_closedBall_one_eq_hausdorffDist (Set.toFinite {b₁, b₂}).isCompact.isBounded]
  exact gaugeHullDist_closedBall_add_pair_sq_le a₁ a₂ b₁ b₂

end TwoPointEuclidean

/-! ### Symmetric planar Dyn–Farkhi conjecture and two-point sharpness -/

section SymmetricConjecture

/-- **Symmetric planar Dyn–Farkhi conjecture** (Mark Meyer, *Norm rigidity and equality cases for
the Dyn–Farkhi inequality*, 2026; see also Nira Dyn and Elza Farkhi, 2004, and Peter van Hintum;
`\label{conj:df-symmetric-planar}`): for every compact nonconvex set `A` in
`EuclideanSpace ℝ (Fin 2)`, the Hausdorff distance from `(2⁻¹ : ℝ) • (A + A)` to its convex hull is
at most `2⁻¹` times the Hausdorff distance from `A` to `convexHull ℝ A`. -/
@[expose] def symmetricPlanarDynFarkhiConjecture : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → ¬ Convex ℝ A →
    Metric.hausdorffDist ((2⁻¹ : ℝ) • (A + A)) (convexHull ℝ ((2⁻¹ : ℝ) • (A + A))) ≤
      2⁻¹ * Metric.hausdorffDist A (convexHull ℝ A)

theorem symmetricPlanarDynFarkhiConjecture_def :
    symmetricPlanarDynFarkhiConjecture =
      ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → ¬ Convex ℝ A →
        Metric.hausdorffDist ((2⁻¹ : ℝ) • (A + A)) (convexHull ℝ ((2⁻¹ : ℝ) • (A + A))) ≤
          2⁻¹ * Metric.hausdorffDist A (convexHull ℝ A) := rfl

/-- Characterization of `symmetricPlanarDynFarkhiConjecture`. -/
@[grind =]
theorem symmetricPlanarDynFarkhiConjecture_iff :
    symmetricPlanarDynFarkhiConjecture ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → ¬ Convex ℝ A →
        Metric.hausdorffDist ((2⁻¹ : ℝ) • (A + A)) (convexHull ℝ ((2⁻¹ : ℝ) • (A + A))) ≤
          2⁻¹ * Metric.hausdorffDist A (convexHull ℝ A) := Iff.rfl

/-- Reformulation of `symmetricPlanarDynFarkhiConjecture` in terms of `gaugeHullDist` for the
closed Euclidean unit disk. -/
theorem symmetricPlanarDynFarkhiConjecture_iff_gaugeHullDist :
    symmetricPlanarDynFarkhiConjecture ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → ¬ Convex ℝ A →
        gaugeHullDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          ((2⁻¹ : ℝ) • (A + A)) ≤
        2⁻¹ * gaugeHullDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) A := by
  rw [symmetricPlanarDynFarkhiConjecture_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun hAc ↦ imp_congr_right fun _ ↦ ?_
  rw [gaugeHullDist_closedBall_one_eq_hausdorffDist ((hAc.add hAc).smul 2⁻¹).isBounded,
    gaugeHullDist_closedBall_one_eq_hausdorffDist hAc.isBounded]

/-- Assuming `symmetricPlanarDynFarkhiConjecture`, the `1 / 2` midpoint-sumset bound holds for all
compact planar sets `A` (both convex and nonconvex). -/
theorem gaugeHullDist_half_add_self_le_of_symmetricPlanarDynFarkhiConjecture
    (h : symmetricPlanarDynFarkhiConjecture) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : IsCompact A) :
    gaugeHullDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ((2⁻¹ : ℝ) • (A + A)) ≤
      2⁻¹ * gaugeHullDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) A := by
  by_cases hconv : Convex ℝ A
  · have hK : IsCenteredSymmetricConvexBody
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCenteredSymmetricConvexBody_closedBall zero_lt_one
    rw [(gaugeHullDist_eq_zero_iff_convex hK ((hAc.add hAc).smul 2⁻¹)).mpr
        ((hconv.add hconv).smul 2⁻¹),
      (gaugeHullDist_eq_zero_iff_convex hK hAc).mpr hconv, mul_zero]
  · exact symmetricPlanarDynFarkhiConjecture_iff_gaugeHullDist.mp h A hAc hconv

/-- Metric Hausdorff-distance form of the conditional extension of
`symmetricPlanarDynFarkhiConjecture` to all compact planar sets `A`. -/
theorem hausdorffDist_half_add_self_le_of_symmetricPlanarDynFarkhiConjecture
    (h : symmetricPlanarDynFarkhiConjecture) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : IsCompact A) :
    Metric.hausdorffDist ((2⁻¹ : ℝ) • (A + A)) (convexHull ℝ ((2⁻¹ : ℝ) • (A + A))) ≤
      2⁻¹ * Metric.hausdorffDist A (convexHull ℝ A) := by
  rw [← gaugeHullDist_closedBall_one_eq_hausdorffDist ((hAc.add hAc).smul 2⁻¹).isBounded,
    ← gaugeHullDist_closedBall_one_eq_hausdorffDist hAc.isBounded]
  exact gaugeHullDist_half_add_self_le_of_symmetricPlanarDynFarkhiConjecture h hAc

end SymmetricConjecture

section TwoPointSharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact midpoint-sumset identity on any two-point set `{a, b}`: for every centered symmetric
convex body `K`,
`gaugeHullDist K ((2⁻¹ : ℝ) • ({a, b} + {a, b})) = 2⁻¹ * gaugeHullDist K {a, b}`. -/
theorem gaugeHullDist_half_add_self_pair {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (a b : E) :
    gaugeHullDist K ((2⁻¹ : ℝ) • (({a, b} : Set E) + {a, b})) =
      2⁻¹ * gaugeHullDist K {a, b} := by
  -- Step 1: Identify `M ⊆ {a, m, b}` and `convexHull ℝ M = segment ℝ a b`.
  let S : Set E := ({a, b} : Set E)
  let M : Set E := (2⁻¹ : ℝ) • (S + S)
  let m : E := (2⁻¹ : ℝ) • (a + b)
  have hM_bdd : Bornology.IsBounded M :=
    (((Set.toFinite S).add (Set.toFinite S)).isCompact.smul 2⁻¹).isBounded
  have ha_mem : a ∈ M := ⟨a + a, add_mem_add (mem_insert a _) (mem_insert a _), by module⟩
  have hb_mem : b ∈ M := ⟨b + b, add_mem_add (mem_insert_of_mem a (mem_singleton b))
    (mem_insert_of_mem a (mem_singleton b)), by module⟩
  have hm_mem : m ∈ M := ⟨a + b,
    add_mem_add (mem_insert a _) (mem_insert_of_mem a (mem_singleton b)), rfl⟩
  have hM_sub : M ⊆ ({a, m, b} : Set E) := by
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    dsimp only
    rcases mem_insert_iff.mp hx with hxa | hx <;> rcases mem_insert_iff.mp hy with hya | hy
    · rw [hxa, hya]; exact mem_insert_iff.mpr (Or.inl (by module))
    · rw [hxa, mem_singleton_iff.mp hy]; exact mem_insert_of_mem a (mem_insert m {b})
    · rw [mem_singleton_iff.mp hx, hya, show (2⁻¹ : ℝ) • (b + a) = m by dsimp [m]; rw [add_comm]]
      exact mem_insert_of_mem a (mem_insert m {b})
    · rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
      exact mem_insert_of_mem a (mem_insert_of_mem m (mem_singleton_iff.mpr (by module)))
  have hconv_M : convexHull ℝ M = segment ℝ a b := by
    refine Subset.antisymm ?_ ?_
    · rw [← convexHull_pair]
      refine convexHull_min (hM_sub.trans ?_) (convex_convexHull ℝ {a, b})
      intro z hz
      rw [convexHull_pair]
      rcases mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact left_mem_segment ℝ a b
      · rcases mem_insert_iff.mp hz with hzm | hz
        · rw [hzm]
          exact ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by dsimp [m]; module⟩
        · rw [mem_singleton_iff.mp hz]; exact right_mem_segment ℝ a b
    · rw [← convexHull_pair]
      exact convexHull_mono (pair_subset ha_mem hb_mem)
  rw [gaugeHullDist_pair hK, ← mul_assoc, show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num]
  refine le_antisymm ?_ ?_
  -- Step 2: Upper bound by splitting `segment ℝ a b` into `[a, m]` and `[m, b]`.
  · rw [gaugeHullDist_le_iff hK hM_bdd (mul_nonneg (by norm_num) (gauge_nonneg _)), hconv_M]
    rintro x ⟨u, v, hu, hv, huv, rfl⟩
    rcases le_total v (2⁻¹ : ℝ) with hv_le | hv_ge
    · have hmem_am : u • a + v • b ∈ convexHull ℝ ({a, m} : Set E) := by
        rw [convexHull_pair]
        exact ⟨1 - 2 * v, 2 * v, by linarith, by linarith, by ring,
          by dsimp [m]; rw [show u = 1 - v by linarith]; module⟩
      have ham_bdd : Bornology.IsBounded ({a, m} : Set E) :=
        (Set.toFinite {a, m}).isCompact.isBounded
      calc gaugeInfDist K M (u • a + v • b)
          ≤ gaugeInfDist K {a, m} (u • a + v • b) :=
            gaugeInfDist_le_gaugeInfDist_of_subset (insert_nonempty a {m})
              (pair_subset ha_mem hm_mem) _
        _ ≤ gaugeHullDist K {a, m} := gaugeInfDist_le_gaugeHullDist hK ham_bdd hmem_am
        _ = 2⁻¹ * gauge K (a - m) := gaugeHullDist_pair hK a m
        _ = 4⁻¹ * gauge K (a - b) := by
            rw [show a - m = (2⁻¹ : ℝ) • (a - b) by dsimp [m]; module, hK.gauge_smul]
            norm_num; ring
    · have hmem_mb : u • a + v • b ∈ convexHull ℝ ({m, b} : Set E) := by
        rw [convexHull_pair]
        exact ⟨2 * u, 1 - 2 * u, by linarith, by linarith, by ring,
          by dsimp [m]; rw [show v = 1 - u by linarith]; module⟩
      have hmb_bdd : Bornology.IsBounded ({m, b} : Set E) :=
        (Set.toFinite {m, b}).isCompact.isBounded
      calc gaugeInfDist K M (u • a + v • b)
          ≤ gaugeInfDist K {m, b} (u • a + v • b) :=
            gaugeInfDist_le_gaugeInfDist_of_subset (insert_nonempty m {b})
              (pair_subset hm_mem hb_mem) _
        _ ≤ gaugeHullDist K {m, b} := gaugeInfDist_le_gaugeHullDist hK hmb_bdd hmem_mb
        _ = 2⁻¹ * gauge K (m - b) := gaugeHullDist_pair hK m b
        _ = 4⁻¹ * gauge K (a - b) := by
            rw [show m - b = (2⁻¹ : ℝ) • (a - b) by dsimp [m]; module, hK.gauge_smul]
            norm_num; ring
  -- Step 3: Lower bound via the quarter point `q = (3 / 4) • a + 4⁻¹ • b ∈ segment ℝ a b`.
  · let q : E := (3 / 4 : ℝ) • a + (4⁻¹ : ℝ) • b
    have hq_mem : q ∈ convexHull ℝ M := by
      rw [hconv_M]; exact ⟨3 / 4, 4⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    refine le_trans ?_ (gaugeInfDist_le_gaugeHullDist hK hM_bdd hq_mem)
    rw [le_gaugeInfDist_iff ⟨a, ha_mem⟩]
    intro y hy
    rcases mem_insert_iff.mp (hM_sub hy) with hya | hy'
    · rw [hya, show q - a = (-4⁻¹ : ℝ) • (a - b) by dsimp [q]; module, hK.gauge_smul]; norm_num
    · rcases mem_insert_iff.mp hy' with hym | hy''
      · rw [hym, show q - m = (4⁻¹ : ℝ) • (a - b) by dsimp [q, m]; module, hK.gauge_smul]; norm_num
      · rw [mem_singleton_iff.mp hy'',
          show q - b = (3 / 4 : ℝ) • (a - b) by dsimp [q]; module, hK.gauge_smul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (gauge_nonneg _)

/-- Metric Hausdorff-distance identity for `(2⁻¹ : ℝ) • ({a, b} + {a, b})` on any two-point set
`{a, b}`. -/
theorem hausdorffDist_half_add_self_pair (a b : E) :
    Metric.hausdorffDist ((2⁻¹ : ℝ) • (({a, b} : Set E) + {a, b}))
        (convexHull ℝ ((2⁻¹ : ℝ) • (({a, b} : Set E) + {a, b}))) =
      2⁻¹ * Metric.hausdorffDist ({a, b} : Set E) (convexHull ℝ ({a, b} : Set E)) := by
  have hS : Bornology.IsBounded ({a, b} : Set E) := (Set.toFinite {a, b}).isCompact.isBounded
  have hM : Bornology.IsBounded ((2⁻¹ : ℝ) • (({a, b} : Set E) + {a, b})) :=
    (((Set.toFinite {a, b}).add (Set.toFinite {a, b})).isCompact.smul 2⁻¹).isBounded
  rw [← gaugeHullDist_closedBall_one_eq_hausdorffDist hM,
    ← gaugeHullDist_closedBall_one_eq_hausdorffDist hS]
  exact gaugeHullDist_half_add_self_pair (isCenteredSymmetricConvexBody_closedBall zero_lt_one) a b

/-- Sharpness of the constant `1 / 2` for `gaugeHullDist` in any nontrivial real normed space: no
constant `c < 2⁻¹` can bound `gaugeHullDist K ((2⁻¹ : ℝ) • (A + A)) ≤ c * gaugeHullDist K A` over
all compact nonconvex sets `A`. -/
theorem not_forall_gaugeHullDist_half_add_self_le_of_lt_half [Nontrivial E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) {c : ℝ} (hc : c < 2⁻¹) :
    ¬ ∀ A : Set E, IsCompact A → ¬ Convex ℝ A →
      gaugeHullDist K ((2⁻¹ : ℝ) • (A + A)) ≤ c * gaugeHullDist K A := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  have hnc : ¬ Convex ℝ ({(0 : E), b} : Set E) := not_convex_pair_of_ne hb.symm
  have hcp : IsCompact ({(0 : E), b} : Set E) := (Set.toFinite {(0 : E), b}).isCompact
  have hpos : 0 < gaugeHullDist K {(0 : E), b} :=
    (gaugeHullDist_pos_iff_not_convex hK hcp).mpr hnc
  have hineq := h {(0 : E), b} hcp hnc
  rw [gaugeHullDist_half_add_self_pair hK] at hineq
  linarith [mul_lt_mul_of_pos_right hc hpos]

/-- Sharpness of the constant `1 / 2` in `symmetricPlanarDynFarkhiConjecture`: no constant
`c < 2⁻¹` can hold for all compact nonconvex subsets of `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_forall_hausdorffDist_half_add_self_le_of_lt_half {c : ℝ} (hc : c < 2⁻¹) :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → ¬ Convex ℝ A →
      Metric.hausdorffDist ((2⁻¹ : ℝ) • (A + A)) (convexHull ℝ ((2⁻¹ : ℝ) • (A + A))) ≤
        c * Metric.hausdorffDist A (convexHull ℝ A) := by
  intro h
  refine not_forall_gaugeHullDist_half_add_self_le_of_lt_half
    (E := EuclideanSpace ℝ (Fin 2)) (isCenteredSymmetricConvexBody_closedBall zero_lt_one) hc
    fun A hAc hnc ↦ ?_
  rw [gaugeHullDist_closedBall_one_eq_hausdorffDist ((hAc.add hAc).smul 2⁻¹).isBounded,
    gaugeHullDist_closedBall_one_eq_hausdorffDist hAc.isBounded]
  exact h A hAc hnc

end TwoPointSharpness

end PaperLib.Convex
