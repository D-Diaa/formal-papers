/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NonarchimedeanExtension.CompactMap
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Ultrametric Seminorms, Monna's Convergence Criterion, and Non-Archimedean Series Bounds

Reusable infrastructure for ultrametric seminorms and infinite series in non-archimedean locally
convex spaces:

- Ultrametric (`IsNonarchimedean`) closure for seminorms: zero, nonnegative scaling, binary and
  finite suprema, composition along semilinear maps, and domination of any continuous seminorm on a
  non-archimedean locally convex space by a continuous ultrametric seminorm
  (`Seminorm.exists_le_isNonarchimedean_of_continuous`).
- Group non-archimedeanness (`IsNonarchimedeanLocallyConvex.nonarchimedeanAddGroup`,
  `WithSeminorms.nonarchimedeanAddGroup`) and Monna's convergence criterion for unconditionally
  and sequence-summable series in complete non-archimedean locally convex spaces
  (`WithSeminorms.summable_iff_tendsto_seminorm_zero`,
  `IsNonarchimedeanLocallyConvex.summable_iff_tendsto_zero`,
  `IsNonarchimedeanLocallyConvex.hasSum_iff_tendsto_nat`).
- Ultrametric series bounds for continuous ultrametric seminorms (`Seminorm.map_tsum_le_iSup`,
  `Seminorm.map_tsum_nat_from_le_iSup`) and binomial coefficient bounds in ultrametric normed rings
  (`IsUltrametricDist.norm_choose_le_one`).

## Main declarations

- `IsNonarchimedean.seminorm_zero`, `IsNonarchimedean.seminorm_smul`,
  `IsNonarchimedean.seminorm_sup`, `IsNonarchimedean.seminorm_finsetSup`,
  `IsNonarchimedean.seminorm_comp`
- `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.polynormableSpace`,
  `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.nonarchimedeanAddGroup`
- `Seminorm.exists_le_isNonarchimedean_of_continuous`
- `WithSeminorms.nonarchimedeanAddGroup`,
  `WithSeminorms.summable_iff_tendsto_seminorm_zero`,
  `WithSeminorms.hasSum_iff_tendsto_nat_of_nonarchimedean`,
  `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.summable_iff_tendsto_zero`,
  `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.hasSum_iff_tendsto_nat`
- `Seminorm.map_tsum_le_iSup`, `Seminorm.map_tsum_nat_from_le_iSup`,
  `IsUltrametricDist.norm_choose_le_one`
-/

public section

open Filter Set Topology UniformSpace
open scoped BigOperators NNReal Pointwise Topology Uniformity

/-! ### Closure of ultrametric seminorms -/

section UltrametricSeminorms

variable {K K₂ E F ι : Type*} [SeminormedRing K] [SeminormedRing K₂]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K₂ F]

/-- The zero seminorm is ultrametric. -/
theorem IsNonarchimedean.seminorm_zero : IsNonarchimedean ((0 : Seminorm K E) : E → ℝ) :=
  fun _ _ ↦ by simp

/-- A nonnegative scalar multiple of an ultrametric seminorm is ultrametric. -/
theorem IsNonarchimedean.seminorm_smul {p : Seminorm K E} (hp : IsNonarchimedean (p : E → ℝ))
    (c : ℝ≥0) : IsNonarchimedean ((c • p : Seminorm K E) : E → ℝ) := fun x y ↦ by
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hp x y) c.2).trans_eq (mul_max_of_nonneg _ _ c.2)

/-- The supremum of two ultrametric seminorms is ultrametric. -/
theorem IsNonarchimedean.seminorm_sup {p q : Seminorm K E} (hp : IsNonarchimedean (p : E → ℝ))
    (hq : IsNonarchimedean (q : E → ℝ)) :
    IsNonarchimedean ((p ⊔ q : Seminorm K E) : E → ℝ) := fun x y ↦ by
  simp only [Seminorm.coe_sup, Pi.sup_apply]
  exact max_le ((hp x y).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((hq x y).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- A finite supremum of ultrametric seminorms is ultrametric. -/
theorem IsNonarchimedean.seminorm_finsetSup {p : SeminormFamily K E ι}
    (hp : ∀ i, IsNonarchimedean (p i : E → ℝ)) (s : Finset ι) :
    IsNonarchimedean ((s.sup p : Seminorm K E) : E → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Seminorm.bot_eq_zero] using IsNonarchimedean.seminorm_zero (K := K) (E := E)
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact IsNonarchimedean.seminorm_sup (hp i) ih

/-- Precomposition of an ultrametric seminorm by a semilinear map is ultrametric. -/
theorem IsNonarchimedean.seminorm_comp {σ : K →+* K₂} [RingHomIsometric σ]
    {p : Seminorm K₂ F} (hp : IsNonarchimedean (p : F → ℝ)) (f : E →ₛₗ[σ] F) :
    IsNonarchimedean ((p.comp f : Seminorm K E) : E → ℝ) := fun x y ↦ by
  simpa [Seminorm.comp_apply, map_add] using hp (f x) (f y)

end UltrametricSeminorms

/-! ### Ultrametric majorization and group structure on non-archimedean locally convex spaces -/

namespace LocallyConvex.Nonarchimedean

section GroupStructure

variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E] [TopologicalSpace E]

/-- Every non-archimedean locally convex topological additive group is a `NonarchimedeanAddGroup`
(every neighborhood of `0` contains an open additive subgroup). -/
theorem IsNonarchimedeanLocallyConvex.nonarchimedeanAddGroup [IsTopologicalAddGroup E]
    (hE : IsNonarchimedeanLocallyConvex K E) : NonarchimedeanAddGroup E where
  is_nonarchimedean U hU := by
    obtain ⟨L, hLo, hLl, hLU⟩ := isNonarchimedeanLocallyConvex_iff.1 hE U hU
    exact ⟨{ carrier := L
             zero_mem' := hLl.zero_mem
             add_mem' := fun hx hy ↦ hLl.add_mem hx hy
             neg_mem' := fun hx ↦ hLl.neg_mem hx
             isOpen' := hLo }, hLU⟩

end GroupStructure

section Majorization

variable {K E : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
  [TopologicalSpace E]

/-- A non-archimedean locally convex topological vector space over a nontrivially normed field is
polynormable. Not a global instance because `K` cannot be inferred from `E` alone. -/
theorem IsNonarchimedeanLocallyConvex.polynormableSpace [IsTopologicalAddGroup E]
    [ContinuousSMul K E] (hE : IsNonarchimedeanLocallyConvex K E) : PolynormableSpace K E := by
  obtain ⟨ι, p, hp, -⟩ :=
    (isNonarchimedeanLocallyConvex_iff_exists_withSeminorms (K := K) (E := E)).1 hE
  exact hp.toPolynormableSpace

/-- Every continuous seminorm on a non-archimedean locally convex space is dominated by a
continuous ultrametric seminorm. -/
theorem _root_.Seminorm.exists_le_isNonarchimedean_of_continuous [IsTopologicalAddGroup E]
    [ContinuousSMul K E] (hE : IsNonarchimedeanLocallyConvex K E) {q : Seminorm K E}
    (hq : Continuous q) :
    ∃ r : Seminorm K E, Continuous r ∧ IsNonarchimedean (r : E → ℝ) ∧ q ≤ r := by
  obtain ⟨ι, p, hp, hna⟩ :=
    (isNonarchimedeanLocallyConvex_iff_exists_withSeminorms (K := K) (E := E)).1 hE
  obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous hp q hq
  refine ⟨C • s.sup p, (hp.continuous_finsetSup_seminorm s).const_smul C, ?_, hle⟩
  exact (IsNonarchimedean.seminorm_finsetSup (fun i ↦ hna i) s).seminorm_smul C

end Majorization

end LocallyConvex.Nonarchimedean

/-! ### Monna's convergence criterion and ultrametric series bounds -/

section MonnaSeries

variable {K E ι β : Type*} [NormedField K] [AddCommGroup E] [Module K E]

/-- Any topology generated by a family of ultrametric seminorms defines a `NonarchimedeanAddGroup`
(provided `E` carries the corresponding topological group structure). -/
theorem WithSeminorms.nonarchimedeanAddGroup [TopologicalSpace E] {p : SeminormFamily K E ι}
    (hp : WithSeminorms p) (hna : ∀ i, IsNonarchimedean (p i : E → ℝ)) :
    NonarchimedeanAddGroup E :=
  have : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  (LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.of_withSeminorms hp hna
    ).nonarchimedeanAddGroup

/-- **Monna's convergence criterion (with generating ultrametric seminorms)**: in a complete
uniform `K`-vector space whose topology is generated by ultrametric seminorms `p`, a family
`f : β → E` is unconditionally summable if and only if `p i (f b) → 0` along the cofinite filter
for every `i`. -/
theorem WithSeminorms.summable_iff_tendsto_seminorm_zero [UniformSpace E] [IsUniformAddGroup E]
    [CompleteSpace E] {p : SeminormFamily K E ι} (hp : WithSeminorms p)
    (hna : ∀ i, IsNonarchimedean (p i : E → ℝ)) (f : β → E) :
    Summable f ↔ ∀ i, Tendsto (fun b ↦ p i (f b)) cofinite (𝓝 0) := by
  have : NonarchimedeanAddGroup E := hp.nonarchimedeanAddGroup hna
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, hp.tendsto_nhds f 0]
  simp only [sub_zero]
  refine ⟨fun h i ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_, fun h i ε hε ↦ ?_⟩
  · filter_upwards [h i ε hε] with b hb
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p i) _)]
  · filter_upwards [Metric.tendsto_nhds.1 (h i) ε hε] with b hb
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p i) _)] at hb

/-- In a complete uniform `K`-vector space whose topology is generated by ultrametric seminorms, an
`ℕ`-indexed series converges to `a` if and only if its partial sums converge to `a`. -/
theorem WithSeminorms.hasSum_iff_tendsto_nat_of_nonarchimedean [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {p : SeminormFamily K E ι}
    (hp : WithSeminorms p) (hna : ∀ i, IsNonarchimedean (p i : E → ℝ)) {f : ℕ → E} {a : E} :
    HasSum f a ↔ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 a) := by
  refine ⟨HasSum.tendsto_sum_nat, fun h ↦ ?_⟩
  have : NonarchimedeanAddGroup E := hp.nonarchimedeanAddGroup hna
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    have hdiff : Tendsto (fun N ↦ (∑ k ∈ Finset.range (N + 1), f k) -
        (∑ k ∈ Finset.range N, f k)) atTop (𝓝 (a - a)) :=
      (h.comp (tendsto_add_atTop_nat 1)).sub h
    simpa [Finset.sum_range_succ, sub_self] using hdiff
  have hf_cof : Tendsto f cofinite (𝓝 0) := by
    rwa [Nat.cofinite_eq_atTop]
  have hf_sum : Summable f :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).2 hf_cof
  exact hf_sum.hasSum_iff_tendsto_nat.2 h

end MonnaSeries

section MonnaSeriesNontrivial

variable {K E β : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]

/-- **Monna's convergence criterion**: in a complete non-archimedean locally convex space `E`,
a family `f : β → E` is unconditionally summable if and only if `q (f b) → 0` along the cofinite
filter for every continuous seminorm `q` on `E` (equivalently, every continuous ultrametric seminorm
`q` on `E`). -/
theorem LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.summable_iff_tendsto_zero
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [ContinuousSMul K E]
    (hE : IsNonarchimedeanLocallyConvex K E) (f : β → E) :
    Summable f ↔ ∀ q : Seminorm K E, Continuous q → Tendsto (fun b ↦ q (f b)) cofinite (𝓝 0) := by
  obtain ⟨ι, p, hp, hna⟩ :=
    (isNonarchimedeanLocallyConvex_iff_exists_withSeminorms (K := K) (E := E)).1 hE
  refine ⟨fun hf q hq ↦ ?_, fun h ↦
    (hp.summable_iff_tendsto_seminorm_zero hna f).2 fun i ↦
      h (p i) (hp.continuous_seminorm i)⟩
  have hzero : Tendsto f cofinite (𝓝 0) :=
    (WithSeminorms.tendsto_nhds hp f 0).2 fun i ε hε ↦ by
      simpa only [sub_zero] using
        Metric.tendsto_nhds.1 ((hp.summable_iff_tendsto_seminorm_zero hna f).1 hf i) ε hε |>.mono
          fun b hb ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p i) _)] at hb
  have hlim : Tendsto (q ∘ f) cofinite (𝓝 (q 0)) := (hq.tendsto 0).comp hzero
  rwa [map_zero] at hlim

/-- In a complete Hausdorff non-archimedean locally convex space, an `ℕ`-indexed series has sum `a`
if and only if its partial sums `∑ k < N, f k` converge to `a`. -/
theorem LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex.hasSum_iff_tendsto_nat
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [ContinuousSMul K E]
    (hE : IsNonarchimedeanLocallyConvex K E) {f : ℕ → E} {a : E} :
    HasSum f a ↔ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 a) := by
  obtain ⟨ι, p, hp, hna⟩ :=
    (isNonarchimedeanLocallyConvex_iff_exists_withSeminorms (K := K) (E := E)).1 hE
  exact hp.hasSum_iff_tendsto_nat_of_nonarchimedean hna

end MonnaSeriesNontrivial

/-! ### Ultrametric series bounds and binomial norms -/

section SeriesBounds

/-- For a continuous ultrametric seminorm `q` and a summable series whose term seminorms are
bounded above, `q (∑' b, f b) ≤ ⨆ b, q (f b)`. -/
theorem Seminorm.map_tsum_le_iSup {K E β : Type*} [SeminormedRing K] [AddCommGroup E]
    [Module K E] [TopologicalSpace E] {q : Seminorm K E} (hq : Continuous q)
    (hna : IsNonarchimedean (q : E → ℝ)) {f : β → E} (hf : Summable f)
    (hbdd : BddAbove (Set.range fun b ↦ q (f b))) : q (∑' b, f b) ≤ ⨆ b, q (f b) := by
  refine le_of_tendsto' ((hq.tendsto _).comp hf.hasSum) fun s ↦ ?_
  change q (∑ b ∈ s, f b) ≤ ⨆ b, q (f b)
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    rcases isEmpty_or_nonempty β with hβ | hβ
    · simp only [iSup, Set.range_eq_empty, Real.sSup_empty, le_rfl]
    · exact le_ciSup_of_le hbdd (Classical.arbitrary β) (apply_nonneg q _)
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    exact (hna _ _).trans (max_le (le_ciSup hbdd b) ih)

/-- Tail supremum bound for a continuous ultrametric seminorm on `ℕ`-indexed summable series:
`q (∑' k, f (k + j)) ≤ ⨆ k : ℕ, q (f (k + j))`, provided the tail term seminorms are bounded
above (which holds automatically whenever `f` is summable and `q` is continuous). -/
theorem Seminorm.map_tsum_nat_from_le_iSup {K E : Type*} [SeminormedRing K] [AddCommGroup E]
    [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E] {q : Seminorm K E}
    (hq : Continuous q) (hna : IsNonarchimedean (q : E → ℝ)) {f : ℕ → E} (hf : Summable f)
    (j : ℕ) : q (∑' k : ℕ, f (k + j)) ≤ ⨆ k : ℕ, q (f (k + j)) := by
  have htail : Summable (fun k : ℕ ↦ f (k + j)) := (summable_nat_add_iff j).2 hf
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ q (f (k + j))) := by
    have hlim : Tendsto (q ∘ fun k ↦ f (k + j)) cofinite (𝓝 0) := by
      have h0 := (hq.tendsto 0).comp htail.tendsto_cofinite_zero
      rwa [map_zero] at h0
    exact hlim.bddAbove_range_of_cofinite
  exact Seminorm.map_tsum_le_iSup hq hna htail hbdd

/-- In any ultrametric seminormed ring, binomial coefficients have norm at most `‖(1 : R)‖` (hence
at most `1` under `[NormOneClass R]`). -/
theorem IsUltrametricDist.norm_choose_le_one {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    [NormOneClass R] (k n : ℕ) : ‖(Nat.choose k n : R)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one R (Nat.choose k n)

end SeriesBounds
