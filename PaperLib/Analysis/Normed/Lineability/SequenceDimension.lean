/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Defs.Sequences
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Continuum Algebraic Dimension of `lp` Sequence Spaces and Closures

This module establishes the continuum cardinality and continuum algebraic dimension of the
sequence spaces `lp (fun _ : ℕ ↦ 𝕜) p` over `𝕜 ∈ {ℝ, ℂ}` for every exponent `p ∈ (0, ∞]`,
using the linearly independent family of geometric sequences `(r ^ n)_{n ∈ ℕ}` ($0 < r < 1$)
and Lagrange interpolation polynomials. It also proves that in any Fréchet–Urysohn Hausdorff
space (in particular, any first-countable Hausdorff space), the closure of a set of cardinality
at most `𝔠` again has cardinality at most `𝔠`, yielding continuum algebraic dimension for any
subspace sandwiched between the range of an injective linear map from `lp` and its closure.

## Main definitions

* `PaperLib.lp.geomSeq`, `PaperLib.lp.geomLp`: geometric sequences `n ↦ (r ^ n : 𝕜)` and their
  bundled elements in `lp (fun _ : ℕ ↦ 𝕜) p` for `p ≠ 0` and `0 ≤ r < 1`.

## Main results

* `PaperLib.RCLike.mk_eq_continuum`: every `RCLike` scalar field (`ℝ` or `ℂ`) has cardinality `𝔠`.
* `PaperLib.Cardinal.mk_closure_le_continuum`: in a Fréchet–Urysohn Hausdorff space, if `#S ≤ 𝔠`
  then `#(closure S) ≤ 𝔠`.
* `PaperLib.lp.memℓp_geomSeq`, `PaperLib.lp.linearIndependent_geomLp`: `ℓ^p` membership and
  `𝕜`-linear independence of `(PaperLib.lp.geomLp 𝕜 hp r)_{r ∈ (0, 1)}` in
  `lp (fun _ : ℕ ↦ 𝕜) p`.
* `PaperLib.lp.mk_eq_continuum`, `PaperLib.lp.rank_eq_continuum`: both the cardinality and the
  `𝕜`-algebraic dimension of `lp (fun _ : ℕ ↦ 𝕜) p` equal `𝔠` for every `p ≠ 0`.
* `PaperLib.lp.rank_range_eq_continuum`,
  `PaperLib.lp.rank_eq_continuum_of_range_le_of_subset_closure`,
  `PaperLib.lp.rank_topologicalClosure_range_eq_continuum`: any subspace between
  `LinearMap.range T` and `closure (LinearMap.range T)` (in particular,
  `(LinearMap.range T).topologicalClosure`) for an injective `𝕜`-linear map from
  `lp (fun _ : ℕ ↦ 𝕜) p` (`p ≠ 0`) has algebraic dimension `𝔠`.

## References

* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge University Press,
  1984, DOI: 10.1017/cbo9780511662447.
* H. E. Lacey, *The Hamel Dimension of any Infinite Dimensional Separable Banach Space is c*, The
  American Mathematical Monthly 80 (1973), no. 3, 298, DOI: 10.2307/2318458.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

open scoped Cardinal ENNReal Topology
open Filter

/-! ### Cardinality of `RCLike` scalar fields -/

namespace PaperLib.RCLike

/-- Every `RCLike` field (`ℝ` or `ℂ`) has cardinality equal to the continuum `𝔠`. -/
theorem mk_eq_continuum (𝕜 : Type*) [_root_.RCLike 𝕜] : #𝕜 = 𝔠 := by
  apply le_antisymm
  · have hinj : Function.Injective (fun z : 𝕜 ↦ (_root_.RCLike.re z, _root_.RCLike.im z)) := by
      intro x y h
      exact _root_.RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hle := _root_.Cardinal.lift_mk_le_lift_mk_of_injective hinj
    simpa [_root_.Cardinal.mk_prod, _root_.Cardinal.mk_real, _root_.Cardinal.mul_eq_self] using hle
  · have hle := _root_.Cardinal.lift_mk_le_lift_mk_of_injective
      (_root_.RCLike.ofReal_injective (K := 𝕜))
    simpa [_root_.Cardinal.mk_real] using hle

end PaperLib.RCLike

/-! ### Closure cardinality in Fréchet–Urysohn Hausdorff spaces -/

namespace PaperLib.Cardinal

/-- In a Fréchet–Urysohn Hausdorff space (in particular, any first-countable Hausdorff space),
the closure of a subset of cardinality at most `𝔠` has cardinality at most `𝔠`. -/
theorem mk_closure_le_continuum {X : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] {S : _root_.Set X} (hS : #S ≤ 𝔠) : #(closure S) ≤ 𝔠 := by
  have hseq : ∀ x : closure S, ∃ u : ℕ → S, Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x : X)) := by
    intro x
    rcases mem_closure_iff_seq_limit.mp x.2 with ⟨u, huS, hut⟩
    exact ⟨fun n ↦ ⟨u n, huS n⟩, hut⟩
  choose f hf using hseq
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hx := hf x
    have hy := hf y
    rw [hxy] at hx
    exact Subtype.ext (tendsto_nhds_unique hx hy)
  calc #(closure S)
      ≤ #(ℕ → S) := _root_.Cardinal.mk_le_of_injective hfinj
    _ = #S ^ ℵ₀ := by
        rw [_root_.Cardinal.mk_arrow, _root_.Cardinal.mk_nat, _root_.Cardinal.lift_aleph0,
          _root_.Cardinal.lift_uzero]
    _ ≤ 𝔠 ^ ℵ₀ := _root_.Cardinal.power_le_power_right hS
    _ = 𝔠 := _root_.Cardinal.continuum_power_aleph0

end PaperLib.Cardinal

/-! ### Geometric sequences and continuum dimension of `lp` spaces -/

namespace PaperLib.lp

/-- The geometric sequence `n ↦ (r ^ n : 𝕜)` in an `RCLike` scalar field `𝕜`. -/
def geomSeq (𝕜 : Type*) [_root_.RCLike 𝕜] (r : ℝ) (n : ℕ) : 𝕜 :=
  ((r ^ n : ℝ) : 𝕜)

/-- Evaluation formula for `PaperLib.lp.geomSeq`. -/
@[simp]
theorem geomSeq_apply (𝕜 : Type*) [_root_.RCLike 𝕜] (r : ℝ) (n : ℕ) :
    geomSeq 𝕜 r n = ((r ^ n : ℝ) : 𝕜) := by
  rfl

/-- For every `p ≠ 0` and `0 ≤ r < 1`, the geometric sequence `PaperLib.lp.geomSeq 𝕜 r` lies in
`ℓ^p`. -/
theorem memℓp_geomSeq (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Memℓp (geomSeq 𝕜 r) p := by
  refine Memℓp.of_norm_le_geometric (C := 1) hr0 hr1 (fun n ↦ ?_) hp
  simp [abs_of_nonneg hr0]

/-- The geometric sequence `n ↦ (r ^ n : 𝕜)` bundled as an element of `lp (fun _ : ℕ ↦ 𝕜) p`
for `p ≠ 0` and `0 ≤ r < 1`. -/
def geomLp (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : lp (fun _ : ℕ ↦ 𝕜) p :=
  ⟨geomSeq 𝕜 r, memℓp_geomSeq 𝕜 hp hr0 hr1⟩

/-- Coordinate evaluation formula for `PaperLib.lp.geomLp`. -/
@[simp]
theorem geomLp_apply (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    geomLp 𝕜 hp hr0 hr1 n = ((r ^ n : ℝ) : 𝕜) := by
  rfl

/-- The family of geometric sequences `(PaperLib.lp.geomLp 𝕜 hp r)_{r ∈ (0, 1)}` is `𝕜`-linearly
independent in `lp (fun _ : ℕ ↦ 𝕜) p` for every `p ≠ 0`. -/
theorem linearIndependent_geomLp (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) :
    _root_.LinearIndependent 𝕜
      (fun r : _root_.Set.Ioo (0 : ℝ) 1 ↦ geomLp 𝕜 hp r.2.1.le r.2.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc r₀ hr₀
  have hcoord : ∀ n : ℕ, ∑ r ∈ s, c r * ((r.1 : 𝕜) ^ n) = 0 := by
    intro n
    have h := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ f n) hc
    simp only [_root_.lp.coeFn_sum, _root_.lp.coeFn_smul, _root_.lp.coeFn_zero,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, geomLp_apply,
      _root_.RCLike.ofReal_pow] at h
    exact h
  have hpoly : ∀ P : Polynomial 𝕜, ∑ r ∈ s, c r * P.eval (r.1 : 𝕜) = 0 := by
    intro P
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hmul : ∑ r ∈ s, c r * (P.coeff n * (r.1 : 𝕜) ^ n) =
        P.coeff n * ∑ r ∈ s, c r * (r.1 : 𝕜) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hmul, hcoord n, mul_zero]
  let P : Polynomial 𝕜 := ∏ r ∈ s.erase r₀, (Polynomial.X - Polynomial.C (r.1 : 𝕜))
  have hP0 := hpoly P
  have hsingle : ∑ r ∈ s, c r * P.eval (r.1 : 𝕜) = c r₀ * P.eval (r₀.1 : 𝕜) := by
    refine Finset.sum_eq_single r₀ (fun r hr hne ↦ ?_) (fun hnot ↦ False.elim (hnot hr₀))
    have hPeval : P.eval (r.1 : 𝕜) = 0 := by
      simp only [P, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) ?_
      simp
    rw [hPeval, mul_zero]
  rw [hsingle] at hP0
  have hPne : P.eval (r₀.1 : 𝕜) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    have hne : r.1 ≠ r₀.1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h)
    exact sub_ne_zero.mpr (fun h ↦ hne (_root_.RCLike.ofReal_injective h.symm))
  exact (mul_eq_zero.mp hP0).resolve_right hPne

/-- For every `p ≠ 0`, the cardinality of `lp (fun _ : ℕ ↦ 𝕜) p` equals the continuum `𝔠`. -/
theorem mk_eq_continuum (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) :
    #(lp (fun _ : ℕ ↦ 𝕜) p) = 𝔠 := by
  apply le_antisymm
  · have hle : #(lp (fun _ : ℕ ↦ 𝕜) p) ≤ #(ℕ → 𝕜) :=
      _root_.Cardinal.mk_le_of_injective Subtype.val_injective
    calc #(lp (fun _ : ℕ ↦ 𝕜) p)
        ≤ #(ℕ → 𝕜) := hle
      _ = #𝕜 ^ ℵ₀ := by
          rw [_root_.Cardinal.mk_arrow, _root_.Cardinal.mk_nat, _root_.Cardinal.lift_aleph0,
            _root_.Cardinal.lift_uzero]
      _ = 𝔠 ^ ℵ₀ := by rw [PaperLib.RCLike.mk_eq_continuum 𝕜]
      _ = 𝔠 := _root_.Cardinal.continuum_power_aleph0
  · have hle := _root_.Cardinal.lift_mk_le_lift_mk_of_injective
      (linearIndependent_geomLp 𝕜 hp).injective
    simpa [_root_.Cardinal.mk_Ioo_real zero_lt_one] using hle

/-- For every `p ≠ 0`, the `𝕜`-algebraic dimension of `lp (fun _ : ℕ ↦ 𝕜) p` equals `𝔠`. -/
theorem rank_eq_continuum (𝕜 : Type*) [_root_.RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ 0) :
    Module.rank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) = 𝔠 := by
  apply le_antisymm
  · exact (rank_le_card 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)).trans_eq (mk_eq_continuum 𝕜 hp)
  · have hle := (linearIndependent_geomLp 𝕜 hp).cardinal_lift_le_rank
    simpa [_root_.Cardinal.mk_Ioo_real zero_lt_one] using hle

/-- The range of any injective `𝕜`-linear map from `lp (fun _ : ℕ ↦ 𝕜) p` (`p ≠ 0`) has
`𝕜`-algebraic dimension `𝔠`. -/
theorem rank_range_eq_continuum.{u, v} {𝕜 : Type u} {W : Type v} [_root_.RCLike 𝕜] {p : ℝ≥0∞}
    (hp : p ≠ 0) [AddCommGroup W] [Module 𝕜 W] (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] W)
    (hT : Function.Injective T) :
    Module.rank 𝕜 (LinearMap.range T) = 𝔠 := by
  have h := lift_rank_range_of_injective T hT
  have h' : _root_.Cardinal.lift.{u, v} (Module.rank 𝕜 (LinearMap.range T)) =
      _root_.Cardinal.lift.{u, v} (𝔠 : _root_.Cardinal.{v}) := by
    simpa [rank_eq_continuum 𝕜 hp] using h
  exact _root_.Cardinal.lift_inj.mp h'

/-- In a Fréchet–Urysohn Hausdorff `𝕜`-vector space `W` (in particular, any first-countable
Hausdorff space), any subspace `V` sandwiched between the range of an injective `𝕜`-linear map
`T : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] W` (`p ≠ 0`) and its closure has `𝕜`-algebraic dimension `𝔠`. -/
theorem rank_eq_continuum_of_range_le_of_subset_closure {𝕜 W : Type*} [_root_.RCLike 𝕜]
    {p : ℝ≥0∞} (hp : p ≠ 0) [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [FrechetUrysohnSpace W] [T2Space W]
    (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] W) (hT : Function.Injective T)
    {V : Submodule 𝕜 W} (hTV : LinearMap.range T ≤ V)
    (hVcl : (V : _root_.Set W) ⊆ closure (LinearMap.range T : _root_.Set W)) :
    Module.rank 𝕜 V = 𝔠 := by
  apply le_antisymm
  · have hrange_mk : #(LinearMap.range T : _root_.Set W) ≤ 𝔠 := by
      have hset : (LinearMap.range T : _root_.Set W) = _root_.Set.range T :=
        LinearMap.coe_range T
      rw [hset]
      have hlift := _root_.Cardinal.mk_range_le_lift (f := T)
      rw [mk_eq_continuum 𝕜 hp, _root_.Cardinal.lift_continuum] at hlift
      exact _root_.Cardinal.lift_le_continuum.mp hlift
    calc Module.rank 𝕜 V
        ≤ #V := rank_le_card 𝕜 V
      _ ≤ #(closure (LinearMap.range T : _root_.Set W)) :=
          _root_.Cardinal.mk_le_mk_of_subset hVcl
      _ ≤ 𝔠 := PaperLib.Cardinal.mk_closure_le_continuum hrange_mk
  · rw [← rank_range_eq_continuum hp T hT]
    exact Submodule.rank_mono hTV

/-- In a Fréchet–Urysohn Hausdorff topological `𝕜`-vector space `W`, the topological closure of
the range of an injective `𝕜`-linear map `T : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] W` (`p ≠ 0`) has
`𝕜`-algebraic dimension `𝔠`. -/
theorem rank_topologicalClosure_range_eq_continuum {𝕜 W : Type*} [_root_.RCLike 𝕜]
    {p : ℝ≥0∞} (hp : p ≠ 0) [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [FrechetUrysohnSpace W] [T2Space W] [ContinuousAdd W] [ContinuousConstSMul 𝕜 W]
    (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] W) (hT : Function.Injective T) :
    Module.rank 𝕜 (LinearMap.range T).topologicalClosure = 𝔠 :=
  rank_eq_continuum_of_range_le_of_subset_closure hp T hT (Submodule.le_topologicalClosure _)
    (by rw [Submodule.topologicalClosure_coe])

end PaperLib.lp
