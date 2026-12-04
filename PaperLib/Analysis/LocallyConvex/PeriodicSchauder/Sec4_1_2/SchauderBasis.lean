/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.Unconditional
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.Normed.Module.Bases
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive

import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Analysis.LocallyConvex.Completion
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic

/-!
# Schauder Bases in Locally Convex Topological Vector Spaces

General `LocallyConvex.SchauderBasis 𝕜 E` on topological vector spaces over a nontrivially normed
field `𝕜`, its finite-subset and prefix basic projections `finsetProj` and `proj`, the six
fundamental basis properties (equicontinuous, unconditional, absolute, boundedly complete,
shrinking, regular, and normalized), their seminorm and uniformity characterizations, inter-property
implications, dual Schauder basis construction for shrinking bases, Banach-space bridges with
Mathlib's `SchauderBasis`, and equicontinuity of every Schauder basis in a barrelled space.

## Main declarations

- `LocallyConvex.SchauderBasis`: Schauder basis `(x_m, f_m)_{m ∈ ℕ}` with continuous biorthogonal
  coefficient functionals `f_m ∈ StrongDual 𝕜 E` and convergent expansions
  `∑_{m < N} f_m(u) x_m → u`.
- `LocallyConvex.SchauderBasis.finsetProj`, `LocallyConvex.SchauderBasis.proj`: finite-subset and
  prefix basic projections, idempotence, composition, density of linear span, and linear
  independence.
- `LocallyConvex.SchauderBasis.IsEquicontinuous`, `isEquicontinuous_iff_succ`,
  `isEquicontinuous_iff_exists_seminorm`, `isEquicontinuous_iff_equicontinuous`,
  `isEquicontinuous_iff_uniformEquicontinuous`: equicontinuous Schauder bases and their
  0-neighborhood, continuous-seminorm, and uniform-equicontinuity characterizations.
- `LocallyConvex.SchauderBasis.IsUnconditional`, `IsUnconditional.hasSum`,
  `isUnconditional_iff_forall_equiv_tendsto`: unconditional Schauder bases and permutation
  convergence.
- `LocallyConvex.SchauderBasis.IsAbsolute`, `isAbsolute_iff_finset_sum`,
  `isAbsolute_iff_norm_mul`, `IsAbsolute.tsum_seminorm_eq`, `IsAbsolute.isEquicontinuous`,
  `IsAbsolute.isUnconditional`: absolute Schauder bases, absolute homogeneity identity, and
  implications to equicontinuity and unconditionality.
- `LocallyConvex.SchauderBasis.IsBoundedlyComplete`, `isBoundedlyComplete_iff_succ`,
  `IsBoundedlyComplete.exists_coord_eq`: boundedly complete Schauder bases.
- `LocallyConvex.SchauderBasis.IsShrinking`, `IsShrinking.dualBasis`,
  `isShrinking_iff_exists_dualBasis`: shrinking Schauder bases and the dual basis on
  `StrongDual 𝕜 E`.
- `LocallyConvex.SchauderBasis.IsRegular`, `isRegular_iff_exists_seminorm`,
  `IsRegular.tendsto_coord_zero`, `LocallyConvex.SchauderBasis.IsNormalized`: regular and
  normalized Schauder bases, seminorm characterization, and weak-$*$ nullness of coefficient
  functionals.
- `LocallyConvex.SchauderBasis.isEquicontinuous_of_barrelledSpace`: every Schauder basis in a
  barrelled locally convex space is equicontinuous.
- `SchauderBasis.toLocallyConvex`, `SchauderBasis.toLocallyConvex_isShrinking_iff`: canonical
  bridge from Mathlib's normed `SchauderBasis 𝕜 X` to `LocallyConvex.SchauderBasis 𝕜 X`.

## Source correspondence

- Manuscript Section `4.1.2` (`Definition 4.1.2.1`, `Remark 4.1.2.2`), citing
  Jarchow, *Locally Convex Spaces*, Part II, Ch. 14 (§14.2, §14.3, §14.5, §14.7) and
  Kalton, *Normalization properties of Schauder bases*, §1 (Def. 1.1, Def. 1.2).
-/

@[expose] public section

open Bornology Filter Finset Function Set Topology
open scoped BigOperators NNReal Pointwise

namespace LocallyConvex

/-! ### Schauder bases in topological vector spaces -/

section Definition

/-- A **Schauder basis** of a topological vector space `E` over a nontrivially normed field `𝕜` is
a sequence of basis vectors `basis : ℕ → E` together with continuous biorthogonal coefficient
functionals `coord : ℕ → StrongDual 𝕜 E` such that every vector `u : E` is the limit of its
initial partial sums `∑ m ∈ Finset.range N, coord m u • basis m`. -/
@[ext]
structure SchauderBasis (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] where
  /-- The basis vectors `x_m ∈ E`. -/
  basis : ℕ → E
  /-- The continuous coefficient functionals `f_m ∈ StrongDual 𝕜 E`. -/
  coord : ℕ → StrongDual 𝕜 E
  /-- Biorthogonality: `f_i (x_j) = 1` if `i = j` and `0` otherwise. -/
  ortho : ∀ i j : ℕ, coord i (basis j) = if i = j then 1 else 0
  /-- Series expansion: `∑_{m < N} f_m(u) x_m → u` in `E` for every `u ∈ E`. -/
  expansion : ∀ u : E,
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, coord m u • basis m) atTop (𝓝 u)

/-- Coercion of a `LocallyConvex.SchauderBasis` to its sequence of basis vectors `ℕ → E`. -/
instance SchauderBasis.instCoeFun {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    CoeFun (SchauderBasis 𝕜 E) (fun _ ↦ ℕ → E) where
  coe b := b.basis

attribute [coe] SchauderBasis.basis

end Definition

namespace SchauderBasis

section BasicAPI

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (b : SchauderBasis 𝕜 E)

/-- Diagonal biorthogonality `b.coord i (b i) = 1`. -/
@[simp, grind =]
theorem coord_basis_self (i : ℕ) : b.coord i (b i) = 1 := by
  simpa using b.ortho i i

/-- Off-diagonal biorthogonality `b.coord i (b j) = 0` for `i ≠ j`. -/
theorem coord_basis_of_ne {i j : ℕ} (hij : i ≠ j) : b.coord i (b j) = 0 := by
  simpa [hij] using b.ortho i j

/-- Every basis vector is nonzero. -/
theorem basis_ne_zero (i : ℕ) : b i ≠ 0 := fun h0 ↦ by
  have h1 := b.coord_basis_self i
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Any space admitting a Schauder basis is nontrivial. -/
theorem nontrivial (b : SchauderBasis 𝕜 E) : Nontrivial E :=
  ⟨⟨b 0, 0, b.basis_ne_zero 0⟩⟩

/-- The basis vectors of a Schauder basis are linearly independent over `𝕜`. -/
theorem linearIndependent : LinearIndependent 𝕜 b := by
  classical
  refine linearIndependent_iff.mpr fun l hl ↦ l.ext fun i ↦ ?_
  have h := congr_arg (b.coord i) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
    smul_eq_mul] at h
  have hterm : ∀ j ∈ l.support, l j * b.coord i (b j) = if j = i then l i else 0 := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [b.coord_basis_of_ne (Ne.symm hji), hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h
  by_cases hi : i ∈ l.support
  · simpa [hi] using h
  · exact Finsupp.notMem_support_iff.mp hi

/-- Applying the `i`-th coefficient functional to a finite linear combination of basis vectors
extracts the `i`-th coefficient whenever `i` lies in the index set. -/
theorem coord_sum_mem (a : ℕ → 𝕜) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    b.coord i (∑ j ∈ s, a j • b j) = a i := by
  classical
  rw [map_sum]
  have hterm : ∀ j ∈ s, b.coord i (a j • b j) = if j = i then a i else 0 := fun j _ ↦ by
    rw [map_smul, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [b.coord_basis_of_ne (Ne.symm hji), hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hi]

/-- Applying the `i`-th coefficient functional to a finite linear combination of basis vectors
gives `0` when `i` does not lie in the index set. -/
theorem coord_sum_not_mem (a : ℕ → 𝕜) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    b.coord i (∑ j ∈ s, a j • b j) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    rw [map_smul, smul_eq_mul, b.coord_basis_of_ne hij, mul_zero]

/-- The coefficients of any sequentially convergent basis expansion are uniquely determined by the
coordinate functionals `b.coord`. -/
theorem coord_eq_of_tendsto_sum {a : ℕ → 𝕜} {u : E}
    (hu : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, a m • b m) atTop (𝓝 u)) (i : ℕ) :
    b.coord i u = a i := by
  have h1 : Tendsto (fun N : ℕ ↦ b.coord i (∑ m ∈ Finset.range N, a m • b m)) atTop
      (𝓝 (b.coord i u)) := ((b.coord i).continuous.tendsto u).comp hu
  have h2 : Tendsto (fun N : ℕ ↦ b.coord i (∑ m ∈ Finset.range N, a m • b m)) atTop (𝓝 (a i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with N hN
    exact (b.coord_sum_mem a (Finset.mem_range.mpr hN)).symm
  exact tendsto_nhds_unique h1 h2

/-- In a Hausdorff space, the coefficient functionals separate points of `E`. -/
theorem eq_of_forall_coord_eq [T2Space E] {u v : E} (h : ∀ m : ℕ, b.coord m u = b.coord m v) :
    u = v := by
  have hfun : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, b.coord m u • b m) =
      fun N : ℕ ↦ ∑ m ∈ Finset.range N, b.coord m v • b m := by
    ext N; exact Finset.sum_congr rfl fun m _ ↦ by rw [h m]
  exact tendsto_nhds_unique (b.expansion u) (hfun ▸ b.expansion v)

/-- In a Hausdorff space, a vector vanishes iff all its basis coefficients vanish. -/
theorem eq_zero_iff_forall_coord_eq_zero [T2Space E] {u : E} :
    u = 0 ↔ ∀ m : ℕ, b.coord m u = 0 :=
  ⟨fun h m ↦ by rw [h, map_zero],
   fun h ↦ b.eq_of_forall_coord_eq fun m ↦ by rw [h m, map_zero]⟩

/-- The basis vectors span a dense `𝕜`-linear subspace of `E`. -/
theorem dense_span : Dense (Submodule.span 𝕜 (Set.range b) : Set E) := fun u ↦
  mem_closure_of_tendsto (b.expansion u) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))

/-- The shifted partial sums `k ↦ ∑ m ∈ Finset.range (k + 1), f_m(u) • x_m` converge to `u`. -/
theorem expansion_succ (u : E) :
    Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), b.coord m u • b m) atTop (𝓝 u) :=
  (b.expansion u).comp (tendsto_add_atTop_nat 1)

/-- In a topological additive group, the individual basis terms `f_m(u) • x_m` tend to `0`. -/
theorem tendsto_term_zero [IsTopologicalAddGroup E] (u : E) :
    Tendsto (fun m : ℕ ↦ b.coord m u • b m) atTop (𝓝 (0 : E)) := by
  have hsub := (b.expansion_succ u).sub (b.expansion u)
  rw [sub_self] at hsub
  refine hsub.congr fun m ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left]

end BasicAPI

/-! ### Finite-subset and prefix basic projections -/

section Projections

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  (b : SchauderBasis 𝕜 E)

/-- Finite-subset basic projection `P_s(u) = ∑_{m ∈ s} f_m(u) • x_m` as a continuous linear map
`E →L[𝕜] E`. -/
def finsetProj (s : Finset ℕ) : E →L[𝕜] E :=
  ∑ m ∈ s, (b.coord m).smulRight (b m)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.finsetProj`. -/
theorem finsetProj_def (s : Finset ℕ) :
    b.finsetProj s = ∑ m ∈ s, (b.coord m).smulRight (b m) := rfl

@[simp, grind =]
theorem finsetProj_apply (s : Finset ℕ) (u : E) :
    b.finsetProj s u = ∑ m ∈ s, b.coord m u • b m := by
  simp [finsetProj]

@[simp, grind =]
theorem finsetProj_empty : b.finsetProj ∅ = 0 := by
  simp [finsetProj]

/-- Action of `b.finsetProj s` on a basis vector `b i`. -/
theorem finsetProj_basis (s : Finset ℕ) (i : ℕ) :
    b.finsetProj s (b i) = if i ∈ s then b i else 0 := by
  classical
  rw [finsetProj_apply]
  have hterm : ∀ m ∈ s, b.coord m (b i) • b m = if m = i then b i else 0 := fun m _ ↦ by
    by_cases hmi : m = i
    · subst hmi; simp
    · simp [b.coord_basis_of_ne hmi, hmi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Composition law `P_s ∘ P_t = P_{s ∩ t}` for finite-subset basic projections. -/
theorem finsetProj_comp [DecidableEq ℕ] (s t : Finset ℕ) :
    (b.finsetProj s).comp (b.finsetProj t) = b.finsetProj (s ∩ t) := by
  ext u
  rw [ContinuousLinearMap.comp_apply, b.finsetProj_apply t u, map_sum]
  have hterm : ∀ j ∈ t, b.finsetProj s (b.coord j u • b j) =
      if j ∈ s then b.coord j u • b j else 0 := fun j _ ↦ by
    rw [map_smul, finsetProj_basis]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_comm, finsetProj_apply]

/-- Prefix basic projection `P_n(u) = ∑_{m < n} f_m(u) • x_m` as a continuous linear map
`E →L[𝕜] E`. Note that `b.proj (k + 1) u = ∑_{0 ≤ m ≤ k} f_m(u) • x_m`. -/
def proj (n : ℕ) : E →L[𝕜] E :=
  b.finsetProj (Finset.range n)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.proj`. -/
theorem proj_def (n : ℕ) : b.proj n = b.finsetProj (Finset.range n) := rfl

@[simp, grind =]
theorem proj_apply (n : ℕ) (u : E) :
    b.proj n u = ∑ m ∈ Finset.range n, b.coord m u • b m :=
  b.finsetProj_apply (Finset.range n) u

@[simp, grind =]
theorem proj_zero : b.proj 0 = 0 := by
  simp [proj]

/-- Pointwise convergence of the prefix basic projections to the identity. -/
theorem tendsto_proj (u : E) : Tendsto (fun n : ℕ ↦ b.proj n u) atTop (𝓝 u) := by
  simpa only [proj_apply] using b.expansion u

/-- Difference of consecutive prefix projections is the rank-one basis term. -/
theorem proj_succ_sub_proj (m : ℕ) (u : E) :
    b.proj (m + 1) u - b.proj m u = b.coord m u • b m := by
  rw [proj_apply, proj_apply, Finset.sum_range_succ, add_sub_cancel_left]

/-- Composition of prefix basic projections: `P_m ∘ P_n = P_{min m n}`. -/
theorem proj_comp (m n : ℕ) : (b.proj m).comp (b.proj n) = b.proj (min m n) := by
  classical
  rw [proj_def, proj_def, proj_def, b.finsetProj_comp]
  congr 1
  ext k
  simp [Finset.mem_range, lt_min_iff]

/-- Precomposition of a continuous linear functional with `b.proj n` is a finite linear
combination of the first `n` coordinate functionals. -/
theorem comp_proj_eq_sum (φ : StrongDual 𝕜 E) (n : ℕ) :
    φ.comp (b.proj n) = ∑ m ∈ Finset.range n, φ (b m) • b.coord m := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, proj_apply, map_sum, map_smul, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, mul_comm]

end Projections

/-! ### Equicontinuous Schauder bases -/

section Equicontinuous

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- A Schauder basis `b` is **equicontinuous** if its sequence of basic projections
`{b.proj n}_{n ∈ ℕ}` is equicontinuous at `0` (equivalently everywhere, by linearity): for every
`0`-neighborhood `V`, there exists a `0`-neighborhood `U` mapped into `V` by every `b.proj n`. -/
def IsEquicontinuous (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ V ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E), ∀ (n : ℕ) (x : E), x ∈ U → b.proj n x ∈ V

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsEquicontinuous`. -/
theorem isEquicontinuous_def (b : SchauderBasis 𝕜 E) :
    b.IsEquicontinuous =
      ∀ V ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E), ∀ (n : ℕ) (x : E), x ∈ U → b.proj n x ∈ V := rfl

@[simp, grind =]
theorem isEquicontinuous_iff {b : SchauderBasis 𝕜 E} :
    b.IsEquicontinuous ↔
      ∀ V ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E), ∀ (n : ℕ) (x : E), x ∈ U → b.proj n x ∈ V := Iff.rfl

/-- Equicontinuity of `{b.proj n}_{n ≥ 0}` is equivalent to equicontinuity of the shifted
projections `{P_k := b.proj (k + 1)}_{k ≥ 0}` (`∑_{0 ≤ m ≤ k} f_m(·) x_m`). -/
theorem isEquicontinuous_iff_succ {b : SchauderBasis 𝕜 E} :
    b.IsEquicontinuous ↔
      ∀ V ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E), ∀ (k : ℕ) (x : E), x ∈ U → b.proj (k + 1) x ∈ V := by
  refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨U, hU, hUV⟩ := h V hV
    exact ⟨U, hU, fun k x hx ↦ hUV (k + 1) x hx⟩
  · obtain ⟨U, hU, hUV⟩ := h V hV
    refine ⟨U, hU, fun n x hx ↦ ?_⟩
    cases n with
    | zero => simpa using mem_of_mem_nhds hV
    | succ k => exact hUV k x hx

/-- Seminorm characterization of equicontinuity on a polynormable space: `b.IsEquicontinuous` iff
every continuous seminorm `q` is dominated uniformly along `b.proj n` by some continuous seminorm
`q'`. -/
theorem isEquicontinuous_iff_exists_seminorm [PolynormableSpace 𝕜 E] {b : SchauderBasis 𝕜 E} :
    b.IsEquicontinuous ↔
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ q' : Seminorm 𝕜 E, Continuous q' ∧ ∀ (n : ℕ) (x : E), q (b.proj n x) ≤ q' x := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  constructor
  · intro heq q hq
    obtain ⟨U, hU, hUV⟩ := heq (q.ball 0 1) (Seminorm.ball_mem_nhds hq zero_lt_one)
    obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    have hc_pos : 0 < ‖c‖ := lt_trans zero_lt_one hc
    refine ⟨‖c‖₊ • p, hp_cont.const_smul _, fun n x ↦ ?_⟩
    change q (b.proj n x) ≤ ‖c‖ * p x
    by_cases hpx : p x = 0
    · rw [hpx, mul_zero]
      by_contra hgt
      push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_gt (q (b.proj n x))⁻¹
      obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 (max ((k : ℝ) + 1) 1)
      have hmem : a • x ∈ p.ball 0 1 := by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hpx, mul_zero]; exact zero_lt_one
      have hlt : q (b.proj n (a • x)) < 1 := by
        simpa only [Seminorm.mem_ball_zero] using hUV n (a • x) (hp_sub hmem)
      rw [map_smul, map_smul_eq_mul] at hlt
      have h1 : (q (b.proj n x))⁻¹ < ‖a‖ :=
        lt_trans hk (lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ha.le))
      have h2 : 1 < ‖a‖ * q (b.proj n x) := (inv_lt_iff_one_lt_mul₀ hgt).mp h1
      linarith
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hpx)
      have hlog : 0 < Real.log ‖c‖ := Real.log_pos hc
      let k : ℤ := ⌊Real.log (p x) / Real.log ‖c‖⌋ + 1
      have hk_gt : Real.log (p x) / Real.log ‖c‖ < (k : ℝ) := by
        simp [k]
      have hk_le : (k : ℝ) - 1 ≤ Real.log (p x) / Real.log ‖c‖ := by
        have : (k : ℝ) - 1 = (⌊Real.log (p x) / Real.log ‖c‖⌋ : ℝ) := by
          simp [k]
        rw [this]
        exact Int.floor_le _
      let a : 𝕜 := (c ^ k)⁻¹
      have ha_norm : ‖a‖ = (‖c‖ ^ k)⁻¹ := by
        simp [a]
      have ha_pos : 0 < ‖a‖ := by
        rw [ha_norm]
        exact inv_pos.mpr (zpow_pos hc_pos k)
      have hpx_lt : p x < ‖c‖ ^ k := by
        have h1 : Real.log (p x) < (k : ℝ) * Real.log ‖c‖ :=
          (div_lt_iff₀ hlog).mp hk_gt
        rw [← Real.exp_log hpx_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hc_pos, mul_comm]
        exact Real.exp_lt_exp.mpr h1
      have hck_le : ‖c‖ ^ k ≤ ‖c‖ * p x := by
        have h1 : ((k : ℝ) - 1) * Real.log ‖c‖ ≤ Real.log (p x) :=
          (le_div_iff₀ hlog).mp hk_le
        have h2 : (k : ℝ) * Real.log ‖c‖ ≤ Real.log (‖c‖ * p x) := by
          rw [Real.log_mul hc_pos.ne' hpx_pos.ne']
          linarith
        rw [← Real.exp_log (mul_pos hc_pos hpx_pos), ← Real.rpow_intCast,
          Real.rpow_def_of_pos hc_pos, mul_comm]
        exact Real.exp_le_exp.mpr h2
      have hmem : a • x ∈ p.ball 0 1 := by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, ha_norm, inv_mul_lt_iff₀ (zpow_pos hc_pos k),
          mul_one]
        exact hpx_lt
      have hq_lt : q (b.proj n (a • x)) < 1 := by
        simpa only [Seminorm.mem_ball_zero] using hUV n (a • x) (hp_sub hmem)
      rw [map_smul, map_smul_eq_mul] at hq_lt
      calc q (b.proj n x)
          = ‖a‖⁻¹ * (‖a‖ * q (b.proj n x)) := by field_simp [ha_pos.ne']
        _ ≤ ‖a‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hq_lt.le (inv_nonneg.mpr ha_pos.le)
        _ = ‖c‖ ^ k := by rw [mul_one, ha_norm, inv_inv]
        _ ≤ ‖c‖ * p x := hck_le
  · intro h V hV
    obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hV
    obtain ⟨q', hq'_cont, hle⟩ := h q hq_cont
    refine ⟨q'.ball 0 1, Seminorm.ball_mem_nhds hq'_cont zero_lt_one, fun n x hx ↦ hq_sub ?_⟩
    rw [Seminorm.mem_ball_zero] at hx ⊢
    exact (hle n x).trans_lt hx

/-- For an equicontinuous Schauder basis on a polynormable space, every continuous seminorm `q`
uniformly bounds the rank-one basis terms `‖b.coord m u‖ * q (b m)` by a continuous seminorm `q'`.
-/
theorem IsEquicontinuous.exists_seminorm_bound_term
    [PolynormableSpace 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsEquicontinuous)
    {q : Seminorm 𝕜 E} (hq : Continuous q) :
    ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
      ∀ (m : ℕ) (u : E), ‖b.coord m u‖ * q (b m) ≤ q' u := by
  obtain ⟨r, hr_cont, hr⟩ := isEquicontinuous_iff_exists_seminorm.mp hb q hq
  refine ⟨(2 : ℝ≥0) • r, hr_cont.const_smul _, fun m u ↦ ?_⟩
  have hterm : q (b.coord m u • b m) = ‖b.coord m u‖ * q (b m) := map_smul_eq_mul q _ _
  rw [← hterm, ← b.proj_succ_sub_proj m u]
  calc q (b.proj (m + 1) u - b.proj m u)
      ≤ q (b.proj (m + 1) u) + q (b.proj m u) := map_sub_le_add q _ _
    _ ≤ r u + r u := add_le_add (hr (m + 1) u) (hr m u)
    _ = ((2 : ℝ≥0) • r) u := by simp [NNReal.smul_def, two_mul]

end Equicontinuous

section EquicontinuousUniform

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

/-- In a uniform topological vector space, `b.IsEquicontinuous` is equivalent to
`UniformEquicontinuous (fun n : ℕ ↦ (b.proj n : E → E))`. -/
theorem isEquicontinuous_iff_uniformEquicontinuous {b : SchauderBasis 𝕜 E} :
    b.IsEquicontinuous ↔ UniformEquicontinuous (fun n : ℕ ↦ (b.proj n : E → E)) := by
  constructor
  · intro heq U hU
    rw [uniformity_eq_comap_nhds_zero] at hU
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
    obtain ⟨W, hW, hWV⟩ := heq V hV
    have hW_mem : {p : E × E | p.2 - p.1 ∈ W} ∈ uniformity E := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.mem_comap.mpr ⟨W, hW, fun q hq ↦ hq⟩
    filter_upwards [hW_mem] with p hp n
    refine hVU ?_
    change b.proj n p.2 - b.proj n p.1 ∈ V
    rw [← map_sub]
    exact hWV n (p.2 - p.1) hp
  · intro heq V hV
    have hmem : {p : E × E | p.2 - p.1 ∈ V} ∈ uniformity E := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.mem_comap.mpr ⟨V, hV, fun p hp ↦ hp⟩
    have hU := heq _ hmem
    rw [uniformity_eq_comap_nhds_zero] at hU
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
    refine ⟨W, hW, fun n x hx ↦ ?_⟩
    have hpair : ∀ k : ℕ, b.proj k x - b.proj k 0 ∈ V :=
      hWU (a := (0, x)) (by simpa using hx)
    simpa using hpair n

/-- In a uniform topological vector space, `b.IsEquicontinuous` is equivalent to
`Equicontinuous (fun n : ℕ ↦ (b.proj n : E → E))`. -/
theorem isEquicontinuous_iff_equicontinuous {b : SchauderBasis 𝕜 E} :
    b.IsEquicontinuous ↔ Equicontinuous (fun n : ℕ ↦ (b.proj n : E → E)) := by
  refine ⟨fun h ↦ (isEquicontinuous_iff_uniformEquicontinuous.mp h).equicontinuous,
    fun heq V hV ↦ ?_⟩
  have hmem : {p : E × E | p.2 - p.1 ∈ V} ∈ uniformity E := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.mpr ⟨V, hV, fun p hp ↦ hp⟩
  have h0 : {x : E | ∀ n : ℕ, b.proj n x ∈ V} ∈ 𝓝 (0 : E) := by
    filter_upwards [heq 0 _ hmem] with x hx n
    simpa using hx n
  exact ⟨{x : E | ∀ n : ℕ, b.proj n x ∈ V}, h0, fun n x hx ↦ hx n⟩

end EquicontinuousUniform

/-! ### Barrelled spaces: every Schauder basis is equicontinuous -/

section BarrelledEquicontinuous

/-- **Jarchow §14.3, Cor. 3**: in any barrelled polynormable space (in particular any Fréchet
space or strict LF-space), every Schauder basis is equicontinuous. -/
theorem isEquicontinuous_of_barrelledSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] (b : SchauderBasis 𝕜 E) :
    b.IsEquicontinuous := by
  rw [isEquicontinuous_iff_exists_seminorm]
  intro q hq
  let p : ℕ → Seminorm 𝕜 E := fun n ↦ q.comp (b.proj n).toLinearMap
  have hp_cont : ∀ n, Continuous (p n) := fun n ↦ hq.comp (b.proj n).continuous
  have hp_bdd : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    have htend : Tendsto (fun n : ℕ ↦ q (b.proj n u)) atTop (𝓝 (q u)) :=
      (hq.tendsto u).comp (b.tendsto_proj u)
    exact htend.bddAbove_range
  refine ⟨⨆ n, p n, ?_, fun n u ↦ (le_ciSup hp_bdd n) u⟩
  have hcont : Continuous (⨆ n, (p n : E → ℝ)) := Seminorm.continuous_iSup p hp_cont hp_bdd
  rwa [← Seminorm.coe_iSup_eq hp_bdd] at hcont

end BarrelledEquicontinuous

/-! ### Unconditional Schauder bases -/

section Unconditional

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A Schauder basis `b` is **unconditional** if for every `u ∈ E`, the basis series
`m ↦ b.coord m u • b m` is unconditionally summable in `E`. -/
def IsUnconditional (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ u : E, Summable (fun m : ℕ ↦ b.coord m u • b m)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsUnconditional`. -/
theorem isUnconditional_def (b : SchauderBasis 𝕜 E) :
    b.IsUnconditional = ∀ u : E, Summable (fun m : ℕ ↦ b.coord m u • b m) := rfl

@[simp, grind =]
theorem isUnconditional_iff {b : SchauderBasis 𝕜 E} :
    b.IsUnconditional ↔ ∀ u : E, Summable (fun m : ℕ ↦ b.coord m u • b m) := Iff.rfl

/-- In a Hausdorff space, an unconditional Schauder basis satisfies `HasSum` to `u` for every `u`.
-/
theorem IsUnconditional.hasSum [T2Space E] {b : SchauderBasis 𝕜 E} (hb : b.IsUnconditional)
    (u : E) : HasSum (fun m : ℕ ↦ b.coord m u • b m) u := by
  obtain ⟨y, hy⟩ := hb u
  have hyu : y = u := tendsto_nhds_unique hy.tendsto_sum_nat (b.expansion u)
  exact hyu ▸ hy

/-- In a topological vector space, a Schauder basis `b` is unconditional iff every permutation
rearrangement of its expansion converges for every `u ∈ E`. -/
theorem isUnconditional_iff_forall_equiv_tendsto [IsTopologicalAddGroup E]
    {b : SchauderBasis 𝕜 E} :
    b.IsUnconditional ↔
      ∀ (u : E) (σ : Equiv.Perm ℕ),
        ∃ y : E, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, b.coord (σ m) u • b (σ m))
          atTop (𝓝 y) := by
  simp_rw [isUnconditional_iff, summable_iff_forall_equiv_tendsto_sum]

end Unconditional

/-! ### Absolute Schauder bases -/

section Absolute

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A Schauder basis `b` is **absolute** if for every continuous seminorm `q` on `E`, there exists
a continuous seminorm `q'` on `E` such that `m ↦ q (b.coord m u • b m)` is summable and satisfies
`∑' m, q (b.coord m u • b m) ≤ q' u` for all `u : E`. -/
def IsAbsolute (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ q : Seminorm 𝕜 E, Continuous q →
    ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
      ∀ u : E, Summable (fun m : ℕ ↦ q (b.coord m u • b m)) ∧
        ∑' m : ℕ, q (b.coord m u • b m) ≤ q' u

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsAbsolute`. -/
theorem isAbsolute_def (b : SchauderBasis 𝕜 E) :
    b.IsAbsolute =
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
          ∀ u : E, Summable (fun m : ℕ ↦ q (b.coord m u • b m)) ∧
            ∑' m : ℕ, q (b.coord m u • b m) ≤ q' u := rfl

@[simp, grind =]
theorem isAbsolute_iff {b : SchauderBasis 𝕜 E} :
    b.IsAbsolute ↔
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
          ∀ u : E, Summable (fun m : ℕ ↦ q (b.coord m u • b m)) ∧
            ∑' m : ℕ, q (b.coord m u • b m) ≤ q' u := Iff.rfl

/-- Remark 4.1.2.2: by absolute homogeneity of `q`, each term satisfies
`q (f_m(u) • x_m) = ‖f_m(u)‖ * q (x_m)`, and hence the infinite series agree. -/
theorem tsum_seminorm_smul_eq (b : SchauderBasis 𝕜 E) (q : Seminorm 𝕜 E) (u : E) :
    ∑' m : ℕ, q (b.coord m u • b m) = ∑' m : ℕ, ‖b.coord m u‖ * q (b m) :=
  tsum_congr fun m ↦ map_smul_eq_mul q (b.coord m u) (b m)

/-- Equivalent formulation of `IsAbsolute` using `‖b.coord m u‖ * q (b m)`. -/
theorem isAbsolute_iff_norm_mul {b : SchauderBasis 𝕜 E} :
    b.IsAbsolute ↔
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
          ∀ u : E, Summable (fun m : ℕ ↦ ‖b.coord m u‖ * q (b m)) ∧
            ∑' m : ℕ, ‖b.coord m u‖ * q (b m) ≤ q' u := by
  refine forall₂_congr fun q _ ↦ exists_congr fun q' ↦ and_congr_right fun _ ↦
    forall_congr' fun u ↦ ?_
  have hfun : (fun m : ℕ ↦ q (b.coord m u • b m)) = fun m ↦ ‖b.coord m u‖ * q (b m) :=
    funext fun m ↦ map_smul_eq_mul q (b.coord m u) (b m)
  rw [hfun]

/-- Equivalent finite-sum characterization of `IsAbsolute`: no explicit `Summable` clause is needed
when bounding all finite partial sums of nonnegative terms. -/
theorem isAbsolute_iff_finset_sum {b : SchauderBasis 𝕜 E} :
    b.IsAbsolute ↔
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ q' : Seminorm 𝕜 E, Continuous q' ∧
          ∀ (u : E) (s : Finset ℕ), ∑ m ∈ s, q (b.coord m u • b m) ≤ q' u := by
  refine forall₂_congr fun q _ ↦ exists_congr fun q' ↦ and_congr_right fun _ ↦
    forall_congr' fun u ↦ ?_
  constructor
  · rintro ⟨hsum, htsum⟩ s
    exact (hsum.sum_le_tsum s fun m _ ↦ apply_nonneg q _).trans htsum
  · intro hfin
    have hsum : Summable (fun m : ℕ ↦ q (b.coord m u • b m)) :=
      summable_of_sum_le (fun m ↦ apply_nonneg q _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Every absolute Schauder basis in a polynormable space is equicontinuous (with all finite-subset
projections uniformly bounded). -/
theorem IsAbsolute.isEquicontinuous [ContinuousAdd E] [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E]
    {b : SchauderBasis 𝕜 E} (hb : b.IsAbsolute) : b.IsEquicontinuous := by
  rw [isEquicontinuous_iff_exists_seminorm]
  intro q hq
  obtain ⟨q', hq'_cont, hle⟩ := isAbsolute_iff_finset_sum.mp hb q hq
  refine ⟨q', hq'_cont, fun n u ↦ ?_⟩
  rw [b.proj_apply]
  exact (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans
    (hle u (Finset.range n))

/-- Every absolute Schauder basis in a Hausdorff polynormable space is unconditional (no
completeness assumption is required because the initial partial sums already converge to `u`). -/
theorem IsAbsolute.isUnconditional [IsTopologicalAddGroup E] [PolynormableSpace 𝕜 E]
    {b : SchauderBasis 𝕜 E} (hb : b.IsAbsolute) : b.IsUnconditional := by
  intro u
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hcauchy : CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, b.coord m u • b m) := by
    rw [cauchySeq_finset_iff_sum_vanishing]
    intro V hV
    obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hV
    obtain ⟨_, _, hq_sum⟩ := hb q hq_cont
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hq_sum u).1 1 zero_lt_one
    refine ⟨s, fun t ht ↦ hq_sub ?_⟩
    rw [Seminorm.mem_ball_zero]
    calc q (∑ m ∈ t, b.coord m u • b m)
        ≤ ∑ m ∈ t, q (b.coord m u • b m) :=
          Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) t _
      _ ≤ ‖∑ m ∈ t, q (b.coord m u • b m)‖ := Real.le_norm_self _
      _ < 1 := hs t ht
  exact ⟨u, tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_finset_range (b.expansion u)⟩

end Absolute

/-! ### Boundedly complete Schauder bases -/

section BoundedlyComplete

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A Schauder basis `b` is **boundedly complete** if for every scalar sequence `α : ℕ → 𝕜` whose
partial sums `{∑_{m < N} α_m x_m}_{N ∈ ℕ}` form a von Neumann bounded subset of `E`, the series
`∑_{m ≥ 0} α_m x_m` converges in `E`. -/
def IsBoundedlyComplete (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ α : ℕ → 𝕜,
    IsVonNBounded 𝕜 (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) →
      ∃ u : E, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) atTop (𝓝 u)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsBoundedlyComplete`. -/
theorem isBoundedlyComplete_def (b : SchauderBasis 𝕜 E) :
    b.IsBoundedlyComplete =
      ∀ α : ℕ → 𝕜,
        IsVonNBounded 𝕜 (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) →
          ∃ u : E, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) atTop (𝓝 u) := rfl

@[simp, grind =]
theorem isBoundedlyComplete_iff {b : SchauderBasis 𝕜 E} :
    b.IsBoundedlyComplete ↔
      ∀ α : ℕ → 𝕜,
        IsVonNBounded 𝕜 (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) →
          ∃ u : E, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) atTop (𝓝 u) := Iff.rfl

/-- Bounded completeness phrased with `∑_{0 ≤ m ≤ k} α_m x_m` (`Finset.range (k + 1)`). -/
theorem isBoundedlyComplete_iff_succ [ContinuousSMul 𝕜 E] {b : SchauderBasis 𝕜 E} :
    b.IsBoundedlyComplete ↔
      ∀ α : ℕ → 𝕜,
        IsVonNBounded 𝕜 (Set.range fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), α m • b m) →
          ∃ u : E, Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), α m • b m) atTop (𝓝 u) := by
  refine forall_congr' fun α ↦ ?_
  have hrange : (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) =
      insert (0 : E) (Set.range fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), α m • b m) := by
    ext x
    constructor
    · rintro ⟨N, rfl⟩
      cases N with
      | zero => exact Or.inl (by simp)
      | succ k => exact Or.inr ⟨k, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨k + 1, rfl⟩
  have hbdd_iff : IsVonNBounded 𝕜 (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) ↔
      IsVonNBounded 𝕜 (Set.range fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), α m • b m) := by
    rw [hrange, Set.insert_eq, isVonNBounded_union,
      and_iff_right (isVonNBounded_singleton (𝕜 := 𝕜) (0 : E))]
  have htend_iff :
      (∃ u : E, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m) atTop (𝓝 u)) ↔
      (∃ u : E, Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), α m • b m) atTop (𝓝 u)) :=
    exists_congr fun u ↦ (tendsto_add_atTop_iff_nat 1).symm
  rw [hbdd_iff, htend_iff]

/-- A boundedly complete basis produces a vector with prescribed coefficients whenever the partial
sums are von Neumann bounded. -/
theorem IsBoundedlyComplete.exists_coord_eq {b : SchauderBasis 𝕜 E}
    (hb : b.IsBoundedlyComplete) {α : ℕ → 𝕜}
    (hα : IsVonNBounded 𝕜 (Set.range fun N : ℕ ↦ ∑ m ∈ Finset.range N, α m • b m)) :
    ∃ u : E, ∀ m : ℕ, b.coord m u = α m := by
  obtain ⟨u, hu⟩ := hb α hα
  exact ⟨u, b.coord_eq_of_tendsto_sum hu⟩

end BoundedlyComplete

/-! ### Shrinking Schauder bases and dual basis on `StrongDual 𝕜 E` -/

section Shrinking

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A Schauder basis `b` is **shrinking** if its sequence of coefficient functionals
`{b.coord m}_{m ∈ ℕ}` is a Schauder basis for the strong dual `StrongDual 𝕜 E` (`E'_β`): every
`φ ∈ StrongDual 𝕜 E` is the strong-dual limit of `∑_{m < N} φ (b m) • b.coord m`. -/
def IsShrinking (b : SchauderBasis 𝕜 E) : Prop :=
  ∀ φ : StrongDual 𝕜 E,
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, φ (b m) • b.coord m) atTop (𝓝 φ)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsShrinking`. -/
theorem isShrinking_def (b : SchauderBasis 𝕜 E) :
    b.IsShrinking =
      ∀ φ : StrongDual 𝕜 E,
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, φ (b m) • b.coord m) atTop (𝓝 φ) := rfl

@[simp, grind =]
theorem isShrinking_iff {b : SchauderBasis 𝕜 E} :
    b.IsShrinking ↔
      ∀ φ : StrongDual 𝕜 E,
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, φ (b m) • b.coord m) atTop (𝓝 φ) := Iff.rfl

/-- Evaluation at a point `x : E` is a continuous linear functional on `StrongDual 𝕜 E` when `E`
has continuous scalar multiplication (since singletons `{x}` are von Neumann bounded). -/
def evalStrongDual [ContinuousSMul 𝕜 E] (x : E) : StrongDual 𝕜 (StrongDual 𝕜 E) where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let f : StrongDual 𝕜 E →+ 𝕜 :=
      { toFun := fun φ ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : {φ : StrongDual 𝕜 E | ∀ y ∈ ({x} : Set E), φ y ∈ Metric.ball (0 : 𝕜) ε} ∈
        𝓝 (0 : StrongDual 𝕜 E) := by
      refine (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (E := E) (F := 𝕜)).mem_iff.mpr ?_
      exact ⟨({x}, Metric.ball 0 ε),
        ⟨isVonNBounded_singleton (𝕜 := 𝕜) x, Metric.ball_mem_nhds 0 hε⟩, fun φ hφ ↦ hφ⟩
    filter_upwards [hmem] with φ hφ
    simpa [f, Metric.mem_ball, dist_zero_right] using hφ x rfl

@[simp, grind =]
theorem evalStrongDual_apply [ContinuousSMul 𝕜 E] (x : E) (φ : StrongDual 𝕜 E) :
    evalStrongDual x φ = φ x := rfl

/-- For a shrinking Schauder basis `b`, its coefficient functionals `{b.coord m}` form a
`LocallyConvex.SchauderBasis 𝕜 (StrongDual 𝕜 E)` with coordinate functionals
`evalStrongDual (b m)`. -/
def IsShrinking.dualBasis [ContinuousSMul 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsShrinking) :
    SchauderBasis 𝕜 (StrongDual 𝕜 E) where
  basis := b.coord
  coord m := evalStrongDual (b m)
  ortho i j := by simpa [eq_comm] using b.ortho j i
  expansion φ := hb φ

@[simp, grind =]
theorem IsShrinking.dualBasis_apply [ContinuousSMul 𝕜 E] {b : SchauderBasis 𝕜 E}
    (hb : b.IsShrinking) (m : ℕ) : hb.dualBasis m = b.coord m := rfl

@[simp, grind =]
theorem IsShrinking.dualBasis_coord_apply [ContinuousSMul 𝕜 E] {b : SchauderBasis 𝕜 E}
    (hb : b.IsShrinking) (m : ℕ) (φ : StrongDual 𝕜 E) : hb.dualBasis.coord m φ = φ (b m) := rfl

/-- A Schauder basis `b` is shrinking if and only if `{b.coord m}` is the basis sequence of some
`LocallyConvex.SchauderBasis 𝕜 (StrongDual 𝕜 E)`. -/
theorem isShrinking_iff_exists_dualBasis [ContinuousSMul 𝕜 E] {b : SchauderBasis 𝕜 E} :
    b.IsShrinking ↔ ∃ d : SchauderBasis 𝕜 (StrongDual 𝕜 E), d.basis = b.coord := by
  refine ⟨fun hb ↦ ⟨hb.dualBasis, rfl⟩, fun ⟨d, hd⟩ φ ↦ ?_⟩
  have hcoord : ∀ m : ℕ, d.coord m φ = φ (b m) := fun m ↦ by
    have heval : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, d.coord j φ • d j) (b m))
        atTop (𝓝 (φ (b m))) :=
      ((evalStrongDual (b m)).continuous.tendsto φ).comp (d.expansion φ)
    have hconst : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, d.coord j φ • d j) (b m))
        atTop (𝓝 (d.coord m φ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop m] with N hN
      have hterm : ∀ j ∈ Finset.range N, d.coord j φ * d j (b m) =
          if j = m then d.coord m φ else 0 := fun j _ ↦ by
        have hdj : d j = b.coord j := congr_fun hd j
        rw [hdj]
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [b.coord_basis_of_ne hjm, hjm]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        Finset.mem_range.mpr hN, ↓reduceIte]
    exact tendsto_nhds_unique hconst heval
  have hfun : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, φ (b m) • b.coord m) =
      fun N : ℕ ↦ ∑ m ∈ Finset.range N, d.coord m φ • d m := by
    funext N
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hdm : d m = b.coord m := congr_fun hd m
      rw [← hcoord m, hdm]
  rw [hfun]
  exact d.expansion φ

end Shrinking

/-! ### Regular and normalized Schauder bases -/

section RegularAndNormalized

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A Schauder basis `b` is **regular** if there exists a `0`-neighborhood `U ∈ 𝓝 0` containing
no basis vector `b m`. -/
def IsRegular (b : SchauderBasis 𝕜 E) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), ∀ m : ℕ, b m ∉ U

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsRegular`. -/
theorem isRegular_def (b : SchauderBasis 𝕜 E) :
    b.IsRegular = ∃ U ∈ 𝓝 (0 : E), ∀ m : ℕ, b m ∉ U := rfl

@[simp, grind =]
theorem isRegular_iff {b : SchauderBasis 𝕜 E} :
    b.IsRegular ↔ ∃ U ∈ 𝓝 (0 : E), ∀ m : ℕ, b m ∉ U := Iff.rfl

/-- A Schauder basis `b` is **normalized** if it is both regular and von Neumann bounded. -/
def IsNormalized (b : SchauderBasis 𝕜 E) : Prop :=
  b.IsRegular ∧ IsVonNBounded 𝕜 (Set.range b)

/-- Definitional unfolding of `LocallyConvex.SchauderBasis.IsNormalized`. -/
theorem isNormalized_def (b : SchauderBasis 𝕜 E) :
    b.IsNormalized = (b.IsRegular ∧ IsVonNBounded 𝕜 (Set.range b)) := rfl

@[simp, grind =]
theorem isNormalized_iff {b : SchauderBasis 𝕜 E} :
    b.IsNormalized ↔ b.IsRegular ∧ IsVonNBounded 𝕜 (Set.range b) := Iff.rfl

/-- Seminorm characterization of regularity in a polynormable space: `b.IsRegular` iff there
exists a continuous seminorm `q` on `E` with `1 ≤ q (b m)` for all `m`. -/
theorem isRegular_iff_exists_seminorm [PolynormableSpace 𝕜 E] {b : SchauderBasis 𝕜 E} :
    b.IsRegular ↔ ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ m : ℕ, 1 ≤ q (b m) := by
  constructor
  · rintro ⟨U, hU, hnot⟩
    obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    refine ⟨q, hq_cont, fun m ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnot m (hq_sub (by rwa [Seminorm.mem_ball_zero]))
  · rintro ⟨q, hq_cont, hge⟩
    refine ⟨q.ball 0 1, Seminorm.ball_mem_nhds hq_cont zero_lt_one, fun m hm ↦ ?_⟩
    rw [Seminorm.mem_ball_zero] at hm
    exact (hge m).not_gt hm

/-- For every regular Schauder basis in a polynormable space, the coefficient functionals converge
pointwise to `0` (`b.coord m u → 0` for every `u ∈ E`). -/
theorem IsRegular.tendsto_coord_zero [PolynormableSpace 𝕜 E] {b : SchauderBasis 𝕜 E}
    (hb : b.IsRegular) (u : E) : Tendsto (fun m : ℕ ↦ b.coord m u) atTop (𝓝 (0 : 𝕜)) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  obtain ⟨q, hq_cont, hq_ge⟩ := isRegular_iff_exists_seminorm.mp hb
  have hterm : Tendsto (fun m : ℕ ↦ q (b.coord m u • b m)) atTop (𝓝 0) := by
    have h0 := (hq_cont.tendsto 0).comp (b.tendsto_term_zero u)
    rw [map_zero] at h0
    exact h0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hterm
  rw [map_smul_eq_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hq_ge m)

end RegularAndNormalized

/-! ### Rescaling and continuous linear equivalence transfer -/

section RescaleAndTransfer

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Rescaling a Schauder basis `(x_m, f_m)` by nonzero scalars `c : ℕ → 𝕜` yields a new Schauder
basis `(c_m • x_m, c_m⁻¹ • f_m)` with identical basic projections. -/
def rescale (b : SchauderBasis 𝕜 E) (c : ℕ → 𝕜) (hc : ∀ m, c m ≠ 0) : SchauderBasis 𝕜 E where
  basis m := c m • b m
  coord m := (c m)⁻¹ • b.coord m
  ortho i j := by
    simp only [smul_apply, map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hc i)]
    · simp [b.coord_basis_of_ne hij, hij]
  expansion u := by
    refine (b.expansion u).congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, smul_smul]
    rw [mul_comm (c m)⁻¹, mul_assoc, inv_mul_cancel₀ (hc m), mul_one]

@[simp, grind =]
theorem rescale_apply (b : SchauderBasis 𝕜 E) (c : ℕ → 𝕜) (hc : ∀ m, c m ≠ 0) (m : ℕ) :
    b.rescale c hc m = c m • b m := rfl

@[simp, grind =]
theorem rescale_coord (b : SchauderBasis 𝕜 E) (c : ℕ → 𝕜) (hc : ∀ m, c m ≠ 0) (m : ℕ) :
    (b.rescale c hc).coord m = (c m)⁻¹ • b.coord m := rfl

@[simp, grind =]
theorem rescale_proj [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    (b : SchauderBasis 𝕜 E) (c : ℕ → 𝕜) (hc : ∀ m, c m ≠ 0) (n : ℕ) :
    (b.rescale c hc).proj n = b.proj n := by
  ext u
  simp only [proj_apply, rescale_coord, rescale_apply, smul_apply, smul_eq_mul, smul_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm (c m)⁻¹, mul_assoc, inv_mul_cancel₀ (hc m), mul_one]

/-- Transport of a Schauder basis along a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
def map (b : SchauderBasis 𝕜 E) (e : E ≃L[𝕜] F) : SchauderBasis 𝕜 F where
  basis m := e (b m)
  coord m := (b.coord m).comp e.symm.toContinuousLinearMap
  ortho i j := by
    simp [b.ortho i j]
  expansion v := by
    have h := (e.continuous.tendsto (e.symm v)).comp (b.expansion (e.symm v))
    rw [e.apply_symm_apply] at h
    refine h.congr fun N ↦ ?_
    simp [map_sum, map_smul]

@[simp, grind =]
theorem map_apply (b : SchauderBasis 𝕜 E) (e : E ≃L[𝕜] F) (m : ℕ) :
    b.map e m = e (b m) := rfl

@[simp, grind =]
theorem map_coord (b : SchauderBasis 𝕜 E) (e : E ≃L[𝕜] F) (m : ℕ) :
    (b.map e).coord m = (b.coord m).comp e.symm.toContinuousLinearMap := rfl

end RescaleAndTransfer

end SchauderBasis

end LocallyConvex

/-! ### Bridge with Mathlib's normed `SchauderBasis` -/

section NormedBridge

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Canonical embedding of Mathlib's normed `SchauderBasis 𝕜 X` into
`LocallyConvex.SchauderBasis 𝕜 X`. -/
def SchauderBasis.toLocallyConvex (b : SchauderBasis 𝕜 X) :
    LocallyConvex.SchauderBasis 𝕜 X where
  basis := b.basis
  coord := b.coord
  ortho i j := by
    have h := b.ortho i j
    by_cases hij : i = j
    · subst hij; simpa using h
    · simpa [Pi.single_eq_of_ne hij, hij] using h
  expansion x := by
    simpa [GeneralSchauderBasis.proj_apply] using b.tendsto_proj x

@[simp, grind =]
theorem SchauderBasis.toLocallyConvex_apply (b : SchauderBasis 𝕜 X) (m : ℕ) :
    b.toLocallyConvex m = b m := rfl

@[simp, grind =]
theorem SchauderBasis.toLocallyConvex_coord (b : SchauderBasis 𝕜 X) (m : ℕ) :
    b.toLocallyConvex.coord m = b.coord m := rfl

@[simp, grind =]
theorem SchauderBasis.toLocallyConvex_proj (b : SchauderBasis 𝕜 X) (n : ℕ) :
    b.toLocallyConvex.proj n = b.proj n := by
  ext x
  simp

/-- For a Schauder basis of a Banach space, `LocallyConvex.SchauderBasis.IsShrinking` agrees with
TauCeti's `SchauderBasis.IsShrinking`. -/
theorem SchauderBasis.toLocallyConvex_isShrinking_iff [CompleteSpace X] (b : SchauderBasis 𝕜 X) :
    b.toLocallyConvex.IsShrinking ↔ _root_.SchauderBasis.IsShrinking b := by
  rw [_root_.SchauderBasis.isShrinking_iff_tendsto_comp_proj,
    LocallyConvex.SchauderBasis.isShrinking_iff]
  refine forall_congr' fun f ↦ ?_
  have hfun :
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, f (b.toLocallyConvex m) • b.toLocallyConvex.coord m) =
      fun N : ℕ ↦ f.comp (b.proj N) := by
    funext N
    exact (b.comp_proj_eq_sum f N).symm
  rw [hfun]

end NormedBridge
