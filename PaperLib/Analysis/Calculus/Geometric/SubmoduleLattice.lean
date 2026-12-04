/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.Geometric.SequenceSpace

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# Geometric Sequence Submodule Lattice and Strict Inclusion Witnesses

This module proves vector-space closure and inclusion laws for the Türkmen–Başar geometric
sequence spaces `MemGeomLInfty`, `MemGeomC`, `MemGeomC0`, and `MemGeomLp`, bundles them as
`Submodule`s `geomLInftySubmodule`, `geomCSubmodule`, `geomC0Submodule`, and `geomLpSubmodule`,
constructs linear equivalences with classical real and complex sequence submodules via
`LinearEquiv.ofSubmodules`, and proves strict inclusion chains over `GeomReal` and `GeomComplex`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GeometricCalculus.geomLInftySubmodule`, `PaperLib.GeometricCalculus.geomCSubmodule`,
  `PaperLib.GeometricCalculus.geomC0Submodule`, `PaperLib.GeometricCalculus.geomLpSubmodule`:
  `𝕜`-submodules $\ell_\infty(G; E)$, $c(G; E)$, $c_0(G; E)$, and $\ell_p(G; E)$ of `ℕ → E`.
* `PaperLib.GeometricCalculus.geomLInftyRealEquiv`, `PaperLib.GeometricCalculus.geomCRealEquiv`,
  `PaperLib.GeometricCalculus.geomC0RealEquiv`, `PaperLib.GeometricCalculus.geomLpRealEquiv`,
  `PaperLib.GeometricCalculus.geomLInftyComplexEquiv`,
  `PaperLib.GeometricCalculus.geomCComplexEquiv`, `PaperLib.GeometricCalculus.geomC0ComplexEquiv`,
  `PaperLib.GeometricCalculus.geomLpComplexEquiv`: `ℝ`-linear equivalences identifying the
  classical real and complex sequence submodules with their geometric counterparts over `GeomReal`
  and `GeomComplex`.

## Main results

* `PaperLib.GeometricCalculus.MemGeomC.zero`, `PaperLib.GeometricCalculus.MemGeomC.neg`,
  `PaperLib.GeometricCalculus.MemGeomC.add`, `PaperLib.GeometricCalculus.MemGeomC.sub`,
  `PaperLib.GeometricCalculus.MemGeomC.smul`, `PaperLib.GeometricCalculus.MemGeomC.memGeomLInfty`:
  vector-space closure of `MemGeomC` and inclusion into `MemGeomLInfty`.
* `PaperLib.GeometricCalculus.MemGeomC0.zero`, `PaperLib.GeometricCalculus.MemGeomC0.neg`,
  `PaperLib.GeometricCalculus.MemGeomC0.add`, `PaperLib.GeometricCalculus.MemGeomC0.sub`,
  `PaperLib.GeometricCalculus.MemGeomC0.smul`, `PaperLib.GeometricCalculus.MemGeomC0.memGeomC`,
  `PaperLib.GeometricCalculus.MemGeomC0.memGeomLInfty`: vector-space closure of `MemGeomC0` and
  inclusions into `MemGeomC` and `MemGeomLInfty`.
* `PaperLib.GeometricCalculus.MemGeomLInfty.zero`, `PaperLib.GeometricCalculus.MemGeomLInfty.neg`,
  `PaperLib.GeometricCalculus.MemGeomLInfty.add`, `PaperLib.GeometricCalculus.MemGeomLInfty.sub`,
  `PaperLib.GeometricCalculus.MemGeomLInfty.smul`: vector-space closure of `MemGeomLInfty`.
* `PaperLib.GeometricCalculus.MemGeomLp.zero`, `PaperLib.GeometricCalculus.MemGeomLp.neg`,
  `PaperLib.GeometricCalculus.MemGeomLp.add`, `PaperLib.GeometricCalculus.MemGeomLp.sub`,
  `PaperLib.GeometricCalculus.MemGeomLp.smul`, `PaperLib.GeometricCalculus.MemGeomLp.memGeomC0`,
  `PaperLib.GeometricCalculus.MemGeomLp.memGeomLInfty`: vector-space closure of `MemGeomLp` and
  inclusions into `MemGeomC0` and `MemGeomLInfty`.
* `PaperLib.GeometricCalculus.mem_geomLInftySubmodule_iff`,
  `PaperLib.GeometricCalculus.mem_geomCSubmodule_iff`,
  `PaperLib.GeometricCalculus.mem_geomC0Submodule_iff`,
  `PaperLib.GeometricCalculus.mem_geomLpSubmodule_iff`,
  `PaperLib.GeometricCalculus.geomC0Submodule_le_geomCSubmodule`,
  `PaperLib.GeometricCalculus.geomCSubmodule_le_geomLInftySubmodule`,
  `PaperLib.GeometricCalculus.geomLpSubmodule_le_geomC0Submodule`: membership characterizations and
  submodule inclusion chain $\ell_p(G) \le c_0(G) \le c(G) \le \ell_\infty(G)$.
* `PaperLib.GeometricCalculus.geomLInftyRealEquiv_apply`,
  `PaperLib.GeometricCalculus.geomLInftyRealEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomCRealEquiv_apply`,
  `PaperLib.GeometricCalculus.geomCRealEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomC0RealEquiv_apply`,
  `PaperLib.GeometricCalculus.geomC0RealEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomLpRealEquiv_apply`,
  `PaperLib.GeometricCalculus.geomLpRealEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomLInftyComplexEquiv_apply`,
  `PaperLib.GeometricCalculus.geomLInftyComplexEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomCComplexEquiv_apply`,
  `PaperLib.GeometricCalculus.geomCComplexEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomC0ComplexEquiv_apply`,
  `PaperLib.GeometricCalculus.geomC0ComplexEquiv_symm_apply`,
  `PaperLib.GeometricCalculus.geomLpComplexEquiv_apply`,
  `PaperLib.GeometricCalculus.geomLpComplexEquiv_symm_apply`: evaluation laws for the sequence
  submodule equivalences.
* `PaperLib.GeometricCalculus.memGeomC0_single_zero`,
  `PaperLib.GeometricCalculus.memGeomLp_single_zero`,
  `PaperLib.GeometricCalculus.memGeomC_constOneSeq`,
  `PaperLib.GeometricCalculus.not_memGeomC0_constOneSeq`,
  `PaperLib.GeometricCalculus.memGeomLInfty_neg_one_pow`,
  `PaperLib.GeometricCalculus.not_memGeomC_neg_one_pow`,
  `PaperLib.GeometricCalculus.not_memGeomLInfty_natCast`,
  `PaperLib.GeometricCalculus.geomSubmodule_strict_chain`,
  `PaperLib.GeometricCalculus.geomReal_geomComplex_strict_chain`,
  `PaperLib.GeometricCalculus.harmonic_memGeomC0_not_memGeomLp_one`,
  `PaperLib.GeometricCalculus.geomLpSubmodule_one_lt_geomC0Submodule`: strict separation witnesses
  and strict inclusion chains over `GeomReal` and `GeomComplex`.

## References

* C. Türkmen and F. Başar, *Some basic results on the sets of sequences with geometric calculus*
  (2012), Commun. Fac. Sci. Univ. Ank. Ser. A1, no. 2, 17–34.
* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016),
  2nd ed., Graduate Texts in Mathematics 233, Springer International Publishing, Ch. 2, ISBN
  3-319-31557-9.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Ch. 1, ISBN
  0-07-054236-8, Zbl 0867.46001.

## Tags

geometric calculus, sequence spaces, submodule lattice, linear equivalence, strict inclusions
-/

public section

noncomputable section

open Filter Topology
open _root_.GeometricCalculus

namespace PaperLib.GeometricCalculus

/-! ### Closure Laws and Inclusions -/

section ClosureAndSubmodules

section Closure
variable {E : Type*}

namespace MemGeomC

/-- The zero sequence belongs to `MemGeomC`. -/
theorem zero [TopologicalSpace E] [Zero E] : MemGeomC (0 : ℕ → E) :=
  ⟨0, tendsto_const_nhds⟩

/-- `MemGeomC` is closed under negation. -/
theorem neg [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {x : ℕ → E} (hx : MemGeomC x) : MemGeomC (-x) :=
  let ⟨l, hl⟩ := hx
  ⟨-l, hl.neg⟩

/-- `MemGeomC` is closed under addition. -/
theorem add [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {x y : ℕ → E} (hx : MemGeomC x) (hy : MemGeomC y) : MemGeomC (x + y) :=
  let ⟨lx, hlx⟩ := hx
  let ⟨ly, hly⟩ := hy
  ⟨lx + ly, hlx.add hly⟩

/-- `MemGeomC` is closed under subtraction. -/
theorem sub [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {x y : ℕ → E} (hx : MemGeomC x) (hy : MemGeomC y) : MemGeomC (x - y) :=
  let ⟨lx, hlx⟩ := hx
  let ⟨ly, hly⟩ := hy
  ⟨lx - ly, hlx.sub hly⟩

/-- `MemGeomC` is closed under scalar multiplication over any normed field. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {x : ℕ → E} (hx : MemGeomC x) : MemGeomC (c • x) :=
  let ⟨l, hl⟩ := hx
  ⟨c • l, hl.const_smul c⟩

/-- Every sequence in `MemGeomC` belongs to `MemGeomLInfty`. -/
theorem memGeomLInfty [SeminormedAddCommGroup E] {x : ℕ → E} (hx : MemGeomC x) :
    MemGeomLInfty x :=
  memGeomLInfty_iff_memLInftySeq.2 (memGeomC_iff_memConvergentSeq.1 hx).memLInftySeq

end MemGeomC

namespace MemGeomC0

/-- The zero sequence belongs to `MemGeomC0`. -/
theorem zero [TopologicalSpace E] [Zero E] : MemGeomC0 (0 : ℕ → E) := by
  rw [memGeomC0_def]
  exact tendsto_const_nhds

/-- `MemGeomC0` is closed under negation. -/
theorem neg [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {x : ℕ → E} (hx : MemGeomC0 x) : MemGeomC0 (-x) := by
  rw [memGeomC0_def] at hx ⊢
  simpa only [Pi.neg_def, neg_zero] using hx.neg

/-- `MemGeomC0` is closed under addition. -/
theorem add [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {x y : ℕ → E} (hx : MemGeomC0 x) (hy : MemGeomC0 y) : MemGeomC0 (x + y) := by
  rw [memGeomC0_def] at hx hy ⊢
  simpa only [Pi.add_def, add_zero] using hx.add hy

/-- `MemGeomC0` is closed under subtraction. -/
theorem sub [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {x y : ℕ → E} (hx : MemGeomC0 x) (hy : MemGeomC0 y) : MemGeomC0 (x - y) := by
  rw [memGeomC0_def] at hx hy ⊢
  simpa only [Pi.sub_def, sub_zero] using hx.sub hy

/-- `MemGeomC0` is closed under scalar multiplication over any normed field. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {x : ℕ → E} (hx : MemGeomC0 x) : MemGeomC0 (c • x) := by
  rw [memGeomC0_def] at hx ⊢
  simpa only [Pi.smul_def, smul_zero] using hx.const_smul c

/-- Every sequence in `MemGeomC0` belongs to `MemGeomC`. -/
theorem memGeomC [TopologicalSpace E] [Zero E] {x : ℕ → E} (hx : MemGeomC0 x) :
    MemGeomC x :=
  ⟨0, hx⟩

/-- Every sequence in `MemGeomC0` belongs to `MemGeomLInfty`. -/
theorem memGeomLInfty [SeminormedAddCommGroup E] {x : ℕ → E} (hx : MemGeomC0 x) :
    MemGeomLInfty x :=
  MemGeomC.memGeomLInfty (memGeomC hx)

end MemGeomC0

namespace MemGeomLInfty

/-- The zero sequence belongs to `MemGeomLInfty`. -/
theorem zero [SeminormedAddCommGroup E] : MemGeomLInfty (0 : ℕ → E) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def]
  exact ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩

/-- `MemGeomLInfty` is closed under negation. -/
theorem neg [SeminormedAddCommGroup E] {x : ℕ → E} (hx : MemGeomLInfty x) :
    MemGeomLInfty (-x) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def] at hx ⊢
  simpa only [Pi.neg_apply, norm_neg] using hx

/-- `MemGeomLInfty` is closed under addition. -/
theorem add [SeminormedAddCommGroup E] {x y : ℕ → E}
    (hx : MemGeomLInfty x) (hy : MemGeomLInfty y) : MemGeomLInfty (x + y) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def] at hx hy ⊢
  obtain ⟨Mx, hMx⟩ := hx
  obtain ⟨My, hMy⟩ := hy
  refine ⟨Mx + My, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (norm_add_le (x k) (y k)).trans (add_le_add (hMx ⟨k, rfl⟩) (hMy ⟨k, rfl⟩))

/-- `MemGeomLInfty` is closed under subtraction. -/
theorem sub [SeminormedAddCommGroup E] {x y : ℕ → E}
    (hx : MemGeomLInfty x) (hy : MemGeomLInfty y) : MemGeomLInfty (x - y) := by
  rw [sub_eq_add_neg]
  exact add hx (neg hy)

/-- `MemGeomLInfty` is closed under scalar multiplication over any normed field. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {x : ℕ → E} (hx : MemGeomLInfty x) : MemGeomLInfty (c • x) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def] at hx ⊢
  obtain ⟨M, hM⟩ := hx
  refine ⟨‖c‖ * M, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg c)

end MemGeomLInfty

namespace MemGeomLp

/-- The zero sequence belongs to `MemGeomLp p` for `p ≠ 0`. -/
theorem zero [SeminormedAddCommGroup E] {p : ℝ} (hp : p ≠ 0) :
    MemGeomLp p (0 : ℕ → E) := by
  rw [memGeomLp_iff_summable]
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp]
  exact summable_zero

/-- `MemGeomLp` is closed under negation. -/
theorem neg [SeminormedAddCommGroup E] {p : ℝ} {x : ℕ → E} (hx : MemGeomLp p x) :
    MemGeomLp p (-x) := by
  rw [memGeomLp_iff_summable] at hx ⊢
  simpa only [Pi.neg_apply, norm_neg] using hx

/-- `MemGeomLp` is closed under addition for `1 ≤ p`. -/
theorem add [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p) {x y : ℕ → E}
    (hx : MemGeomLp p x) (hy : MemGeomLp p y) : MemGeomLp p (x + y) := by
  rw [memGeomLp_iff_summable] at hx hy ⊢
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun k ↦ ?_)
    ((hx.add hy).mul_left (2 ^ (p - 1)))
  have h1 : ‖(x + y) k‖ ^ p ≤ (‖x k‖ + ‖y k‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (x k) (y k)) hp0
  have h2 : (‖x k‖ + ‖y k‖) ^ p ≤ 2 ^ (p - 1) * (‖x k‖ ^ p + ‖y k‖ ^ p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖x k‖₊ ‖y k‖₊ hp
  exact h1.trans h2

/-- `MemGeomLp` is closed under subtraction for `1 ≤ p`. -/
theorem sub [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p) {x y : ℕ → E}
    (hx : MemGeomLp p x) (hy : MemGeomLp p y) : MemGeomLp p (x - y) := by
  rw [sub_eq_add_neg]
  exact add hp hx (neg hy)

/-- `MemGeomLp` is closed under scalar multiplication over any normed field. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {p : ℝ} {x : ℕ → E} (hx : MemGeomLp p x) : MemGeomLp p (c • x) := by
  rw [memGeomLp_iff_summable] at hx ⊢
  have heq : (fun k ↦ ‖(c • x) k‖ ^ p) = fun k ↦ ‖c‖ ^ p * ‖x k‖ ^ p := by
    ext k
    rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (x k))]
  rw [heq]
  exact hx.mul_left _

/-- Every sequence in `MemGeomLp p` (`0 < p`) belongs to `MemGeomC0`. -/
theorem memGeomC0 [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {x : ℕ → E}
    (hx : MemGeomLp p x) : MemGeomC0 x := by
  have hpow : Tendsto (fun k ↦ ‖x k‖ ^ p) atTop (𝓝 0) :=
    (memGeomLp_iff_summable.1 hx).tendsto_atTop_zero
  have hroot : Tendsto (fun k ↦ (‖x k‖ ^ p) ^ p⁻¹) atTop (𝓝 ((0 : ℝ) ^ p⁻¹)) :=
    (Real.continuous_rpow_const (inv_nonneg.2 hp.le)).continuousAt.tendsto.comp hpow
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at hroot
  rw [memGeomC0_def, tendsto_zero_iff_norm_tendsto_zero]
  refine hroot.congr fun k ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg (x k)), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Every sequence in `MemGeomLp p` (`0 < p`) belongs to `MemGeomLInfty`. -/
theorem memGeomLInfty [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {x : ℕ → E}
    (hx : MemGeomLp p x) : MemGeomLInfty x :=
  MemGeomC0.memGeomLInfty (memGeomC0 hp hx)

end MemGeomLp

end Closure

section Submodules

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `𝕜`-submodule `ℓ_∞(G)` of geometrically bounded sequences in `ℕ → E`. -/
def geomLInftySubmodule : Submodule 𝕜 (ℕ → E) where
  carrier := {x | MemGeomLInfty x}
  add_mem' hx hy := MemGeomLInfty.add hx hy
  zero_mem' := MemGeomLInfty.zero
  smul_mem' c _ hx := MemGeomLInfty.smul c hx

/-- The `𝕜`-submodule `c(G)` of geometrically convergent sequences in `ℕ → E`. -/
def geomCSubmodule : Submodule 𝕜 (ℕ → E) where
  carrier := {x | MemGeomC x}
  add_mem' hx hy := MemGeomC.add hx hy
  zero_mem' := MemGeomC.zero
  smul_mem' c _ hx := MemGeomC.smul c hx

/-- The `𝕜`-submodule `c₀(G)` of geometrically null sequences in `ℕ → E`. -/
def geomC0Submodule : Submodule 𝕜 (ℕ → E) where
  carrier := {x | MemGeomC0 x}
  add_mem' hx hy := MemGeomC0.add hx hy
  zero_mem' := MemGeomC0.zero
  smul_mem' c _ hx := MemGeomC0.smul c hx

/-- The `𝕜`-submodule `ℓ_p(G)` of geometrically `p`-summable sequences in `ℕ → E` (`1 ≤ p`). -/
def geomLpSubmodule (p : ℝ) (hp : 1 ≤ p) : Submodule 𝕜 (ℕ → E) where
  carrier := {x | MemGeomLp p x}
  add_mem' hx hy := MemGeomLp.add hp hx hy
  zero_mem' := MemGeomLp.zero (zero_lt_one.trans_le hp).ne'
  smul_mem' c _ hx := MemGeomLp.smul c hx

variable {𝕜 E}

/-- Membership characterization for `PaperLib.GeometricCalculus.geomLInftySubmodule`. -/
@[simp, grind =]
theorem mem_geomLInftySubmodule_iff {x : ℕ → E} :
    x ∈ geomLInftySubmodule 𝕜 E ↔ MemGeomLInfty x := Iff.rfl

/-- Membership characterization for `PaperLib.GeometricCalculus.geomCSubmodule`. -/
@[simp, grind =]
theorem mem_geomCSubmodule_iff {x : ℕ → E} :
    x ∈ geomCSubmodule 𝕜 E ↔ MemGeomC x := Iff.rfl

/-- Membership characterization for `PaperLib.GeometricCalculus.geomC0Submodule`. -/
@[simp, grind =]
theorem mem_geomC0Submodule_iff {x : ℕ → E} :
    x ∈ geomC0Submodule 𝕜 E ↔ MemGeomC0 x := Iff.rfl

/-- Membership characterization for `PaperLib.GeometricCalculus.geomLpSubmodule`. -/
@[simp, grind =]
theorem mem_geomLpSubmodule_iff {p : ℝ} {hp : 1 ≤ p} {x : ℕ → E} :
    x ∈ geomLpSubmodule 𝕜 E p hp ↔ MemGeomLp p x := Iff.rfl

/-- Inclusion `c₀(G) ≤ c(G)` in the submodule lattice of `ℕ → E`. -/
theorem geomC0Submodule_le_geomCSubmodule :
    geomC0Submodule 𝕜 E ≤ geomCSubmodule 𝕜 E :=
  fun _ hx ↦ MemGeomC0.memGeomC hx

/-- Inclusion `c(G) ≤ ℓ_∞(G)` in the submodule lattice of `ℕ → E`. -/
theorem geomCSubmodule_le_geomLInftySubmodule :
    geomCSubmodule 𝕜 E ≤ geomLInftySubmodule 𝕜 E :=
  fun _ hx ↦ MemGeomC.memGeomLInfty hx

/-- Inclusion `ℓ_p(G) ≤ c₀(G)` for `1 ≤ p` in the submodule lattice of `ℕ → E`. -/
theorem geomLpSubmodule_le_geomC0Submodule (p : ℝ) (hp : 1 ≤ p) :
    geomLpSubmodule 𝕜 E p hp ≤ geomC0Submodule 𝕜 E :=
  fun _ hx ↦ MemGeomLp.memGeomC0 (zero_lt_one.trans_le hp) hx

end Submodules

section SubmoduleEquivs

private lemma submoduleMap_eq_of_linearEquiv {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (e : V ≃ₗ[ℝ] W)
    (S : Submodule ℝ V) (T : Submodule ℝ W)
    (hmap : ∀ x, x ∈ S → e x ∈ T) (hinv : ∀ y, y ∈ T → e.symm y ∈ S) :
    S.map (e : V →ₗ[ℝ] W) = T := by
  ext y
  rw [Submodule.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmap x hx, fun hy ↦ ⟨e.symm y, hinv y hy, e.apply_symm_apply y⟩⟩

/-- `ℝ`-linear isomorphism between classical bounded sequences `geomLInftySubmodule ℝ ℝ` and
geometric bounded sequences `geomLInftySubmodule ℝ GeomReal`. -/
def geomLInftyRealEquiv : geomLInftySubmodule ℝ ℝ ≃ₗ[ℝ] geomLInftySubmodule ℝ GeomReal :=
  seqExpRealEquiv.ofSubmodules (geomLInftySubmodule ℝ ℝ) (geomLInftySubmodule ℝ GeomReal)
    (submoduleMap_eq_of_linearEquiv seqExpRealEquiv _ _
      (fun _ hx ↦ memGeomLInfty_ofReal_iff.2 (memGeomLInfty_iff_memLInftySeq.1 hx))
      (fun _ hy ↦ memGeomLInfty_iff_memLInftySeq.2 (memGeomLInfty_geomReal_iff.1 hy)))

/-- Underlying sequence of `geomLInftyRealEquiv x`. -/
@[simp]
theorem geomLInftyRealEquiv_apply (x : geomLInftySubmodule ℝ ℝ) :
    (geomLInftyRealEquiv x : ℕ → GeomReal) = seqExpRealEquiv (x : ℕ → ℝ) :=
  LinearEquiv.ofSubmodules_apply seqExpRealEquiv _ x

/-- Underlying sequence of `geomLInftyRealEquiv.symm y`. -/
@[simp]
theorem geomLInftyRealEquiv_symm_apply (y : geomLInftySubmodule ℝ GeomReal) :
    (geomLInftyRealEquiv.symm y : ℕ → ℝ) = seqExpRealEquiv.symm (y : ℕ → GeomReal) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpRealEquiv _ y

/-- `ℝ`-linear isomorphism between classical convergent sequences `geomCSubmodule ℝ ℝ` and
geometric convergent sequences `geomCSubmodule ℝ GeomReal`. -/
def geomCRealEquiv : geomCSubmodule ℝ ℝ ≃ₗ[ℝ] geomCSubmodule ℝ GeomReal :=
  seqExpRealEquiv.ofSubmodules (geomCSubmodule ℝ ℝ) (geomCSubmodule ℝ GeomReal)
    (submoduleMap_eq_of_linearEquiv seqExpRealEquiv _ _
      (fun _ hx ↦ memGeomC_ofReal_iff.2 (memGeomC_iff_memConvergentSeq.1 hx))
      (fun _ hy ↦ memGeomC_iff_memConvergentSeq.2 (memGeomC_geomReal_iff.1 hy)))

/-- Underlying sequence of `geomCRealEquiv x`. -/
@[simp]
theorem geomCRealEquiv_apply (x : geomCSubmodule ℝ ℝ) :
    (geomCRealEquiv x : ℕ → GeomReal) = seqExpRealEquiv (x : ℕ → ℝ) :=
  LinearEquiv.ofSubmodules_apply seqExpRealEquiv _ x

/-- Underlying sequence of `geomCRealEquiv.symm y`. -/
@[simp]
theorem geomCRealEquiv_symm_apply (y : geomCSubmodule ℝ GeomReal) :
    (geomCRealEquiv.symm y : ℕ → ℝ) = seqExpRealEquiv.symm (y : ℕ → GeomReal) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpRealEquiv _ y

/-- `ℝ`-linear isomorphism between classical null sequences `geomC0Submodule ℝ ℝ` and geometric
null sequences `geomC0Submodule ℝ GeomReal`. -/
def geomC0RealEquiv : geomC0Submodule ℝ ℝ ≃ₗ[ℝ] geomC0Submodule ℝ GeomReal :=
  seqExpRealEquiv.ofSubmodules (geomC0Submodule ℝ ℝ) (geomC0Submodule ℝ GeomReal)
    (submoduleMap_eq_of_linearEquiv seqExpRealEquiv _ _
      (fun _ hx ↦ memGeomC0_ofReal_iff.2 (memGeomC0_iff_memC0Seq.1 hx))
      (fun _ hy ↦ memGeomC0_iff_memC0Seq.2 (memGeomC0_geomReal_iff.1 hy)))

/-- Underlying sequence of `geomC0RealEquiv x`. -/
@[simp]
theorem geomC0RealEquiv_apply (x : geomC0Submodule ℝ ℝ) :
    (geomC0RealEquiv x : ℕ → GeomReal) = seqExpRealEquiv (x : ℕ → ℝ) :=
  LinearEquiv.ofSubmodules_apply seqExpRealEquiv _ x

/-- Underlying sequence of `geomC0RealEquiv.symm y`. -/
@[simp]
theorem geomC0RealEquiv_symm_apply (y : geomC0Submodule ℝ GeomReal) :
    (geomC0RealEquiv.symm y : ℕ → ℝ) = seqExpRealEquiv.symm (y : ℕ → GeomReal) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpRealEquiv _ y

/-- `ℝ`-linear isomorphism between complex bounded sequences and geometric complex bounded
sequences. -/
def geomLInftyComplexEquiv :
    geomLInftySubmodule ℝ ℂ ≃ₗ[ℝ] geomLInftySubmodule ℝ GeomComplex :=
  seqExpComplexEquiv.ofSubmodules (geomLInftySubmodule ℝ ℂ) (geomLInftySubmodule ℝ GeomComplex)
    (submoduleMap_eq_of_linearEquiv seqExpComplexEquiv _ _
      (fun _ hx ↦ memGeomLInfty_ofComplex_iff.2 (memGeomLInfty_iff_memLInftySeq.1 hx))
      (fun _ hy ↦ memGeomLInfty_iff_memLInftySeq.2 (memGeomLInfty_geomComplex_iff.1 hy)))

/-- Underlying sequence of `geomLInftyComplexEquiv x`. -/
@[simp]
theorem geomLInftyComplexEquiv_apply (x : geomLInftySubmodule ℝ ℂ) :
    (geomLInftyComplexEquiv x : ℕ → GeomComplex) = seqExpComplexEquiv (x : ℕ → ℂ) :=
  LinearEquiv.ofSubmodules_apply seqExpComplexEquiv _ x

/-- Underlying sequence of `geomLInftyComplexEquiv.symm y`. -/
@[simp]
theorem geomLInftyComplexEquiv_symm_apply (y : geomLInftySubmodule ℝ GeomComplex) :
    (geomLInftyComplexEquiv.symm y : ℕ → ℂ) = seqExpComplexEquiv.symm (y : ℕ → GeomComplex) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpComplexEquiv _ y

/-- `ℝ`-linear isomorphism between complex convergent sequences and geometric complex convergent
sequences. -/
def geomCComplexEquiv : geomCSubmodule ℝ ℂ ≃ₗ[ℝ] geomCSubmodule ℝ GeomComplex :=
  seqExpComplexEquiv.ofSubmodules (geomCSubmodule ℝ ℂ) (geomCSubmodule ℝ GeomComplex)
    (submoduleMap_eq_of_linearEquiv seqExpComplexEquiv _ _
      (fun _ hx ↦ memGeomC_ofComplex_iff.2 (memGeomC_iff_memConvergentSeq.1 hx))
      (fun _ hy ↦ memGeomC_iff_memConvergentSeq.2 (memGeomC_geomComplex_iff.1 hy)))

/-- Underlying sequence of `geomCComplexEquiv x`. -/
@[simp]
theorem geomCComplexEquiv_apply (x : geomCSubmodule ℝ ℂ) :
    (geomCComplexEquiv x : ℕ → GeomComplex) = seqExpComplexEquiv (x : ℕ → ℂ) :=
  LinearEquiv.ofSubmodules_apply seqExpComplexEquiv _ x

/-- Underlying sequence of `geomCComplexEquiv.symm y`. -/
@[simp]
theorem geomCComplexEquiv_symm_apply (y : geomCSubmodule ℝ GeomComplex) :
    (geomCComplexEquiv.symm y : ℕ → ℂ) = seqExpComplexEquiv.symm (y : ℕ → GeomComplex) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpComplexEquiv _ y

/-- `ℝ`-linear isomorphism between complex null sequences and geometric complex null sequences. -/
def geomC0ComplexEquiv : geomC0Submodule ℝ ℂ ≃ₗ[ℝ] geomC0Submodule ℝ GeomComplex :=
  seqExpComplexEquiv.ofSubmodules (geomC0Submodule ℝ ℂ) (geomC0Submodule ℝ GeomComplex)
    (submoduleMap_eq_of_linearEquiv seqExpComplexEquiv _ _
      (fun _ hx ↦ memGeomC0_ofComplex_iff.2 (memGeomC0_iff_memC0Seq.1 hx))
      (fun _ hy ↦ memGeomC0_iff_memC0Seq.2 (memGeomC0_geomComplex_iff.1 hy)))

/-- Underlying sequence of `geomC0ComplexEquiv x`. -/
@[simp]
theorem geomC0ComplexEquiv_apply (x : geomC0Submodule ℝ ℂ) :
    (geomC0ComplexEquiv x : ℕ → GeomComplex) = seqExpComplexEquiv (x : ℕ → ℂ) :=
  LinearEquiv.ofSubmodules_apply seqExpComplexEquiv _ x

/-- Underlying sequence of `geomC0ComplexEquiv.symm y`. -/
@[simp]
theorem geomC0ComplexEquiv_symm_apply (y : geomC0Submodule ℝ GeomComplex) :
    (geomC0ComplexEquiv.symm y : ℕ → ℂ) = seqExpComplexEquiv.symm (y : ℕ → GeomComplex) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpComplexEquiv _ y

/-- `ℝ`-linear isomorphism between classical `p`-summable real sequences
`geomLpSubmodule ℝ ℝ p hp` and geometric `p`-summable real sequences
`geomLpSubmodule ℝ GeomReal p hp` for `1 ≤ p`. -/
def geomLpRealEquiv (p : ℝ) (hp : 1 ≤ p) :
    geomLpSubmodule ℝ ℝ p hp ≃ₗ[ℝ] geomLpSubmodule ℝ GeomReal p hp :=
  seqExpRealEquiv.ofSubmodules (geomLpSubmodule ℝ ℝ p hp) (geomLpSubmodule ℝ GeomReal p hp)
    (submoduleMap_eq_of_linearEquiv seqExpRealEquiv _ _
      (fun _ hx ↦ memGeomLp_ofReal_iff.2 (memGeomLp_iff_summable.1 hx))
      (fun _ hy ↦ memGeomLp_iff_summable.2 (memGeomLp_geomReal_iff.1 hy)))

/-- Underlying sequence of `geomLpRealEquiv p hp x`. -/
@[simp]
theorem geomLpRealEquiv_apply {p : ℝ} {hp : 1 ≤ p} (x : geomLpSubmodule ℝ ℝ p hp) :
    (geomLpRealEquiv p hp x : ℕ → GeomReal) = seqExpRealEquiv (x : ℕ → ℝ) :=
  LinearEquiv.ofSubmodules_apply seqExpRealEquiv _ x

/-- Underlying sequence of `(geomLpRealEquiv p hp).symm y`. -/
@[simp]
theorem geomLpRealEquiv_symm_apply {p : ℝ} {hp : 1 ≤ p}
    (y : geomLpSubmodule ℝ GeomReal p hp) :
    ((geomLpRealEquiv p hp).symm y : ℕ → ℝ) = seqExpRealEquiv.symm (y : ℕ → GeomReal) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpRealEquiv _ y

/-- `ℝ`-linear isomorphism between classical `p`-summable complex sequences
`geomLpSubmodule ℝ ℂ p hp` and geometric `p`-summable complex sequences
`geomLpSubmodule ℝ GeomComplex p hp` for `1 ≤ p`. -/
def geomLpComplexEquiv (p : ℝ) (hp : 1 ≤ p) :
    geomLpSubmodule ℝ ℂ p hp ≃ₗ[ℝ] geomLpSubmodule ℝ GeomComplex p hp :=
  seqExpComplexEquiv.ofSubmodules (geomLpSubmodule ℝ ℂ p hp)
    (geomLpSubmodule ℝ GeomComplex p hp)
    (submoduleMap_eq_of_linearEquiv seqExpComplexEquiv _ _
      (fun _ hx ↦ memGeomLp_ofComplex_iff.2 (memGeomLp_iff_summable.1 hx))
      (fun _ hy ↦ memGeomLp_iff_summable.2 (memGeomLp_geomComplex_iff.1 hy)))

/-- Underlying sequence of `geomLpComplexEquiv p hp x`. -/
@[simp]
theorem geomLpComplexEquiv_apply {p : ℝ} {hp : 1 ≤ p} (x : geomLpSubmodule ℝ ℂ p hp) :
    (geomLpComplexEquiv p hp x : ℕ → GeomComplex) = seqExpComplexEquiv (x : ℕ → ℂ) :=
  LinearEquiv.ofSubmodules_apply seqExpComplexEquiv _ x

/-- Underlying sequence of `(geomLpComplexEquiv p hp).symm y`. -/
@[simp]
theorem geomLpComplexEquiv_symm_apply {p : ℝ} {hp : 1 ≤ p}
    (y : geomLpSubmodule ℝ GeomComplex p hp) :
    ((geomLpComplexEquiv p hp).symm y : ℕ → ℂ) = seqExpComplexEquiv.symm (y : ℕ → GeomComplex) :=
  LinearEquiv.ofSubmodules_symm_apply seqExpComplexEquiv _ y

end SubmoduleEquivs

end ClosureAndSubmodules

/-! ### Strict Inclusion and Separation Witnesses -/

section Witnesses

/-- Any coordinate impulse `Pi.single 0 v` lies in `MemGeomC0`. -/
theorem memGeomC0_single_zero {E : Type*} [TopologicalSpace E] [Zero E] (v : E) :
    MemGeomC0 (Pi.single (0 : ℕ) v : ℕ → E) := by
  rw [memGeomC0_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [Pi.single_eq_of_ne hk.ne']

/-- Any coordinate impulse `Pi.single 0 v` lies in `MemGeomLp p` for `p ≠ 0`. -/
theorem memGeomLp_single_zero {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp : p ≠ 0)
    (v : E) : MemGeomLp p (Pi.single (0 : ℕ) v : ℕ → E) := by
  rw [memGeomLp_iff_summable]
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  rw [Finset.mem_singleton] at hk
  simp [Pi.single_eq_of_ne hk, Real.zero_rpow hp]

/-- The constant-one sequence `constOneSeq` belongs to `MemGeomC`. -/
theorem memGeomC_constOneSeq {E : Type*} [TopologicalSpace E] [One E] :
    MemGeomC (SequenceSpace.constOneSeq : ℕ → E) :=
  memGeomC_iff_memConvergentSeq.2 SequenceSpace.memConvergentSeq_constOneSeq

/-- Over any nontrivial Hausdorff topological semiring, `constOneSeq ∉ MemGeomC0`. -/
theorem not_memGeomC0_constOneSeq {𝕜 : Type*} [TopologicalSpace 𝕜] [T2Space 𝕜] [Semiring 𝕜]
    [Nontrivial 𝕜] : ¬ MemGeomC0 (SequenceSpace.constOneSeq : ℕ → 𝕜) := by
  rw [memGeomC0_iff_memC0Seq]
  exact SequenceSpace.not_memC0Seq_constOneSeq

/-- The alternating sign sequence `k ↦ (-1) ^ k` belongs to `MemGeomLInfty`. -/
theorem memGeomLInfty_neg_one_pow {E : Type*} [NormedRing E] [NormOneClass E] :
    MemGeomLInfty (fun k : ℕ ↦ (-1 : E) ^ k) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def]
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [pow_add, pow_mul]

/-- Over any normed field that is a normed `ℝ`-algebra, `k ↦ (-1) ^ k` is not convergent
(`∉ MemGeomC`). -/
theorem not_memGeomC_neg_one_pow {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    ¬ MemGeomC (fun k : ℕ ↦ (-1 : 𝕜) ^ k) := by
  rintro ⟨l, hl⟩
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro hzero
    have hnorm : ‖(2 : ℝ) • (1 : 𝕜)‖ = 0 := by
      have hcast : (2 : ℝ) • (1 : 𝕜) = (2 : 𝕜) := by
        rw [Algebra.smul_def, map_ofNat, mul_one]
      rw [hcast, hzero, norm_zero]
    rw [norm_smul, Real.norm_ofNat, norm_one, mul_one] at hnorm
    norm_num at hnorm
  have hdiff : (1 : 𝕜) ≠ (-1 : 𝕜) := fun h ↦ h2 (by
    calc (2 : 𝕜) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.2 h)
  have heven : Tendsto (fun m : ℕ ↦ (-1 : 𝕜) ^ (2 * m)) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have hodd : Tendsto (fun m : ℕ ↦ (-1 : 𝕜) ^ (2 * m + 1)) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  have heven1 : (fun m : ℕ ↦ (-1 : 𝕜) ^ (2 * m)) = fun _ ↦ 1 := by
    ext m
    simp [pow_mul]
  have hodd1 : (fun m : ℕ ↦ (-1 : 𝕜) ^ (2 * m + 1)) = fun _ ↦ -1 := by
    ext m
    simp [pow_add, pow_mul]
  rw [heven1] at heven
  rw [hodd1] at hodd
  have hl1 : l = 1 := tendsto_nhds_unique heven tendsto_const_nhds
  have hl2 : l = -1 := tendsto_nhds_unique hodd tendsto_const_nhds
  exact hdiff (hl1.symm.trans hl2)

/-- Over any normed field that is a normed `ℝ`-algebra, `k ↦ (k : 𝕜)` is unbounded
(`∉ MemGeomLInfty`). -/
theorem not_memGeomLInfty_natCast {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    ¬ MemGeomLInfty (fun k : ℕ ↦ (k : 𝕜)) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def]
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hle : ‖(k : 𝕜)‖ ≤ M := hM ⟨k, rfl⟩
  have hnorm : ‖(k : 𝕜)‖ = (k : ℝ) := by
    have hcast : (k : 𝕜) = (k : ℝ) • (1 : 𝕜) := by
      rw [Algebra.smul_def, map_natCast, mul_one]
    rw [hcast, norm_smul, Real.norm_natCast, norm_one, mul_one]
  linarith

private theorem geomSubmodule_witnesses (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    (Pi.single (0 : ℕ) (1 : 𝕜) : ℕ → 𝕜) ∈ geomC0Submodule 𝕜 𝕜 ∧
      ((SequenceSpace.constOneSeq : ℕ → 𝕜) ∈ geomCSubmodule 𝕜 𝕜 ∧
        (SequenceSpace.constOneSeq : ℕ → 𝕜) ∉ geomC0Submodule 𝕜 𝕜) ∧
      ((fun k : ℕ ↦ (-1 : 𝕜) ^ k) ∈ geomLInftySubmodule 𝕜 𝕜 ∧
        (fun k : ℕ ↦ (-1 : 𝕜) ^ k) ∉ geomCSubmodule 𝕜 𝕜) ∧
      (fun k : ℕ ↦ (k : 𝕜)) ∉ geomLInftySubmodule 𝕜 𝕜 :=
  ⟨memGeomC0_single_zero 1,
    ⟨memGeomC_constOneSeq, not_memGeomC0_constOneSeq⟩,
    ⟨memGeomLInfty_neg_one_pow, not_memGeomC_neg_one_pow⟩,
    not_memGeomLInfty_natCast⟩

private theorem geomSubmodule_strict_chain_of {𝕜 E : Type*} [NormedField 𝕜]
    [NormedField E] [NormedAlgebra ℝ E] [NormedSpace 𝕜 E] :
    geomC0Submodule 𝕜 E < geomCSubmodule 𝕜 E ∧
      geomCSubmodule 𝕜 E < geomLInftySubmodule 𝕜 E ∧
      geomLInftySubmodule 𝕜 E < ⊤ := by
  obtain ⟨_, ⟨h1c, h1z⟩, ⟨h2b, h2c⟩, h3b⟩ := geomSubmodule_witnesses E
  exact ⟨lt_of_le_of_ne geomC0Submodule_le_geomCSubmodule fun h ↦
      h1z (show (SequenceSpace.constOneSeq : ℕ → E) ∈ geomC0Submodule 𝕜 E from h ▸ h1c),
    lt_of_le_of_ne geomCSubmodule_le_geomLInftySubmodule fun h ↦
      h2c (show (fun k : ℕ ↦ (-1 : E) ^ k) ∈ geomCSubmodule 𝕜 E from h ▸ h2b),
    lt_top_iff_ne_top.2 fun h ↦
      h3b (show (fun k : ℕ ↦ (k : E)) ∈ geomLInftySubmodule 𝕜 E from h ▸ trivial)⟩

/-- Strict submodule chain `c₀(G) < c(G) < ℓ_∞(G) < ⊤` over any normed field `𝕜` that is a
normed `ℝ`-algebra. -/
theorem geomSubmodule_strict_chain (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    geomC0Submodule 𝕜 𝕜 < geomCSubmodule 𝕜 𝕜 ∧
      geomCSubmodule 𝕜 𝕜 < geomLInftySubmodule 𝕜 𝕜 ∧
      geomLInftySubmodule 𝕜 𝕜 < ⊤ :=
  geomSubmodule_strict_chain_of

/-- Strict submodule chain `c₀(G) < c(G) < ℓ_∞(G) < ⊤` over `GeomReal`, `GeomComplex`, and the
`GeomReal`-module `ℕ → GeomComplex`. -/
theorem geomReal_geomComplex_strict_chain :
    (geomC0Submodule GeomReal GeomReal < geomCSubmodule GeomReal GeomReal ∧
      geomCSubmodule GeomReal GeomReal < geomLInftySubmodule GeomReal GeomReal ∧
      geomLInftySubmodule GeomReal GeomReal < ⊤) ∧
    (geomC0Submodule GeomComplex GeomComplex < geomCSubmodule GeomComplex GeomComplex ∧
      geomCSubmodule GeomComplex GeomComplex < geomLInftySubmodule GeomComplex GeomComplex ∧
      geomLInftySubmodule GeomComplex GeomComplex < ⊤) ∧
    (geomC0Submodule GeomReal GeomComplex < geomCSubmodule GeomReal GeomComplex ∧
      geomCSubmodule GeomReal GeomComplex < geomLInftySubmodule GeomReal GeomComplex ∧
      geomLInftySubmodule GeomReal GeomComplex < ⊤) :=
  ⟨geomSubmodule_strict_chain_of, geomSubmodule_strict_chain_of, geomSubmodule_strict_chain_of⟩

/-- Separation witness between `ℓ₁(G)`, `ℓ₂(G)`, and `c₀(G)` on `GeomReal`: the harmonic
geometric sequence `k ↦ exp ((k + 1)⁻¹)` belongs to `c₀(G)` and `ℓ₂(G)` but not `ℓ₁(G)`. -/
theorem harmonic_memGeomC0_not_memGeomLp_one :
    let u : ℕ → GeomReal := fun k ↦ GeomReal.ofReal ((k : ℝ) + 1)⁻¹
    MemGeomC0 u ∧ MemGeomLp 2 u ∧ ¬ MemGeomLp 1 u := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · rw [memGeomC0_ofReal_iff, SequenceSpace.memC0Seq_def]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · rw [memGeomLp_ofReal_iff]
    have h2 : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    refine h2.congr fun k ↦ ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.2 hk), Real.inv_rpow hk]
    simp
  · rw [memGeomLp_ofReal_iff]
    intro hsum
    have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
      refine hsum.congr fun k ↦ ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (inv_nonneg.2 hk), Real.rpow_one]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (by simpa using h1))

/-- Strict inclusion `ℓ₁(G) < c₀(G)` in the `ℝ`-submodule lattice of `ℕ → GeomReal`. -/
theorem geomLpSubmodule_one_lt_geomC0Submodule :
    geomLpSubmodule GeomReal GeomReal 1 le_rfl < geomC0Submodule GeomReal GeomReal :=
  lt_of_le_of_ne (geomLpSubmodule_le_geomC0Submodule 1 le_rfl) fun h ↦
    let ⟨h0, _, h1⟩ := harmonic_memGeomC0_not_memGeomLp_one
    h1 (show (fun k : ℕ ↦ GeomReal.ofReal ((k : ℝ) + 1)⁻¹) ∈
      geomLpSubmodule GeomReal GeomReal 1 le_rfl from h ▸ h0)

-- Sanity check for the `ℝ`-linear submodule equivalences and `mem_geom*Submodule_iff`.
example (x : geomLInftySubmodule ℝ ℝ) (p : ℝ) (hp : 1 ≤ p)
    (y : geomLpSubmodule ℝ GeomReal p hp) (k : ℕ) :
    (geomLInftyRealEquiv x : ℕ → GeomReal) k = GeomReal.ofReal ((x : ℕ → ℝ) k) ∧
      ((geomLpRealEquiv p hp).symm y : ℕ → ℝ) k = ((y : ℕ → GeomReal) k).toReal := by
  simp

end Witnesses

end PaperLib.GeometricCalculus
