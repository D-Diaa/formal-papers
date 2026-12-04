/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.StrictDeriv
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-adic Lipschitz Functions and Banach Space $\mathrm{Lip}(\mathbb{Z}_p, E)$

Following Schikhof and Colmez, a map $f : \mathbb{Z}_p \to E$ into a normed $\mathbb{Q}_p$-vector
space is $p$-adic Lipschitz (`PaperLib.PadicInt.IsPadicLipschitz`) if its first difference
quotient $\Phi_1 f(x + m, x) = m^{-1} \cdot (f(x + m) - f(x))$ is uniformly bounded for $m \neq 0$
and $x \in \mathbb{Z}_p$. Equipping the space $\mathrm{Lip}(\mathbb{Z}_p, E)$
(`PaperLib.PadicInt.PadicLipschitz`) with the norm
$\lVert f \rVert = \max(\lVert f \rVert_\infty, \lVert \Phi_1 f \rVert_\infty)$ yields a
$\mathbb{Q}_p$-Banach space (and $K$-Banach space for any normed field extension $K / \mathbb{Q}_p$
acting compatibly on $E$), ultrametric when $E$ is ultrametric, containing $C^1(\mathbb{Z}_p, E)$
with van der Put coefficients decaying at least as $M p^{-(\ell(n) - 1)}$.

## Main declarations

* `PaperLib.PadicInt.IsPadicLipschitz`, `PaperLib.PadicInt.isPadicLipschitz_def`,
  `PaperLib.PadicInt.isPadicLipschitz_iff_nonneg`,
  `PaperLib.PadicInt.isPadicLipschitz_iff_forall_norm_sub_le`:
  pointwise difference-quotient Lipschitz predicate and global Lipschitz equivalence.
* `PaperLib.PadicInt.IsPadicLipschitz.continuous`,
  `PaperLib.PadicInt.IsPadicLipschitz.bddAbove_diffQuotient`,
  `PaperLib.PadicInt.IsPadicLipschitz.const`, `PaperLib.PadicInt.IsPadicLipschitz.add`,
  `PaperLib.PadicInt.IsPadicLipschitz.neg`, `PaperLib.PadicInt.IsPadicLipschitz.sub`,
  `PaperLib.PadicInt.IsPadicLipschitz.smul`, `PaperLib.PadicInt.IsPadicLipschitz.mul`:
  continuity, boundedness of difference quotients, and algebraic closure.
* `PaperLib.PadicInt.PadicLipschitz`, `PaperLib.PadicInt.PadicLipschitz.toContinuousMap`,
  `PaperLib.PadicInt.PadicLipschitz.diffQuotientNorm`,
  `PaperLib.PadicInt.PadicLipschitz.norm_def`: the normed space $\mathrm{Lip}(\mathbb{Z}_p, E)$
  with `NormedAddCommGroup`, `Module K`, `NormedSpace K` (including $\mathbb{Q}_p$),
  `IsUltrametricDist`, and `CompleteSpace`.
* `PaperLib.PadicInt.ContDiffOne.isPadicLipschitz`,
  `PaperLib.PadicInt.ContDiffOne.toPadicLipschitz`: embedding of $C^1(\mathbb{Z}_p, E)$ into
  $\mathrm{Lip}(\mathbb{Z}_p, E)$.
* `PaperLib.PadicInt.norm_vanDerPutCoeff_le_of_lipschitz`,
  `PaperLib.PadicInt.PadicLipschitz.norm_vanDerPutCoeff_le`: van der Put coefficient decay bounds
  for Lipschitz functions.
* `PaperLib.PadicInt.nonDiffLipschitzWitness`, `PaperLib.PadicInt.nonDiffLipschitzWitnessLip`,
  `PaperLib.PadicInt.isPadicLipschitz_nonDiffLipschitzWitness`,
  `PaperLib.PadicInt.not_padicDifferentiableAt_zero_nonDiffLipschitzWitness`,
  `PaperLib.PadicInt.not_contDiffOne_nonDiffLipschitzWitness`: explicit $1$-Lipschitz witness
  separating $\mathrm{Lip}(\mathbb{Z}_p, \mathbb{Q}_p)$ from $C^1(\mathbb{Z}_p, \mathbb{Q}_p)$.
* `PaperLib.PadicInt.nonLipContinuousWitness`,
  `PaperLib.PadicInt.not_isPadicLipschitz_nonLipContinuousWitness`,
  `PaperLib.PadicInt.lipschitz_separation_witness_three`: explicit continuous van der Put series
  separating $C(\mathbb{Z}_p, \mathbb{Q}_p)$ from $\mathrm{Lip}(\mathbb{Z}_p, \mathbb{Q}_p)$, with
  concrete witnesses on $\mathbb{Q}_3$.
-/

public section

open Filter Topology

namespace PaperLib.PadicInt

open _root_.PadicInt

/-! ### 1. Pointwise difference quotient & Lipschitz predicate -/

section Helpers

private theorem norm_diffQuotient_of_ne {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] (f : ℤ_[p] → E) {x y : ℤ_[p]}
    (hxy : x ≠ y) : ‖diffQuotient f x y‖ = ‖x - y‖⁻¹ * ‖f x - f y‖ := by
  rw [diffQuotient_of_ne f hxy, norm_smul, norm_inv, _root_.PadicInt.norm_coe]

private theorem norm_sub_eq_norm_diffQuotient_mul {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] (f : ℤ_[p] → E) (x y : ℤ_[p]) :
    ‖f x - f y‖ = ‖diffQuotient f x y‖ * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [norm_diffQuotient_of_ne f hxy, mul_comm ‖x - y‖⁻¹ _, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), mul_one]

private theorem diffQuotient_const {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] (c : E) (x y : ℤ_[p]) :
    diffQuotient (fun _ : ℤ_[p] ↦ c) x y = 0 := by
  by_cases hxy : x = y
  · subst hxy; exact diffQuotient_self _ x
  · rw [diffQuotient_of_ne _ hxy, sub_self, smul_zero]

private theorem diffQuotient_add {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] (f g : ℤ_[p] → E) (x y : ℤ_[p]) :
    diffQuotient (f + g) x y = diffQuotient f x y + diffQuotient g x y := by
  by_cases hxy : x = y
  · subst hxy; simp [diffQuotient_self]
  · simp only [diffQuotient_of_ne _ hxy, Pi.add_apply, add_sub_add_comm, smul_add]

private theorem diffQuotient_neg {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] (f : ℤ_[p] → E) (x y : ℤ_[p]) :
    diffQuotient (-f) x y = -diffQuotient f x y := by
  by_cases hxy : x = y
  · subst hxy; simp [diffQuotient_self]
  · rw [diffQuotient_of_ne _ hxy, diffQuotient_of_ne _ hxy, Pi.neg_apply, Pi.neg_apply,
      ← smul_neg]
    congr 1; abel

private theorem smul_comm_padic_ext {p : ℕ} [Fact p.Prime] {K E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [NormedField K] [NormedAlgebra ℚ_[p] K]
    [NormedSpace K E] [IsScalarTower ℚ_[p] K E] (q : ℚ_[p]) (c : K) (v : E) :
    q • (c • v) = c • (q • v) := by
  rw [← smul_assoc, Algebra.smul_def, mul_comm, mul_smul, algebraMap_smul]

private theorem diffQuotient_smul {p : ℕ} [Fact p.Prime] {K E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [NormedField K] [NormedAlgebra ℚ_[p] K]
    [NormedSpace K E] [IsScalarTower ℚ_[p] K E] (c : K) (f : ℤ_[p] → E) (x y : ℤ_[p]) :
    diffQuotient (c • f) x y = c • diffQuotient f x y := by
  by_cases hxy : x = y
  · subst hxy; simp [diffQuotient_self]
  · rw [diffQuotient_of_ne _ hxy, diffQuotient_of_ne _ hxy, Pi.smul_apply, Pi.smul_apply,
      ← smul_sub, smul_comm_padic_ext]

end Helpers

section IsPadicLipschitz

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- A map `f : ℤ_[p] → E` into a normed `ℚ_[p]`-vector space is `p`-adic Lipschitz if its
difference quotients `(m : ℚ_[p])⁻¹ • (f (x + m) - f x)` (`m ≠ 0`) are uniformly bounded. -/
def IsPadicLipschitz (f : ℤ_[p] → E) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ m : ℤ_[p], m ≠ 0 → ∀ x : ℤ_[p], ‖diffQuotient f (x + m) x‖ ≤ M

/-- Definitional unfolding of `PaperLib.PadicInt.IsPadicLipschitz`. -/
theorem isPadicLipschitz_def {f : ℤ_[p] → E} :
    IsPadicLipschitz f ↔
      ∃ M : ℝ, 0 < M ∧ ∀ m : ℤ_[p], m ≠ 0 → ∀ x : ℤ_[p], ‖diffQuotient f (x + m) x‖ ≤ M :=
  Iff.rfl

/-- Characterization of `PaperLib.PadicInt.IsPadicLipschitz` allowing a nonnegative bound
`0 ≤ M`. -/
theorem isPadicLipschitz_iff_nonneg {f : ℤ_[p] → E} :
    IsPadicLipschitz f ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ_[p], m ≠ 0 → ∀ x : ℤ_[p], ‖diffQuotient f (x + m) x‖ ≤ M := by
  refine ⟨fun ⟨M, hM, hb⟩ ↦ ⟨M, hM.le, hb⟩, fun ⟨M, _, hb⟩ ↦
    ⟨M + 1, by linarith, fun m hm x ↦ (hb m hm x).trans (by linarith)⟩⟩

/-- Equivalence between `PaperLib.PadicInt.IsPadicLipschitz` and the global Lipschitz inequality
`‖f x - f y‖ ≤ M * ‖x - y‖` with `0 ≤ M`. -/
theorem isPadicLipschitz_iff_forall_norm_sub_le {f : ℤ_[p] → E} :
    IsPadicLipschitz f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  rw [isPadicLipschitz_iff_nonneg]
  constructor
  · rintro ⟨M, hM, hb⟩
    refine ⟨M, hM, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [norm_sub_eq_norm_diffQuotient_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [add_sub_cancel] using hb (x - y) (sub_ne_zero.mpr hxy) y
  · rintro ⟨M, hM, hb⟩
    refine ⟨M, hM, fun m hm x ↦ ?_⟩
    have hne : x + m ≠ x := by simpa [add_eq_right] using hm
    rw [norm_diffQuotient_of_ne f hne]
    calc ‖(x + m) - x‖⁻¹ * ‖f (x + m) - f x‖
        ≤ ‖(x + m) - x‖⁻¹ * (M * ‖(x + m) - x‖) :=
          mul_le_mul_of_nonneg_left (hb (x + m) x) (inv_nonneg.mpr (norm_nonneg _))
      _ = M := by
          rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), mul_one]

/-- Every `p`-adic Lipschitz function is `LipschitzWith K` for some `K : ℝ≥0`. -/
theorem IsPadicLipschitz.exists_lipschitzWith {f : ℤ_[p] → E} (hf : IsPadicLipschitz f) :
    ∃ K : NNReal, LipschitzWith K f := by
  obtain ⟨M, hM, hb⟩ := isPadicLipschitz_iff_forall_norm_sub_le.mp hf
  let K : NNReal := ⟨M, hM⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (f x) (f y) ≤ M * dist x y
  simpa only [dist_eq_norm] using hb x y

/-- Every `p`-adic Lipschitz function `f : ℤ_[p] → E` is continuous. -/
theorem IsPadicLipschitz.continuous {f : ℤ_[p] → E} (hf : IsPadicLipschitz f) : Continuous f :=
  let ⟨_, hK⟩ := hf.exists_lipschitzWith
  hK.continuous

/-- The norms of the difference quotients of a `p`-adic Lipschitz function are bounded above on
`ℤ_[p] × ℤ_[p]`. -/
theorem IsPadicLipschitz.bddAbove_diffQuotient {f : ℤ_[p] → E} (hf : IsPadicLipschitz f) :
    BddAbove (Set.range fun q : ℤ_[p] × ℤ_[p] ↦ ‖diffQuotient f q.1 q.2‖) := by
  obtain ⟨M, hM, hb⟩ := hf
  refine ⟨M, Set.forall_mem_range.mpr fun ⟨x, y⟩ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simpa [diffQuotient_self] using hM.le
  · simpa only [add_sub_cancel] using hb (x - y) (sub_ne_zero.mpr hxy) y

/-- Constant maps are `p`-adic Lipschitz. -/
theorem IsPadicLipschitz.const (c : E) : IsPadicLipschitz (fun _ : ℤ_[p] ↦ c) :=
  ⟨1, zero_lt_one, fun _ _ _ ↦ by rw [diffQuotient_const, norm_zero]; exact zero_le_one⟩

/-- Sums of `p`-adic Lipschitz functions are `p`-adic Lipschitz. -/
theorem IsPadicLipschitz.add {f g : ℤ_[p] → E} (hf : IsPadicLipschitz f)
    (hg : IsPadicLipschitz g) : IsPadicLipschitz (f + g) := by
  obtain ⟨Mf, hMf, hbf⟩ := hf
  obtain ⟨Mg, hMg, hbg⟩ := hg
  refine ⟨Mf + Mg, add_pos hMf hMg, fun m hm x ↦ ?_⟩
  rw [diffQuotient_add]
  exact (norm_add_le _ _).trans (add_le_add (hbf m hm x) (hbg m hm x))

/-- Negations of `p`-adic Lipschitz functions are `p`-adic Lipschitz. -/
theorem IsPadicLipschitz.neg {f : ℤ_[p] → E} (hf : IsPadicLipschitz f) :
    IsPadicLipschitz (-f) := by
  obtain ⟨M, hM, hb⟩ := hf
  exact ⟨M, hM, fun m hm x ↦ by rw [diffQuotient_neg, norm_neg]; exact hb m hm x⟩

/-- Differences of `p`-adic Lipschitz functions are `p`-adic Lipschitz. -/
theorem IsPadicLipschitz.sub {f g : ℤ_[p] → E} (hf : IsPadicLipschitz f)
    (hg : IsPadicLipschitz g) : IsPadicLipschitz (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiples of `p`-adic Lipschitz functions over any normed field `K` acting on `E` are
`p`-adic Lipschitz. -/
theorem IsPadicLipschitz.smul {K : Type*} [NormedField K] [NormedSpace K E] (c : K)
    {f : ℤ_[p] → E} (hf : IsPadicLipschitz f) : IsPadicLipschitz (c • f) := by
  obtain ⟨M, hM, hb⟩ := isPadicLipschitz_iff_forall_norm_sub_le.mp hf
  refine isPadicLipschitz_iff_forall_norm_sub_le.mpr
    ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun x y ↦ ?_⟩
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x y) (norm_nonneg c)

/-- Products of `p`-adic Lipschitz functions into a normed `ℚ_[p]`-algebra `A` are `p`-adic
Lipschitz. -/
theorem IsPadicLipschitz.mul {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {f g : ℤ_[p] → A} (hf : IsPadicLipschitz f) (hg : IsPadicLipschitz g) :
    IsPadicLipschitz (f * g) := by
  obtain ⟨Mf, hMf, hbf⟩ := isPadicLipschitz_iff_forall_norm_sub_le.mp hf
  obtain ⟨Mg, hMg, hbg⟩ := isPadicLipschitz_iff_forall_norm_sub_le.mp hg
  let fC : C(ℤ_[p], A) := ⟨f, hf.continuous⟩
  let gC : C(ℤ_[p], A) := ⟨g, hg.continuous⟩
  refine isPadicLipschitz_iff_forall_norm_sub_le.mpr
    ⟨Mf * ‖gC‖ + ‖fC‖ * Mg, by positivity, fun x y ↦ ?_⟩
  have hmul : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by noncomm_ring
  dsimp only [Pi.mul_apply]
  rw [hmul]
  calc ‖(f x - f y) * g x + f y * (g x - g y)‖
      ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (Mf * ‖x - y‖) * ‖gC‖ + ‖fC‖ * (Mg * ‖x - y‖) :=
        add_le_add
          (mul_le_mul (hbf x y) (gC.norm_coe_le_norm x) (norm_nonneg _)
            (mul_nonneg hMf (norm_nonneg _)))
          (mul_le_mul (fC.norm_coe_le_norm y) (hbg x y) (norm_nonneg _) (norm_nonneg _))
    _ = (Mf * ‖gC‖ + ‖fC‖ * Mg) * ‖x - y‖ := by ring

end IsPadicLipschitz

/-! ### 2. Banach space `Lip(ℤ_[p], E)` -/

/-- The space `Lip(ℤ_[p], E)` of `p`-adic Lipschitz functions `ℤ_[p] → E` into a normed
`ℚ_[p]`-vector space `E`, equipped with the norm `max ‖f‖_∞ (diffQuotientNorm f)`. -/
structure PadicLipschitz (p : ℕ) [Fact p.Prime] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] where
  /-- The underlying function `ℤ_[p] → E`. -/
  toFun : ℤ_[p] → E
  /-- Witness that `toFun` is `p`-adic Lipschitz. -/
  isPadicLipschitz' : IsPadicLipschitz toFun

namespace PadicLipschitz

section Basic

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- `FunLike` instance viewing `PadicLipschitz p E` as functions `ℤ_[p] → E`. -/
instance instFunLike : FunLike (PadicLipschitz p E) ℤ_[p] E where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `PaperLib.PadicInt.PadicLipschitz`. -/
@[ext]
theorem ext {f g : PadicLipschitz p E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (f : ℤ_[p] → E) (hf : IsPadicLipschitz f) : ⇑(mk f hf) = f := rfl

/-- Every bundled `PadicLipschitz` function satisfies `PaperLib.PadicInt.IsPadicLipschitz`. -/
theorem isPadicLipschitz (f : PadicLipschitz p E) : IsPadicLipschitz f := f.isPadicLipschitz'

/-- Forgetful bundled continuous map `C(ℤ_[p], E)` associated to `f : PadicLipschitz p E`. -/
@[expose]
def toContinuousMap (f : PadicLipschitz p E) : C(ℤ_[p], E) := ⟨f, f.isPadicLipschitz.continuous⟩

@[simp, grind =]
theorem coe_toContinuousMap (f : PadicLipschitz p E) : ⇑f.toContinuousMap = f := rfl

/-- Constant function in `PaperLib.PadicInt.PadicLipschitz`. -/
@[expose]
def const (c : E) : PadicLipschitz p E := ⟨fun _ ↦ c, IsPadicLipschitz.const c⟩

@[simp] theorem const_apply (c : E) (x : ℤ_[p]) : const (p := p) c x = c := rfl

/-- Pointwise zero element of `PaperLib.PadicInt.PadicLipschitz`. -/
instance instZero : Zero (PadicLipschitz p E) := ⟨⟨0, IsPadicLipschitz.const 0⟩⟩

/-- Pointwise evaluation compatibility for `0 : PadicLipschitz p E`. -/
instance : IsZeroApply (PadicLipschitz p E) where

/-- Inhabited instance for `PaperLib.PadicInt.PadicLipschitz`. -/
instance instInhabited : Inhabited (PadicLipschitz p E) := ⟨0⟩

/-- Pointwise addition on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instAdd : Add (PadicLipschitz p E) :=
  ⟨fun f g ↦ ⟨f + g, f.isPadicLipschitz.add g.isPadicLipschitz⟩⟩

/-- Pointwise evaluation compatibility for addition on `PadicLipschitz p E`. -/
instance : IsAddApply (PadicLipschitz p E) where

/-- Pointwise negation on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instNeg : Neg (PadicLipschitz p E) := ⟨fun f ↦ ⟨-f, f.isPadicLipschitz.neg⟩⟩

/-- Pointwise evaluation compatibility for negation on `PadicLipschitz p E`. -/
instance : IsNegApply (PadicLipschitz p E) where

/-- Pointwise subtraction on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instSub : Sub (PadicLipschitz p E) :=
  ⟨fun f g ↦ ⟨f - g, f.isPadicLipschitz.sub g.isPadicLipschitz⟩⟩

/-- Pointwise evaluation compatibility for subtraction on `PadicLipschitz p E`. -/
instance : IsSubApply (PadicLipschitz p E) where

/-- Natural scalar multiplication on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instNSMul : SMul ℕ (PadicLipschitz p E) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by
    simpa only [← Nat.cast_smul_eq_nsmul ℚ_[p]] using f.isPadicLipschitz.smul (n : ℚ_[p])⟩⟩

/-- Pointwise evaluation compatibility for `ℕ`-scalar multiplication on `PadicLipschitz p E`. -/
instance : IsSMulApply ℕ (PadicLipschitz p E) where

/-- Integer scalar multiplication on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instZSMul : SMul ℤ (PadicLipschitz p E) :=
  ⟨fun z f ↦ ⟨z • ⇑f, by
    simpa only [← Int.cast_smul_eq_zsmul ℚ_[p]] using f.isPadicLipschitz.smul (z : ℚ_[p])⟩⟩

/-- Pointwise evaluation compatibility for `ℤ`-scalar multiplication on `PadicLipschitz p E`. -/
instance : IsSMulApply ℤ (PadicLipschitz p E) where

/-- Additive commutative group structure on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instAddCommGroup : AddCommGroup (PadicLipschitz p E) := fast_instance% FunLike.addCommGroup

@[simp] theorem toContinuousMap_zero : (0 : PadicLipschitz p E).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_add (f g : PadicLipschitz p E) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_neg (f : PadicLipschitz p E) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (f g : PadicLipschitz p E) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

section ScalarAction

variable {K : Type*} [NormedField K] [NormedSpace K E]

/-- Pointwise scalar multiplication by any normed field `K` acting on `E`. -/
instance instSMul : SMul K (PadicLipschitz p E) where
  smul c f := ⟨c • ⇑f, f.isPadicLipschitz.smul c⟩

/-- Pointwise evaluation compatibility for `K`-scalar multiplication on `PadicLipschitz p E`. -/
instance : IsSMulApply K (PadicLipschitz p E) where

/-- `K`-module structure on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instModule : Module K (PadicLipschitz p E) := fast_instance% FunLike.module

/-- Scalar tower compatibility on `PaperLib.PadicInt.PadicLipschitz`. -/
instance instIsScalarTower {K' : Type*} [NormedField K'] [NormedSpace K' E] [SMul K K']
    [IsScalarTower K K' E] : IsScalarTower K K' (PadicLipschitz p E) := FunLike.isScalarTower

@[simp] theorem toContinuousMap_smul (c : K) (f : PadicLipschitz p E) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

end ScalarAction

/-- `PadicLipschitz p E` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PadicLipschitz p E) :=
  let ⟨e, he⟩ := exists_ne (0 : E)
  ⟨⟨const e, 0, fun h ↦ he (congrArg (fun f : PadicLipschitz p E ↦ f 0) h)⟩⟩

end Basic

section NormAndBanach

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- Difference-quotient seminorm on `PadicLipschitz p E`, defined as the supremum of
`‖diffQuotient f x y‖` over `(x, y) : ℤ_[p] × ℤ_[p]`. -/
noncomputable def diffQuotientNorm (f : PadicLipschitz p E) : ℝ :=
  sSup (Set.range fun q : ℤ_[p] × ℤ_[p] ↦ ‖diffQuotient f q.1 q.2‖)

/-- Definitional unfolding of `PaperLib.PadicInt.PadicLipschitz.diffQuotientNorm`. -/
theorem diffQuotientNorm_def (f : PadicLipschitz p E) :
    f.diffQuotientNorm = sSup (Set.range fun q : ℤ_[p] × ℤ_[p] ↦ ‖diffQuotient f q.1 q.2‖) := by
  rw [diffQuotientNorm]

/-- Pointwise difference-quotient norm bound by `f.diffQuotientNorm`. -/
theorem norm_diffQuotient_le (f : PadicLipschitz p E) (x y : ℤ_[p]) :
    ‖diffQuotient f x y‖ ≤ f.diffQuotientNorm :=
  le_csSup f.isPadicLipschitz.bddAbove_diffQuotient ⟨(x, y), rfl⟩

/-- Nonnegativity of `f.diffQuotientNorm`. -/
theorem diffQuotientNorm_nonneg (f : PadicLipschitz p E) : 0 ≤ f.diffQuotientNorm :=
  (norm_nonneg _).trans (f.norm_diffQuotient_le 0 0)

/-- Upper bound criterion for `f.diffQuotientNorm`. -/
theorem diffQuotientNorm_le (f : PadicLipschitz p E) {M : ℝ}
    (hM : ∀ x y : ℤ_[p], ‖diffQuotient f x y‖ ≤ M) : f.diffQuotientNorm ≤ M :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun q ↦ hM q.1 q.2)

/-- Upper bound for `f.diffQuotientNorm` from a global Lipschitz constant `M ≥ 0`. -/
theorem diffQuotientNorm_le_of_norm_sub_le (f : PadicLipschitz p E) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ M * ‖x - y‖) : f.diffQuotientNorm ≤ M := by
  refine f.diffQuotientNorm_le fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simpa [diffQuotient_self] using hM
  · rw [norm_diffQuotient_of_ne f hxy]
    calc ‖x - y‖⁻¹ * ‖f x - f y‖ ≤ ‖x - y‖⁻¹ * (M * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hf x y) (inv_nonneg.mpr (norm_nonneg _))
      _ = M := by
          rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), mul_one]

/-- Global Lipschitz inequality with constant `f.diffQuotientNorm`. -/
theorem norm_sub_le_diffQuotientNorm_mul (f : PadicLipschitz p E) (x y : ℤ_[p]) :
    ‖f x - f y‖ ≤ f.diffQuotientNorm * ‖x - y‖ := by
  rw [norm_sub_eq_norm_diffQuotient_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_diffQuotient_le x y) (norm_nonneg _)

@[simp]
theorem diffQuotientNorm_zero : (0 : PadicLipschitz p E).diffQuotientNorm = 0 :=
  le_antisymm (diffQuotientNorm_le _ fun _ _ ↦ by
    change ‖diffQuotient (fun _ : ℤ_[p] ↦ (0 : E)) _ _‖ ≤ 0
    rw [diffQuotient_const, norm_zero]) (diffQuotientNorm_nonneg _)

@[simp]
theorem diffQuotientNorm_const (c : E) : (const (p := p) c).diffQuotientNorm = 0 :=
  le_antisymm (diffQuotientNorm_le _ fun _ _ ↦ by
    change ‖diffQuotient (fun _ : ℤ_[p] ↦ c) _ _‖ ≤ 0
    rw [diffQuotient_const, norm_zero]) (diffQuotientNorm_nonneg _)

@[simp]
theorem diffQuotientNorm_neg (f : PadicLipschitz p E) :
    (-f).diffQuotientNorm = f.diffQuotientNorm := by
  refine le_antisymm (diffQuotientNorm_le _ fun x y ↦ ?_) (diffQuotientNorm_le _ fun x y ↦ ?_)
  · change ‖diffQuotient (-⇑f) x y‖ ≤ _
    rw [diffQuotient_neg, norm_neg]; exact f.norm_diffQuotient_le x y
  · rw [← neg_neg f]
    change ‖diffQuotient (-⇑(-f)) x y‖ ≤ _
    rw [diffQuotient_neg, norm_neg, neg_neg]; exact (-f).norm_diffQuotient_le x y

/-- Triangle inequality for `diffQuotientNorm`. -/
theorem diffQuotientNorm_add_le (f g : PadicLipschitz p E) :
    (f + g).diffQuotientNorm ≤ f.diffQuotientNorm + g.diffQuotientNorm := by
  refine diffQuotientNorm_le _ fun x y ↦ ?_
  change ‖diffQuotient (⇑f + ⇑g) x y‖ ≤ _
  rw [diffQuotient_add]
  exact (norm_add_le _ _).trans (add_le_add (f.norm_diffQuotient_le x y)
    (g.norm_diffQuotient_le x y))

/-- Ultrametric inequality for `diffQuotientNorm` when `E` is ultrametric. -/
theorem diffQuotientNorm_add_le_max [IsUltrametricDist E] (f g : PadicLipschitz p E) :
    (f + g).diffQuotientNorm ≤ max f.diffQuotientNorm g.diffQuotientNorm := by
  refine diffQuotientNorm_le _ fun x y ↦ ?_
  change ‖diffQuotient (⇑f + ⇑g) x y‖ ≤ _
  rw [diffQuotient_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (f.norm_diffQuotient_le x y) (g.norm_diffQuotient_le x y))

@[simp]
theorem diffQuotientNorm_smul {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [NormedSpace K E] [IsScalarTower ℚ_[p] K E] (c : K) (f : PadicLipschitz p E) :
    (c • f).diffQuotientNorm = ‖c‖ * f.diffQuotientNorm := by
  have hle : ∀ (a : K) (g : PadicLipschitz p E),
      (a • g).diffQuotientNorm ≤ ‖a‖ * g.diffQuotientNorm := fun a g ↦
    diffQuotientNorm_le _ fun x y ↦ by
      change ‖diffQuotient (a • ⇑g) x y‖ ≤ _
      rw [diffQuotient_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (g.norm_diffQuotient_le x y) (norm_nonneg a)
  refine le_antisymm (hle c f) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · calc ‖c‖ * f.diffQuotientNorm
        = ‖c‖ * (c⁻¹ • (c • f)).diffQuotientNorm := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * (c • f).diffQuotientNorm) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • f)) (norm_nonneg c)
      _ = (c • f).diffQuotientNorm := by
          rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Lipschitz norm `‖f‖ = max ‖f.toContinuousMap‖ f.diffQuotientNorm` on `PadicLipschitz p E`. -/
noncomputable instance instNorm : Norm (PadicLipschitz p E) where
  norm f := max ‖f.toContinuousMap‖ f.diffQuotientNorm

/-- Definitional formula `‖f‖ = max ‖f.toContinuousMap‖ f.diffQuotientNorm`. -/
theorem norm_def (f : PadicLipschitz p E) :
    ‖f‖ = max ‖f.toContinuousMap‖ f.diffQuotientNorm :=
  rfl

/-- Sup-norm bound by the Lipschitz norm on `PadicLipschitz p E`. -/
theorem norm_toContinuousMap_le (f : PadicLipschitz p E) : ‖f.toContinuousMap‖ ≤ ‖f‖ :=
  le_max_left _ _

/-- Difference-quotient seminorm bound by the Lipschitz norm on `PadicLipschitz p E`. -/
theorem diffQuotientNorm_le_norm (f : PadicLipschitz p E) : f.diffQuotientNorm ≤ ‖f‖ :=
  le_max_right _ _

/-- Pointwise norm bound by the Lipschitz norm on `PadicLipschitz p E`. -/
theorem norm_coe_le_norm (f : PadicLipschitz p E) (x : ℤ_[p]) : ‖f x‖ ≤ ‖f‖ :=
  (f.toContinuousMap.norm_coe_le_norm x).trans f.norm_toContinuousMap_le

/-- Pointwise difference-quotient bound by the Lipschitz norm on `PadicLipschitz p E`. -/
theorem norm_diffQuotient_le_norm (f : PadicLipschitz p E) (x y : ℤ_[p]) :
    ‖diffQuotient f x y‖ ≤ ‖f‖ :=
  (f.norm_diffQuotient_le x y).trans f.diffQuotientNorm_le_norm

/-- Global Lipschitz inequality with constant `‖f‖`. -/
theorem norm_sub_le_norm_mul (f : PadicLipschitz p E) (x y : ℤ_[p]) :
    ‖f x - f y‖ ≤ ‖f‖ * ‖x - y‖ :=
  (f.norm_sub_le_diffQuotientNorm_mul x y).trans
    (mul_le_mul_of_nonneg_right f.diffQuotientNorm_le_norm (norm_nonneg _))

/-- Homogeneity of the Lipschitz norm under `K`-scalar multiplication. -/
theorem norm_smul_eq {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [NormedSpace K E]
    [IsScalarTower ℚ_[p] K E] (c : K) (f : PadicLipschitz p E) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [norm_def, toContinuousMap_smul, diffQuotientNorm_smul, norm_smul,
    ← mul_max_of_nonneg _ _ (norm_nonneg c), ← norm_def]

/-- Normed additive commutative group structure on `PaperLib.PadicInt.PadicLipschitz`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PadicLipschitz p E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℚ_[p])
    { norm_nonneg := fun f ↦ le_max_of_le_left (norm_nonneg _)
      norm_smul := fun (c : ℚ_[p]) f ↦ norm_smul_eq c f
      norm_triangle := fun f g ↦ by
        rw [norm_def, toContinuousMap_add]
        refine max_le ((norm_add_le _ _).trans (add_le_add f.norm_toContinuousMap_le
          g.norm_toContinuousMap_le)) ?_
        exact (diffQuotientNorm_add_le f g).trans
          (add_le_add f.diffQuotientNorm_le_norm g.diffQuotientNorm_le_norm)
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
        · have h0 : ‖f.toContinuousMap‖ = 0 :=
            le_antisymm (f.norm_toContinuousMap_le.trans_eq hf) (norm_nonneg _)
          ext x
          exact DFunLike.congr_fun (norm_eq_zero.mp h0) x
        · subst hf; simp [norm_def] }

/-- `K`-normed space structure on `PaperLib.PadicInt.PadicLipschitz`
(specializing to `ℚ_[p]`). -/
instance instNormedSpace {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [NormedSpace K E]
    [IsScalarTower ℚ_[p] K E] : NormedSpace K (PadicLipschitz p E) where
  __ := instModule
  norm_smul_le c f := (norm_smul_eq c f).le

@[simp]
theorem norm_const (c : E) : ‖const (p := p) c‖ = ‖c‖ := by
  rw [norm_def, diffQuotientNorm_const]
  have hc : ‖(const (p := p) c).toContinuousMap‖ = ‖c‖ := by
    change ‖ContinuousMap.const ℤ_[p] c‖ = ‖c‖
    rw [← BoundedContinuousFunction.norm_mkOfCompact]
    exact BoundedContinuousFunction.norm_const_eq c
  rw [hc, max_eq_left (norm_nonneg c)]

/-- Ultrametric norm inequality on `PadicLipschitz p E` when `E` is ultrametric. -/
theorem norm_add_le_max [IsUltrametricDist E] (f g : PadicLipschitz p E) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  rw [norm_def, toContinuousMap_add]
  refine max_le ?_ ((diffQuotientNorm_add_le_max f g).trans
    (max_le_max f.diffQuotientNorm_le_norm g.diffQuotientNorm_le_norm))
  exact (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg f))).mpr fun x ↦
    (IsUltrametricDist.norm_add_le_max (f x) (g x)).trans
      (max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x))

/-- Ultrametric distance instance on `PadicLipschitz p E` inherited from `[IsUltrametricDist E]`. -/
instance instIsUltrametricDist [IsUltrametricDist E] :
    IsUltrametricDist (PadicLipschitz p E) where
  dist_triangle_max f g h := by
    simp only [dist_eq_norm]
    rw [show f - h = (f - g) + (g - h) by abel]
    exact norm_add_le_max (f - g) (g - h)

/-- Completeness (Banach space structure) of `PadicLipschitz p E` whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PadicLipschitz p E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let v : ℕ → BoundedContinuousFunction ℤ_[p] E := fun n ↦
    BoundedContinuousFunction.mkOfCompact (u n).toContinuousMap
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : dist (u m) (u n) < ε := hN m hm n hn
    rw [dist_eq_norm] at hmn
    calc dist (v m) (v n) = ‖(u m - u n).toContinuousMap‖ := by
          rw [BoundedContinuousFunction.dist_mkOfCompact, dist_eq_norm]; rfl
      _ ≤ ‖u m - u n‖ := (u m - u n).norm_toContinuousMap_le
      _ < ε := hmn
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hv
  have hpt : ∀ x : ℤ_[p], Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := fun x ↦ by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg ε hε
    exact ⟨N, fun n hn ↦ by simpa [v] using
      (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)⟩
  have hlim_sub : ∀ (n : ℕ) {M : ℝ}, (∀ m ≥ n, ‖u m - u n‖ ≤ M) → ∀ (x y : ℤ_[p]),
      ‖(g x - u n x) - (g y - u n y)‖ ≤ M * ‖x - y‖ := fun n M hM x y ↦ by
    have ht : Tendsto (fun m ↦ ‖(u m x - u n x) - (u m y - u n y)‖) atTop
        (𝓝 ‖(g x - u n x) - (g y - u n y)‖) :=
      (((hpt x).sub tendsto_const_nhds).sub ((hpt y).sub tendsto_const_nhds)).norm
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    have hdiff : (u m x - u n x) - (u m y - u n y) = (u m - u n) x - (u m - u n) y := by
      simp [sub_eq_add_neg]
    rw [hdiff]
    exact ((u m - u n).norm_sub_le_norm_mul x y).trans
      (mul_le_mul_of_nonneg_right (hM m hm) (norm_nonneg _))
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hg_lip : IsPadicLipschitz g := by
    refine isPadicLipschitz_iff_forall_norm_sub_le.mpr
      ⟨1 + ‖u N₀‖, by positivity, fun x y ↦ ?_⟩
    have hb1 := hlim_sub N₀ (fun m hm ↦ (by simpa [dist_eq_norm] using (hN₀ m hm N₀ le_rfl).le))
      x y
    have hb2 := (u N₀).norm_sub_le_norm_mul x y
    calc ‖g x - g y‖
        = ‖((g x - u N₀ x) - (g y - u N₀ y)) + (u N₀ x - u N₀ y)‖ := by congr 1; abel
      _ ≤ ‖(g x - u N₀ x) - (g y - u N₀ y)‖ + ‖u N₀ x - u N₀ y‖ := norm_add_le _ _
      _ ≤ 1 * ‖x - y‖ + ‖u N₀‖ * ‖x - y‖ := add_le_add hb1 hb2
      _ = (1 + ‖u N₀‖) * ‖x - y‖ := by ring
  let G : PadicLipschitz p E := ⟨g, hg_lip⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hsup : ‖(G - u n).toContinuousMap‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro x
    simpa [G, v, dist_eq_norm, norm_sub_rev] using
      ((BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN₁ n hn₁)).le
  have hdq : (G - u n).diffQuotientNorm ≤ ε / 2 := by
    refine diffQuotientNorm_le_of_norm_sub_le _ (half_pos hε).le fun x y ↦ ?_
    simpa [G] using hlim_sub n (fun m hm ↦
      (by simpa [dist_eq_norm] using (hN₂ m (hn₂.trans hm) n hn₂).le)) x y
  rw [dist_eq_norm, show u n - G = -(G - u n) by abel, norm_neg, norm_def]
  exact (max_le hsup hdq).trans_lt (half_lt_self hε)

end NormAndBanach

end PadicLipschitz

section ContDiffOneBridge

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- Every strictly continuously differentiable map `f ∈ C^1(ℤ_[p], E)` is `p`-adic Lipschitz. -/
theorem ContDiffOne.isPadicLipschitz {f : ℤ_[p] → E} (hf : ContDiffOne f) : IsPadicLipschitz f :=
  isPadicLipschitz_iff_forall_norm_sub_le.mpr hf.exists_lipschitz

/-- Bundled `PaperLib.PadicInt.PadicLipschitz` map associated to `f ∈ C^1(ℤ_[p], E)`. -/
@[expose]
def ContDiffOne.toPadicLipschitz {f : ℤ_[p] → E} (hf : ContDiffOne f) : PadicLipschitz p E :=
  ⟨f, ContDiffOne.isPadicLipschitz hf⟩

@[simp, grind =]
theorem ContDiffOne.coe_toPadicLipschitz {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ⇑(ContDiffOne.toPadicLipschitz hf) = f := rfl

end ContDiffOneBridge

/-! ### 3. Van der Put coefficient bounds for Lipschitz functions -/

section VanDerPutBounds

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an `M`-Lipschitz map `f : ℤ_[p] → E`, the `n`-th van der Put coefficient (`n ≠ 0`)
satisfies `‖vanDerPutCoeff f n‖ ≤ M * p ^ (-((p.digits n).length - 1 : ℤ))`. -/
theorem norm_vanDerPutCoeff_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {f : ℤ_[p] → E} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ M * ‖x - y‖) {n : ℕ} (hn : n ≠ 0) :
    ‖vanDerPutCoeff f n‖ ≤ M * (p : ℝ) ^ (-(((p.digits n).length - 1 : ℕ) : ℤ)) := by
  have hlen : (p.digits n).length - 1 = Nat.log p n := by
    rw [Nat.length_digits p n hp.out.one_lt hn, Nat.add_sub_cancel]
  rw [hlen, vanDerPutCoeff_of_ne_zero f hn, ← appr_natCast n (Nat.log p n)]
  calc ‖f (n : ℤ_[p]) - f (((n : ℤ_[p]).appr (Nat.log p n) : ℕ) : ℤ_[p])‖
      ≤ M * ‖(n : ℤ_[p]) - ((n : ℤ_[p]).appr (Nat.log p n) : ℤ_[p])‖ := hf _ _
    _ ≤ M * (p : ℝ) ^ (-(Nat.log p n : ℤ)) :=
        mul_le_mul_of_nonneg_left (norm_sub_appr_le (n : ℤ_[p]) (Nat.log p n)) hM

/-- Van der Put coefficient bound in terms of `f.diffQuotientNorm` for `f : PadicLipschitz p E`. -/
theorem PadicLipschitz.norm_vanDerPutCoeff_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] (f : PadicLipschitz p E) {n : ℕ} (hn : n ≠ 0) :
    ‖vanDerPutCoeff f n‖ ≤
      f.diffQuotientNorm * (p : ℝ) ^ (-(((p.digits n).length - 1 : ℕ) : ℤ)) :=
  norm_vanDerPutCoeff_le_of_lipschitz f.diffQuotientNorm_nonneg
    f.norm_sub_le_diffQuotientNorm_mul hn

end VanDerPutBounds

/-! ### 4. Concrete separating witnesses on `ℚ_[p]` and `ℚ_[3]` -/

section Witnesses

/-- Continuous $1$-Lipschitz witness `∑' k, if 1 ≤ k ∧ x.appr k = p ^ (k - 1) then p ^ k else 0`
which is not `p`-adically differentiable at `0` (hence not `ContDiffOne`). -/
noncomputable def nonDiffLipschitzWitness (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℚ_[p] :=
  ∑' k : ℕ, if 1 ≤ k ∧ x.appr k = p ^ (k - 1) then (p : ℚ_[p]) ^ k else 0

/-- Definitional unfolding of `PaperLib.PadicInt.nonDiffLipschitzWitness`. -/
theorem nonDiffLipschitzWitness_def (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    nonDiffLipschitzWitness p x =
      ∑' k : ℕ, if 1 ≤ k ∧ x.appr k = p ^ (k - 1) then (p : ℚ_[p]) ^ k else 0 := by
  rw [nonDiffLipschitzWitness]

private theorem nonDiffLipschitzWitness_unique_index {p : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}
    {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁ ∧ x.appr k₁ = p ^ (k₁ - 1))
    (h2 : 1 ≤ k₂ ∧ x.appr k₂ = p ^ (k₂ - 1)) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hmod := appr_mod_pow x hlt.le
    rw [h1.2, h2.2, Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by omega))] at hmod
    exact False.elim ((pow_pos hp.out.pos (k₁ - 1)).ne hmod)
  · rfl
  · have hmod := appr_mod_pow x hgt.le
    rw [h2.2, h1.2, Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by omega))] at hmod
    exact False.elim ((pow_pos hp.out.pos (k₂ - 1)).ne hmod)

private theorem nonDiffLipschitzWitness_eq_pow {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k : ℕ}
    (hk : 1 ≤ k ∧ x.appr k = p ^ (k - 1)) :
    nonDiffLipschitzWitness p x = (p : ℚ_[p]) ^ k := by
  rw [nonDiffLipschitzWitness_def, tsum_eq_single k]
  · simp [hk]
  · intro j hj
    have hnot : ¬ (1 ≤ j ∧ x.appr j = p ^ (j - 1)) := fun h ↦
      hj (nonDiffLipschitzWitness_unique_index h hk)
    simp [hnot]

private theorem nonDiffLipschitzWitness_eq_zero_of_not_exists {p : ℕ} [Fact p.Prime]
    {x : ℤ_[p]} (hx : ¬ ∃ k : ℕ, 1 ≤ k ∧ x.appr k = p ^ (k - 1)) :
    nonDiffLipschitzWitness p x = 0 := by
  rw [nonDiffLipschitzWitness_def]
  have hzero : ∀ k : ℕ, (if 1 ≤ k ∧ x.appr k = p ^ (k - 1) then (p : ℚ_[p]) ^ k else 0) = 0 :=
    fun k ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx ⟨k, h⟩)
  simp [hzero]

@[simp]
theorem nonDiffLipschitzWitness_zero (p : ℕ) [hp : Fact p.Prime] :
    nonDiffLipschitzWitness p 0 = 0 := by
  refine nonDiffLipschitzWitness_eq_zero_of_not_exists ?_
  rintro ⟨k, -, hk⟩
  rw [show (0 : ℤ_[p]) = ((0 : ℕ) : ℤ_[p]) by simp, appr_natCast, Nat.zero_mod] at hk
  exact (pow_pos hp.out.pos (k - 1)).ne hk

/-- Evaluation of `PaperLib.PadicInt.nonDiffLipschitzWitness p` at `p ^ n`. -/
theorem nonDiffLipschitzWitness_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    nonDiffLipschitzWitness p ((p : ℤ_[p]) ^ n) = (p : ℚ_[p]) ^ (n + 1) := by
  refine nonDiffLipschitzWitness_eq_pow ⟨Nat.le_add_left 1 n, ?_⟩
  rw [← Nat.cast_pow, appr_natCast, Nat.add_sub_cancel,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n))]

/-- Evaluation of `PaperLib.PadicInt.nonDiffLipschitzWitness p` at `(1 + p) * p ^ n`. -/
theorem nonDiffLipschitzWitness_one_add_mul_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    nonDiffLipschitzWitness p (((1 + p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) =
      (p : ℚ_[p]) ^ (n + 1) := by
  refine nonDiffLipschitzWitness_eq_pow ⟨Nat.le_add_left 1 n, ?_⟩
  rw [← Nat.cast_pow, ← Nat.cast_mul, appr_natCast, Nat.add_sub_cancel, add_mul, one_mul,
    ← pow_succ', Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n))]

@[simp]
theorem nonDiffLipschitzWitness_one (p : ℕ) [Fact p.Prime] :
    nonDiffLipschitzWitness p 1 = (p : ℚ_[p]) := by
  simpa using nonDiffLipschitzWitness_pow p 0

private theorem norm_nonDiffLipschitzWitness_le_of_ne {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hne : nonDiffLipschitzWitness p x ≠ nonDiffLipschitzWitness p y) :
    ‖nonDiffLipschitzWitness p x‖ ≤ ‖x - y‖ := by
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ x.appr k = p ^ (k - 1)
  · obtain ⟨k, hk⟩ := hex
    rw [nonDiffLipschitzWitness_eq_pow hk, norm_pow, Padic.norm_p, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    by_contra! hlt
    have hdvd : (p : ℤ_[p]) ^ k ∣ y - x := by
      simpa only [neg_sub] using
        dvd_neg.mpr (Ideal.mem_span_singleton.mp ((norm_le_pow_iff_mem_span_pow _ k).mp hlt.le))
    have happr : x.appr k = y.appr k := by
      rw [← val_toZModPow_eq_appr, ← val_toZModPow_eq_appr,
        (toZModPow_eq_iff_dvd_sub k).mpr hdvd]
    have hyk : 1 ≤ k ∧ y.appr k = p ^ (k - 1) := ⟨hk.1, happr.symm.trans hk.2⟩
    exact hne ((nonDiffLipschitzWitness_eq_pow hk).trans
      (nonDiffLipschitzWitness_eq_pow hyk).symm)
  · rw [nonDiffLipschitzWitness_eq_zero_of_not_exists hex, norm_zero]
    exact norm_nonneg _

/-- `PaperLib.PadicInt.nonDiffLipschitzWitness p` is `1`-Lipschitz everywhere on `ℤ_[p]`. -/
theorem norm_nonDiffLipschitzWitness_sub_le (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    ‖nonDiffLipschitzWitness p x - nonDiffLipschitzWitness p y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  by_cases hxy : nonDiffLipschitzWitness p x = nonDiffLipschitzWitness p y
  · rw [hxy, sub_self, norm_zero]; exact norm_nonneg _
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (norm_nonDiffLipschitzWitness_le_of_ne hxy)
      (norm_sub_rev x y ▸ norm_nonDiffLipschitzWitness_le_of_ne (Ne.symm hxy))

/-- `PaperLib.PadicInt.nonDiffLipschitzWitness p` satisfies
`PaperLib.PadicInt.IsPadicLipschitz`. -/
theorem isPadicLipschitz_nonDiffLipschitzWitness (p : ℕ) [Fact p.Prime] :
    IsPadicLipschitz (nonDiffLipschitzWitness p) :=
  isPadicLipschitz_iff_forall_norm_sub_le.mpr
    ⟨1, zero_le_one, norm_nonDiffLipschitzWitness_sub_le p⟩

/-- Bundled `PaperLib.PadicInt.PadicLipschitz` element for
`PaperLib.PadicInt.nonDiffLipschitzWitness p`. -/
noncomputable def nonDiffLipschitzWitnessLip (p : ℕ) [Fact p.Prime] : PadicLipschitz p ℚ_[p] :=
  ⟨nonDiffLipschitzWitness p, isPadicLipschitz_nonDiffLipschitzWitness p⟩

/-- `PaperLib.PadicInt.nonDiffLipschitzWitness p` is not `p`-adically differentiable at `0`. -/
theorem not_padicDifferentiableAt_zero_nonDiffLipschitzWitness (p : ℕ) [hp : Fact p.Prime] :
    ¬ PadicDifferentiableAt (nonDiffLipschitzWitness p) 0 := by
  intro hdiff
  obtain ⟨L, hL⟩ := padicDifferentiableAt_iff.mp hdiff
  have hz_lim : Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      pow_ne_zero n (NeZero.ne (p : ℤ_[p]))⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt_one
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1p_ne : ((1 + p : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_lim : Tendsto (fun n : ℕ ↦ ((1 + p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) atTop
      (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have hc : Tendsto (fun n : ℕ ↦ ((1 + p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) atTop
          (𝓝 (((1 + p : ℕ) : ℤ_[p]) * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hz_lim).1
      simpa only [mul_zero] using hc
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero n (NeZero.ne (p : ℤ_[p])))
  have hLp : L = (p : ℚ_[p]) := by
    refine tendsto_nhds_unique ((hasPadicDerivAt_iff.mp hL).comp hz_lim) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [sub_zero, nonDiffLipschitzWitness_pow, nonDiffLipschitzWitness_zero, sub_zero,
      smul_eq_mul, _root_.PadicInt.coe_pow, _root_.PadicInt.coe_natCast, pow_succ, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hp_ne), one_mul]
  have hLq : L = (p : ℚ_[p]) / ((1 + p : ℕ) : ℚ_[p]) := by
    refine tendsto_nhds_unique ((hasPadicDerivAt_iff.mp hL).comp hw_lim) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [sub_zero, nonDiffLipschitzWitness_one_add_mul_pow, nonDiffLipschitzWitness_zero,
      sub_zero, smul_eq_mul, _root_.PadicInt.coe_mul, _root_.PadicInt.coe_pow,
      _root_.PadicInt.coe_natCast, _root_.PadicInt.coe_natCast, pow_succ]
    field_simp
  have heq : (p : ℚ_[p]) = (p : ℚ_[p]) / ((1 + p : ℕ) : ℚ_[p]) := hLp.symm.trans hLq
  have hmul : (p : ℚ_[p]) * ((1 + p : ℕ) : ℚ_[p]) = (p : ℚ_[p]) :=
    (eq_div_iff h1p_ne).mp heq
  have h1 : ((1 + p : ℕ) : ℚ_[p]) = 1 :=
    mul_left_cancel₀ hp_ne (hmul.trans (mul_one _).symm)
  rw [Nat.cast_add, Nat.cast_one, add_eq_left] at h1
  exact hp_ne h1

/-- `PaperLib.PadicInt.nonDiffLipschitzWitness p` does not belong to `C^1(ℤ_[p], ℚ_[p])`. -/
theorem not_contDiffOne_nonDiffLipschitzWitness (p : ℕ) [Fact p.Prime] :
    ¬ ContDiffOne (nonDiffLipschitzWitness p) :=
  fun hf ↦ not_padicDifferentiableAt_zero_nonDiffLipschitzWitness p
    (hf.hasPadicDerivAt 0).padicDifferentiableAt

private theorem tendsto_nonLipSeqFun (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun n : ℕ ↦
      if n ≠ 0 ∧ 2 ∣ Nat.log p n ∧ Nat.log p n ≠ 0 ∧ n = p ^ Nat.log p n then
        (p : ℚ_[p]) ^ (Nat.log p n / 2)
      else 0) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ‖(p : ℚ_[p])‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p (p := p) ▸ inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  refine ⟨p ^ (2 * max K 1), fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  split_ifs with h
  · have hlog : 2 * max K 1 ≤ Nat.log p n := (Nat.le_log_iff_pow_le hp.out.one_lt h.1).mpr hn
    have hp_le : ‖(p : ℚ_[p])‖ ≤ 1 :=
      Padic.norm_p (p := p) ▸ inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) hp_le (by omega : K ≤ Nat.log p n / 2)).trans_lt
      hK
  · simpa using hε

private theorem nonLipSeqFun_pow_two_mul (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (if p ^ (2 * k) ≠ 0 ∧ 2 ∣ Nat.log p (p ^ (2 * k)) ∧
        Nat.log p (p ^ (2 * k)) ≠ 0 ∧ p ^ (2 * k) = p ^ Nat.log p (p ^ (2 * k)) then
      (p : ℚ_[p]) ^ (Nat.log p (p ^ (2 * k)) / 2)
    else 0) = (p : ℚ_[p]) ^ k := by
  have hlog : Nat.log p (p ^ (2 * k)) = 2 * k := Nat.log_pow hp.out.one_lt (2 * k)
  have hcond : p ^ (2 * k) ≠ 0 ∧ 2 ∣ Nat.log p (p ^ (2 * k)) ∧
      Nat.log p (p ^ (2 * k)) ≠ 0 ∧ p ^ (2 * k) = p ^ Nat.log p (p ^ (2 * k)) :=
    ⟨pow_ne_zero _ hp.out.ne_zero, by rw [hlog]; exact dvd_mul_right 2 k, by omega, by rw [hlog]⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hlog, Nat.mul_div_right _ two_pos]

/-- Explicit continuous function `∑_{k ≥ 1} p^k e_{p^{2k}}` in `C(ℤ_[p], ℚ_[p])` via
`PadicInt.vanDerPutSeries` whose van der Put coefficients violate the Lipschitz decay bound. -/
noncomputable def nonLipContinuousWitness (p : ℕ) [Fact p.Prime] : C(ℤ_[p], ℚ_[p]) :=
  vanDerPutSeries fun n ↦
    if n ≠ 0 ∧ 2 ∣ Nat.log p n ∧ Nat.log p n ≠ 0 ∧ n = p ^ Nat.log p n then
      (p : ℚ_[p]) ^ (Nat.log p n / 2)
    else 0

/-- The continuous witness `PaperLib.PadicInt.nonLipContinuousWitness p` is not
`p`-adic Lipschitz. -/
theorem not_isPadicLipschitz_nonLipContinuousWitness (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPadicLipschitz (nonLipContinuousWitness p : ℤ_[p] → ℚ_[p]) := by
  intro hlip
  obtain ⟨M, hM, hb⟩ := isPadicLipschitz_iff_forall_norm_sub_le.mp hlip
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨k, hkM⟩ := pow_unbounded_of_one_lt (max M 1) hp1
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hkM
    exact (hkM.trans_le (le_max_right M 1)).false
  have hkM' : M < (p : ℝ) ^ k := (le_max_left M 1).trans_lt hkM
  have hcoeff : vanDerPutCoeff (nonLipContinuousWitness p : ℤ_[p] → ℚ_[p]) (p ^ (2 * k)) =
      (p : ℚ_[p]) ^ k := by
    rw [nonLipContinuousWitness, vanDerPutCoeff_vanDerPutSeries (tendsto_nonLipSeqFun p),
      nonLipSeqFun_pow_two_mul p hk1]
  have hbd := norm_vanDerPutCoeff_le_of_lipschitz hM hb (pow_ne_zero (2 * k) hp.out.ne_zero)
  have hlen : (p.digits (p ^ (2 * k))).length - 1 = 2 * k := by
    rw [Nat.length_digits p _ hp.out.one_lt (pow_ne_zero _ hp.out.ne_zero), Nat.add_sub_cancel,
      Nat.log_pow hp.out.one_lt (2 * k)]
  rw [hcoeff, hlen, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] at hbd
  have hle : (p : ℝ) ^ k ≤ M := by
    have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((2 * k : ℕ) : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbd hpow_pos.le
    have hcancel : (p : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (p : ℝ) ^ ((2 * k : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]
    rw [mul_assoc, hcancel, mul_one, ← zpow_add₀ hp_pos.ne',
      show -(k : ℤ) + ((2 * k : ℕ) : ℤ) = (k : ℤ) by omega, zpow_natCast] at hmul
    exact hmul
  exact (hkM'.trans_le hle).false

/-- Concrete `[Nontrivial]` separation witnesses on `ℚ_[3]`:
`nonDiffLipschitzWitnessLip 3` witnesses `Nontrivial (PadicLipschitz 3 ℚ_[3])` while failing
`ContDiffOne`, and `nonLipContinuousWitness 3` witnesses `C(ℤ_[3], ℚ_[3]) \ Lip(ℤ_[3], ℚ_[3])`. -/
theorem lipschitz_separation_witness_three :
    nonDiffLipschitzWitnessLip 3 ≠ 0 ∧
      ¬ PadicDifferentiableAt (nonDiffLipschitzWitness 3) 0 ∧
      ¬ ContDiffOne (nonDiffLipschitzWitness 3) ∧
      ¬ IsPadicLipschitz (nonLipContinuousWitness 3 : ℤ_[3] → ℚ_[3]) :=
  ⟨fun h ↦ by
      have h1 := congrArg (fun f : PadicLipschitz 3 ℚ_[3] ↦ f 1) h
      simp [nonDiffLipschitzWitnessLip] at h1,
    not_padicDifferentiableAt_zero_nonDiffLipschitzWitness 3,
    not_contDiffOne_nonDiffLipschitzWitness 3,
    not_isPadicLipschitz_nonLipContinuousWitness 3⟩

end Witnesses

end PaperLib.PadicInt
