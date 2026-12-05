/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

/-!
# Rank-Two Parabolic Structures, Mehta--Seshadri Stability, and Parabolic Higgs/Fuchsian Residues

Foundational linear-algebraic and numerical theory for parabolic structures on rank-`2` vector
bundles over a finite parabolic divisor, induced rank-`1` subbundle parabolic degrees and
Mehta--Seshadri parabolic stability/semistability, strongly parabolic Higgs residues, logarithmic
Fuchsian connection residues, and residue-sum and determinant identities on `ℙ¹`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicGeometry.ParabolicFlag`, `AlgebraicGeometry.ParabolicFlag.weightSum`,
  `AlgebraicGeometry.ParabolicFlag.map`, `AlgebraicGeometry.ParabolicFlag.inducedWeight`:
  fiberwise `1`-dimensional parabolic flag in a `2`-dimensional vector space with weights
  `0 ≤ weight₁ < weight₂ < 1`, linear equivalence transport, and induced subspace weight.
* `AlgebraicGeometry.RankTwoParabolicSubbundle`, `AlgebraicGeometry.RankTwoParabolicStructure`:
  fiberwise rank-`1` subbundle data and rank-`2` parabolic bundle structures over a finite divisor.
* `AlgebraicGeometry.RankTwoParabolicStructure.parabolicDegree`,
  `AlgebraicGeometry.RankTwoParabolicStructure.parabolicSlope`,
  `AlgebraicGeometry.RankTwoParabolicStructure.subbundleParabolicDegree`,
  `AlgebraicGeometry.RankTwoParabolicStructure.IsParabolicSemistable`,
  `AlgebraicGeometry.RankTwoParabolicStructure.IsParabolicStable`:
  parabolic degree/slope, induced subbundle parabolic degree, and Mehta--Seshadri stability.
* `AlgebraicGeometry.IsStronglyParabolicRes`, `AlgebraicGeometry.IsStronglyParabolicMat`:
  strongly parabolic Higgs residues on vector spaces and `2 × 2` matrices.
* `AlgebraicGeometry.IsParabolicConnRes`, `AlgebraicGeometry.residueAtInfty`:
  logarithmic parabolic connection residues with eigenvalue pair `(μF, μQ)` and residue at `∞`.

## Main results

* `AlgebraicGeometry.ParabolicFlag.finrank_quotient`,
  `AlgebraicGeometry.ParabolicFlag.inf_line_ne_bot_iff_eq`,
  `AlgebraicGeometry.ParabolicFlag.inducedWeight_eq_ite_of_finrank_eq_one`:
  graded quotient dimension `1` and line-intersection weight dichotomy.
* `AlgebraicGeometry.RankTwoParabolicStructure.parabolicDegree_hyperelliptic_eq_zero`,
  `AlgebraicGeometry.RankTwoParabolicStructure.subbundleParabolicDegree_of_const_weights`,
  `AlgebraicGeometry.RankTwoParabolicStructure.not_isParabolicSemistable_of_lt_deg_add_sum_weight₁`,
  `AlgebraicGeometry.RankTwoParabolicStructure.not_isParabolicSemistable_of_deg_pos`,
  `AlgebraicGeometry.RankTwoParabolicStructure.isParabolicSemistable_of_bound`,
  `AlgebraicGeometry.RankTwoParabolicStructure.isParabolicStable_of_bound`:
  hyperelliptic zero-parabolic-degree identity, uniform-weight degree formula, and parabolic
  stability criteria.
* `AlgebraicGeometry.IsStronglyParabolicRes.sq_eq_zero`,
  `AlgebraicGeometry.IsStronglyParabolicRes.comp_eq_zero`,
  `AlgebraicGeometry.IsStronglyParabolicRes.trace_eq_zero`,
  `AlgebraicGeometry.IsStronglyParabolicRes.det_eq_zero`,
  `AlgebraicGeometry.isStronglyParabolicMat_iff_mulVec_and_col`:
  nilpotency, trace/determinant vanishing, and `2 × 2` matrix characterization.
* `AlgebraicGeometry.IsParabolicConnRes.lie_stronglyParabolic`,
  `AlgebraicGeometry.IsParabolicConnRes.trace_eq`,
  `AlgebraicGeometry.IsParabolicConnRes.det_eq`,
  `AlgebraicGeometry.IsParabolicConnRes.sq_eq_of_neg`,
  `AlgebraicGeometry.det_eq_neg_half_trace_sq_of_trace_eq_zero`,
  `AlgebraicGeometry.det_threePoleHiggs_eq`:
  Higgs--connection commutation, adapted-basis trace/determinant formulas, and three-pole Fuchsian
  determinant identity.

## References

* V. B. Mehta and C. S. Seshadri, *Moduli of vector bundles on curves with parabolic structures*,
  Math. Ann. **248** (1980), 205–239, `doi:10.1007/bf01420526`.
* D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, 2nd ed., Cambridge
  University Press, 2010, `doi:10.1017/cbo9780511711985`.
* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math.
  **163**, Springer, Berlin, 1970, `doi:10.1007/bfb0061194`.

## Tags

parabolic vector bundle, parabolic flag, Mehta–Seshadri stability, strongly parabolic residue,
Higgs field, Fuchsian connection
-/

public section

namespace AlgebraicGeometry

section ParabolicStructures

/-- Fiberwise parabolic datum at a point of a rank-`2` vector bundle: a `1`-dimensional subspace
`line` inside a `2`-dimensional `K`-vector space `V` with weights `0 ≤ weight₁ < weight₂ < 1`. -/
structure ParabolicFlag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The distinguished `1`-dimensional parabolic line in the fiber `V`. -/
  line : Submodule K V
  /-- Dimension `1` invariant for the parabolic line. -/
  finrank_line : Module.finrank K line = 1
  /-- Ambient dimension `2` invariant for the rank-`2` fiber `V`. -/
  finrank_ambient : Module.finrank K V = 2
  /-- Smaller parabolic weight. -/
  weight₁ : ℝ
  /-- Larger parabolic weight. -/
  weight₂ : ℝ
  /-- Nonnegativity of `weight₁`. -/
  weight₁_nonneg : 0 ≤ weight₁
  /-- Strict ordering `weight₁ < weight₂`. -/
  weight₁_lt_weight₂ : weight₁ < weight₂
  /-- Upper bound `weight₂ < 1`. -/
  weight₂_lt_one : weight₂ < 1

namespace ParabolicFlag
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Extensionality for `ParabolicFlag`: equality is determined by `line` and both weights. -/
@[ext] theorem ext {F₁ F₂ : ParabolicFlag K V} (hline : F₁.line = F₂.line)
    (hw₁ : F₁.weight₁ = F₂.weight₁) (hw₂ : F₁.weight₂ = F₂.weight₂) : F₁ = F₂ := by
  cases F₁; cases F₂; simp only [mk.injEq]; exact ⟨hline, hw₁, hw₂⟩

/-- The distinguished `1`-dimensional parabolic line `F.line` is nontrivial. -/
@[simp] theorem line_ne_bot (F : ParabolicFlag K V) : F.line ≠ ⊥ := fun hbot ↦ by
  have h0 : Module.finrank K F.line = 0 := by rw [hbot]; simp
  linarith [F.finrank_line]

/-- In a rank-`2` parabolic flag, the graded quotient `V ⧸ F.line` has dimension `1`. -/
@[simp] theorem finrank_quotient (F : ParabolicFlag K V) : Module.finrank K (V ⧸ F.line) = 1 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by linarith [F.finrank_ambient])
  have hsum := Submodule.finrank_quotient_add_finrank F.line
  rw [F.finrank_line, F.finrank_ambient] at hsum
  omega

/-- Sum of the two parabolic weights `weight₁ + weight₂` at a flag. -/
@[expose] def weightSum (F : ParabolicFlag K V) : ℝ := F.weight₁ + F.weight₂

/-- Definitional unfolding of `ParabolicFlag.weightSum`. -/
theorem weightSum_def (F : ParabolicFlag K V) : F.weightSum = F.weight₁ + F.weight₂ := rfl

/-- The parabolic weight sum `weight₁ + weight₂` is strictly positive. -/
theorem weightSum_pos (F : ParabolicFlag K V) : 0 < F.weightSum := by
  rw [weightSum_def]; linarith [F.weight₁_nonneg, F.weight₁_lt_weight₂]

/-- Transport a `ParabolicFlag` along a `K`-linear equivalence `e : V ≃ₗ[K] V'`. -/
@[expose] def map {V' : Type*} [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V')
    (F : ParabolicFlag K V) : ParabolicFlag K V' :=
  ⟨F.line.map (e : V →ₗ[K] V'), (e.submoduleMap F.line).finrank_eq.symm.trans F.finrank_line,
    e.finrank_eq.symm.trans F.finrank_ambient, F.weight₁, F.weight₂, F.weight₁_nonneg,
    F.weight₁_lt_weight₂, F.weight₂_lt_one⟩

/-- The transported parabolic line `(F.map e).line` is `F.line.map e`. -/
@[simp, grind =] theorem map_line {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) : (F.map e).line = F.line.map (e : V →ₗ[K] V') := rfl

/-- Transport preserves the smaller parabolic weight `weight₁`. -/
@[simp, grind =] theorem map_weight₁ {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) : (F.map e).weight₁ = F.weight₁ := rfl

/-- Transport preserves the larger parabolic weight `weight₂`. -/
@[simp, grind =] theorem map_weight₂ {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) : (F.map e).weight₂ = F.weight₂ := rfl

/-- Transport preserves the weight sum `weightSum`. -/
@[simp, grind =] theorem map_weightSum {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) : (F.map e).weightSum = F.weightSum := rfl

/-- Transporting a parabolic flag along the identity linear equivalence leaves it unchanged. -/
@[simp, grind =] theorem map_refl (F : ParabolicFlag K V) :
    F.map (LinearEquiv.refl K V) = F := by ext <;> simp

/-- Functoriality of `ParabolicFlag.map` under composition of linear equivalences. -/
theorem map_trans {V' V'' : Type*} [AddCommGroup V'] [Module K V']
    [AddCommGroup V''] [Module K V''] (e₁ : V ≃ₗ[K] V') (e₂ : V' ≃ₗ[K] V'')
    (F : ParabolicFlag K V) : F.map (e₁.trans e₂) = (F.map e₁).map e₂ :=
  ext (Submodule.ext fun _ ↦ by simp) rfl rfl

/-- Transporting by `e` and then `e.symm` recovers the original parabolic flag. -/
@[simp, grind =] theorem map_symm_map {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) : (F.map e).map e.symm = F := by
  rw [← map_trans, LinearEquiv.self_trans_symm, map_refl]

/-- Induced Mehta--Seshadri parabolic weight of a subspace `L ≤ V` at a parabolic flag `F`:
`F.weight₂` when `L ⊓ F.line ≠ ⊥`, and `F.weight₁` when `L ⊓ F.line = ⊥`. -/
@[expose] noncomputable def inducedWeight (F : ParabolicFlag K V) (L : Submodule K V) : ℝ :=
  @ite ℝ (L ⊓ F.line ≠ ⊥) (Classical.propDecidable _) F.weight₂ F.weight₁

/-- Definitional unfolding of `ParabolicFlag.inducedWeight`. -/
theorem inducedWeight_def (F : ParabolicFlag K V) (L : Submodule K V) : F.inducedWeight L =
    @ite ℝ (L ⊓ F.line ≠ ⊥) (Classical.propDecidable _) F.weight₂ F.weight₁ := rfl

/-- Conditional formula for `ParabolicFlag.inducedWeight` under `[Decidable (L ⊓ F.line ≠ ⊥)]`. -/
theorem inducedWeight_eq_ite (F : ParabolicFlag K V) (L : Submodule K V)
    [Decidable (L ⊓ F.line ≠ ⊥)] :
    F.inducedWeight L = if L ⊓ F.line ≠ ⊥ then F.weight₂ else F.weight₁ := by
  rw [inducedWeight_def]; congr

/-- The induced weight on the parabolic line `F.line` itself is `F.weight₂`. -/
@[simp, grind =] theorem inducedWeight_line (F : ParabolicFlag K V) :
    F.inducedWeight F.line = F.weight₂ := by
  classical rw [inducedWeight_eq_ite]; simp [F.line_ne_bot]

/-- The induced weight on the zero subspace `⊥` is `F.weight₁`. -/
@[simp, grind =] theorem inducedWeight_bot (F : ParabolicFlag K V) :
    F.inducedWeight ⊥ = F.weight₁ := by classical rw [inducedWeight_eq_ite]; simp

/-- When `L ⊓ F.line ≠ ⊥`, the induced parabolic weight of `L` equals `F.weight₂`. -/
theorem inducedWeight_of_inf_ne_bot {F : ParabolicFlag K V} {L : Submodule K V}
    (h : L ⊓ F.line ≠ ⊥) : F.inducedWeight L = F.weight₂ := by
  classical rw [inducedWeight_eq_ite]; simp [h]

/-- When `L ⊓ F.line = ⊥`, the induced parabolic weight of `L` equals `F.weight₁`. -/
theorem inducedWeight_of_inf_eq_bot {F : ParabolicFlag K V} {L : Submodule K V}
    (h : L ⊓ F.line = ⊥) : F.inducedWeight L = F.weight₁ := by
  classical rw [inducedWeight_eq_ite]; simp [h]

/-- Lower bound `F.weight₁ ≤ F.inducedWeight L` for every subspace `L ≤ V`. -/
theorem weight₁_le_inducedWeight (F : ParabolicFlag K V) (L : Submodule K V) :
    F.weight₁ ≤ F.inducedWeight L := by
  classical rw [inducedWeight_eq_ite]; split_ifs; exacts [F.weight₁_lt_weight₂.le, le_rfl]

/-- Nonnegativity `0 ≤ F.inducedWeight L` for every subspace `L ≤ V`. -/
theorem inducedWeight_nonneg (F : ParabolicFlag K V) (L : Submodule K V) :
    0 ≤ F.inducedWeight L := F.weight₁_nonneg.trans (F.weight₁_le_inducedWeight L)

/-- Upper bound `F.inducedWeight L ≤ F.weight₂` for every subspace `L ≤ V`. -/
theorem inducedWeight_le_weight₂ (F : ParabolicFlag K V) (L : Submodule K V) :
    F.inducedWeight L ≤ F.weight₂ := by
  classical rw [inducedWeight_eq_ite]; split_ifs; exacts [le_rfl, F.weight₁_lt_weight₂.le]

/-- For any `1`-dimensional subspace `L ≤ V`, `L ⊓ F.line ≠ ⊥` if and only if `L = F.line`. -/
theorem inf_line_ne_bot_iff_eq (F : ParabolicFlag K V) {L : Submodule K V}
    (hL : Module.finrank K L = 1) : L ⊓ F.line ≠ ⊥ ↔ L = F.line := by
  refine ⟨fun hne ↦ ?_, fun h ↦ by rw [h, inf_idem]; exact F.line_ne_bot⟩
  obtain ⟨x, ⟨hxL, hxF⟩, hx0⟩ := (L ⊓ F.line).ne_bot_iff.mp hne
  exact (eq_span_singleton_of_mem_of_finrank_eq_one hL hxL hx0).trans
    (eq_span_singleton_of_mem_of_finrank_eq_one F.finrank_line hxF hx0).symm

/-- For any `1`-dimensional subspace `L ≤ V`, `F.inducedWeight L` equals `F.weight₂` if
`L = F.line` and `F.weight₁` otherwise. -/
theorem inducedWeight_eq_ite_of_finrank_eq_one (F : ParabolicFlag K V) {L : Submodule K V}
    (hL : Module.finrank K L = 1) [Decidable (L = F.line)] :
    F.inducedWeight L = if L = F.line then F.weight₂ else F.weight₁ := by
  by_cases h : L = F.line
  · simp [h]
  · simp [h, F.inducedWeight_of_inf_eq_bot (not_not.mp ((F.inf_line_ne_bot_iff_eq hL).not.mpr h))]

/-- A `1`-dimensional subspace `L ≠ F.line` receives the smaller parabolic weight `F.weight₁`. -/
theorem inducedWeight_of_ne_line {F : ParabolicFlag K V} {L : Submodule K V}
    (hL : Module.finrank K L = 1) (hne : L ≠ F.line) : F.inducedWeight L = F.weight₁ := by
  classical rw [F.inducedWeight_eq_ite_of_finrank_eq_one hL]; simp [hne]

/-- Induced parabolic weight is invariant under transporting both the flag and subspace by `e`. -/
@[simp, grind =] theorem map_inducedWeight {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : ParabolicFlag K V) (L : Submodule K V) :
    (F.map e).inducedWeight (L.map (e : V →ₗ[K] V')) = F.inducedWeight L := by
  classical rw [inducedWeight_eq_ite, inducedWeight_eq_ite, map_line,
    ← Submodule.map_inf _ e.injective]
  have hbot : (L ⊓ F.line).map (e : V →ₗ[K] V') = ⊥ ↔ L ⊓ F.line = ⊥ :=
    ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ e.injective
      (by simpa using (Submodule.eq_bot_iff _).mp h (e x) ⟨x, hx, rfl⟩), fun h ↦ by simp [h]⟩
  simp [hbot]

end ParabolicFlag

/-- Fiberwise datum of a rank-`1` subbundle of algebraic degree `deg` inside a rank-`2` bundle
with fibers `V p` over `p : P`: degree `deg` and a `1`-dimensional line `line p ≤ V p`. -/
structure RankTwoParabolicSubbundle (K : Type*) [DivisionRing K] (P : Type*)
    (V : P → Type*) [∀ p, AddCommGroup (V p)] [∀ p, Module K (V p)] where
  /-- Algebraic degree of the rank-`1` subbundle. -/
  deg : ℤ
  /-- Fiberwise `1`-dimensional subspace of `V p` at each marked point `p : P`. -/
  line : ∀ p : P, Submodule K (V p)
  /-- Dimension `1` invariant for `line p` at each marked point `p : P`. -/
  finrank_line : ∀ p : P, Module.finrank K (line p) = 1

namespace RankTwoParabolicSubbundle
variable {K P : Type*} [DivisionRing K] {V : P → Type*}
  [∀ p, AddCommGroup (V p)] [∀ p, Module K (V p)]

/-- Extensionality for `RankTwoParabolicSubbundle` by `deg` and fiberwise `line`. -/
@[ext] theorem ext {S₁ S₂ : RankTwoParabolicSubbundle K P V} (hdeg : S₁.deg = S₂.deg)
    (hline : ∀ p : P, S₁.line p = S₂.line p) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact ⟨hdeg, funext hline⟩

end RankTwoParabolicSubbundle

/-- A parabolic structure on a rank-`2` vector bundle of degree `deg` over a finite parabolic
divisor `D`, attaching a `ParabolicFlag K (E p)` to each divisor point `p : D`. -/
structure RankTwoParabolicStructure (K : Type*) [Field K] (D : Type*) [Fintype D]
    (E : D → Type*) [∀ p, AddCommGroup (E p)] [∀ p, Module K (E p)] where
  /-- Algebraic degree of the underlying rank-`2` vector bundle. -/
  deg : ℤ
  /-- Parabolic flag and weights at each divisor point `p : D`. -/
  flag : ∀ p : D, ParabolicFlag K (E p)

namespace RankTwoParabolicStructure
variable {K D : Type*} [Field K] [Fintype D] {E : D → Type*}
  [∀ p, AddCommGroup (E p)] [∀ p, Module K (E p)]

/-- Extensionality for `RankTwoParabolicStructure` by `deg` and fiberwise `flag`. -/
@[ext] theorem ext {P₁ P₂ : RankTwoParabolicStructure K D E} (hdeg : P₁.deg = P₂.deg)
    (hflag : ∀ p : D, P₁.flag p = P₂.flag p) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; exact ⟨hdeg, funext hflag⟩

/-- Parabolic degree `deg + ∑ p, (weight₁ p + weight₂ p)` of a rank-`2` parabolic bundle. -/
@[expose] def parabolicDegree (P : RankTwoParabolicStructure K D E) : ℝ :=
  (P.deg : ℝ) + ∑ p : D, (P.flag p).weightSum

/-- Definitional unfolding of `RankTwoParabolicStructure.parabolicDegree`. -/
theorem parabolicDegree_def (P : RankTwoParabolicStructure K D E) :
    P.parabolicDegree = (P.deg : ℝ) + ∑ p : D, (P.flag p).weightSum := rfl

/-- Parabolic slope `parabolicDegree / 2` of a rank-`2` parabolic bundle. -/
@[expose] noncomputable def parabolicSlope (P : RankTwoParabolicStructure K D E) : ℝ :=
  P.parabolicDegree / 2

/-- Definitional unfolding of `RankTwoParabolicStructure.parabolicSlope`. -/
theorem parabolicSlope_def (P : RankTwoParabolicStructure K D E) :
    P.parabolicSlope = P.parabolicDegree / 2 := rfl

/-- The parabolic slope vanishes if and only if the parabolic degree vanishes. -/
@[simp] theorem parabolicSlope_eq_zero_iff (P : RankTwoParabolicStructure K D E) :
    P.parabolicSlope = 0 ↔ P.parabolicDegree = 0 := by
  rw [parabolicSlope_def]; constructor <;> intro h <;> linarith

/-- Parabolic degree formula when every divisor point carries constant weights `(w₁, w₂)`. -/
theorem parabolicDegree_of_const_weights (P : RankTwoParabolicStructure K D E)
    (w₁ w₂ : ℝ) (hw₁ : ∀ p : D, (P.flag p).weight₁ = w₁) (hw₂ : ∀ p : D, (P.flag p).weight₂ = w₂) :
    P.parabolicDegree = (P.deg : ℝ) + (Fintype.card D : ℝ) * (w₁ + w₂) := by
  rw [parabolicDegree_def]
  have hpt : ∀ p : D, (P.flag p).weightSum = w₁ + w₂ := fun p ↦ by
    rw [ParabolicFlag.weightSum_def, hw₁ p, hw₂ p]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Parabolic slope formula when every divisor point carries constant weights `(w₁, w₂)`. -/
theorem parabolicSlope_of_const_weights (P : RankTwoParabolicStructure K D E)
    (w₁ w₂ : ℝ) (hw₁ : ∀ p : D, (P.flag p).weight₁ = w₁) (hw₂ : ∀ p : D, (P.flag p).weight₂ = w₂) :
    P.parabolicSlope = ((P.deg : ℝ) + (Fintype.card D : ℝ) * (w₁ + w₂)) / 2 := by
  rw [parabolicSlope_def, parabolicDegree_of_const_weights P w₁ w₂ hw₁ hw₂]

/-- **Hyperelliptic orbifold zero-parabolic-degree theorem**: over `2g + 2` Weierstrass points
with constant orbifold weights `(0, 1 / 2)` and underlying degree `-(g + 1)`, the parabolic degree
vanishes. -/
theorem parabolicDegree_hyperelliptic_eq_zero (P : RankTwoParabolicStructure K D E) (g : ℕ)
    (hcard : Fintype.card D = 2 * g + 2) (hdeg : P.deg = -(g + 1 : ℤ))
    (hw : ∀ p : D, (P.flag p).weight₁ = 0 ∧ (P.flag p).weight₂ = 1 / 2) :
    P.parabolicDegree = 0 := by
  rw [parabolicDegree_of_const_weights P 0 (1 / 2) (fun p ↦ (hw p).1) (fun p ↦ (hw p).2),
    hdeg, hcard]; push_cast; ring

/-- Over `2g + 2` Weierstrass points with weights `(0, 1 / 2)` and degree `-(g + 1)`, the
parabolic slope vanishes. -/
theorem parabolicSlope_hyperelliptic_eq_zero (P : RankTwoParabolicStructure K D E) (g : ℕ)
    (hcard : Fintype.card D = 2 * g + 2) (hdeg : P.deg = -(g + 1 : ℤ))
    (hw : ∀ p : D, (P.flag p).weight₁ = 0 ∧ (P.flag p).weight₂ = 1 / 2) :
    P.parabolicSlope = 0 :=
  (parabolicSlope_eq_zero_iff P).mpr (parabolicDegree_hyperelliptic_eq_zero P g hcard hdeg hw)

/-- Induced Mehta--Seshadri parabolic degree `S.deg + ∑ p, (P.flag p).inducedWeight (S.line p)`
of a rank-`1` subbundle `S`. -/
@[expose] noncomputable def subbundleParabolicDegree (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) : ℝ :=
  (S.deg : ℝ) + ∑ p : D, (P.flag p).inducedWeight (S.line p)

/-- Definitional unfolding of `RankTwoParabolicStructure.subbundleParabolicDegree`. -/
theorem subbundleParabolicDegree_def (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) :
    P.subbundleParabolicDegree S = (S.deg : ℝ) + ∑ p : D, (P.flag p).inducedWeight (S.line p) := rfl

/-- Lower bound on `subbundleParabolicDegree`: every marked point contributes at least `weight₁`. -/
theorem deg_add_sum_weight₁_le_subbundleParabolicDegree (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) :
    (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₁ ≤ P.subbundleParabolicDegree S := by
  rw [subbundleParabolicDegree_def]; gcongr with p; exact (P.flag p).weight₁_le_inducedWeight _

/-- Because parabolic weights are nonnegative, `S.deg ≤ P.subbundleParabolicDegree S`. -/
theorem deg_le_subbundleParabolicDegree (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) : (S.deg : ℝ) ≤ P.subbundleParabolicDegree S := by
  refine le_trans ?_ (P.deg_add_sum_weight₁_le_subbundleParabolicDegree S)
  linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ (P.flag p).weight₁_nonneg]

/-- Upper bound on `subbundleParabolicDegree`: every marked point contributes at most `weight₂`. -/
theorem subbundleParabolicDegree_le_deg_add_sum_weight₂ (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) :
    P.subbundleParabolicDegree S ≤ (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₂ := by
  rw [subbundleParabolicDegree_def]; gcongr with p; exact (P.flag p).inducedWeight_le_weight₂ _

/-- When `S.line p ≠ (P.flag p).line` for all `p : D`, `subbundleParabolicDegree` equals
`S.deg + ∑ p, (P.flag p).weight₁`. -/
theorem subbundleParabolicDegree_of_forall_ne (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) (hne : ∀ p : D, S.line p ≠ (P.flag p).line) :
    P.subbundleParabolicDegree S = (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₁ := by
  rw [subbundleParabolicDegree_def]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦
    (P.flag p).inducedWeight_of_ne_line (S.finrank_line p) (hne p)

/-- If `S.line p₀ = (P.flag p₀).line` at `p₀ : D`, then
`S.deg + (P.flag p₀).weight₂ ≤ P.subbundleParabolicDegree S`. -/
theorem deg_add_weight₂_le_subbundleParabolicDegree_of_eq (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) {p₀ : D} (hp₀ : S.line p₀ = (P.flag p₀).line) :
    (S.deg : ℝ) + (P.flag p₀).weight₂ ≤ P.subbundleParabolicDegree S := by
  classical
  rw [subbundleParabolicDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
    hp₀, ParabolicFlag.inducedWeight_line]
  linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ.erase p₀) ↦
    (P.flag p).inducedWeight_nonneg (S.line p)]

/-- Induced parabolic degree formula when every marked point carries constant weights `(w₁, w₂)`,
evaluated in terms of `(Finset.univ.filter fun p ↦ S.line p = (P.flag p).line).card`. -/
theorem subbundleParabolicDegree_of_const_weights (P : RankTwoParabolicStructure K D E)
    (S : RankTwoParabolicSubbundle K D E) (w₁ w₂ : ℝ)
    (hw₁ : ∀ p : D, (P.flag p).weight₁ = w₁) (hw₂ : ∀ p : D, (P.flag p).weight₂ = w₂)
    [DecidablePred fun p : D ↦ S.line p = (P.flag p).line] :
    P.subbundleParabolicDegree S = (S.deg : ℝ) + (Fintype.card D : ℝ) * w₁ +
      ((Finset.univ.filter fun p : D ↦ S.line p = (P.flag p).line).card : ℝ) * (w₂ - w₁) := by
  rw [subbundleParabolicDegree_def]
  have hpt : ∀ p : D, (P.flag p).inducedWeight (S.line p) =
      w₁ + if S.line p = (P.flag p).line then w₂ - w₁ else 0 := fun p ↦ by
    rw [(P.flag p).inducedWeight_eq_ite_of_finrank_eq_one (S.finrank_line p), hw₁ p, hw₂ p]
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, add_assoc]

/-- Mehta--Seshadri parabolic semistability of `P` with respect to an admissible family `𝒜` of
rank-`1` subbundles: every `S ∈ 𝒜` satisfies `P.subbundleParabolicDegree S ≤ P.parabolicSlope`. -/
@[expose] def IsParabolicSemistable (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) : Prop :=
  ∀ S ∈ 𝒜, P.subbundleParabolicDegree S ≤ P.parabolicSlope

/-- Definitional unfolding of `RankTwoParabolicStructure.IsParabolicSemistable`. -/
theorem isParabolicSemistable_def (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) :
    P.IsParabolicSemistable 𝒜 = (∀ S ∈ 𝒜, P.subbundleParabolicDegree S ≤ P.parabolicSlope) := rfl

/-- Characterization of `RankTwoParabolicStructure.IsParabolicSemistable`. -/
@[grind =] theorem isParabolicSemistable_iff (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) :
    P.IsParabolicSemistable 𝒜 ↔ ∀ S ∈ 𝒜, P.subbundleParabolicDegree S ≤ P.parabolicSlope := Iff.rfl

/-- Every parabolic structure is semistable with respect to the empty family `∅`. -/
@[simp] theorem isParabolicSemistable_empty (P : RankTwoParabolicStructure K D E) :
    P.IsParabolicSemistable ∅ := fun _ hS ↦ False.elim hS

/-- Monotonicity of `IsParabolicSemistable` under shrinking the subbundle family. -/
theorem IsParabolicSemistable.mono {P : RankTwoParabolicStructure K D E}
    {𝒜₁ 𝒜₂ : Set (RankTwoParabolicSubbundle K D E)} (h : P.IsParabolicSemistable 𝒜₂)
    (hsub : 𝒜₁ ⊆ 𝒜₂) : P.IsParabolicSemistable 𝒜₁ := fun S hS ↦ h S (hsub hS)

/-- Mehta--Seshadri parabolic stability of `P` with respect to an admissible family `𝒜` of
rank-`1` subbundles: every `S ∈ 𝒜` satisfies `P.subbundleParabolicDegree S < P.parabolicSlope`. -/
@[expose] def IsParabolicStable (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) : Prop :=
  ∀ S ∈ 𝒜, P.subbundleParabolicDegree S < P.parabolicSlope

/-- Definitional unfolding of `RankTwoParabolicStructure.IsParabolicStable`. -/
theorem isParabolicStable_def (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) :
    P.IsParabolicStable 𝒜 = (∀ S ∈ 𝒜, P.subbundleParabolicDegree S < P.parabolicSlope) := rfl

/-- Characterization of `RankTwoParabolicStructure.IsParabolicStable`. -/
@[grind =] theorem isParabolicStable_iff (P : RankTwoParabolicStructure K D E)
    (𝒜 : Set (RankTwoParabolicSubbundle K D E)) :
    P.IsParabolicStable 𝒜 ↔ ∀ S ∈ 𝒜, P.subbundleParabolicDegree S < P.parabolicSlope := Iff.rfl

/-- Every parabolic structure is vacuously stable with respect to the empty family `∅`. -/
@[simp] theorem isParabolicStable_empty (P : RankTwoParabolicStructure K D E) :
    P.IsParabolicStable ∅ := fun _ hS ↦ False.elim hS

/-- Monotonicity of `IsParabolicStable` under shrinking the subbundle family. -/
theorem IsParabolicStable.mono {P : RankTwoParabolicStructure K D E}
    {𝒜₁ 𝒜₂ : Set (RankTwoParabolicSubbundle K D E)} (h : P.IsParabolicStable 𝒜₂)
    (hsub : 𝒜₁ ⊆ 𝒜₂) : P.IsParabolicStable 𝒜₁ := fun S hS ↦ h S (hsub hS)

/-- Every parabolic stable rank-`2` bundle is parabolic semistable. -/
theorem IsParabolicStable.isParabolicSemistable {P : RankTwoParabolicStructure K D E}
    {𝒜 : Set (RankTwoParabolicSubbundle K D E)} (h : P.IsParabolicStable 𝒜) :
    P.IsParabolicSemistable 𝒜 := fun S hS ↦ (h S hS).le

/-- **Destabilizing lower-bound criterion**: if an admissible subbundle `S ∈ 𝒜` satisfies
`P.parabolicSlope < S.deg + ∑ p, (P.flag p).weight₁`, then `¬ P.IsParabolicSemistable 𝒜`. -/
theorem not_isParabolicSemistable_of_lt_deg_add_sum_weight₁
    {P : RankTwoParabolicStructure K D E} {𝒜 : Set (RankTwoParabolicSubbundle K D E)}
    {S : RankTwoParabolicSubbundle K D E} (hS : S ∈ 𝒜)
    (hlt : P.parabolicSlope < (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₁) :
    ¬ P.IsParabolicSemistable 𝒜 :=
  fun hss ↦ by linarith [hss S hS, P.deg_add_sum_weight₁_le_subbundleParabolicDegree S]

/-- When `P.parabolicSlope ≤ 0`, any admissible subbundle `S ∈ 𝒜` of strictly positive algebraic
degree (`0 < S.deg`) destabilizes `P`. -/
theorem not_isParabolicSemistable_of_deg_pos
    {P : RankTwoParabolicStructure K D E} {𝒜 : Set (RankTwoParabolicSubbundle K D E)}
    {S : RankTwoParabolicSubbundle K D E} (hS : S ∈ 𝒜)
    (hμ : P.parabolicSlope ≤ 0) (hdeg : 0 < S.deg) : ¬ P.IsParabolicSemistable 𝒜 := by
  refine P.not_isParabolicSemistable_of_lt_deg_add_sum_weight₁ hS ?_
  linarith [Int.cast_pos (R := ℝ).mpr hdeg,
    Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ (P.flag p).weight₁_nonneg]

/-- If `S ∈ 𝒜` coincides with the parabolic flag at `p₀ : D` and
`P.parabolicSlope < S.deg + (P.flag p₀).weight₂`, then `¬ P.IsParabolicSemistable 𝒜`. -/
theorem not_isParabolicSemistable_of_lt_deg_add_weight₂
    {P : RankTwoParabolicStructure K D E} {𝒜 : Set (RankTwoParabolicSubbundle K D E)}
    {S : RankTwoParabolicSubbundle K D E} (hS : S ∈ 𝒜) {p₀ : D}
    (hp₀ : S.line p₀ = (P.flag p₀).line)
    (hlt : P.parabolicSlope < (S.deg : ℝ) + (P.flag p₀).weight₂) : ¬ P.IsParabolicSemistable 𝒜 :=
  fun hss ↦ by linarith [hss S hS, P.deg_add_weight₂_le_subbundleParabolicDegree_of_eq S hp₀]

/-- **Sufficient bound criterion for parabolic semistability**: if `P.parabolicSlope = μ` and
every `S ∈ 𝒜` either satisfies `S.deg + ∑ p, (P.flag p).weight₂ ≤ μ` or avoids every parabolic
flag while satisfying `S.deg + ∑ p, (P.flag p).weight₁ ≤ μ`, then `P.IsParabolicSemistable 𝒜`. -/
theorem isParabolicSemistable_of_bound {P : RankTwoParabolicStructure K D E}
    {𝒜 : Set (RankTwoParabolicSubbundle K D E)} {μ : ℝ} (hμ : P.parabolicSlope = μ)
    (hbound : ∀ S ∈ 𝒜, (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₂ ≤ μ ∨
      ((S.deg : ℝ) + ∑ p : D, (P.flag p).weight₁ ≤ μ ∧ ∀ p : D, S.line p ≠ (P.flag p).line)) :
    P.IsParabolicSemistable 𝒜 := fun S hS ↦ by
  rw [hμ]; rcases hbound S hS with hw₂ | ⟨hw₁, hne⟩
  · exact (P.subbundleParabolicDegree_le_deg_add_sum_weight₂ S).trans hw₂
  · rwa [P.subbundleParabolicDegree_of_forall_ne S hne]

/-- **Sufficient bound criterion for parabolic stability**: if `P.parabolicSlope = μ` and every
`S ∈ 𝒜` either satisfies `S.deg + ∑ p, (P.flag p).weight₂ < μ` or avoids every parabolic flag
while satisfying `S.deg + ∑ p, (P.flag p).weight₁ < μ`, then `P.IsParabolicStable 𝒜`. -/
theorem isParabolicStable_of_bound {P : RankTwoParabolicStructure K D E}
    {𝒜 : Set (RankTwoParabolicSubbundle K D E)} {μ : ℝ} (hμ : P.parabolicSlope = μ)
    (hbound : ∀ S ∈ 𝒜, (S.deg : ℝ) + ∑ p : D, (P.flag p).weight₂ < μ ∨
      ((S.deg : ℝ) + ∑ p : D, (P.flag p).weight₁ < μ ∧ ∀ p : D, S.line p ≠ (P.flag p).line)) :
    P.IsParabolicStable 𝒜 := fun S hS ↦ by
  rw [hμ]; rcases hbound S hS with hw₂ | ⟨hw₁, hne⟩
  · exact (P.subbundleParabolicDegree_le_deg_add_sum_weight₂ S).trans_lt hw₂
  · rwa [P.subbundleParabolicDegree_of_forall_ne S hne]

end RankTwoParabolicStructure
end ParabolicStructures

section StronglyParabolicRes

section General
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An endomorphism `R : Module.End K V` is strongly parabolic with respect to a subspace
`F : Submodule K V` if `R` maps `V` into `F` and annihilates `F`. -/
@[expose] def IsStronglyParabolicRes (F : Submodule K V) (R : Module.End K V) : Prop :=
  LinearMap.range R ≤ F ∧ F ≤ LinearMap.ker R

/-- Definitional unfolding of `IsStronglyParabolicRes`. -/
theorem isStronglyParabolicRes_def (F : Submodule K V) (R : Module.End K V) :
    IsStronglyParabolicRes F R = (LinearMap.range R ≤ F ∧ F ≤ LinearMap.ker R) := rfl

/-- Characterization of `IsStronglyParabolicRes`. -/
@[grind =] theorem isStronglyParabolicRes_iff (F : Submodule K V) (R : Module.End K V) :
    IsStronglyParabolicRes F R ↔ LinearMap.range R ≤ F ∧ F ≤ LinearMap.ker R := Iff.rfl

/-- Pointwise characterization of `IsStronglyParabolicRes`. -/
theorem isStronglyParabolicRes_iff_forall (F : Submodule K V) (R : Module.End K V) :
    IsStronglyParabolicRes F R ↔ (∀ v : V, R v ∈ F) ∧ (∀ v ∈ F, R v = 0) := by
  rw [isStronglyParabolicRes_iff]
  refine ⟨fun ⟨hr, hk⟩ ↦ ⟨fun v ↦ hr (LinearMap.mem_range_self R v), fun v hv ↦ hk hv⟩, ?_⟩
  rintro ⟨hr, hk⟩; exact ⟨by rintro _ ⟨v, rfl⟩; exact hr v, fun v hv ↦ hk v hv⟩

/-- The zero endomorphism is strongly parabolic with respect to every subspace `F`. -/
@[simp] theorem isStronglyParabolicRes_zero (F : Submodule K V) :
    IsStronglyParabolicRes F (0 : Module.End K V) := by simp [isStronglyParabolicRes_iff]

/-- Any strongly parabolic residue is square-zero (`R ^ 2 = 0`). -/
theorem IsStronglyParabolicRes.sq_eq_zero {F : Submodule K V} {R : Module.End K V}
    (hR : IsStronglyParabolicRes F R) : R ^ 2 = 0 := by
  rw [isStronglyParabolicRes_iff_forall] at hR
  ext v; simp only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply]
  exact hR.2 (R v) (hR.1 v)

/-- Two strongly parabolic residues for the same subspace `F` have zero composition. -/
theorem IsStronglyParabolicRes.comp_eq_zero {F : Submodule K V} {R₁ R₂ : Module.End K V}
    (h₁ : IsStronglyParabolicRes F R₁) (h₂ : IsStronglyParabolicRes F R₂) : R₁ ∘ₗ R₂ = 0 := by
  rw [isStronglyParabolicRes_iff_forall] at h₁ h₂; ext v; exact h₁.2 (R₂ v) (h₂.1 v)

/-- Conjugation by `e : V ≃ₗ[K] V'` preserves and reflects `IsStronglyParabolicRes`. -/
@[simp, grind =] theorem IsStronglyParabolicRes.conj {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : Submodule K V) (R : Module.End K V) :
    IsStronglyParabolicRes (F.map (e : V →ₗ[K] V')) (e.conj R) ↔ IsStronglyParabolicRes F R := by
  simp only [isStronglyParabolicRes_iff_forall, LinearEquiv.conj_apply_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun w ↦ ⟨R (e.symm w), h₁ (e.symm w), rfl⟩, fun w ⟨v, hv, hvw⟩ ↦ ?_⟩⟩
  · rcases h₁ (e v) with ⟨w, hw, hew⟩
    exact e.injective (by simpa [e.symm_apply_apply] using hew) ▸ hw
  · have hv' := h₂ (e v) ⟨v, hv, rfl⟩
    rw [e.symm_apply_apply] at hv'; exact e.injective (hv'.trans e.map_zero.symm)
  · subst hvw; change e (R (e.symm (e v))) = 0; rw [e.symm_apply_apply, h₂ v hv, e.map_zero]

/-- Every strongly parabolic residue on a vector space over a field has trace zero. -/
theorem IsStronglyParabolicRes.trace_eq_zero {F : Submodule K V} {R : Module.End K V}
    (hR : IsStronglyParabolicRes F R) : LinearMap.trace K V R = 0 :=
  isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, hR.sq_eq_zero⟩)

/-- Every strongly parabolic residue on a nontrivial finite-dimensional vector space over a field
has determinant zero. -/
theorem IsStronglyParabolicRes.det_eq_zero [Module.Finite K V] [Nontrivial V]
    {F : Submodule K V} {R : Module.End K V} (hR : IsStronglyParabolicRes F R) :
    LinearMap.det R = 0 := by
  refine sq_eq_zero_iff.mp ?_
  rw [← map_pow, hR.sq_eq_zero, LinearMap.det_zero, zero_pow Module.finrank_pos.ne']

end General

section MatrixFinTwo
variable {K : Type*} [Field K]

/-- A `2 × 2` matrix `M` is strongly parabolic with respect to `span {v}` if `Matrix.toLin' M`
is strongly parabolic for `Submodule.span K {v}`. -/
@[expose] def IsStronglyParabolicMat (v : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  IsStronglyParabolicRes (Submodule.span K {v}) (Matrix.toLin' M)

/-- Definitional unfolding of `IsStronglyParabolicMat`. -/
theorem isStronglyParabolicMat_def (v : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K) :
    IsStronglyParabolicMat v M =
      IsStronglyParabolicRes (Submodule.span K {v}) (Matrix.toLin' M) := rfl

/-- Characterization of `IsStronglyParabolicMat` via `Matrix.toLin'`. -/
@[simp, grind =] theorem isStronglyParabolicMat_iff (v : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K) :
    IsStronglyParabolicMat v M ↔
      IsStronglyParabolicRes (Submodule.span K {v}) (Matrix.toLin' M) := Iff.rfl

/-- Concrete characterization of strongly parabolic `2 × 2` matrices: `M` is strongly parabolic
for `span {v}` if and only if `M *ᵥ v = 0` and every column of `M` lies in `span {v}`. -/
theorem isStronglyParabolicMat_iff_mulVec_and_col (v : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K) :
    IsStronglyParabolicMat v M ↔ M.mulVec v = 0 ∧ ∀ j : Fin 2, M.col j ∈ Submodule.span K {v} := by
  rw [isStronglyParabolicMat_iff, isStronglyParabolicRes_iff_forall]
  refine ⟨fun ⟨hr, hk⟩ ↦ ⟨by simpa [Matrix.toLin'_apply] using hk v (Submodule.subset_span rfl),
    fun j ↦ by simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one] using hr (Pi.single j 1)⟩, ?_⟩
  rintro ⟨hmul, hcol⟩; refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · have hwsum : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    rw [hwsum, map_add, map_smul, map_smul, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hcol 0)) (Submodule.smul_mem _ _ (hcol 1))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, Matrix.toLin'_apply, hmul, smul_zero]

/-- A strongly parabolic `2 × 2` matrix is square-zero (`M ^ 2 = 0`). -/
theorem IsStronglyParabolicMat.sq_eq_zero {v : Fin 2 → K} {M : Matrix (Fin 2) (Fin 2) K}
    (hM : IsStronglyParabolicMat v M) : M ^ 2 = 0 := by
  apply Matrix.toLin'.injective
  rw [pow_two, Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ← pow_two, map_zero]
  exact IsStronglyParabolicRes.sq_eq_zero hM

/-- A strongly parabolic `2 × 2` matrix has trace zero. -/
theorem IsStronglyParabolicMat.trace_eq_zero {v : Fin 2 → K} {M : Matrix (Fin 2) (Fin 2) K}
    (hM : IsStronglyParabolicMat v M) : M.trace = 0 := by
  rw [← Matrix.trace_toLin'_eq]; exact IsStronglyParabolicRes.trace_eq_zero hM

/-- A strongly parabolic `2 × 2` matrix has determinant zero. -/
theorem IsStronglyParabolicMat.det_eq_zero {v : Fin 2 → K} {M : Matrix (Fin 2) (Fin 2) K}
    (hM : IsStronglyParabolicMat v M) : M.det = 0 := by
  rw [← LinearMap.det_toLin']; exact IsStronglyParabolicRes.det_eq_zero hM

end MatrixFinTwo

end StronglyParabolicRes

section ParabolicConnRes

section General
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An endomorphism `A : Module.End K V` is a logarithmic parabolic connection residue with
flag eigenvalue `μF` and quotient eigenvalue `μQ` if `A` acts as `μF` on `F` and `μQ` on `V / F`. -/
@[expose] def IsParabolicConnRes (F : Submodule K V) (μF μQ : K) (A : Module.End K V) : Prop :=
  (∀ v ∈ F, A v = μF • v) ∧ (∀ v : V, A v - μQ • v ∈ F)

/-- Definitional unfolding of `IsParabolicConnRes`. -/
theorem isParabolicConnRes_def (F : Submodule K V) (μF μQ : K) (A : Module.End K V) :
    IsParabolicConnRes F μF μQ A = ((∀ v ∈ F, A v = μF • v) ∧ (∀ v : V, A v - μQ • v ∈ F)) := rfl

/-- Characterization of `IsParabolicConnRes`. -/
@[grind =] theorem isParabolicConnRes_iff (F : Submodule K V) (μF μQ : K) (A : Module.End K V) :
    IsParabolicConnRes F μF μQ A ↔ (∀ v ∈ F, A v = μF • v) ∧ (∀ v : V, A v - μQ • v ∈ F) := Iff.rfl

/-- Any parabolic connection residue preserves the parabolic subspace `F`. -/
theorem IsParabolicConnRes.map_mem {F : Submodule K V} {μF μQ : K} {A : Module.End K V}
    (hA : IsParabolicConnRes F μF μQ A) {v : V} (hv : v ∈ F) : A v ∈ F :=
  hA.1 v hv ▸ F.smul_mem μF hv

/-- Conjugation by `e : V ≃ₗ[K] V'` preserves and reflects `IsParabolicConnRes`. -/
@[simp, grind =] theorem IsParabolicConnRes.conj {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') (F : Submodule K V) (μF μQ : K) (A : Module.End K V) :
    IsParabolicConnRes (F.map (e : V →ₗ[K] V')) μF μQ (e.conj A) ↔
      IsParabolicConnRes F μF μQ A := by
  simp only [isParabolicConnRes_iff, LinearEquiv.conj_apply_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun v hv ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun w ⟨v, hv, hvw⟩ ↦ ?_, fun w ↦ ?_⟩⟩
  · have hv' := h₁ (e v) ⟨v, hv, rfl⟩
    rw [e.symm_apply_apply, ← map_smul] at hv'; exact e.injective hv'
  · rcases h₂ (e v) with ⟨w, hw, hew⟩
    have heq : e w = e (A v - μQ • v) := by simpa [e.symm_apply_apply, map_sub, map_smul] using hew
    exact e.injective heq ▸ hw
  · subst hvw; change e (A (e.symm (e v))) = μF • e v; rw [e.symm_apply_apply, h₁ v hv, map_smul]
  · refine ⟨A (e.symm w) - μQ • e.symm w, h₂ (e.symm w), ?_⟩
    change e (A (e.symm w) - μQ • e.symm w) = e (A (e.symm w)) - μQ • w
    rw [map_sub, map_smul, e.apply_symm_apply]

/-- Left composition of a strongly parabolic Higgs residue by a parabolic connection residue:
`A ∘ₗ Φ = μF • Φ`. -/
theorem IsParabolicConnRes.comp_stronglyParabolic {F : Submodule K V} {μF μQ : K}
    {A Φ : Module.End K V} (hA : IsParabolicConnRes F μF μQ A)
    (hΦ : IsStronglyParabolicRes F Φ) : A ∘ₗ Φ = μF • Φ := by
  rw [isStronglyParabolicRes_iff_forall] at hΦ; ext v; exact hA.1 (Φ v) (hΦ.1 v)

/-- Right composition of a strongly parabolic Higgs residue with a parabolic connection residue:
`Φ ∘ₗ A = μQ • Φ`. -/
theorem IsParabolicConnRes.stronglyParabolic_comp {F : Submodule K V} {μF μQ : K}
    {A Φ : Module.End K V} (hA : IsParabolicConnRes F μF μQ A)
    (hΦ : IsStronglyParabolicRes F Φ) : Φ ∘ₗ A = μQ • Φ := by
  rw [isStronglyParabolicRes_iff_forall] at hΦ; ext v
  have hker := hΦ.2 (A v - μQ • v) (hA.2 v); rw [map_sub, map_smul, sub_eq_zero] at hker; exact hker

/-- Commutator identity `A ∘ₗ Φ - Φ ∘ₗ A = (μF - μQ) • Φ` for connection and Higgs residues. -/
theorem IsParabolicConnRes.lie_stronglyParabolic {F : Submodule K V} {μF μQ : K}
    {A Φ : Module.End K V} (hA : IsParabolicConnRes F μF μQ A)
    (hΦ : IsStronglyParabolicRes F Φ) : A ∘ₗ Φ - Φ ∘ₗ A = (μF - μQ) • Φ := by
  rw [hA.comp_stronglyParabolic hΦ, hA.stronglyParabolic_comp hΦ, sub_smul]

/-- When `μQ = -μF`, a parabolic connection residue satisfies `A ^ 2 = (μF ^ 2) • 1`. -/
theorem IsParabolicConnRes.sq_eq_of_neg {F : Submodule K V} {μF : K} {A : Module.End K V}
    (hA : IsParabolicConnRes F μF (-μF) A) : A ^ 2 = (μF ^ 2) • 1 := by
  ext v; have hv := hA.1 _ (hA.2 v)
  rw [neg_smul, sub_neg_eq_add, map_add, map_smul, smul_add, smul_smul] at hv
  have hcancel := congrArg (· - μF • A v) hv
  rw [add_sub_cancel_right, add_comm (μF • A v), add_sub_cancel_right] at hcancel
  simpa [pow_two, mul_apply_eq_comp, one_apply_eq_self] using hcancel

private lemma exists_adapted_basis_toMatrix {F : Submodule K V} {μF μQ : K} {A : Module.End K V}
    (hA : IsParabolicConnRes F μF μQ A) (hV : Module.finrank K V = 2)
    (hF : Module.finrank K F = 1) :
    ∃ (b : Module.Basis (Fin 2) K V) (c : K),
      LinearMap.toMatrix b b A 0 0 = μF ∧ LinearMap.toMatrix b b A 0 1 = c ∧
      LinearMap.toMatrix b b A 1 0 = 0 ∧ LinearMap.toMatrix b b A 1 1 = μQ := by
  -- Step 1: Pick a nonzero generator `e₀ ∈ F` and a vector `e₁ ∉ F` to span `V`.
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e₀, he₀F, he₀⟩ := F.ne_bot_iff.mp fun hbot ↦ by
    have h0 : Module.finrank K F = 0 := by rw [hbot]; simp
    linarith
  have hF_span : F = Submodule.span K {e₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hF he₀F he₀
  have ⟨e₁, he₁F⟩ : ∃ e₁ : V, e₁ ∉ F := by
    by_contra h; push Not at h
    have hfin : Module.finrank K F = 2 := by rw [Submodule.eq_top_iff'.mpr h, finrank_top]; exact hV
    linarith
  -- Step 2: Verify linear independence of `![e₀, e₁]` and build the adapted basis `b`.
  have hli : LinearIndependent K ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • e₀ + c 1 • e₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmul : c 1 • e₁ = -(c 0 • e₀) := eq_neg_of_add_eq_zero_right hsum
      have heq : e₁ = (-((c 1)⁻¹ * c 0)) • e₀ := by
        calc e₁ = (c 1)⁻¹ • (c 1 • e₁) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (-((c 1)⁻¹ * c 0)) • e₀ := by rw [hmul, smul_neg, smul_smul, neg_smul]
      exact he₁F (heq ▸ F.smul_mem _ he₀F)
    rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right he₀
    fin_cases i <;> assumption
  have hfin_span : Module.finrank K (Submodule.span K (Set.range ![e₀, e₁])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let b : Module.Basis (Fin 2) K V :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (hfin_span.trans hV.symm)).ge
  -- Step 3: Read off the upper-triangular matrix entries of `A` in basis `b`.
  have hb0 : b 0 = e₀ := by simp [b]
  have hA0 : A (b 0) = μF • b 0 := hA.1 (b 0) (hb0 ▸ he₀F)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show A (b 1) - μQ • b 1 ∈ Submodule.span K {b 0} by rw [hb0, ← hF_span]; exact hA.2 (b 1))
  have hA1 : A (b 1) = c • b 0 + μQ • b 1 := eq_add_of_sub_eq hc.symm
  exact ⟨b, c, by simp [LinearMap.toMatrix_apply, hA0], by simp [LinearMap.toMatrix_apply, hA1],
    by simp [LinearMap.toMatrix_apply, hA0], by simp [LinearMap.toMatrix_apply, hA1]⟩

/-- On a `2`-dimensional vector space with a `1`-dimensional subspace `F`, a parabolic connection
residue with eigenvalues `(μF, μQ)` has trace `μF + μQ`. -/
theorem IsParabolicConnRes.trace_eq {F : Submodule K V} {μF μQ : K} {A : Module.End K V}
    (hA : IsParabolicConnRes F μF μQ A) (hV : Module.finrank K V = 2)
    (hF : Module.finrank K F = 1) : LinearMap.trace K V A = μF + μQ := by
  obtain ⟨b, _, h00, _, _, h11⟩ := exists_adapted_basis_toMatrix hA hV hF
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace_fin_two, h00, h11]

/-- On a `2`-dimensional vector space with a `1`-dimensional subspace `F`, a parabolic connection
residue with eigenvalues `(μF, μQ)` has determinant `μF * μQ`. -/
theorem IsParabolicConnRes.det_eq {F : Submodule K V} {μF μQ : K} {A : Module.End K V}
    (hA : IsParabolicConnRes F μF μQ A) (hV : Module.finrank K V = 2)
    (hF : Module.finrank K F = 1) : LinearMap.det A = μF * μQ := by
  obtain ⟨b, _, h00, _, h10, h11⟩ := exists_adapted_basis_toMatrix hA hV hF
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, h00, h10, h11, mul_zero, sub_zero]

end General

section ResidueAtInftyAndThreePole

/-- Residue at infinity `-∑ i, A i` of a logarithmic `1`-form on `ℙ¹` with finite poles `A i`. -/
@[expose] def residueAtInfty {K : Type*} [Ring K] {n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := -∑ i, A i

/-- Definitional unfolding of `residueAtInfty`. -/
theorem residueAtInfty_def {K : Type*} [Ring K] {n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) K) : residueAtInfty A = -∑ i, A i := rfl

/-- The sum of all finite residues and the residue at infinity is zero. -/
@[simp, grind =] theorem sum_add_residueAtInfty_eq_zero {K : Type*} [Ring K] {n : ℕ}
    {ι : Type*} [Fintype ι] (A : ι → Matrix (Fin n) (Fin n) K) :
    (∑ i, A i) + residueAtInfty A = 0 := by rw [residueAtInfty_def, add_neg_cancel]

/-- Trace of the residue at infinity equals the negated sum of the finite residue traces. -/
theorem trace_residueAtInfty {K : Type*} [Ring K] {n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) K) : (residueAtInfty A).trace = -∑ i, (A i).trace := by
  rw [residueAtInfty_def, Matrix.trace_neg, Matrix.trace_sum]

/-- For a traceless `2 × 2` matrix `M` over a field of characteristic `≠ 2`,
`M.det = -(1 / 2) * (M ^ 2).trace`. -/
theorem det_eq_neg_half_trace_sq_of_trace_eq_zero {K : Type*} [Field K] [NeZero (2 : K)]
    {M : Matrix (Fin 2) (Fin 2) K} (htr : M.trace = 0) : M.det = -(1 / 2 : K) * (M ^ 2).trace := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, pow_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, eq_neg_of_add_eq_zero_right htr]
  field_simp [NeZero.ne (2 : K)]; ring

/-- **Fuchsian logarithmic sum determinant formula**: for three traceless square-zero `2 × 2`
residues `Φ₀, Φ₁, Φₘ` at poles `0, 1, m` over a field of characteristic `≠ 2`, for `z ∉ {0, 1, m}`,
`det (z⁻¹ • Φ₀ + (z - 1)⁻¹ • Φ₁ + (z - m)⁻¹ • Φₘ)` expands in `(Φᵢ * Φⱼ).trace`. -/
theorem det_threePoleHiggs_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {Φ₀ Φ₁ Φₘ : Matrix (Fin 2) (Fin 2) K}
    (htr₀ : Φ₀.trace = 0) (htr₁ : Φ₁.trace = 0) (htrₘ : Φₘ.trace = 0)
    (hsq₀ : Φ₀ ^ 2 = 0) (hsq₁ : Φ₁ ^ 2 = 0) (hsqₘ : Φₘ ^ 2 = 0)
    {z m : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm : z ≠ m) :
    (z⁻¹ • Φ₀ + (z - 1)⁻¹ • Φ₁ + (z - m)⁻¹ • Φₘ).det =
      -((Φ₀ * Φ₁).trace / (z * (z - 1)) + (Φ₀ * Φₘ).trace / (z * (z - m)) +
        (Φ₁ * Φₘ).trace / ((z - 1) * (z - m))) := by
  -- Step 1: Set `L = z⁻¹ Φ₀ + (z - 1)⁻¹ Φ₁ + (z - m)⁻¹ Φₘ` and compute `L.trace = 0` and `L ^ 2`.
  let L : Matrix (Fin 2) (Fin 2) K := z⁻¹ • Φ₀ + (z - 1)⁻¹ • Φ₁ + (z - m)⁻¹ • Φₘ
  have hLtr : L.trace = 0 := by simp [L, htr₀, htr₁, htrₘ]
  have hLsq : L ^ 2 = (z⁻¹ * (z - 1)⁻¹) • (Φ₀ * Φ₁ + Φ₁ * Φ₀) +
      (z⁻¹ * (z - m)⁻¹) • (Φ₀ * Φₘ + Φₘ * Φ₀) + ((z - 1)⁻¹ * (z - m)⁻¹) • (Φ₁ * Φₘ + Φₘ * Φ₁) := by
    rw [pow_two] at hsq₀ hsq₁ hsqₘ
    simp only [L, pow_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq₀, hsq₁, hsqₘ, smul_zero, add_zero, zero_add]
    rw [smul_add, smul_add, smul_add, mul_comm (z - 1)⁻¹ z⁻¹, mul_comm (z - m)⁻¹ z⁻¹,
      mul_comm (z - m)⁻¹ (z - 1)⁻¹]; abel
  -- Step 2: Take traces via `tr(A B + B A) = 2 tr(A B)` and use `det = -(1/2) * tr(L ^ 2)`.
  have hcomm : ∀ A B : Matrix (Fin 2) (Fin 2) K, (A * B + B * A).trace = 2 * (A * B).trace :=
    fun A B ↦ by rw [Matrix.trace_add, Matrix.trace_mul_comm B A, two_mul]
  have hLsqTr : (L ^ 2).trace = 2 * ((Φ₀ * Φ₁).trace / (z * (z - 1)) +
      (Φ₀ * Φₘ).trace / (z * (z - m)) + (Φ₁ * Φₘ).trace / ((z - 1) * (z - m))) := by
    rw [hLsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, hcomm Φ₀ Φ₁, hcomm Φ₀ Φₘ, hcomm Φ₁ Φₘ]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
  rw [det_eq_neg_half_trace_sq_of_trace_eq_zero hLtr, hLsqTr]
  field_simp [NeZero.ne (2 : K), hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzm]

end ResidueAtInftyAndThreePole
end ParabolicConnRes

section Witnesses

/-- Upper-triangular nilpotent `2 × 2` complex matrix `[[0, 1], [0, 0]]`. -/
@[expose] noncomputable def upperNilpotentMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Rank-one diagonal projection `2 × 2` complex matrix `[[1, 0], [0, 0]]`. -/
@[expose] noncomputable def rankOneProjMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Diagonal parabolic connection residue `2 × 2` complex matrix `[[1/4, 0], [0, -1/4]]`. -/
@[expose] noncomputable def quarterDiagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / 4, 0], ![0, -1 / 4]]

/-- Coordinate-swap `2 × 2` complex matrix `[[0, 1], [1, 0]]`. -/
@[expose] noncomputable def swapMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- Positive witness: `upperNilpotentMat` is nonzero and strongly parabolic for `span {e₀}`. -/
theorem isStronglyParabolicMat_upperNilpotentMat :
    upperNilpotentMat ≠ 0 ∧ IsStronglyParabolicMat ![(1 : ℂ), 0] upperNilpotentMat := by
  refine ⟨fun h0 ↦ by have h01 := congrFun (congrFun h0 0) 1; simp [upperNilpotentMat] at h01, ?_⟩
  rw [isStronglyParabolicMat_iff_mulVec_and_col]
  refine ⟨by ext i; fin_cases i <;> simp [upperNilpotentMat, Matrix.mulVec, dotProduct], fun j ↦ ?_⟩
  fin_cases j <;> [refine Submodule.mem_span_singleton.mpr ⟨0, ?_⟩;
    refine Submodule.mem_span_singleton.mpr ⟨1, ?_⟩] <;> ext i <;> fin_cases i <;>
    simp [upperNilpotentMat]

/-- Negative witness: `rankOneProjMat` is not strongly parabolic for `span {e₀}`. -/
theorem not_isStronglyParabolicMat_rankOneProjMat :
    ¬ IsStronglyParabolicMat ![(1 : ℂ), 0] rankOneProjMat := by
  rw [isStronglyParabolicMat_iff_mulVec_and_col]; rintro ⟨hmul, _⟩
  have h0 := congrFun hmul 0; simp [rankOneProjMat, Matrix.mulVec, dotProduct] at h0

/-- Positive witness: `quarterDiagMat.toLin'` is a parabolic connection residue for `span {e₀}`
with eigenvalues `(1/4, -1/4)`. -/
theorem isParabolicConnRes_quarterDiagMat :
    IsParabolicConnRes (Submodule.span ℂ {![(1 : ℂ), 0]}) (1 / 4) (-1 / 4)
      (Matrix.toLin' quarterDiagMat) := by
  rw [isParabolicConnRes_iff]
  refine ⟨fun v hv ↦ ?_, fun v ↦ Submodule.mem_span_singleton.mpr ⟨(1 / 2 : ℂ) * v 0, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    ext i; fin_cases i <;> simp [quarterDiagMat, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [quarterDiagMat, dotProduct]; ring

/-- Negative witness: `swapMat.toLin'` is not a parabolic connection residue for `span {e₀}` for
any pair of eigenvalues `(μF, μQ)`. -/
theorem not_isParabolicConnRes_swapMat (μF μQ : ℂ) :
    ¬ IsParabolicConnRes (Submodule.span ℂ {![(1 : ℂ), 0]}) μF μQ (Matrix.toLin' swapMat) := by
  intro hA; have h1 := congrFun (hA.1 ![(1 : ℂ), 0] (Submodule.subset_span rfl)) 1
  simp [swapMat] at h1

/-- Concrete genus-`1` hyperelliptic rank-`2` parabolic structure over `Fin 4` (`2 * 1 + 2 = 4`)
with degree `-2` (`-(1 + 1)`) and constant orbifold weights `(0, 1 / 2)`. -/
@[expose] noncomputable def hyperellipticFourPointParabolic :
    RankTwoParabolicStructure ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ) where
  deg := -2
  flag _ := ⟨Submodule.span ℂ {![(1 : ℂ), 0]},
    finrank_span_singleton (by intro h; have := congrFun h 0; simp at this),
    Module.finrank_fin_fun ℂ, 0, 1 / 2, le_rfl, by norm_num, by norm_num⟩

/-- The four-point hyperelliptic parabolic structure has zero parabolic degree. -/
theorem parabolicDegree_hyperellipticFourPointParabolic :
    hyperellipticFourPointParabolic.parabolicDegree = 0 :=
  hyperellipticFourPointParabolic.parabolicDegree_hyperelliptic_eq_zero 1 rfl rfl fun _ ↦ ⟨rfl, rfl⟩

/-- The four-point hyperelliptic parabolic structure has zero parabolic slope. -/
theorem parabolicSlope_hyperellipticFourPointParabolic :
    hyperellipticFourPointParabolic.parabolicSlope = 0 :=
  hyperellipticFourPointParabolic.parabolicSlope_hyperelliptic_eq_zero 1 rfl rfl fun _ ↦ ⟨rfl, rfl⟩

private lemma span_e1_ne_span_e0 :
    Submodule.span ℂ {![(0 : ℂ), 1]} ≠ Submodule.span ℂ {![(1 : ℂ), 0]} := by
  intro h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.subset_span rfl)
  have h1 := congrFun hc 1; simp at h1

/-- Rank-`1` subbundle of degree `-1` over `Fin 4` spanned by `e₁ = (0, 1)` at all four points. -/
@[expose] noncomputable def avoidingDegNegOneSubbundle :
    RankTwoParabolicSubbundle ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ) :=
  ⟨-1, fun _ ↦ Submodule.span ℂ {![(0 : ℂ), 1]},
    fun _ ↦ finrank_span_singleton (by intro h; have := congrFun h 1; simp at this)⟩

/-- Rank-`1` subbundle of degree `0` over `Fin 4` spanned by `e₁ = (0, 1)` at all four points. -/
@[expose] noncomputable def avoidingDegZeroSubbundle :
    RankTwoParabolicSubbundle ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ) :=
  ⟨0, fun _ ↦ Submodule.span ℂ {![(0 : ℂ), 1]},
    fun _ ↦ finrank_span_singleton (by intro h; have := congrFun h 1; simp at this)⟩

/-- Rank-`1` subbundle of degree `0` over `Fin 4` equal to `span {e₀}` at `0` and `span {e₁}`
away from `0`. -/
@[expose] noncomputable def hittingFirstFlagDegZeroSubbundle :
    RankTwoParabolicSubbundle ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ) where
  deg := 0
  line p := if p = 0 then Submodule.span ℂ {![(1 : ℂ), 0]} else Submodule.span ℂ {![(0 : ℂ), 1]}
  finrank_line p := by
    by_cases hp : p = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      exact finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      exact finrank_span_singleton (by intro h; have := congrFun h 1; simp at this)

/-- Positive witness for `IsParabolicStable`: `avoidingDegNegOneSubbundle` has induced parabolic
degree `-1 < 0`, so `hyperellipticFourPointParabolic` is parabolic stable with respect to it. -/
theorem isParabolicStable_avoidingDegNegOneSubbundle :
    hyperellipticFourPointParabolic.subbundleParabolicDegree avoidingDegNegOneSubbundle = -1 ∧
      hyperellipticFourPointParabolic.IsParabolicStable {avoidingDegNegOneSubbundle} := by
  have hdeg : hyperellipticFourPointParabolic.subbundleParabolicDegree
      avoidingDegNegOneSubbundle = -1 := by
    rw [hyperellipticFourPointParabolic.subbundleParabolicDegree_of_forall_ne
      avoidingDegNegOneSubbundle fun _ ↦ span_e1_ne_span_e0]
    simp [avoidingDegNegOneSubbundle, hyperellipticFourPointParabolic]
  refine ⟨hdeg, fun S hS ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hS, hdeg, parabolicSlope_hyperellipticFourPointParabolic]; norm_num

/-- Degree-`0` flag-avoiding witness: `avoidingDegZeroSubbundle` has induced parabolic degree `0`,
witnessing `IsParabolicSemistable` (`0 ≤ 0`) while refuting `IsParabolicStable` (`¬ (0 < 0)`). -/
theorem isParabolicSemistable_avoidingDegZeroSubbundle :
    hyperellipticFourPointParabolic.subbundleParabolicDegree avoidingDegZeroSubbundle = 0 ∧
      hyperellipticFourPointParabolic.IsParabolicSemistable {avoidingDegZeroSubbundle} ∧
      ¬ hyperellipticFourPointParabolic.IsParabolicStable {avoidingDegZeroSubbundle} := by
  have hdeg : hyperellipticFourPointParabolic.subbundleParabolicDegree
      avoidingDegZeroSubbundle = 0 := by
    rw [hyperellipticFourPointParabolic.subbundleParabolicDegree_of_forall_ne
      avoidingDegZeroSubbundle fun _ ↦ span_e1_ne_span_e0]
    simp [avoidingDegZeroSubbundle, hyperellipticFourPointParabolic]
  refine ⟨hdeg, fun S hS ↦ by
    rw [Set.mem_singleton_iff.mp hS, hdeg, parabolicSlope_hyperellipticFourPointParabolic],
    fun hst ↦ lt_irrefl (0 : ℝ) (by
      simpa [hdeg, parabolicSlope_hyperellipticFourPointParabolic] using
        hst avoidingDegZeroSubbundle rfl)⟩

/-- Any subbundle `S` of `hyperellipticFourPointParabolic` with `0 ≤ S.deg` that hits a flag
satisfies `1 / 2 ≤ subbundleParabolicDegree S`; `hittingFirstFlagDegZeroSubbundle` attains `1 / 2`
and destabilizes `hyperellipticFourPointParabolic`. -/
theorem subbundleParabolicDegree_hittingFirstFlagDegZeroSubbundle :
    hyperellipticFourPointParabolic.subbundleParabolicDegree hittingFirstFlagDegZeroSubbundle =
        1 / 2 ∧
      ¬ hyperellipticFourPointParabolic.IsParabolicSemistable {hittingFirstFlagDegZeroSubbundle} ∧
      ∀ S : RankTwoParabolicSubbundle ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ),
        0 ≤ S.deg → (∃ p : Fin 4, S.line p = (hyperellipticFourPointParabolic.flag p).line) →
          1 / 2 ≤ hyperellipticFourPointParabolic.subbundleParabolicDegree S := by
  classical
  have hhit : hyperellipticFourPointParabolic.subbundleParabolicDegree
      hittingFirstFlagDegZeroSubbundle = 1 / 2 := by
    rw [hyperellipticFourPointParabolic.subbundleParabolicDegree_of_const_weights
      hittingFirstFlagDegZeroSubbundle 0 (1 / 2) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hflt : (Finset.univ.filter fun p : Fin 4 ↦ hittingFirstFlagDegZeroSubbundle.line p =
        (hyperellipticFourPointParabolic.flag p).line) = {0} := by
      ext p; by_cases hp : p = 0 <;>
        simp [hp, hittingFirstFlagDegZeroSubbundle, hyperellipticFourPointParabolic,
          span_e1_ne_span_e0]
    rw [hflt, Finset.card_singleton]; simp [hittingFirstFlagDegZeroSubbundle]
  refine ⟨hhit, hyperellipticFourPointParabolic.not_isParabolicSemistable_of_lt_deg_add_weight₂
    (Set.mem_singleton _) (p₀ := 0)
    (by simp [hittingFirstFlagDegZeroSubbundle, hyperellipticFourPointParabolic])
    (by rw [parabolicSlope_hyperellipticFourPointParabolic]
        simp [hittingFirstFlagDegZeroSubbundle, hyperellipticFourPointParabolic]),
    fun S hdeg ⟨p₀, hp₀⟩ ↦ ?_⟩
  linarith [hyperellipticFourPointParabolic.deg_add_weight₂_le_subbundleParabolicDegree_of_eq S hp₀,
    show (0 : ℝ) ≤ S.deg by exact_mod_cast hdeg,
    show (hyperellipticFourPointParabolic.flag p₀).weight₂ = 1 / 2 from rfl]

/-- Every subbundle `S` of `hyperellipticFourPointParabolic` with `1 ≤ S.deg` has
`1 ≤ subbundleParabolicDegree S` and destabilizes `hyperellipticFourPointParabolic`. -/
theorem one_le_subbundleParabolicDegree_of_one_le_deg
    (S : RankTwoParabolicSubbundle ℂ (Fin 4) (fun _ ↦ Fin 2 → ℂ)) (hdeg : 1 ≤ S.deg) :
    1 ≤ hyperellipticFourPointParabolic.subbundleParabolicDegree S ∧
      ¬ hyperellipticFourPointParabolic.IsParabolicSemistable {S} :=
  ⟨(show (1 : ℝ) ≤ S.deg by exact_mod_cast hdeg).trans
      (hyperellipticFourPointParabolic.deg_le_subbundleParabolicDegree S),
    hyperellipticFourPointParabolic.not_isParabolicSemistable_of_deg_pos
      (Set.mem_singleton S) parabolicSlope_hyperellipticFourPointParabolic.le (by omega)⟩

end Witnesses

end AlgebraicGeometry
