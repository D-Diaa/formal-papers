/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.DeterminantPointCounting
public import PaperLib.NumberTheory.DiophantineApproximation.NumberFieldSiegel
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.Height.Subspace.Basic

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Regulator
import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount
import TauCeti.NumberTheory.Height.Arakelov.Comparison
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Units.Balanced
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding

/-!
# Hyperplane Covering, Projective Counting, and Relative-Height Curve Bounds
This module develops quantitative projective subspace and point-counting infrastructure over
arbitrary number fields `K` under standard Lean axioms, built on `Mathlib`, `TauCeti`, and
`PaperLib` height and Siegel-lemma machinery:
1. **Projective subspace loci and hyperplane duality (`Projectivization`)**:
   `Projectivization.subspaceLocus` associates to any subspace `W ≤ V` its projective locus
   `{p : ℙ K V | p.rep ∈ W}` with representative-independent API, and
   `Projectivization.dualHyperplaneEquiv` gives the canonical height-preserving bijection between
   `ℙ K (Fin (n + 1) → K)` and `n`-dimensional hyperplanes in `Fin (n + 1) → K` via
   `Submodule.euclideanDual`.
2. **Schmidt's Hyperplane Covering Theorem (`NumberField`)**:
   applying Bombieri–Vaaler subspace Siegel's lemma
   (`NumberField.exists_ne_zero_mem_mulHeight_rpow_le_subspaceHeight`) to the orthogonal
   complement of `p ∈ ℙ K (Fin (n + 1) → K)` yields a hyperplane `H` containing `p` with
   `H.relativeSubspaceHeight ≤ C_{K,n} * p.mulHeight ^ (1 / n)` (in particular, planes in `ℙ³(K)`
   of height `≪_K p.mulHeight ^ (1 / 3)`).
3. **Schanuel Upper Bound, Balanced Integral Representatives, and Dual Hyperplane Counting
   (`NumberField.RingOfIntegers`, `NumberField`)**:
   lattice counting in the Minkowski mixed box bounds algebraic integers of house `≤ R` by
   `C * R ^ [K : ℚ]`; class-group finiteness and Dirichlet unit balancing yield balanced integral
   representatives of projective tuples, proving Schanuel's upper bound
   `#{p ∈ ℙⁿ(K) | H_K(p) ≤ B} ≤ C * B ^ (n + 1)`, the dual hyperplane count `≪_K T ^ (n + 1)`,
   and the `O_K(B ^ (4 / 3))` covering of bounded-height points in `ℙ³(K)` by planes of height
   `≪_K B ^ (1 / 3)`.
4. **Quadratic Lower Bound on Projective Lines (`NumberField`)**:
   combining an explicit `ℤ`-basis lower bound on bounded-house algebraic integers, the
   balanced-representative fiber bound `O_K(B / H_K(p))`, and dyadic summation against Schanuel's
   upper bound proves `c * B ^ 2 ≤ #{p ∈ ℙ¹(K) | H_K(p) ≤ B}` over every number field `K`, and
   bi-Lipschitz height transport transfers this bound to every projective line `subspaceLocus L`.
5. **Paredes–Sasyk Relative-Height Curve Point Counting (`NumberField`)**:
   rescaling `NumberField.curve_point_counting_of_brunebarbeMaculan` from absolute height to
   relative height `H_K(p)` yields `#{p ∈ V(I)(K) | H_K(p) ≤ B} ≤ C * B ^ (2 / e + ε)` for every
   curve of degree `e`, and `≤ C * B ^ (1 + ε)` when `e ≥ 2`.
6. **Concrete `[Nontrivial]` witnesses over `ℚ`**:
   explicit coordinate and height-`2` hyperplanes in `ℚ^4`.

## Main declarations
* `Projectivization.subspaceLocus`, `Projectivization.subspaceLocus_def`,
  `Projectivization.mem_subspaceLocus_iff`, `Projectivization.mem_subspaceLocus_mk_iff`,
  `Projectivization.subspaceLocus_mono`, `Projectivization.subspaceLocus_bot`,
  `Projectivization.subspaceLocus_top`, `Projectivization.subspaceLocus_inf`,
  `Projectivization.dualHyperplaneEquiv`, `Projectivization.dualHyperplaneEquiv_apply`,
  `Projectivization.dualHyperplaneEquiv_mk`, `Projectivization.mem_dualHyperplaneEquiv_iff`,
  `Projectivization.relativeSubspaceHeight_dualHyperplaneEquiv`.
* `NumberField.exists_hyperplane_mem_relativeSubspaceHeight_le`,
  `NumberField.exists_plane_mem_relativeSubspaceHeight_le`.
* `NumberField.RingOfIntegers.finite_house_le`,
  `NumberField.RingOfIntegers.exists_ncard_house_le_bound`,
  `NumberField.exists_balanced_integral_rep`, `NumberField.exists_ncard_proj_mulHeight_le_bound`,
  `NumberField.exists_ncard_hyperplane_relativeSubspaceHeight_le_bound`,
  `NumberField.exists_plane_covering_card_le_rpow_four_div_three`.
* `NumberField.exists_sq_le_ncard_projLine_mulHeight`,
  `NumberField.exists_sq_le_ncard_subspaceLocus_line`.
* `NumberField.curve_point_counting_mulHeight`,
  `NumberField.curve_point_counting_mulHeight_of_two_le`.
* `Projectivization.relativeSubspaceHeight_coordHyperplane_rat`,
  `Projectivization.mem_subspaceLocus_coordHyperplane_rat`,
  `Projectivization.notMem_subspaceLocus_coordHyperplane_rat`,
  `Projectivization.relativeSubspaceHeight_dualHyperplane_one_two_rat`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix NumberField nonZeroDivisors BigOperators
  Pointwise Topology

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Part 1: Projective subspace locus and hyperplane duality -/

namespace Projectivization

section SubspaceLocus

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The projective locus of a linear subspace `W ≤ V`: the set of projective points `p ∈ ℙ K V`
whose representative lies in `W`. -/
def subspaceLocus (W : Submodule K V) : Set (ℙ K V) :=
  {p | p.rep ∈ W}

/-- Unfolding equation for `Projectivization.subspaceLocus`. -/
theorem subspaceLocus_def (W : Submodule K V) :
    subspaceLocus W = {p | p.rep ∈ W} := by rfl

/-- Membership in `Projectivization.subspaceLocus W` is equivalent to `p.rep ∈ W`. -/
@[simp]
theorem mem_subspaceLocus_iff {W : Submodule K V} {p : ℙ K V} :
    p ∈ subspaceLocus W ↔ p.rep ∈ W := by rfl

/-- Membership in `Projectivization.subspaceLocus W` is independent of the chosen representative. -/
theorem mem_subspaceLocus_mk_iff {W : Submodule K V} {x : V} (hx : x ≠ 0) :
    mk K x hx ∈ subspaceLocus W ↔ x ∈ W := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  rw [mem_subspaceLocus_iff, ← ha, Units.smul_def, W.smul_mem_iff a.ne_zero]

/-- Monotonicity of `Projectivization.subspaceLocus` in the subspace. -/
theorem subspaceLocus_mono {W₁ W₂ : Submodule K V} (h : W₁ ≤ W₂) :
    subspaceLocus W₁ ⊆ subspaceLocus W₂ :=
  fun _ hp ↦ h hp

/-- The projective locus of the zero subspace is empty. -/
@[simp]
theorem subspaceLocus_bot : subspaceLocus (⊥ : Submodule K V) = ∅ := by
  ext p; simp [p.rep_ne_zero]

/-- The projective locus of the whole ambient space is all of projective space. -/
@[simp]
theorem subspaceLocus_top : subspaceLocus (⊤ : Submodule K V) = Set.univ := by
  ext p; simp

/-- The projective locus of an intersection of subspaces is the intersection of their loci. -/
@[simp]
theorem subspaceLocus_inf (W₁ W₂ : Submodule K V) :
    subspaceLocus (W₁ ⊓ W₂) = subspaceLocus W₁ ∩ subspaceLocus W₂ := by
  ext p; simp

end SubspaceLocus

section DualHyperplane

variable (K : Type*) [Field K] (n : ℕ)

private lemma finrank_euclideanDual_span_singleton {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    Module.finrank K (Submodule.span K {x}).euclideanDual = n := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (Submodule.span K {x})
  rw [finrank_span_singleton hx, Fintype.card_fin] at hsum
  omega

private lemma exists_ne_zero_mem_euclideanDual_of_finrank
    {H : Submodule K (Fin (n + 1) → K)} (hH : Module.finrank K H = n) :
    ∃ v : Fin (n + 1) → K, v ∈ H.euclideanDual ∧ v ≠ 0 := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual H
  rw [hH, Fintype.card_fin] at hsum
  have hdim : Module.finrank K H.euclideanDual = 1 := by omega
  have hne : H.euclideanDual ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- Canonical projective duality between points of `ℙ K (Fin (n + 1) → K)` and `n`-dimensional
hyperplanes in `Fin (n + 1) → K`, mapping `p` to `(span K {p.rep}).euclideanDual`. -/
noncomputable def dualHyperplaneEquiv :
    ℙ K (Fin (n + 1) → K) ≃ {H : Submodule K (Fin (n + 1) → K) // Module.finrank K H = n} where
  toFun p :=
    ⟨(Submodule.span K {p.rep}).euclideanDual,
      finrank_euclideanDual_span_singleton K n p.rep_ne_zero⟩
  invFun H :=
    let h := exists_ne_zero_mem_euclideanDual_of_finrank K n H.2
    mk K h.choose h.choose_spec.2
  left_inv p := by
    dsimp only
    set h := exists_ne_zero_mem_euclideanDual_of_finrank K n
      (finrank_euclideanDual_span_singleton K n p.rep_ne_zero)
    have hv : h.choose ∈ Submodule.span K {p.rep} := by
      simpa [Submodule.euclideanDual_euclideanDual] using h.choose_spec.1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    conv_rhs => rw [← p.mk_rep]
    rw [mk_eq_mk_iff']
    exact ⟨c, hc⟩
  right_inv H := by
    apply Subtype.ext
    dsimp only
    set h := exists_ne_zero_mem_euclideanDual_of_finrank K n H.2
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K h.choose h.choose_spec.2
    have hspan_eq :
        Submodule.span K {(mk K h.choose h.choose_spec.2).rep} = Submodule.span K {h.choose} := by
      rw [← ha, Units.smul_def, Submodule.span_singleton_smul_eq a.isUnit]
    have hle : Submodule.span K {h.choose} ≤ H.1.euclideanDual :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr h.choose_spec.1
    have hsum := Submodule.finrank_add_finrank_euclideanDual H.1
    rw [H.2, Fintype.card_fin] at hsum
    have hspan_dual : Submodule.span K {h.choose} = H.1.euclideanDual :=
      Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_singleton h.choose_spec.2]; omega)
    rw [hspan_eq, hspan_dual, Submodule.euclideanDual_euclideanDual]

/-- The underlying hyperplane of `dualHyperplaneEquiv K n p` is
`(Submodule.span K {p.rep}).euclideanDual`. -/
theorem dualHyperplaneEquiv_apply (p : ℙ K (Fin (n + 1) → K)) :
    (dualHyperplaneEquiv K n p).1 = (Submodule.span K {p.rep}).euclideanDual := by rfl

/-- Representative-independent formula for `dualHyperplaneEquiv K n (mk K x hx)`. -/
theorem dualHyperplaneEquiv_mk {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    (dualHyperplaneEquiv K n (mk K x hx)).1 = (Submodule.span K {x}).euclideanDual := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  rw [dualHyperplaneEquiv_apply, ← ha, Units.smul_def, Submodule.span_singleton_smul_eq a.isUnit]

/-- Incidence characterization for projective hyperplane duality: `q` lies on the hyperplane dual
to `p` if and only if `p.rep ⬝ᵥ q.rep = 0`. -/
theorem mem_dualHyperplaneEquiv_iff (p q : ℙ K (Fin (n + 1) → K)) :
    q ∈ subspaceLocus (dualHyperplaneEquiv K n p).1 ↔ p.rep ⬝ᵥ q.rep = 0 := by
  rw [mem_subspaceLocus_iff, dualHyperplaneEquiv_apply, Submodule.mem_euclideanDual_span]
  simp

/-- Projective hyperplane duality preserves relative multiplicative height. -/
@[simp]
theorem relativeSubspaceHeight_dualHyperplaneEquiv [Height.AdmissibleAbsValues K]
    (p : ℙ K (Fin (n + 1) → K)) :
    (dualHyperplaneEquiv K n p).1.relativeSubspaceHeight = p.mulHeight := by
  rw [dualHyperplaneEquiv_apply, Submodule.relativeSubspaceHeight_euclideanDual,
    Submodule.relativeSubspaceHeight_span_singleton]
  conv_rhs => rw [← p.mk_rep]
  rw [mulHeight_mk]

end DualHyperplane

end Projectivization

/-! ### Part 2: Schmidt's Hyperplane Covering Theorem -/

namespace NumberField

/-- **Schmidt's Hyperplane Covering Theorem** over an arbitrary number field `K`: for every `n ≥ 1`
and every projective point `p ∈ ℙ K (Fin (n + 1) → K)`, there exists an `n`-dimensional hyperplane
`H ≤ Fin (n + 1) → K` containing `p` whose relative subspace height satisfies
`H_K(H) ≤ (siegelConst K * √(n + 1) ^ (1 / n)) ^ [K : ℚ] * H_K(p) ^ (1 / n)`. -/
theorem exists_hyperplane_mem_relativeSubspaceHeight_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (p : ℙ K (Fin (n + 1) → K)) :
    ∃ H : Submodule K (Fin (n + 1) → K),
      Module.finrank K H = n ∧
      p ∈ Projectivization.subspaceLocus H ∧
      H.relativeSubspaceHeight ≤
        (NumberField.siegelConst K * (√((n + 1 : ℕ) : ℝ)) ^ (n : ℝ)⁻¹) ^ Module.finrank ℚ K *
          p.mulHeight ^ (n : ℝ)⁻¹ := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set V : Submodule K (Fin (n + 1) → K) := (Projectivization.dualHyperplaneEquiv K n p).1
  have hV_dim : Module.finrank K V = n := (Projectivization.dualHyperplaneEquiv K n p).2
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV_dim; omega
  obtain ⟨x, hxV, hx0, -, hxH⟩ := exists_ne_zero_mem_mulHeight_rpow_le_subspaceHeight hV_ne
  rw [hV_dim] at hxH
  set H : Submodule K (Fin (n + 1) → K) :=
    (Projectivization.dualHyperplaneEquiv K n (Projectivization.mk K x hx0)).1
  have hH_dim : Module.finrank K H = n :=
    (Projectivization.dualHyperplaneEquiv K n (Projectivization.mk K x hx0)).2
  have hpH : p ∈ Projectivization.subspaceLocus H := by
    rw [Projectivization.mem_subspaceLocus_iff]
    dsimp only [H]
    rw [Projectivization.dualHyperplaneEquiv_mk, Submodule.mem_euclideanDual_span]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, dotProduct_comm]
    have hV_mem := hxV
    rw [show V = (Submodule.span K {p.rep}).euclideanDual from rfl,
      Submodule.mem_euclideanDual_span] at hV_mem
    exact hV_mem (Set.mem_singleton p.rep)
  have hV_ht : V.subspaceHeight ≤ √((n + 1 : ℕ) : ℝ) * p.mulHeight ^ (d : ℝ)⁻¹ := by
    have hdual : V.subspaceHeight = TauCeti.height2 p.rep := by
      dsimp only [V]
      rw [Projectivization.dualHyperplaneEquiv_apply, Submodule.subspaceHeight_euclideanDual,
        Submodule.subspaceHeight_span_singleton p.rep_ne_zero]
    rw [hdual]
    have hcmp := TauCeti.height2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight p.rep
    rwa [Nat.card_fin, TauCeti.absoluteProjectiveTupleHeight_eq,
      ← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep] at hcmp
  have hstep :
      Height.mulHeight x ^ (d : ℝ)⁻¹ ≤
        (NumberField.siegelConst K * (√((n + 1 : ℕ) : ℝ)) ^ (n : ℝ)⁻¹) *
          (p.mulHeight ^ (d : ℝ)⁻¹) ^ (n : ℝ)⁻¹ := by
    calc Height.mulHeight x ^ (d : ℝ)⁻¹
        ≤ NumberField.siegelConst K * V.subspaceHeight ^ (n : ℝ)⁻¹ := hxH
      _ ≤ NumberField.siegelConst K *
            (√((n + 1 : ℕ) : ℝ) * p.mulHeight ^ (d : ℝ)⁻¹) ^ (n : ℝ)⁻¹ := by
          gcongr
          · exact (NumberField.siegelConst_pos K).le
          · exact V.subspaceHeight_pos.le
      _ = (NumberField.siegelConst K * (√((n + 1 : ℕ) : ℝ)) ^ (n : ℝ)⁻¹) *
            (p.mulHeight ^ (d : ℝ)⁻¹) ^ (n : ℝ)⁻¹ := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg p.mulHeight_pos.le _), mul_assoc]
  refine ⟨H, hH_dim, hpH, ?_⟩
  rw [Projectivization.relativeSubspaceHeight_dualHyperplaneEquiv, Projectivization.mulHeight_mk]
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Height.mulHeight_pos x).le _) hstep d
  rw [Real.rpow_inv_natCast_pow (Height.mulHeight_pos x).le hd_pos.ne', mul_pow] at hpow
  have hp_pow : ((p.mulHeight ^ (d : ℝ)⁻¹) ^ (n : ℝ)⁻¹) ^ d = p.mulHeight ^ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul p.mulHeight_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul p.mulHeight_pos.le]
    congr 1; field_simp [hd_ne]
  rwa [hp_pow] at hpow

/-- Explicit `n = 3` specialization of Schmidt's hyperplane covering theorem: every projective
point `p ∈ ℙ³(K)` lies on a projective plane `H` of relative height at most
`(siegelConst K * 2 ^ (1 / 3)) ^ [K : ℚ] * H_K(p) ^ (1 / 3)`. -/
theorem exists_plane_mem_relativeSubspaceHeight_le {K : Type*} [Field K] [NumberField K]
    (p : ℙ K (Fin 4 → K)) :
    ∃ H : Submodule K (Fin 4 → K),
      Module.finrank K H = 3 ∧
      p ∈ Projectivization.subspaceLocus H ∧
      H.relativeSubspaceHeight ≤
        (NumberField.siegelConst K * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ Module.finrank ℚ K *
          p.mulHeight ^ (1 / 3 : ℝ) := by
  obtain ⟨H, hdim, hpH, hht⟩ :=
    exists_hyperplane_mem_relativeSubspaceHeight_le (n := 3) (by decide) p
  have hsqrt4 : √((3 + 1 : ℕ) : ℝ) = 2 := by
    rw [show ((3 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv3 : ((3 : ℕ) : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
  rw [hsqrt4, hinv3] at hht
  exact ⟨H, hdim, hpH, hht⟩

end NumberField

/-! ### Part 3: Schanuel Upper Bound, Balanced Representatives, and Dual Hyperplane Counting -/

namespace NumberField.RingOfIntegers

section HouseCount

open MeasureTheory NumberField.InfinitePlace NumberField.mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

/-- Only finitely many algebraic integers in `𝓞 K` have house at most `R`. -/
theorem finite_house_le (R : ℝ) :
    {β : 𝓞 K | NumberField.house (β : K) ≤ R}.Finite :=
  ((NumberField.Embeddings.finite_of_norm_le K ℂ R).preimage
    (RingOfIntegers.coe_injective (K := K)).injOn).subset fun β hβ ↦
      ⟨β.isIntegral_coe, fun φ ↦ (NumberField.norm_embedding_le_house (β : K) φ).trans hβ⟩

/-- Coordinatewise `L∞` unit box in the Minkowski mixed space `mixedSpace K`. -/
private def mixedUnitBox : Set (mixedEmbedding.mixedSpace K) :=
  {x | (∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| ≤ 1) ∧
    (∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| ≤ 1 ∧ |(x.2 w).im| ≤ 1)}

private lemma isBounded_mixedUnitBox : Bornology.IsBounded (mixedUnitBox K) := by
  classical
  refine (Metric.isBounded_closedBall (x := (0 : mixedEmbedding.mixedSpace K)) (r := 2)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun w ↦ by
      rw [Real.norm_eq_abs]; linarith [hx.1 w],
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun w ↦
      (Complex.norm_le_abs_re_add_abs_im (x.2 w)).trans (by linarith [(hx.2 w).1, (hx.2 w).2])⟩

omit [NumberField K] in
private lemma isClosed_mixedUnitBox : IsClosed (mixedUnitBox K) := by
  have h1 : IsClosed {x : mixedEmbedding.mixedSpace K |
      ∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {x : mixedEmbedding.mixedSpace K |
      ∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| ≤ 1 ∧ |(x.2 w).im| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦
      (isClosed_le (Complex.continuous_re.comp ((continuous_apply w).comp continuous_snd)).abs
        continuous_const).inter
      (isClosed_le (Complex.continuous_im.comp ((continuous_apply w).comp continuous_snd)).abs
        continuous_const)
  exact h1.inter h2

private lemma isLipschitzParametrizable_hyperplane_slice [DecidablePred (IsReal (K := K))]
    [DecidablePred (IsComplex (K := K))]
    (f : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1)
      {x ∈ mixedUnitBox K | f x = c} := by
  set S : Set (mixedEmbedding.mixedSpace K) := {x ∈ mixedUnitBox K | f x = c}
  rcases Set.eq_empty_or_nonempty S with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact .empty
  · let T : Set (mixedEmbedding.mixedSpace K) := (-x₀) +ᵥ S
    have hTb : Bornology.IsBounded T :=
      ((isBounded_mixedUnitBox K).subset (s := S) fun _ h ↦ h.1).vadd (-x₀)
    have hTker : T ⊆ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, hx.2, hx₀.2,
        neg_add_cancel]
    have hshift : (fun z ↦ z + x₀) '' T = S := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [vadd_eq_add] using hy
      · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, neg_add_cancel_comm x₀ x⟩
    rw [← hshift]
    exact (TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker hf hTb hTker).image
      (isometry_add_right x₀).lipschitzWith

private lemma isLipschitzParametrizable_frontier_mixedUnitBox [DecidablePred (IsReal (K := K))]
    [DecidablePred (IsComplex (K := K))] :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1)
      (frontier (mixedUnitBox K)) := by
  classical
  let realCoord (w : {w : InfinitePlace K // IsReal w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    (LinearMap.proj w).comp (LinearMap.fst ℝ _ _)
  let reCoord (w : {w : InfinitePlace K // IsComplex w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _))
  let imCoord (w : {w : InfinitePlace K // IsComplex w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    Complex.imLm.comp ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _))
  have hreal_ne (w) : realCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(Pi.single w 1, 0), by simp [realCoord]⟩
  have hre_ne (w) : reCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(0, Pi.single w 1), by simp [reCoord]⟩
  have him_ne (w) : imCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(0, Pi.single w Complex.I), by simp [imCoord]⟩
  let Rface (p : {w : InfinitePlace K // IsReal w} × Bool) :=
    {x ∈ mixedUnitBox K | realCoord p.1 x = if p.2 then 1 else -1}
  let Reface (p : {w : InfinitePlace K // IsComplex w} × Bool) :=
    {x ∈ mixedUnitBox K | reCoord p.1 x = if p.2 then 1 else -1}
  let Imface (p : {w : InfinitePlace K // IsComplex w} × Bool) :=
    {x ∈ mixedUnitBox K | imCoord p.1 x = if p.2 then 1 else -1}
  have hcov : frontier (mixedUnitBox K) ⊆
      (⋃ p, Rface p) ∪ ((⋃ p, Reface p) ∪ (⋃ p, Imface p)) := by
    intro x hx
    have hx_mem : x ∈ mixedUnitBox K :=
      (isClosed_mixedUnitBox K).closure_eq ▸ frontier_subset_closure hx
    have hnot_strict : ¬ ((∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| < 1) ∧
        (∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| < 1 ∧ |(x.2 w).im| < 1)) := by
      intro hstrict; apply hx.2
      have hopen1 : IsOpen {z : mixedEmbedding.mixedSpace K |
          ∀ w : {w : InfinitePlace K // IsReal w}, |z.1 w| < 1} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun w ↦ isOpen_lt (by fun_prop) continuous_const
      have hopen2 : IsOpen {z : mixedEmbedding.mixedSpace K |
          ∀ w : {w : InfinitePlace K // IsComplex w}, |(z.2 w).re| < 1 ∧ |(z.2 w).im| < 1} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun w ↦
          (isOpen_lt (Complex.continuous_re.comp ((continuous_apply w).comp continuous_snd)).abs
            continuous_const).inter
          (isOpen_lt (Complex.continuous_im.comp ((continuous_apply w).comp continuous_snd)).abs
            continuous_const)
      exact mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset ((hopen1.inter hopen2).mem_nhds hstrict) fun z hz ↦
          ⟨fun w ↦ (hz.1 w).le, fun w ↦ ⟨(hz.2 w).1.le, (hz.2 w).2.le⟩⟩
    push Not at hnot_strict
    by_cases hr : ∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| < 1
    · obtain ⟨w, hw⟩ := hnot_strict hr
      by_cases hre : |(x.2 w).re| < 1
      · rcases eq_or_eq_neg_of_abs_eq (le_antisymm (hx_mem.2 w).2 (hw hre)) with h | h
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [imCoord]⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [imCoord]⟩))
      · rcases eq_or_eq_neg_of_abs_eq (le_antisymm (hx_mem.2 w).1 (not_lt.mp hre)) with h | h
        · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [reCoord]⟩))
        · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [reCoord]⟩))
    · push Not at hr; obtain ⟨w, hw⟩ := hr
      rcases eq_or_eq_neg_of_abs_eq (le_antisymm (hx_mem.1 w) hw) with h | h
      · exact Or.inl (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [realCoord]⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [realCoord]⟩)
  exact ((TauCeti.IsLipschitzParametrizable.iUnion fun p : {w : InfinitePlace K // IsReal w} × Bool
      ↦ isLipschitzParametrizable_hyperplane_slice K _ (hreal_ne p.1) _).union
    ((TauCeti.IsLipschitzParametrizable.iUnion fun p : {w : InfinitePlace K // IsComplex w} × Bool
      ↦ isLipschitzParametrizable_hyperplane_slice K _ (hre_ne p.1) _).union
    (TauCeti.IsLipschitzParametrizable.iUnion fun p : {w : InfinitePlace K // IsComplex w} × Bool
      ↦ isLipschitzParametrizable_hyperplane_slice K _ (him_ne p.1) _))).mono hcov

private lemma mixedEmbedding_mem_smul_mixedUnitBox_of_house_le {α : K} {R : ℝ} (hR : 0 < R)
    (hhouse : NumberField.house α ≤ R) : mixedEmbedding K α ∈ R • mixedUnitBox K := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']; have hinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · change |R⁻¹ * (mixedEmbedding K α).1 w| ≤ 1
    rw [abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one,
      mixedEmbedding.mixedEmbedding_apply_isReal, ← Real.norm_eq_abs,
      InfinitePlace.norm_embedding_of_isReal w.2, ← InfinitePlace.norm_embedding_eq]
    exact (NumberField.norm_embedding_le_house α w.1.embedding).trans hhouse
  · have hnorm : ‖(mixedEmbedding K α).2 w‖ ≤ R := by
      rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
      exact (NumberField.norm_embedding_le_house α w.1.embedding).trans hhouse
    refine ⟨?_, ?_⟩
    · change |(R⁻¹ • (mixedEmbedding K α).2 w).re| ≤ 1
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one]
      exact (Complex.abs_re_le_norm _).trans hnorm
    · change |(R⁻¹ • (mixedEmbedding K α).2 w).im| ≤ 1
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one]
      exact (Complex.abs_im_le_norm _).trans hnorm

/-- **Counting algebraic integers of bounded house**: for every number field `K`, there exists
`C > 0` such that for all `R ≥ 1`, `#{β ∈ 𝓞 K | house β ≤ R} ≤ C * R ^ [K : ℚ]`. -/
theorem exists_ncard_house_le_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) ≤ C * R ^ Module.finrank ℚ K := by
  classical
  obtain ⟨A, hA0, hlat⟩ := TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le
    (μ := (MeasureTheory.volume : Measure (mixedEmbedding.mixedSpace K)))
    (L := mixedEmbedding.integerLattice K)
    (isBounded_mixedUnitBox K) (isLipschitzParametrizable_frontier_mixedUnitBox K)
  let V : ℝ := MeasureTheory.volume.real (mixedUnitBox K) /
    ZLattice.covolume (mixedEmbedding.integerLattice K) MeasureTheory.volume
  have hV0 : 0 ≤ V := div_nonneg ENNReal.toReal_nonneg
    (ZLattice.covolume_pos (mixedEmbedding.integerLattice K) MeasureTheory.volume).le
  refine ⟨V + A + 1, by linarith, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  let T : Set (mixedEmbedding.mixedSpace K) :=
    (R • mixedUnitBox K) ∩ (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K))
  have hTfin : T.Finite := by
    have : DiscreteTopology (mixedEmbedding.integerLattice K).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (mixedEmbedding.integerLattice K))
    exact (mixedEmbedding.integerLattice K).toAddSubgroup.finite_inter
      ((isBounded_mixedUnitBox K).smul₀ R)
  have hmaps : Set.MapsTo (fun β : 𝓞 K ↦ mixedEmbedding K (β : K))
      {β : 𝓞 K | NumberField.house (β : K) ≤ R} T := fun β hβ ↦
    ⟨mixedEmbedding_mem_smul_mixedUnitBox_of_house_le K hRpos hβ, ⟨β, rfl⟩⟩
  have hinj : Function.Injective (fun β : 𝓞 K ↦ mixedEmbedding K (β : K)) :=
    (mixedEmbedding_injective K).comp RingOfIntegers.coe_injective
  have hcard_le : ({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard ≤ T.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard hmaps.image_subset hTfin
  have hkey := (abs_le.mp (hlat 0 R hR)).2
  simp only [zero_vadd, mixedEmbedding.finrank] at hkey
  have hpow : R ^ (Module.finrank ℚ K - 1) ≤ R ^ Module.finrank ℚ K :=
    pow_le_pow_right₀ hR (Nat.sub_le (Module.finrank ℚ K) 1)
  have hRpow : 0 ≤ R ^ Module.finrank ℚ K := pow_nonneg hRpos.le _
  calc (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ)
      ≤ (T.ncard : ℝ) := by exact_mod_cast hcard_le
    _ ≤ V * R ^ Module.finrank ℚ K + A * R ^ (Module.finrank ℚ K - 1) := by linarith
    _ ≤ V * R ^ Module.finrank ℚ K + A * R ^ Module.finrank ℚ K := by gcongr
    _ ≤ (V + A + 1) * R ^ Module.finrank ℚ K := by nlinarith

end HouseCount

end NumberField.RingOfIntegers

namespace NumberField

section BalancedAndSchanuel

open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem

private lemma exists_integral_rep_absNorm_le (K : Type*) [Field K] [NumberField K] {n : ℕ}
    {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    let d : ℕ := Module.finrank ℚ K
    let M : ℕ := max 1 ⌊(4 / Real.pi) ^ nrComplexPlaces K *
      ((d.factorial : ℝ) / (d : ℝ) ^ d * √|(NumberField.discr K : ℝ)|)⌋₊
    ∃ y₁ : Fin (n + 1) → 𝓞 K, y₁ ≠ 0 ∧
      (∃ c : K, c ≠ 0 ∧ ∀ i, (y₁ i : K) = c * x i) ∧
      (Ideal.span (Set.range y₁)).absNorm ≤ M := by
  intro d M
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y₀ hy₀ using hbx
  have hb0 : (b : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0; apply hx; funext i
    have hi := hy₀ i
    rw [h0, Pi.zero_apply, map_zero, Algebra.smul_def] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hb0
  let 𝔞 : Ideal (𝓞 K) := Ideal.span (Set.range y₀)
  have h𝔞_ne : 𝔞 ≠ ⊥ := fun hbot ↦ hy₀_ne <| funext fun i ↦
    Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_range_self i))
  let 𝔞₀ : (Ideal (𝓞 K))⁰ := ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞_ne⟩
  obtain ⟨𝔟₀, hclass, h𝔟_norm⟩ := exists_ideal_in_class_of_norm_le (ClassGroup.mk0 𝔞₀)
  obtain ⟨t, ht0, ht_eq⟩ :=
    (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring (K := K)).mp hclass.symm
  have hy₁_mem (i : Fin (n + 1)) : ∃ z : 𝓞 K, (z : K) = t * (y₀ i : K) := by
    have hmem_𝔟 : t * (y₀ i : K) ∈ (𝔟₀ : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← ht_eq]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ t)
        ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y₀ i, Ideal.subset_span (Set.mem_range_self i), rfl⟩)
    obtain ⟨z, -, hz⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem_𝔟
    exact ⟨z, hz⟩
  choose y₁ hy₁ using hy₁_mem
  have hy₁_scale (i : Fin (n + 1)) : (y₁ i : K) = (t * (b : K)) * x i := by
    rw [hy₁ i, RingOfIntegers.coe_eq_algebraMap, hy₀ i, Algebra.smul_def, mul_assoc]
  have htb0 : t * (b : K) ≠ 0 := mul_ne_zero ht0 hb0
  have hy₁_ne : y₁ ≠ 0 := by
    intro h0; apply hx; funext i
    have hi := hy₁_scale i
    rw [h0, Pi.zero_apply, RingOfIntegers.coe_eq_algebraMap, map_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left htb0
  have hspan_y₁ : Ideal.span (Set.range y₁) = (𝔟₀ : Ideal (𝓞 K)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : (y₁ i : K) ∈ ((𝔟₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← ht_eq, hy₁ i]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ t)
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y₀ i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩)
      obtain ⟨r, hr, hreq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
      exact RingOfIntegers.coe_injective hreq ▸ hr
    · rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, ← ht_eq,
        FractionalIdeal.spanSingleton_mul_le_iff]
      set J : Ideal (𝓞 K) :=
        (((Ideal.span (Set.range y₁) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).comap
          ((LinearMap.mulLeft (𝓞 K) t).comp (Algebra.linearMap (𝓞 K) K))
      have hsub : (𝔞₀ : Ideal (𝓞 K)) ≤ J := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change t * (y₀ i : K) ∈
          ((Ideal.span (Set.range y₁) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        rw [← hy₁ i]
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y₁ i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      intro z hz
      obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
      exact hsub hr
  exact ⟨y₁, hy₁_ne, ⟨t * (b : K), htb0, hy₁_scale⟩,
    hspan_y₁.symm ▸ (Nat.le_floor h𝔟_norm).trans (le_max_right _ _)⟩

/-- **Balanced integral representatives of projective tuples**: for every number field `K` and
every `n : ℕ`, there exist `C > 0` and `M ≥ 1` such that every nonzero tuple
`x : Fin (n + 1) → K` has a nonzero scalar multiple `y : Fin (n + 1) → 𝓞 K` whose coordinate ideal
has absolute norm at most `M` and whose coordinates all satisfy
`house (y i) ≤ C * H_K(x) ^ (1 / [K : ℚ])`. -/
theorem exists_balanced_integral_rep (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 1 ≤ M ∧
      ∀ x : Fin (n + 1) → K, x ≠ 0 →
        ∃ y : Fin (n + 1) → 𝓞 K,
          (∃ c : K, c ≠ 0 ∧ ∀ i, (y i : K) = c * x i) ∧
          (∀ i, NumberField.house (y i : K) ≤
            C * Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹) ∧
          (Ideal.span (Set.range y)).absNorm ≤ M := by
  classical
  set d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let Mbound : ℝ := (4 / Real.pi) ^ nrComplexPlaces K *
    ((d.factorial : ℝ) / (d : ℝ) ^ d * √|(NumberField.discr K : ℝ)|)
  let M : ℕ := max 1 ⌊Mbound⌋₊; have hM1 : 1 ≤ M := le_max_left _ _
  let u : Fin (Units.rank K) → (𝓞 K)ˣ := Units.fundSystem K
  have hu : Units.IsMaxRank u := Units.isMaxRank_fundSystem K
  let c₀ : ℝ := ∑ j : Fin (Units.rank K), ‖logEmbedding K (Additive.ofMul (u j))‖
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let c₁ : ℝ := Units.rank K * c₀; let C : ℝ := Real.exp c₁ * (M : ℝ) ^ (d : ℝ)⁻¹
  refine ⟨C, by positivity, M, hM1, fun x hx ↦ ?_⟩
  obtain ⟨y₁, hy₁_ne, ⟨c_rep, htb0, hy₁_scale⟩, hnorm_y₁_le⟩ :=
    exists_integral_rep_absNorm_le K hx
  set S : InfinitePlace K → ℝ := fun w ↦ ⨆ i : Fin (n + 1), w (y₁ i : K)
  have hS_pos (w : InfinitePlace K) : 0 < S w := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy₁_ne
    exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hi₀))
      (Finite.le_ciSup_of_le i₀ le_rfl)
  set P : ℝ := ∏ w : InfinitePlace K, (S w) ^ w.mult
  have hP_eq : P = Height.mulHeight x * (Ideal.span (Set.range y₁)).absNorm := by
    have hmy₁ : Height.mulHeight (fun i ↦ (y₁ i : K)) = Height.mulHeight x := by
      rw [show (fun i ↦ (y₁ i : K)) = c_rep • x from funext hy₁_scale,
        Height.mulHeight_smul_eq_mulHeight x htb0]
    rw [← hmy₁]; exact (NumberField.mulHeight_mul_absNorm_span_range y₁).symm
  have hP_pos : 0 < P := Finset.prod_pos fun w _ ↦ pow_pos (hS_pos w) _
  set L : ℝ := Real.log P / (d : ℝ)
  obtain ⟨m, hm⟩ := TauCeti.NumberField.Units.exists_norm_sub_logEmbedding_prod_zpow_le hu
    (fun w ↦ (w.1.mult : ℝ) * (L - Real.log (S w.1)))
  set ε : (𝓞 K)ˣ := ∏ j, u j ^ m j
  let y : Fin (n + 1) → 𝓞 K := fun i ↦ (ε : 𝓞 K) * y₁ i
  have hy_scale (i : Fin (n + 1)) : (y i : K) = ((ε : K) * c_rep) * x i := by
    change algebraMap (𝓞 K) K ((ε : 𝓞 K) * y₁ i) = _
    rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      hy₁_scale i]
    ring
  have hc_ne : ((ε : K) * c_rep) ≠ 0 :=
    mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero) htb0
  have hspan_y : Ideal.span (Set.range y) = Ideal.span (Set.range y₁) := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      exact Ideal.mul_mem_left _ (ε : 𝓞 K) (Ideal.subset_span (Set.mem_range_self i))
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      have hmul : ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * y i = y₁ i := by simp [y, ← mul_assoc]
      rw [← hmul]
      exact Ideal.mul_mem_left _ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) (Ideal.subset_span (Set.mem_range_self i))
  set f : InfinitePlace K → ℝ := fun w ↦ (w.mult : ℝ) * (Real.log (w (ε : K) * S w) - L)
  have hlog_mul (w : InfinitePlace K) :
      Real.log (w (ε : K) * S w) = Real.log (w (ε : K)) + Real.log (S w) :=
    Real.log_mul (Units.pos_at_place ε w).ne' (hS_pos w).ne'
  have hcoord (w : {w : InfinitePlace K // w ≠ w₀}) : |f w.1| ≤ c₀ := by
    have h := (norm_le_pi_norm (fun w' : {w' : InfinitePlace K // w' ≠ w₀} ↦
      (w'.1.mult : ℝ) * (L - Real.log (S w'.1)) - logEmbedding K (Additive.ofMul ε) w') w).trans hm
    rw [Real.norm_eq_abs, ← abs_neg] at h
    convert h using 2
    simp only [f, hlog_mul, logEmbedding_component]; ring
  have hsum_log : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (S w) = Real.log P := by
    rw [Real.log_prod fun w _ ↦ (pow_pos (hS_pos w) _).ne']
    exact Finset.sum_congr rfl fun w _ ↦ (Real.log_pow _ _).symm
  have hsum_f : ∑ w : InfinitePlace K, f w = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, hlog_mul, mul_add, Finset.sum_add_distrib,
      Units.sum_mult_mul_log, hsum_log, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, L, zero_add]
    rw [mul_div_cancel₀ _ hd_ne, sub_self]
  have hf_bound (w : InfinitePlace K) : Real.log (w (ε : K) * S w) - L ≤ c₁ := by
    have habs : |Real.log (w (ε : K) * S w) - L| ≤ |f w| := by
      rw [show |f w| = |(w.mult : ℝ)| * |Real.log (w (ε : K) * S w) - L| from abs_mul _ _,
        Nat.abs_cast]
      exact le_mul_of_one_le_left (abs_nonneg _) InfinitePlace.one_le_mult
    have hfw : |f w| ≤ c₁ := by
      by_cases hw : w = w₀
      · have hw₀ : f w = -∑ w' : {w' : InfinitePlace K // w' ≠ w₀}, f w'.1 := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum_f; rw [hw]; linarith
        rw [hw₀, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun w' _ ↦ hcoord w').trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
        rfl
      · have hr : 1 ≤ Units.rank K := by
          rw [Units.rank, Nat.one_le_iff_ne_zero, Nat.sub_ne_zero_iff_lt]
          exact Fintype.one_lt_card_iff.mpr ⟨w, w₀, hw⟩
        exact (hcoord ⟨w, hw⟩).trans (le_mul_of_one_le_left hc₀ (by exact_mod_cast hr))
    exact (le_abs_self _).trans (habs.trans hfw)
  refine ⟨y, ⟨(ε : K) * c_rep, hc_ne, hy_scale⟩, fun i ↦ ?_,
    by rw [hspan_y]; exact hnorm_y₁_le⟩
  rw [NumberField.house, pi_norm_le_iff_of_nonneg (by positivity)]
  intro φ
  let w : InfinitePlace K := InfinitePlace.mk φ
  have hφ_eq : ‖φ (y i : K)‖ = w (ε : K) * w (y₁ i : K) := by
    change w (algebraMap (𝓞 K) K ((ε : 𝓞 K) * y₁ i)) = _
    rw [map_mul, map_mul]
  have hprod_le : w (ε : K) * S w ≤ Real.exp c₁ * P ^ (d : ℝ)⁻¹ := by
    rw [← Real.exp_log (mul_pos (Units.pos_at_place ε w) (hS_pos w)),
      Real.rpow_def_of_pos hP_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := hf_bound w
    dsimp only [L] at h
    rw [div_eq_mul_inv] at h
    linarith
  have hP_le : P ≤ Height.mulHeight x * (M : ℝ) := by
    rw [hP_eq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnorm_y₁_le) (Height.mulHeight_pos x).le
  calc ‖canonicalEmbedding K (y i : K) φ‖
      = w (ε : K) * w (y₁ i : K) := hφ_eq
    _ ≤ w (ε : K) * S w :=
        mul_le_mul_of_nonneg_left (Finite.le_ciSup_of_le i le_rfl) (apply_nonneg w _)
    _ ≤ Real.exp c₁ * P ^ (d : ℝ)⁻¹ := hprod_le
    _ ≤ Real.exp c₁ * (Height.mulHeight x * (M : ℝ)) ^ (d : ℝ)⁻¹ := by gcongr
    _ = C * Height.mulHeight x ^ (d : ℝ)⁻¹ := by
        rw [Real.mul_rpow (Height.mulHeight_pos x).le (Nat.cast_nonneg M)]; dsimp only [C]; ring

/-- **Schanuel Upper Bound** on projective space `ℙⁿ(K)`: for every number field `K` and `n : ℕ`,
there exists `C > 0` such that `#{p ∈ ℙ K (Fin (n + 1) → K) | H_K(p) ≤ B} ≤ C * B ^ (n + 1)`
for all `B ≥ 1`. -/
theorem exists_ncard_proj_mulHeight_le_bound (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      (({p : ℙ K (Fin (n + 1) → K) | p.mulHeight ≤ B}).ncard : ℝ) ≤ C * B ^ (n + 1) := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨C₀, hC₀, _, _, hrep⟩ := exists_balanced_integral_rep K n
  obtain ⟨Ch, hCh, hhouse_cnt⟩ := RingOfIntegers.exists_ncard_house_le_bound K
  set C₁ : ℝ := max 1 C₀
  have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge
  refine ⟨(Ch * C₁ ^ d) ^ (n + 1), by positivity, fun B hB ↦ ?_⟩
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  set R : ℝ := C₁ * B ^ (d : ℝ)⁻¹
  have hR_ge : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC₁_ge (Real.one_le_rpow hB (by positivity))
  set S : Set (𝓞 K) := {β : 𝓞 K | NumberField.house (β : K) ≤ R}
  have hSfin : S.Finite := RingOfIntegers.finite_house_le K R
  set P : Set (ℙ K (Fin (n + 1) → K)) := {p | p.mulHeight ≤ B}
  have hchoose (p : ℙ K (Fin (n + 1) → K)) :
      ∃ y : Fin (n + 1) → 𝓞 K,
        (p ∈ P → (∃ c : K, c ≠ 0 ∧ ∀ i, (y i : K) = c * p.rep i) ∧ ∀ i, y i ∈ S) := by
    by_cases hp : p ∈ P
    · obtain ⟨y, hc, hhouse, -⟩ := hrep p.rep p.rep_ne_zero
      refine ⟨y, fun _ ↦ ⟨hc, fun i ↦ ?_⟩⟩
      have hp_ht : Height.mulHeight p.rep ≤ B := by
        simpa [P, ← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep] using hp
      exact (hhouse i).trans (mul_le_mul (le_max_right 1 C₀)
        (Real.rpow_le_rpow (Height.mulHeight_pos _).le hp_ht (by positivity))
        (by positivity) hC₁_pos.le)
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose g hg using hchoose
  set box : Set (Fin (n + 1) → 𝓞 K) := {y | ∀ i, y i ∈ S}
  have hmaps : Set.MapsTo g P box := fun p hp i ↦ (hg p hp).2 i
  have hinj : Set.InjOn g P := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨c₁, hc₁, h₁⟩ := (hg p₁ hp₁).1
    obtain ⟨c₂, hc₂, h₂⟩ := (hg p₂ hp₂).1
    rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨c₁⁻¹ * c₂, funext fun i ↦ ?_⟩
    have hi : c₂ * p₂.rep i = c₁ * p₁.rep i := by rw [← h₁ i, ← h₂ i, heq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hi, inv_mul_cancel_left₀ hc₁]
  have hbox_fin : box.Finite := Set.Finite.pi' fun _ ↦ hSfin
  have hbox_ncard : box.ncard = S.ncard ^ (n + 1) := by
    have heq_coe : box = ((Fintype.piFinset fun _ : Fin (n + 1) ↦ hSfin.toFinset :
        Finset (Fin (n + 1) → 𝓞 K)) : Set (Fin (n + 1) → 𝓞 K)) := by
      ext y; simp [box]
    rw [heq_coe, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Set.ncard_eq_toFinset_card S hSfin]
  have hP_le : P.ncard ≤ S.ncard ^ (n + 1) := by
    rw [← hinj.ncard_image, ← hbox_ncard]
    exact Set.ncard_le_ncard hmaps.image_subset hbox_fin
  have hS_le : (S.ncard : ℝ) ≤ (Ch * C₁ ^ d) * B := by
    calc (S.ncard : ℝ) ≤ Ch * R ^ d := hhouse_cnt R hR_ge
      _ = Ch * (C₁ ^ d * (B ^ (d : ℝ)⁻¹) ^ d) := by rw [mul_pow]
      _ = (Ch * C₁ ^ d) * B := by rw [Real.rpow_inv_natCast_pow hBpos.le hd_pos.ne']; ring
  calc (P.ncard : ℝ)
      ≤ ((S.ncard : ℝ)) ^ (n + 1) := by exact_mod_cast hP_le
    _ ≤ ((Ch * C₁ ^ d) * B) ^ (n + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le (n + 1)
    _ = (Ch * C₁ ^ d) ^ (n + 1) * B ^ (n + 1) := mul_pow _ _ _

/-- **Dual Hyperplane Counting Bound**: for every number field `K` and `n : ℕ`, there exists
`C > 0` such that the number of `n`-dimensional hyperplanes `H ≤ Fin (n + 1) → K` of relative
height at most `T` is at most `C * T ^ (n + 1)` for all `T ≥ 1`. -/
theorem exists_ncard_hyperplane_relativeSubspaceHeight_le_bound
    (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (({H : Submodule K (Fin (n + 1) → K) |
        Module.finrank K H = n ∧ H.relativeSubspaceHeight ≤ T}).ncard : ℝ) ≤ C * T ^ (n + 1) := by
  obtain ⟨C, hC, hproj⟩ := exists_ncard_proj_mulHeight_le_bound K n
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  let f : ℙ K (Fin (n + 1) → K) → Submodule K (Fin (n + 1) → K) :=
    fun p ↦ (Projectivization.dualHyperplaneEquiv K n p).1
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (Projectivization.dualHyperplaneEquiv K n).injective
  have himg :
      f '' {p : ℙ K (Fin (n + 1) → K) | p.mulHeight ≤ T} =
        {H : Submodule K (Fin (n + 1) → K) |
          Module.finrank K H = n ∧ H.relativeSubspaceHeight ≤ T} := by
    ext H; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(Projectivization.dualHyperplaneEquiv K n p).2,
        by simpa [f, Projectivization.relativeSubspaceHeight_dualHyperplaneEquiv] using hp⟩
    · rintro ⟨hdim, hht⟩
      refine ⟨(Projectivization.dualHyperplaneEquiv K n).symm ⟨H, hdim⟩, ?_, by simp [f]⟩
      have hval : f ((Projectivization.dualHyperplaneEquiv K n).symm ⟨H, hdim⟩) = H := by simp [f]
      have hht' : ((Projectivization.dualHyperplaneEquiv K n).symm ⟨H, hdim⟩).mulHeight =
          H.relativeSubspaceHeight := by
        rw [← Projectivization.relativeSubspaceHeight_dualHyperplaneEquiv]
        exact congrArg Submodule.relativeSubspaceHeight hval
      exact hht'.le.trans hht
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]
  exact hproj T hT

/-- **Plane Covering of Bounded-Height Points in `ℙ³(K)`**: for every number field `K`, there exist
constants `C₁, C₂ > 0` such that for all `B ≥ 1`, the set `P` of projective planes in `K^4` of
relative height at most `C₁ * B ^ (1 / 3)` is finite, has cardinality at most `C₂ * B ^ (4 / 3)`,
and covers every point `p ∈ ℙ³(K)` with `H_K(p) ≤ B`. -/
theorem exists_plane_covering_card_le_rpow_four_div_three (K : Type*) [Field K] [NumberField K] :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ B : ℝ, 1 ≤ B →
      let P : Set (Submodule K (Fin 4 → K)) :=
        {H : Submodule K (Fin 4 → K) |
          Module.finrank K H = 3 ∧ H.relativeSubspaceHeight ≤ C₁ * B ^ (1 / 3 : ℝ)}
      P.Finite ∧ (P.ncard : ℝ) ≤ C₂ * B ^ (4 / 3 : ℝ) ∧
        ∀ p : ℙ K (Fin 4 → K), p.mulHeight ≤ B →
          ∃ H ∈ P, p ∈ Projectivization.subspaceLocus H := by
  let C₁ : ℝ := (NumberField.siegelConst K * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ Module.finrank ℚ K
  have hC₁_ge : 1 ≤ C₁ := one_le_pow₀ <| one_le_mul_of_one_le_of_one_le
    (NumberField.one_le_siegelConst K) (Real.one_le_rpow (by norm_num) (by norm_num))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge
  obtain ⟨C₀, hC₀, hhyp⟩ := exists_ncard_hyperplane_relativeSubspaceHeight_le_bound K 3
  refine ⟨C₁, C₀ * C₁ ^ 4, hC₁_pos, by positivity, fun B hB ↦ ?_⟩
  intro P
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  set T : ℝ := C₁ * B ^ (1 / 3 : ℝ)
  have hT_ge : 1 ≤ T :=
    one_le_mul_of_one_le_of_one_le hC₁_ge (Real.one_le_rpow hB (by norm_num))
  have hP_fin : P.Finite :=
    (Northcott.finite_le (h := Submodule.relativeSubspaceHeight (ι := Fin 4) (K := K)) T).subset
      fun _ hH ↦ hH.2
  have hP_card : (P.ncard : ℝ) ≤ C₀ * C₁ ^ 4 * B ^ (4 / 3 : ℝ) := by
    calc (P.ncard : ℝ) ≤ C₀ * T ^ 4 := hhyp T hT_ge
      _ = C₀ * (C₁ ^ 4 * (B ^ (1 / 3 : ℝ)) ^ 4) := by rw [mul_pow]
      _ = C₀ * C₁ ^ 4 * B ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (B ^ (1 / 3 : ℝ)) 4, ← Real.rpow_mul hBpos.le,
            show (1 / 3 : ℝ) * (4 : ℕ) = (4 / 3 : ℝ) by norm_num]; ring
  refine ⟨hP_fin, hP_card, fun p hpB ↦ ?_⟩
  obtain ⟨H, hdim, hpH, hht⟩ := exists_plane_mem_relativeSubspaceHeight_le p
  exact ⟨H, ⟨hdim, hht.trans (by gcongr)⟩, hpH⟩

end BalancedAndSchanuel

/-! ### Part 4: Quadratic Lower Bound on Projective Lines -/

section QuadraticLowerBound

/-- For any ideal `I` of `𝓞 K`, its absolute norm belongs to `I`. -/
private lemma natCast_absNorm_mem {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} : (I.absNorm : 𝓞 K) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
  have hcard : I.absNorm = Nat.card (𝓞 K ⧸ I) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hcard]
  exact card_nsmul_eq_zero' (x := (1 : 𝓞 K ⧸ I))

/-- Lower bound on the local sup norm at every infinite place from a uniform upper bound on the
house of an integral tuple. -/
private lemma lower_iSup_infinitePlace_of_house_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {y : Fin (n + 1) → 𝓞 K} (hy : y ≠ 0) {C : ℝ} (hC : 1 ≤ C)
    (hhouse : ∀ i, NumberField.house (y i : K) ≤
      C * Height.mulHeight (fun j ↦ (y j : K)) ^ (Module.finrank ℚ K : ℝ)⁻¹)
    (w : InfinitePlace K) :
    C ^ (-(Module.finrank ℚ K : ℝ)) *
        Height.mulHeight (fun j ↦ (y j : K)) ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
      ⨆ i, w (y i : K) := by
  classical
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set H : ℝ := Height.mulHeight (fun j ↦ (y j : K))
  have hH_pos : 0 < H := Height.mulHeight_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC
  have hspan_ne : Ideal.span (Set.range y) ≠ ⊥ := fun hbot ↦ hy <| funext fun i ↦
    Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_range_self i))
  have hN_ge : (1 : ℝ) ≤ (Ideal.span (Set.range y)).absNorm := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_iff_ne_zero.mpr hspan_ne⟩
  have hprod_ge : H ≤ ∏ w' : InfinitePlace K, (⨆ i, w' (y i : K)) ^ w'.mult := by
    rw [← NumberField.mulHeight_mul_absNorm_span_range y]
    exact le_mul_of_one_le_right hH_pos.le hN_ge
  set B : ℝ := C * H ^ (d : ℝ)⁻¹
  have hB_pos : 0 < B := by positivity
  have hw_le (w' : InfinitePlace K) : ⨆ i, w' (y i : K) ≤ B := ciSup_le fun i ↦ by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (NumberField.norm_embedding_le_house (y i : K) w'.embedding).trans (hhouse i)
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun w' : InfinitePlace K ↦ (⨆ i, w' (y i : K)) ^ w'.mult) (Finset.mem_univ w)
  have hsum_erase : ∑ w' ∈ Finset.univ.erase w, w'.mult = d - w.mult := by
    have h := Finset.add_sum_erase Finset.univ (fun w' : InfinitePlace K ↦ w'.mult)
      (Finset.mem_univ w)
    rw [InfinitePlace.sum_mult_eq] at h; omega
  have hmw_le_d : w.mult ≤ d := by
    dsimp only [d]; rw [← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (f := fun w' : InfinitePlace K ↦ w'.mult)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  have herase_le :
      ∏ w' ∈ Finset.univ.erase w, (⨆ i, w' (y i : K)) ^ w'.mult ≤ B ^ (d - w.mult) := by
    calc ∏ w' ∈ Finset.univ.erase w, (⨆ i, w' (y i : K)) ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, B ^ w'.mult :=
          Finset.prod_le_prod₀
            (fun w' _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w' _) _)
            fun w' _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w' _) (hw_le w') _
      _ = B ^ (d - w.mult) := by rw [Finset.prod_pow_eq_pow_sum, hsum_erase]
  have hmw_ge1 : (1 : ℝ) ≤ (w.mult : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero w.mult_ne_zero
  have hsup_nn : 0 ≤ ⨆ i, w (y i : K) := Real.iSup_nonneg_of_nonnegHomClass w _
  have hkey : H ≤ (⨆ i, w (y i : K)) ^ w.mult * B ^ (d - w.mult) := by
    calc H ≤ (⨆ i, w (y i : K)) ^ w.mult *
              ∏ w' ∈ Finset.univ.erase w, (⨆ i, w' (y i : K)) ^ w'.mult :=
          hprod_ge.trans_eq hsplit.symm
      _ ≤ (⨆ i, w (y i : K)) ^ w.mult * B ^ (d - w.mult) := by gcongr
  have hpow_le : (C ^ (-(d : ℝ)) * H ^ (d : ℝ)⁻¹) ^ w.mult ≤ (⨆ i, w (y i : K)) ^ w.mult := by
    have hBd : B ^ (d - w.mult) = C ^ (d - w.mult) * H ^ (((d - w.mult : ℕ) : ℝ) / (d : ℝ)) := by
      dsimp only [B]
      rw [mul_pow, ← Real.rpow_natCast (H ^ (d : ℝ)⁻¹) (d - w.mult), ← Real.rpow_mul hH_pos.le,
        inv_mul_eq_div]
    have hH_split :
        H ^ ((w.mult : ℝ) / (d : ℝ)) * H ^ (((d - w.mult : ℕ) : ℝ) / (d : ℝ)) = H := by
      rw [← Real.rpow_add hH_pos, ← add_div, Nat.cast_sub hmw_le_d, add_sub_cancel,
        div_self hd_ne, Real.rpow_one]
    have hC_step : C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult) ≤ 1 := by
      rw [← Real.rpow_natCast C (d - w.mult), ← Real.rpow_add hC_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos hC ?_
      have hd_sub : ((d - w.mult : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d w.mult
      have hdm : (d : ℝ) ≤ (d : ℝ) * (w.mult : ℝ) := le_mul_of_one_le_right (by positivity) hmw_ge1
      linarith
    have hmul_le : (C ^ (-(d : ℝ)) * H ^ (d : ℝ)⁻¹) ^ w.mult * B ^ (d - w.mult) ≤ H := by
      rw [mul_pow, ← Real.rpow_natCast (C ^ (-(d : ℝ))) w.mult, ← Real.rpow_mul hC_pos.le,
        ← Real.rpow_natCast (H ^ (d : ℝ)⁻¹) w.mult, ← Real.rpow_mul hH_pos.le,
        inv_mul_eq_div, hBd]
      calc C ^ (-(d : ℝ) * (w.mult : ℝ)) * H ^ ((w.mult : ℝ) / (d : ℝ)) *
              (C ^ (d - w.mult) * H ^ (((d - w.mult : ℕ) : ℝ) / (d : ℝ)))
          = (C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult)) *
              (H ^ ((w.mult : ℝ) / (d : ℝ)) * H ^ (((d - w.mult : ℕ) : ℝ) / (d : ℝ))) := by ring
        _ = (C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult)) * H := by rw [hH_split]
        _ ≤ 1 * H := mul_le_mul_of_nonneg_right hC_step hH_pos.le
        _ = H := one_mul H
    exact le_of_mul_le_mul_right (hmul_le.trans hkey) (pow_pos hB_pos _)
  exact le_of_pow_le_pow_left₀ w.mult_ne_zero hsup_nn hpow_le

/-- Elementary `ℤ`-basis lower bound for algebraic integers of bounded house. -/
private lemma exists_lower_ncard_house_le (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      c * R ^ Module.finrank ℚ K ≤ (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) := by
  set d : ℕ := Module.finrank ℚ K
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  let b : Module.Basis (Fin d) ℤ (𝓞 K) :=
    (Module.Free.chooseBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq hcard_idx)
  let M₀ : ℝ := 1 + ∑ j : Fin d, NumberField.house (b j : K)
  have hM₀_ge : 1 ≤ M₀ := by
    have : 0 ≤ ∑ j : Fin d, NumberField.house (b j : K) :=
      Finset.sum_nonneg fun j _ ↦ NumberField.house_nonneg (b j : K)
    linarith
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos hM₀_ge
  refine ⟨M₀⁻¹ ^ d, by positivity, M₀, hM₀_ge, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hM₀_pos hR
  let m : ℕ := ⌊R / M₀⌋₊
  have hm_lt : R / M₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one (R / M₀)
  have hm_le : (m : ℝ) ≤ R / M₀ := Nat.floor_le (by positivity)
  let φ : (Fin d → Fin (m + 1)) → 𝓞 K := fun k ↦ ∑ j : Fin d, (k j : ℤ) • b j
  have hφ_inj : Function.Injective φ := fun k₁ k₂ heq ↦ by
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
    have hzero : ∑ j : Fin d, ((k₁ j : ℤ) - (k₂ j : ℤ)) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heq
    funext j
    have hj := hlin (fun j ↦ (k₁ j : ℤ) - (k₂ j : ℤ)) hzero j
    exact Fin.ext (by omega)
  have hφ_mem (k : Fin d → Fin (m + 1)) : NumberField.house (φ k : K) ≤ R := by
    rw [NumberField.house, pi_norm_le_iff_of_nonneg hR_pos.le]
    intro σ
    have hval : σ (φ k : K) = ∑ j : Fin d, ((k j : ℕ) : ℂ) * σ (b j : K) := by
      simp [φ, map_sum, zsmul_eq_mul, map_mul]
    calc ‖canonicalEmbedding K (φ k : K) σ‖
        = ‖∑ j : Fin d, ((k j : ℕ) : ℂ) * σ (b j : K)‖ := by rw [← hval]; rfl
      _ ≤ ∑ j : Fin d, ‖((k j : ℕ) : ℂ) * σ (b j : K)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, (m : ℝ) * NumberField.house (b j : K) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (k j).isLt)
              (NumberField.norm_embedding_le_house (b j : K) σ) (norm_nonneg _) (Nat.cast_nonneg m)
      _ = (m : ℝ) * ∑ j : Fin d, NumberField.house (b j : K) := (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℝ) * M₀ :=
          mul_le_mul_of_nonneg_left (by dsimp only [M₀]; linarith) (Nat.cast_nonneg m)
      _ ≤ (R / M₀) * M₀ := mul_le_mul_of_nonneg_right hm_le hM₀_pos.le
      _ = R := div_mul_cancel₀ R hM₀_pos.ne'
  have hcard_le : (m + 1) ^ d ≤ ({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard := by
    calc (m + 1) ^ d = (Set.univ : Set (Fin d → Fin (m + 1))).ncard := by
          rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      _ = (φ '' Set.univ).ncard := (Set.ncard_image_of_injective _ hφ_inj).symm
      _ ≤ ({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨k, -, rfl⟩; exact hφ_mem k)
            (RingOfIntegers.finite_house_le K R)
  calc M₀⁻¹ ^ d * R ^ d = (R / M₀) ^ d := by rw [div_eq_inv_mul, mul_pow]
    _ ≤ ((m : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) hm_lt.le d
    _ = (((m + 1) ^ d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) := by exact_mod_cast hcard_le

private lemma projLine_fiber_card_le {K : Type*} [Field K] [NumberField K]
    [DecidableEq (ℙ K (Fin 2 → K))] {Ch C₁ C_rep B : ℝ} {M : ℕ}
    (hC₁_ge : 1 ≤ C₁) (hC_rep_le : C_rep ≤ C₁) (hM1 : 1 ≤ M) (hB_pos : 0 < B)
    (hhouse_hi : ∀ R : ℝ, 1 ≤ R →
      (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) ≤ Ch * R ^ Module.finrank ℚ K)
    (hrep : ∀ x : Fin 2 → K, x ≠ 0 → ∃ y : Fin 2 → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ i, (y i : K) = c * x i) ∧
      (∀ i, NumberField.house (y i : K) ≤
        C_rep * Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹) ∧
      (Ideal.span (Set.range y)).absNorm ≤ M)
    {Afin : Finset (Fin 2 → 𝓞 K)}
    (hAfin_house : ∀ v ∈ Afin, ∀ i : Fin 2,
      NumberField.house (v i : K) ≤ B ^ (Module.finrank ℚ K : ℝ)⁻¹)
    (hAfin_ne : ∀ v ∈ Afin, v ≠ 0) (projOf : (Fin 2 → 𝓞 K) → ℙ K (Fin 2 → K))
    (hprojOf : ∀ (v : Fin 2 → 𝓞 K) (hv : (fun i ↦ (v i : K)) ≠ 0),
      projOf v = Projectivization.mk K (fun i ↦ (v i : K)) hv)
    {p : ℙ K (Fin 2 → K)} (hpB : p.mulHeight ≤ B) :
    let d := Module.finrank ℚ K
    ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤
      Ch * ((M : ℝ) * C₁ ^ d) ^ d * B / p.mulHeight := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge
  have hC₂_ge : 1 ≤ (M : ℝ) * C₁ ^ d :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM1) (one_le_pow₀ hC₁_ge)
  obtain ⟨y, ⟨c, hc0, hyc⟩, hy_house, hy_norm⟩ := hrep p.rep p.rep_ne_zero
  have hy_ne : y ≠ 0 := fun h0 ↦ p.rep_ne_zero <| funext fun i ↦ by
    have hi := hyc i
    rw [h0, Pi.zero_apply, RingOfIntegers.coe_eq_algebraMap, map_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hc0
  have hyK_eq : (fun i ↦ (y i : K)) = c • p.rep := funext hyc
  have hy_ht : Height.mulHeight (fun i ↦ (y i : K)) = p.mulHeight := by
    rw [hyK_eq, Height.mulHeight_smul_eq_mulHeight p.rep hc0,
      ← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep]
  have hI_ne : Ideal.span (Set.range y) ≠ ⊥ := fun hbot ↦ hy_ne <| funext fun i ↦
    Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_range_self i))
  set N : ℕ := (Ideal.span (Set.range y)).absNorm
  have hN_pos : 0 < N := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_iff_ne_zero.mpr hI_ne⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (natCast_absNorm_mem (I := Ideal.span (Set.range y)))
  let zMap : (Fin 2 → 𝓞 K) → 𝓞 K := fun v ↦ ∑ i : Fin 2, r i * v i
  have hratio (v : Fin 2 → 𝓞 K) (hv : v ∈ Afin.filter fun v ↦ projOf v = p) :
      ∃ t : K, t ≠ 0 ∧ (∀ i, (v i : K) = t * (y i : K)) ∧ (zMap v : K) = t * (N : K) := by
    obtain ⟨hvA, hvp⟩ := Finset.mem_filter.mp hv
    have hvK : (fun i ↦ (v i : K)) ≠ 0 :=
      mt RingOfIntegers.coe_tuple_eq_zero_iff.mp (hAfin_ne v hvA)
    have hmk_eq : Projectivization.mk K (fun i ↦ (v i : K)) hvK = p := by rwa [hprojOf v hvK] at hvp
    have hyK_ne : (fun i ↦ (y i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hy_ne
    have hp_eq_y : p = Projectivization.mk K (fun i ↦ (y i : K)) hyK_ne := by
      rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨c⁻¹, by rw [hyK_eq, inv_smul_smul₀ hc0]⟩
    rw [hp_eq_y, Projectivization.mk_eq_mk_iff'] at hmk_eq
    obtain ⟨u, hu⟩ := hmk_eq
    have hvu (i : Fin 2) : (v i : K) = u * (y i : K) := (congrFun hu i).symm
    refine ⟨u, fun h0 ↦ hvK (by rw [← hu, h0, zero_smul]), hvu, ?_⟩
    have hhr : (N : K) = ∑ i : Fin 2, (r i : K) * (y i : K) := by
      simpa [map_sum, smul_eq_mul, map_mul] using (congrArg (algebraMap (𝓞 K) K) hr).symm
    calc (zMap v : K) = ∑ i : Fin 2, (r i : K) * (u * (y i : K)) := by
          simp only [zMap, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap, hvu]
      _ = u * ∑ i : Fin 2, (r i : K) * (y i : K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = u * (N : K) := by rw [← hhr]
  have hz_inj : Set.InjOn zMap (Afin.filter fun v ↦ projOf v = p : Set (Fin 2 → 𝓞 K)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨t₁, -, hv₁_eq, hz₁⟩ := hratio v₁ hv₁; obtain ⟨t₂, -, hv₂_eq, hz₂⟩ := hratio v₂ hv₂
    have ht_eq : t₁ = t₂ :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne') (by rw [← hz₁, ← hz₂, heq])
    funext i; exact RingOfIntegers.coe_injective (by
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        hv₁_eq i, hv₂_eq i, ht_eq])
  set Rz : ℝ := (M : ℝ) * C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹
  have hRz_ge : 1 ≤ Rz := one_le_mul_of_one_le_of_one_le hC₂_ge
    (Real.one_le_rpow ((one_le_div p.mulHeight_pos).mpr hpB) (by positivity))
  have hz_mem (v : Fin 2 → 𝓞 K) (hv : v ∈ Afin.filter fun v ↦ projOf v = p) :
      NumberField.house (zMap v : K) ≤ Rz := by
    obtain ⟨t, -, hv_eq, hz_eq⟩ := hratio v hv
    rw [NumberField.house, pi_norm_le_iff_of_nonneg (by positivity)]; intro σ
    let w : InfinitePlace K := InfinitePlace.mk σ
    have hlo_w : C₁ ^ (-(d : ℝ)) * p.mulHeight ^ (d : ℝ)⁻¹ ≤ ⨆ i, w (y i : K) := by
      rw [← hy_ht]; refine lower_iSup_infinitePlace_of_house_le hy_ne hC₁_ge (fun i ↦ ?_) w
      rw [hy_ht]; exact (hy_house i).trans (by
        rw [← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep]
        exact mul_le_mul_of_nonneg_right hC_rep_le (Real.rpow_nonneg p.mulHeight_pos.le _))
    have hhi_w : w t * (⨆ i, w (y i : K)) ≤ B ^ (d : ℝ)⁻¹ := by
      rw [Real.mul_iSup_of_nonneg (apply_nonneg w t)]; refine ciSup_le fun i ↦ ?_
      rw [← map_mul, ← hv_eq i, ← InfinitePlace.norm_embedding_eq]
      exact (NumberField.norm_embedding_le_house (v i : K) w.embedding).trans
        (hAfin_house v (Finset.mem_filter.mp hv).1 i)
    have hwt_le : w t ≤ C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹ := by
      refine ((le_div_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_left hlo_w (apply_nonneg w t)).trans hhi_w)).trans_eq ?_
      rw [Real.div_rpow hB_pos.le p.mulHeight_pos.le, Real.rpow_neg hC₁_pos.le, Real.rpow_natCast]
      field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos p.mulHeight_pos _).ne']
    calc ‖canonicalEmbedding K (zMap v : K) σ‖
        = w t * (N : ℝ) := by
          change w (zMap v : K) = _; rw [hz_eq, map_mul, InfinitePlace.map_natCast]
      _ ≤ (C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹) * (M : ℝ) :=
          mul_le_mul hwt_le (by exact_mod_cast hy_norm) (Nat.cast_nonneg N) (by positivity)
      _ = Rz := by dsimp only [Rz]; ring
  have hcard_z : (Afin.filter fun v ↦ projOf v = p).card ≤
      ({β : 𝓞 K | NumberField.house (β : K) ≤ Rz}).ncard := by
    rw [← Set.ncard_coe_finset, ← hz_inj.ncard_image]
    exact Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hz_mem v hv)
      (RingOfIntegers.finite_house_le K Rz)
  calc ((Afin.filter fun v ↦ projOf v = p).card : ℝ)
      ≤ (({β : 𝓞 K | NumberField.house (β : K) ≤ Rz}).ncard : ℝ) := by exact_mod_cast hcard_z
    _ ≤ Ch * Rz ^ d := hhouse_hi Rz hRz_ge
    _ = Ch * ((M : ℝ) * C₁ ^ d) ^ d * B / p.mulHeight := by
        rw [mul_pow, Real.rpow_inv_natCast_pow (div_nonneg hB_pos.le p.mulHeight_pos.le)
          hd_pos.ne']; ring

private lemma projLine_dyadic_lo_sum_le {K : Type*} [Field K] [NumberField K]
    {C_sch C₃ δ B : ℝ} (hC_sch : 0 < C_sch) (hC₃ : 0 < C₃) (hδ : 0 < δ) (hB : 0 < B)
    (hδB_ge1 : 1 ≤ δ * B) (hsch : ∀ T : ℝ, 1 ≤ T →
      (({p : ℙ K (Fin 2 → K) | p.mulHeight ≤ T}).ncard : ℝ) ≤ C_sch * T ^ 2)
    {Pfin Plo : Finset (ℙ K (Fin 2 → K))} (hPlo : ∀ p ∈ Plo, p ∈ Pfin ∧ p.mulHeight ≤ δ * B)
    {f : ℙ K (Fin 2 → K) → ℕ} (hfiber : ∀ p ∈ Pfin, (f p : ℝ) ≤ C₃ * B / p.mulHeight) :
    ∑ p ∈ Plo, (f p : ℝ) ≤ 8 * C_sch * C₃ * δ * B ^ 2 := by
  classical
  let K₀ : ℕ := Nat.log 2 ⌊δ * B⌋₊
  have h2K₀_le : (2 : ℝ) ^ K₀ ≤ δ * B :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hδB_ge1).ne' :
      (2 : ℝ) ^ K₀ ≤ (⌊δ * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  let shell (k : ℕ) : Finset (ℙ K (Fin 2 → K)) :=
    Pfin.filter fun p ↦ (2 : ℝ) ^ k ≤ p.mulHeight ∧ p.mulHeight < (2 : ℝ) ^ (k + 1)
  have hshell_disj : Set.PairwiseDisjoint (Finset.range (K₀ + 1) : Set ℕ) shell := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.2, h2.1, (pow_le_pow_right₀ (by norm_num) hlt : (2 : ℝ) ^ (k₁ + 1) ≤ 2 ^ k₂)]
    · linarith [h2.2, h1.1, (pow_le_pow_right₀ (by norm_num) hgt : (2 : ℝ) ^ (k₂ + 1) ≤ 2 ^ k₁)]
  have hPlo_sub : Plo ⊆ (Finset.range (K₀ + 1)).biUnion shell := by
    intro p hp; obtain ⟨hpP, hpδ⟩ := hPlo p hp; let k : ℕ := Nat.log 2 ⌊p.mulHeight⌋₊
    have hk_le : (2 : ℝ) ^ k ≤ p.mulHeight :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr p.one_le_mulHeight).ne' :
        (2 : ℝ) ^ k ≤ (⌊p.mulHeight⌋₊ : ℝ)).trans (Nat.floor_le p.mulHeight_pos.le)
    have hk_lt : p.mulHeight < (2 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊p.mulHeight⌋₊)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.floor_mono hpδ))), Finset.mem_filter.mpr ⟨hpP, hk_le, hk_lt⟩⟩
  have hshell_bound (k : ℕ) :
      ∑ p ∈ shell k, (f p : ℝ) ≤ 4 * C_sch * C₃ * B * (2 : ℝ) ^ k := by
    have hshell_card : (shell k).card ≤
        ({p : ℙ K (Fin 2 → K) | p.mulHeight ≤ (2 : ℝ) ^ (k + 1)}).ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.le)
        (Northcott.finite_le (h := Projectivization.mulHeight) _)
    have hcard_le : ((shell k).card : ℝ) ≤ C_sch * ((2 : ℝ) ^ (k + 1)) ^ 2 :=
      (Nat.cast_le.mpr hshell_card).trans (hsch ((2 : ℝ) ^ (k + 1)) (one_le_pow₀ (by norm_num)))
    calc ∑ p ∈ shell k, (f p : ℝ)
        ≤ ∑ _p ∈ shell k, (C₃ * B / (2 : ℝ) ^ k) := Finset.sum_le_sum fun p hp ↦
          (hfiber p (Finset.mem_filter.mp hp).1).trans (div_le_div_of_nonneg_left
            (by positivity) (by positivity) (Finset.mem_filter.mp hp).2.1)
      _ = ((shell k).card : ℝ) * (C₃ * B / (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_sch * ((2 : ℝ) ^ (k + 1)) ^ 2) * (C₃ * B / (2 : ℝ) ^ k) := by gcongr
      _ = 4 * C_sch * C₃ * B * (2 : ℝ) ^ k := by
          have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ]; field_simp [h2ne]; ring
  have hgeom : ∑ k ∈ Finset.range (K₀ + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K₀ := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K₀ + 1)]
    have : (2 : ℝ) ^ (K₀ + 1) = 2 * (2 : ℝ) ^ K₀ := by ring
    linarith
  calc ∑ p ∈ Plo, (f p : ℝ)
      ≤ ∑ p ∈ (Finset.range (K₀ + 1)).biUnion shell, (f p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hPlo_sub fun _ _ _ ↦ Nat.cast_nonneg _
    _ = ∑ k ∈ Finset.range (K₀ + 1), ∑ p ∈ shell k, (f p : ℝ) := Finset.sum_biUnion hshell_disj
    _ ≤ ∑ k ∈ Finset.range (K₀ + 1), (4 * C_sch * C₃ * B * (2 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ hshell_bound k
    _ = (4 * C_sch * C₃ * B) * ∑ k ∈ Finset.range (K₀ + 1), (2 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * C_sch * C₃ * B) * (2 * (δ * B)) :=
        mul_le_mul_of_nonneg_left (hgeom.trans (by linarith)) (by positivity)
    _ = 8 * C_sch * C₃ * δ * B ^ 2 := by ring

/-- **Quadratic Lower Bound on `ℙ¹(K)`**: over every number field `K`, there exist `c > 0` and
`B₀ ≥ 1` such that `c * B ^ 2 ≤ #{p ∈ ℙ K (Fin 2 → K) | H_K(p) ≤ B}` for all `B ≥ B₀`. -/
theorem exists_sq_le_ncard_projLine_mulHeight (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c * B ^ 2 ≤ (({p : ℙ K (Fin 2 → K) | p.mulHeight ≤ B}).ncard : ℝ) := by
  classical
  set d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨c_lo, hc_lo, R₀, hR₀, hhouse_lo⟩ := exists_lower_ncard_house_le K
  obtain ⟨Ch, hCh, hhouse_hi⟩ := RingOfIntegers.exists_ncard_house_le_bound K
  obtain ⟨C_rep, hC_rep, M, hM1, hrep⟩ := exists_balanced_integral_rep K 1
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_ncard_proj_mulHeight_le_bound K 1
  set C₁ : ℝ := max 1 C_rep; have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  set C₃ : ℝ := Ch * ((M : ℝ) * C₁ ^ d) ^ d; have hC₃_pos : 0 < C₃ := by positivity
  set c₁ : ℝ := c_lo ^ 2 / 2; have hc₁_pos : 0 < c₁ := by positivity
  set δ : ℝ := min 1 (c₁ / (16 * C_sch * C₃)); have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  set B₀ : ℝ := max (max (R₀ ^ d) (2 / c_lo)) δ⁻¹
  have hB₀_ge1 : 1 ≤ B₀ := (one_le_pow₀ hR₀).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₁ * δ / (2 * C₃), by positivity, B₀, hB₀_ge1, fun B hB ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (hB₀_ge1.trans hB)
  set R : ℝ := B ^ (d : ℝ)⁻¹; have hR_pos : 0 < R := Real.rpow_pos_of_pos hB_pos _
  have hR_pow : R ^ d = B := Real.rpow_inv_natCast_pow hB_pos.le hd_pos.ne'
  have hR_ge : R₀ ≤ R := le_of_pow_le_pow_left₀ hd_pos.ne' hR_pos.le
    (hR_pow.symm ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans hB)
  set S : Set (𝓞 K) := {β : 𝓞 K | NumberField.house (β : K) ≤ R}
  have hSfin : S.Finite := RingOfIntegers.finite_house_le K R; set Sfin := hSfin.toFinset
  have hS_lower : c_lo * B ≤ (Sfin.card : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card S hSfin, ← hR_pow]; exact hhouse_lo R hR_ge
  have hS_ge2 : (2 : ℝ) ≤ (Sfin.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_left _ _)).trans hB) hc_lo.le
    rw [mul_div_cancel₀ _ hc_lo.ne'] at hmul; exact hmul.trans hS_lower
  set Afin : Finset (Fin 2 → 𝓞 K) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Sfin).filter (fun v ↦ v ≠ 0)
  have hAfin_card : c₁ * B ^ 2 ≤ (Afin.card : ℝ) := by
    have h0_mem : (0 : Fin 2 → 𝓞 K) ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Sfin) := by
      rw [Fintype.mem_piFinset]; intro i; rw [Set.Finite.mem_toFinset]
      change NumberField.house ((0 : 𝓞 K) : K) ≤ R
      rw [RingOfIntegers.coe_eq_algebraMap, map_zero, NumberField.house, map_zero, norm_zero]
      exact hR_pos.le
    have hcard_eq : (Afin.card : ℝ) = (Sfin.card : ℝ) ^ 2 - 1 := by
      rw [show Afin = (Fintype.piFinset fun _ : Fin 2 ↦ Sfin).erase 0 from by
          ext v; simp [Afin, and_comm], Finset.card_erase_of_mem h0_mem, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpos1 : 1 ≤ Sfin.card ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (show (1 : ℝ) ≤ (Sfin.card : ℝ) by linarith))
      rw [Nat.cast_sub hpos1, Nat.cast_pow, Nat.cast_one]
    rw [hcard_eq]; have hsq := pow_le_pow_left₀ (by positivity) hS_lower 2
    rw [mul_pow] at hsq; dsimp only [c₁]; nlinarith
  set P : Set (ℙ K (Fin 2 → K)) := {p | p.mulHeight ≤ B}
  have hPfin : P.Finite := Northcott.finite_le (h := Projectivization.mulHeight) B
  set Pfin : Finset (ℙ K (Fin 2 → K)) := hPfin.toFinset
  let projOf : (Fin 2 → 𝓞 K) → ℙ K (Fin 2 → K) := fun v ↦
    if hv : (fun i ↦ (v i : K)) ≠ 0 then Projectivization.mk K (fun i ↦ (v i : K)) hv
    else Projectivization.mk K ![1, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
  have hAfin_house (v : Fin 2 → 𝓞 K) (hv : v ∈ Afin) (i : Fin 2) :
      NumberField.house (v i : K) ≤ R :=
    (Set.Finite.mem_toFinset hSfin).mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)
  have hproj_mem (v : Fin 2 → 𝓞 K) (hv : v ∈ Afin) : projOf v ∈ Pfin := by
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hvK : (fun i ↦ (v i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hv0
    rw [Set.Finite.mem_toFinset]; change (projOf v).mulHeight ≤ B
    rw [show projOf v = Projectivization.mk K (fun i ↦ (v i : K)) hvK from
      dite_eq_left (c := (fun i ↦ (v i : K)) ≠ 0) hvK, Projectivization.mulHeight_mk, ← hR_pow]
    exact NumberField.mulHeight_le_pow_finrank_of_forall_le hv0 fun i w ↦ by
      rw [← InfinitePlace.norm_embedding_eq]
      exact (NumberField.norm_embedding_le_house (v i : K) w.embedding).trans (hAfin_house v hv i)
  have hfiber (p : ℙ K (Fin 2 → K)) (hp : p ∈ Pfin) :
      ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤ C₃ * B / p.mulHeight :=
    projLine_fiber_card_le hC₁_ge (le_max_right 1 C_rep) hM1 hB_pos hhouse_hi hrep hAfin_house
      (fun v hv ↦ (Finset.mem_filter.mp hv).2) projOf
      (fun v hv ↦ dite_eq_left (c := (fun i ↦ (v i : K)) ≠ 0) hv)
      ((Set.Finite.mem_toFinset hPfin).mp hp)
  have hsum_fibers : (Afin.card : ℝ) =
      ∑ p ∈ Pfin, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun v hv ↦ hproj_mem v hv
  set Plo := Pfin.filter fun p ↦ p.mulHeight ≤ δ * B
  set Phi := Pfin.filter fun p ↦ ¬ (p.mulHeight ≤ δ * B)
  have hsum_split : ∑ p ∈ Pfin, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) =
      ∑ p ∈ Plo, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) +
      ∑ p ∈ Phi, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Pfin (fun p ↦ p.mulHeight ≤ δ * B) _).symm
  have hhi_sum : ∑ p ∈ Phi, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤
      (C₃ / δ) * (Pfin.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ Phi, (C₃ / δ) := Finset.sum_le_sum fun p hp ↦ by
          have hp_gt : δ * B < p.mulHeight := lt_of_not_ge (Finset.mem_filter.mp hp).2
          calc ((Afin.filter fun v ↦ projOf v = p).card : ℝ)
              ≤ C₃ * B / p.mulHeight := hfiber p (Finset.mem_filter.mp hp).1
            _ ≤ C₃ * B / (δ * B) := div_le_div_of_nonneg_left (by positivity)
                (mul_pos hδ_pos hB_pos) hp_gt.le
            _ = C₃ / δ := by field_simp [hδ_pos.ne', hB_pos.ne']
      _ = (Phi.card : ℝ) * (C₃ / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Pfin.card : ℝ) * (C₃ / δ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
      _ = (C₃ / δ) * (Pfin.card : ℝ) := mul_comm _ _
  have hδB_ge1 : 1 ≤ δ * B := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hB) hδ_pos.le
    rwa [mul_inv_cancel₀ hδ_pos.ne'] at this
  have hlo_sum : ∑ p ∈ Plo, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤ (c₁ / 2) * B ^ 2 := by
    refine (projLine_dyadic_lo_sum_le hC_sch hC₃_pos hδ_pos hB_pos hδB_ge1 hsch
      (fun p hp ↦ Finset.mem_filter.mp hp) hfiber).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (c₁ / (16 * C_sch * C₃)))
      (by positivity : 0 ≤ 8 * C_sch * C₃)
    have h2 : 8 * C_sch * C₃ * (c₁ / (16 * C_sch * C₃)) = c₁ / 2 := by
      field_simp [hC_sch.ne', hC₃_pos.ne']; ring
    linarith
  have hfinal : (c₁ / 2) * B ^ 2 ≤ (C₃ / δ) * (Pfin.card : ℝ) := by
    linarith [hAfin_card, hsum_fibers, hsum_split, hlo_sum, hhi_sum]
  rw [Set.ncard_eq_toFinset_card P hPfin,
    show (c₁ * δ / (2 * C₃)) * B ^ 2 = (δ / C₃) * ((c₁ / 2) * B ^ 2) by field_simp [hC₃_pos.ne']]
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity : 0 ≤ δ / C₃)
  have hcancel : δ / C₃ * (C₃ / δ * (Pfin.card : ℝ)) = (Pfin.card : ℝ) := by
    field_simp [hC₃_pos.ne', hδ_pos.ne']
  linarith

/-- **Quadratic Lower Bound on Any Projective Line in `ℙⁿ(K)`**: for every number field `K`,
every `n : ℕ`, and every 2-dimensional subspace `L ≤ Fin (n + 1) → K`, there exist `c > 0` and
`B₀ ≥ 1` such that `c * B ^ 2 ≤ #{p ∈ subspaceLocus L | H_K(p) ≤ B}` for all `B ≥ B₀`. -/
theorem exists_sq_le_ncard_subspaceLocus_line {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {L : Submodule K (Fin (n + 1) → K)} (hL : Module.finrank K L = 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c * B ^ 2 ≤ (({p ∈ Projectivization.subspaceLocus L | p.mulHeight ≤ B}).ncard : ℝ) := by
  let b : Module.Basis (Fin 2) K L := (Module.finBasis K L).reindex (finCongr hL)
  let f : (Fin 2 → K) →ₗ[K] (Fin (n + 1) → K) := L.subtype.comp b.equivFun.symm.toLinearMap
  have hf_inj : Function.Injective f := L.subtype_injective.comp b.equivFun.symm.injective
  let Cf : ℝ := Nat.card (Fin 2) ^ Height.totalWeight K *
    (LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin (n + 1))) f).mulHeight
  have hCf_ge : 1 ≤ Cf := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by rw [Nat.card_fin]; norm_num)) (Matrix.one_le_mulHeight _)
  have hCf_pos : 0 < Cf := lt_of_lt_of_le one_pos hCf_ge
  obtain ⟨c₀, hc₀, B₁, hB₁, hline⟩ := exists_sq_le_ncard_projLine_mulHeight K
  refine ⟨c₀ / Cf ^ 2, by positivity, Cf * B₁, one_le_mul_of_one_le_of_one_le hCf_ge hB₁,
    fun B hB ↦ ?_⟩
  have hB_div : B₁ ≤ B / Cf := (le_div_iff₀ hCf_pos).mpr (by linarith)
  have hmaps : Set.MapsTo (Projectivization.map f hf_inj)
      {q : ℙ K (Fin 2 → K) | q.mulHeight ≤ B / Cf}
      {p ∈ Projectivization.subspaceLocus L | p.mulHeight ≤ B} := fun q hq ↦ by
    refine ⟨?_, (Projectivization.mulHeight_map_le hf_inj q).trans
      ((mul_le_mul_of_nonneg_left hq hCf_pos.le).trans_eq (mul_div_cancel₀ B hCf_pos.ne'))⟩
    induction q using Projectivization.ind with | h x hx =>
      rw [Projectivization.map_mk, Projectivization.mem_subspaceLocus_mk_iff]
      exact (b.equivFun.symm x).2
  have hfin : ({p ∈ Projectivization.subspaceLocus L | p.mulHeight ≤ B}).Finite :=
    (Northcott.finite_le (h := Projectivization.mulHeight) B).subset fun _ hp ↦ hp.2
  have hcard_le :
      ({q : ℙ K (Fin 2 → K) | q.mulHeight ≤ B / Cf}).ncard ≤
        ({p ∈ Projectivization.subspaceLocus L | p.mulHeight ≤ B}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Projectivization.map_injective f hf_inj)]
    exact Set.ncard_le_ncard hmaps.image_subset hfin
  calc c₀ / Cf ^ 2 * B ^ 2 = c₀ * (B / Cf) ^ 2 := by rw [div_pow]; ring
    _ ≤ (({q : ℙ K (Fin 2 → K) | q.mulHeight ≤ B / Cf}).ncard : ℝ) := hline (B / Cf) hB_div
    _ ≤ (({p ∈ Projectivization.subspaceLocus L | p.mulHeight ≤ B}).ncard : ℝ) :=
        Nat.cast_le.mpr hcard_le

end QuadraticLowerBound

/-! ### Part 5: Paredes–Sasyk Relative-Height Curve Point Counting -/

section CurveCounting

/-- **Relative-Height Curve Point Counting** (Paredes–Sasyk / Brunebarbe–Maculan): for every
relevant homogeneous prime ideal `I` of Hilbert dimension `1` and degree `e` over a number field
`K`, and every `ε > 0`, there exists `C > 0` such that
`#{p ∈ V(I)(K) | H_K(p) ≤ B} ≤ C * B ^ (2 / e + ε)` for all `B ≥ 1`. -/
theorem curve_point_counting_mulHeight
    {K : Type*} [Field K] [NumberField K] {M e : ℕ} {ε : ℝ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I 1 e) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ({p ∈ Projectivization.idealZeroLocus I | p.mulHeight ≤ B}.ncard : ℝ) ≤
        C * B ^ (2 / (e : ℝ) + ε) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hIDimDeg.one_le_deg
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let ε' : ℝ := ε * (e : ℝ) / 2
  obtain ⟨C, hC, hbm⟩ :=
    curve_point_counting_of_brunebarbeMaculan hIHom hIPrime hIRel hIDimDeg (by positivity : 0 < ε')
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB
  set B' : ℝ := B ^ (d : ℝ)⁻¹
  have hset :
      {p ∈ Projectivization.idealZeroLocus I | p.mulHeight ≤ B} =
        {p ∈ Projectivization.idealZeroLocus I | p.absMulHeight ≤ B'} := by
    ext p
    simp only [Set.mem_ofPred_eq, Projectivization.absMulHeight_def, B']
    refine and_congr_right fun _ ↦ ⟨fun h ↦ Real.rpow_le_rpow p.mulHeight_pos.le h (by positivity),
      fun h ↦ ?_⟩
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg p.mulHeight_pos.le _) h d
    rwa [Real.rpow_inv_natCast_pow p.mulHeight_pos.le hd_pos.ne',
      Real.rpow_inv_natCast_pow hB_pos.le hd_pos.ne'] at hpow
  rw [hset]
  refine (hbm B' (Real.one_le_rpow hB (by positivity))).trans_eq ?_
  dsimp only [B', ε']
  rw [← Real.rpow_mul hB_pos.le]
  congr 2
  dsimp only [d] at hd_ne ⊢
  field_simp [hd_ne, he_pos.ne']

/-- **Degree `≥ 2` Relative-Height Curve Point Counting**: when the curve degree satisfies `2 ≤ e`,
every `ε > 0` yields `C > 0` with `#{p ∈ V(I)(K) | H_K(p) ≤ B} ≤ C * B ^ (1 + ε)` for `B ≥ 1`. -/
theorem curve_point_counting_mulHeight_of_two_le
    {K : Type*} [Field K] [NumberField K] {M e : ℕ} {ε : ℝ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I 1 e) (he2 : 2 ≤ e) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ({p ∈ Projectivization.idealZeroLocus I | p.mulHeight ≤ B}.ncard : ℝ) ≤
        C * B ^ (1 + ε) := by
  obtain ⟨C, hC, hcnt⟩ := curve_point_counting_mulHeight hIHom hIPrime hIRel hIDimDeg hε
  refine ⟨C, hC, fun B hB ↦ (hcnt B hB).trans ?_⟩
  have he_ge : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
  have hdiv_le : 2 / (e : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr he_ge
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) hC.le

end CurveCounting

end NumberField

/-! ### Part 6: Concrete `[Nontrivial]` witnesses over `ℚ` -/

namespace Projectivization

/-- Witness over `ℚ`: the coordinate hyperplane `{x₃ = 0}` in `ℚ⁴` (dual to `[0 : 0 : 0 : 1]`) has
dimension `3` and relative subspace height `1`. -/
theorem relativeSubspaceHeight_coordHyperplane_rat :
    let p : ℙ ℚ (Fin 4 → ℚ) := mk ℚ ![(0 : ℚ), 0, 0, 1] (fun h0 ↦ one_ne_zero (congrFun h0 3))
    Module.finrank ℚ (dualHyperplaneEquiv ℚ 3 p).1 = 3 ∧
      (dualHyperplaneEquiv ℚ 3 p).1.relativeSubspaceHeight = 1 := by
  intro p
  refine ⟨(dualHyperplaneEquiv ℚ 3 p).2, ?_⟩
  rw [relativeSubspaceHeight_dualHyperplaneEquiv, mulHeight_mk,
    show ![(0 : ℚ), 0, 0, 1] = ((↑) : ℤ → ℚ) ∘ ![(0 : ℤ), 0, 0, 1] by ext i; fin_cases i <;> simp,
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide : (Finset.univ : Finset (Fin 4)).gcd
      ![(0 : ℤ), 0, 0, 1] = 1),
    show (⨆ i : Fin 4, |![(0 : ℤ), 0, 0, 1] i|) = 1 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
        (Finite.le_ciSup_of_le (3 : Fin 4) (by simp)), Int.cast_one]

/-- Witness over `ℚ`: `[1 : 0 : 0 : 0]` belongs to the projective locus of `{x₃ = 0}`. -/
theorem mem_subspaceLocus_coordHyperplane_rat :
    mk ℚ ![(1 : ℚ), 0, 0, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0)) ∈ subspaceLocus
      (dualHyperplaneEquiv ℚ 3
        (mk ℚ ![(0 : ℚ), 0, 0, 1] (fun h0 ↦ one_ne_zero (congrFun h0 3)))).1 := by
  rw [mem_subspaceLocus_mk_iff, dualHyperplaneEquiv_mk, Submodule.mem_euclideanDual_span]
  intro y hy; rw [Set.mem_singleton_iff.mp hy]; simp [dotProduct, Fin.sum_univ_four]

/-- Witness over `ℚ`: `[0 : 0 : 0 : 1]` does not belong to the projective locus of `{x₃ = 0}`. -/
theorem notMem_subspaceLocus_coordHyperplane_rat :
    mk ℚ ![(0 : ℚ), 0, 0, 1] (fun h0 ↦ one_ne_zero (congrFun h0 3)) ∉ subspaceLocus
      (dualHyperplaneEquiv ℚ 3
        (mk ℚ ![(0 : ℚ), 0, 0, 1] (fun h0 ↦ one_ne_zero (congrFun h0 3)))).1 := by
  rw [mem_subspaceLocus_mk_iff, dualHyperplaneEquiv_mk, Submodule.mem_euclideanDual_span]
  intro h; have h0 := h (Set.mem_singleton _); simp [dotProduct, Fin.sum_univ_four] at h0

/-- Nontrivial height witness over `ℚ`: the hyperplane `{x₀ + 2 x₁ = 0}` in `ℚ⁴` (dual to
`[1 : 2 : 0 : 0]`) has relative subspace height `2`. -/
theorem relativeSubspaceHeight_dualHyperplane_one_two_rat :
    (dualHyperplaneEquiv ℚ 3
      (mk ℚ ![(1 : ℚ), 2, 0, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0)))).1.relativeSubspaceHeight =
      2 := by
  rw [relativeSubspaceHeight_dualHyperplaneEquiv, mulHeight_mk,
    show ![(1 : ℚ), 2, 0, 0] = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 2, 0, 0] by ext i; fin_cases i <;> simp,
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide : (Finset.univ : Finset (Fin 4)).gcd
      ![(1 : ℤ), 2, 0, 0] = 1),
    show (⨆ i : Fin 4, |![(1 : ℤ), 2, 0, 0] i|) = 2 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num)
        (Finite.le_ciSup_of_le (1 : Fin 4) (by norm_num))]
  norm_num

end Projectivization

end
