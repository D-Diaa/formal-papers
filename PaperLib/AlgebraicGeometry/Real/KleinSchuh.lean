/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Real.PlaneCurveReality
import PaperLib.AlgebraicGeometry.Real.KleinSchuh.FlexFiniteness
import PaperLib.AlgebraicGeometry.Real.KleinSchuh.PolarCount
import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SecantForm
import Mathlib.Tactic.Push

/-!
# Klein–Schuh Reality Formulas for Nodal and Smooth Plane Algebraic Curves

This module proves Schuh's nodal extension (1904) of Klein's reality formula (1876) for
homogeneous real plane polynomials $F \in \mathbb{R}[X_0, X_1, X_2]$, derives Klein's smooth plane
curve formula $2 t_0(F) + i(F) = d(d - 2)$ together with its degree-$\le 5$ automatic
specialization and parity/cardinality bounds, and establishes hypothesis-sharpness counterexamples
on the tacnodal concentric-circles quartic
$(X_0^2 + X_1^2 - X_2^2)(X_0^2 + X_1^2 - 4 X_2^2)$ (refuting Schuh's formula when ordinary-node
regularity is dropped while all other hypotheses hold) and on the smooth undulation quartic
$X_0^4 + X_1^4 - X_2^4$ (refuting Klein's formula when real flex simplicity is dropped while all
other hypotheses hold).

The proof constructs two continuous global $1$-forms on the compact Riemann surface normalization
of $V_{\mathbb{P}}(F_{\mathbb{C}})$—a polar $1$-form with local index sum
$d(d - 1) - 2 N(F) - 2 d$ and a damped real-secant $1$-form with local index sum
$-d - 2 n_0(F) + i(F) + 2 t_0(F)$—and equates their sums via the Poincaré–Hopf Euler-class
identity for the holomorphic cotangent bundle.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.schuh_nodal_klein_formula`: Schuh's nodal Klein
  reality formula $d + i(F) + 2 t_0(F) = d(d - 1) - 2 N(F) + 2 n_0(F)$ in $\mathbb{Z}$ together
  with finiteness of $\mathrm{Flex}_{\mathbb{R}}(F)$ and $\mathrm{Bit}_{\mathbb{R}, 0}(F)$.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.klein_smooth_formula`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.klein_smooth_formula_of_le_five`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.klein_smooth_bounds_and_parity`: smooth Klein formula
  $2 t_0(F) + i(F) = d(d - 2)$, automatic degree-$\le 5$ specialization, upper bounds
  $i(F) \le d(d - 2)$ and $2 t_0(F) \le d(d - 2)$, and parity
  `Even (d * (d - 2) - realFlexCount F)`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.concentricCirclesQuarticWitness`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.concentricCirclesQuarticWitness_sharpness`:
  sharpness counterexample $(X_0^2 + X_1^2 - X_2^2)(X_0^2 + X_1^2 - 4 X_2^2)$ ($d = 4$, $N = 2$,
  $n_0 = 0$, $i = 0$, $t_0 = 0$) satisfying every hypothesis of `schuh_nodal_klein_formula` except
  `IsOrdinaryNode` and violating $d + i + 2 t_0 = d(d - 1) - 2 N + 2 n_0$.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.undulationQuarticWitness`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.undulationQuarticWitness_sharpness`:
  sharpness counterexample $X_0^4 + X_1^4 - X_2^4$ ($d = 4$, smooth over $\mathbb{C}$, $i = 4$,
  $t_0 = 0$) satisfying every hypothesis of `klein_smooth_formula` except `simple_real_flex` and
  violating $2 t_0 + i = d(d - 2)$.
-/

public section

open scoped LinearAlgebra.Projectivization Polynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

open _root_.AlgebraicGeometry MvPolynomial

section SchuhAndKleinFormulas

/-- **Schuh's Nodal Klein Reality Formula** (Schuh 1904, *Proc. Kon. Akad. Wet. Amsterdam* 6,
764–773; Klein 1876, *Math. Ann.* 10(2), 199–209): for a homogeneous real plane polynomial
$F \in \mathbb{R}[X_0, X_1, X_2]$ of degree $d \ge 2$ whose complex singular locus is finite and
consists of ordinary double points, containing no complex projective line, with simple real
inflections, uninflected real hyperbolic node branches, transverse real secants across non-real
conjugate node pairs, and generic non-split bitangents, the real inflection and non-split bitangent
loci are finite and satisfy
$d + i(F) + 2 t_0(F) = d(d - 1) - 2 N(F) + 2 n_0(F)$ over $\mathbb{Z}$. -/
theorem schuh_nodal_klein_formula (F : MvPolynomial (Fin 3) ℝ) (d : ℕ)
    (hd : 2 ≤ d)
    (hF : F.IsHomogeneous d)
    (hfin_sing : (projComplexSingularSet F).Finite)
    (hord : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ projComplexSingularSet F →
        IsOrdinaryNode (MvPolynomial.map (algebraMap ℝ ℂ) F) v)
    (hno_line : ∀ u w : Fin 3 → ℂ, LinearIndependent ℂ ![u, w] →
      ∃ z : ℂ, eval (u + z • w) (MvPolynomial.map (algebraMap ℝ ℂ) F) ≠ 0)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v F = 0 → ¬ IsSingularPoint F v →
        eval v (firstPolar w F) = 0 → hessianQuad F v w = 0 → cubicDirDeriv F v w ≠ 0)
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint F v → hessianQuad F v w = 0 → cubicDirDeriv F v w ≠ 0)
    (hnonreal_secant : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ projComplexSingularSet F →
        Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) →
          hessianQuad (MvPolynomial.map (algebraMap ℝ ℂ) F) v
            (Projectivization.complexCoordConj v) ≠ 0)
    (hbit_gen : HasGenericNonSplitBitangents F) :
    (realFlexSet F).Finite ∧
    (nonSplitBitangentSet F).Finite ∧
    (d : ℤ) + (realFlexCount F : ℤ) + 2 * (nonSplitBitangentCount F : ℤ) =
      (d : ℤ) * ((d : ℤ) - 1) - 2 * (totalNodeCount F : ℤ) +
        2 * (isolatedRealNodeCount F : ℤ) := by
  let C : PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve :=
    ⟨F, d, hd, hF, hfin_sing, hord⟩
  have hfin_flex : (realFlexSet F).Finite :=
    C.finite_realFlexSet hflex_simple hnode_uninflected
  obtain ⟨s₁, hZ₁, hsum₁⟩ := C.exists_polarOneForm
  obtain ⟨hfin_bit, s₂, hZ₂, hsum₂⟩ := C.exists_secantOneForm hno_line hflex_simple
    hnode_uninflected
    (fun v hv hsing hnr ↦ by
      rw [PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.FC_eq]
      exact hnonreal_secant v hv hsing hnr)
    hbit_gen
  have heq :=
    @PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.sum_localIndex_eq
      C.Normalization _ C.instChartedSpaceNormalization C.instIsManifoldNormalization
      C.instT2SpaceNormalization C.instCompactSpaceNormalization s₁ s₂ hZ₁ hZ₂
  refine ⟨hfin_flex, hfin_bit, ?_⟩
  change (C.d : ℤ) + (realFlexCount C.F : ℤ) + 2 * (nonSplitBitangentCount C.F : ℤ) =
    (C.d : ℤ) * ((C.d : ℤ) - 1) - 2 * (totalNodeCount C.F : ℤ) +
      2 * (isolatedRealNodeCount C.F : ℤ)
  linarith

/-- **Klein's Formula for Smooth Real Plane Curves** (Klein 1876, *Math. Ann.* 10(2), 199–209):
if $F \in \mathbb{R}[X_0, X_1, X_2]$ is homogeneous of degree $d \ge 2$, smooth over $\mathbb{C}$,
with simple real inflections and generic non-split bitangents, then $\mathrm{Flex}_{\mathbb{R}}(F)$
and $\mathrm{Bit}_{\mathbb{R}, 0}(F)$ are finite and $2 t_0(F) + i(F) = d(d - 2)$. -/
theorem klein_smooth_formula {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hF : F.IsHomogeneous d)
    (hsmooth : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v F = 0 → ¬ IsSingularPoint F v →
        eval v (firstPolar w F) = 0 → hessianQuad F v w = 0 → cubicDirDeriv F v w ≠ 0)
    (hbit_gen : HasGenericNonSplitBitangents F) :
    (realFlexSet F).Finite ∧
    (nonSplitBitangentSet F).Finite ∧
    2 * nonSplitBitangentCount F + realFlexCount F = d * (d - 2) := by
  have hsing_empty : projComplexSingularSet F = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    exact hsmooth v hv ((mem_projComplexSingularSet_mk hF v hv).mp hp)
  have hiso_empty : isolatedRealNodeSet F = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    have hmem := embedReal_mem_projComplexSingularSet_of_isSingularPoint hF hv
      ((mem_isolatedRealNodeSet_mk hF v hv).mp hp).1
    rw [hsing_empty] at hmem
    exact hmem
  have hno_real_sing : ∀ v : Fin 3 → ℝ, v ≠ 0 → ¬ IsSingularPoint F v := fun v hv hs ↦ by
    have hmem := embedReal_mem_projComplexSingularSet_of_isSingularPoint hF hv hs
    rw [hsing_empty] at hmem
    exact hmem
  obtain ⟨hfin_flex, hfin_bit, hschuh⟩ := schuh_nodal_klein_formula F d hd hF
    (by simp [hsing_empty])
    (fun v hv hp ↦ by rw [hsing_empty] at hp; exact False.elim hp)
    (no_complex_line_of_projComplexSingularSet_eq_empty hd hF hsing_empty)
    hflex_simple
    (fun v w hli hs _ ↦ False.elim (hno_real_sing v
      (fun h0 ↦ (one_ne_zero (α := ℝ)) (by
        have h := Fintype.linearIndependent_iff.mp hli (![1, 0] : Fin 2 → ℝ)
          (by simp [Fin.sum_univ_two, h0]) 0
        simp at h)) hs))
    (fun v hv hp _ ↦ by rw [hsing_empty] at hp; exact False.elim hp)
    hbit_gen
  have hN : totalNodeCount F = 0 := by rw [totalNodeCount_def, hsing_empty, Set.ncard_empty]
  have hn0 : isolatedRealNodeCount F = 0 := by
    rw [isolatedRealNodeCount_def, hiso_empty, Set.ncard_empty]
  rw [hN, hn0] at hschuh
  refine ⟨hfin_flex, hfin_bit, ?_⟩
  have hZ : (2 * nonSplitBitangentCount F + realFlexCount F : ℤ) = ((d * (d - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    linarith
  exact Int.ofNat.inj hZ

/-- Automatic low-degree ($2 \le d \le 5$) specialization of Klein's smooth plane curve formula,
requiring no `HasGenericNonSplitBitangents` hypothesis. -/
theorem klein_smooth_formula_of_le_five {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hd5 : d ≤ 5) (hF : F.IsHomogeneous d)
    (hsmooth : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v F = 0 → ¬ IsSingularPoint F v →
        eval v (firstPolar w F) = 0 → hessianQuad F v w = 0 → cubicDirDeriv F v w ≠ 0) :
    (realFlexSet F).Finite ∧
    (nonSplitBitangentSet F).Finite ∧
    2 * nonSplitBitangentCount F + realFlexCount F = d * (d - 2) :=
  klein_smooth_formula hd hF hsmooth hflex_simple (hasGenericNonSplitBitangents_of_le_five hF hd5)

/-- Upper bounds and parity congruence derived from Klein's smooth plane curve formula:
$i(F) \le d(d - 2)$, $2 t_0(F) \le d(d - 2)$, and $d(d - 2) - i(F)$ is even. -/
theorem klein_smooth_bounds_and_parity {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hF : F.IsHomogeneous d)
    (hsmooth : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F) v)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v F = 0 → ¬ IsSingularPoint F v →
        eval v (firstPolar w F) = 0 → hessianQuad F v w = 0 → cubicDirDeriv F v w ≠ 0)
    (hbit_gen : HasGenericNonSplitBitangents F) :
    realFlexCount F ≤ d * (d - 2) ∧
    2 * nonSplitBitangentCount F ≤ d * (d - 2) ∧
    Even (d * (d - 2) - realFlexCount F) := by
  obtain ⟨_, _, hklein⟩ := klein_smooth_formula hd hF hsmooth hflex_simple hbit_gen
  exact ⟨by omega, by omega, ⟨nonSplitBitangentCount F, by omega⟩⟩

end SchuhAndKleinFormulas

section StandardLeanAxiomsSharpnessWitnesses

private noncomputable def unitCircleConic : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2

private noncomputable def radiusTwoCircleConic : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 - C 4 * X 2 ^ 2

/-- The tacnodal concentric-circles quartic
$F = (X_0^2 + X_1^2 - X_2^2)(X_0^2 + X_1^2 - 4 X_2^2) \in \mathbb{R}[X_0, X_1, X_2]$ ($d = 4$). -/
@[expose] noncomputable def concentricCirclesQuarticWitness : MvPolynomial (Fin 3) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 - C 4 * X 2 ^ 2)

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Real.KleinSchuh.concentricCirclesQuarticWitness`. -/
theorem concentricCirclesQuarticWitness_def :
    concentricCirclesQuarticWitness =
      (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 - C 4 * X 2 ^ 2) := rfl

private theorem unitCircleConic_isHomogeneous : unitCircleConic.IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).add
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)).sub
    (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 2)

private theorem radiusTwoCircleConic_isHomogeneous : radiusTwoCircleConic.IsHomogeneous 2 := by
  have h4 : (C (4 : ℝ) * (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 3) (4 : ℝ)).mul (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 2)
  exact ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).add
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)).sub h4

private theorem concentricCirclesQuarticWitness_isHomogeneous :
    concentricCirclesQuarticWitness.IsHomogeneous 4 := by
  simpa [concentricCirclesQuarticWitness_def, unitCircleConic, radiusTwoCircleConic] using
    unitCircleConic_isHomogeneous.mul radiusTwoCircleConic_isHomogeneous

private theorem unitCircleConic_sing_empty : projComplexSingularSet unitCircleConic = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨_, hd⟩ := (mem_projComplexSingularSet_mk unitCircleConic_isHomogeneous v hv).mp hp
  have hv0 : v 0 = 0 := by
    have h := hd 0
    have heq : eval v (pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic)) =
        2 * v 0 := by simp [unitCircleConic, pderiv_X]
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hv1 : v 1 = 0 := by
    have h := hd 1
    have heq : eval v (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic)) =
        2 * v 1 := by simp [unitCircleConic, pderiv_X]
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hv2 : v 2 = 0 := by
    have h := hd 2
    have heq : eval v (pderiv 2 (MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic)) =
        -2 * v 2 := by simp [unitCircleConic, pderiv_X]
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact hv (funext fun | 0 => hv0 | 1 => hv1 | 2 => hv2)

private theorem radiusTwoCircleConic_sing_empty :
    projComplexSingularSet radiusTwoCircleConic = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨_, hd⟩ := (mem_projComplexSingularSet_mk radiusTwoCircleConic_isHomogeneous v hv).mp hp
  have hv0 : v 0 = 0 := by
    have h := hd 0
    have heq : eval v (pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic)) =
        2 * v 0 := by simp [radiusTwoCircleConic, pderiv_X]
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hv1 : v 1 = 0 := by
    have h := hd 1
    have heq : eval v (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic)) =
        2 * v 1 := by simp [radiusTwoCircleConic, pderiv_X]
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hv2 : v 2 = 0 := by
    have h := hd 2
    have heq : eval v (pderiv 2 (MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic)) =
        -8 * v 2 := by simp [radiusTwoCircleConic, pderiv_X]; ring
    rw [heq] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact hv (funext fun | 0 => hv0 | 1 => hv1 | 2 => hv2)

private theorem concentricCircles_isSingular_complex_iff (v : Fin 3 → ℂ) :
    IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness) v ↔
      v 2 = 0 ∧ v 0 ^ 2 + v 1 ^ 2 = 0 := by
  have hval : eval v (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness) =
      (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 - 4 * v 2 ^ 2) := by
    simp [concentricCirclesQuarticWitness_def]
  have hp0 : eval v (pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ)
      concentricCirclesQuarticWitness)) =
      2 * v 0 * (2 * (v 0 ^ 2 + v 1 ^ 2) - 5 * v 2 ^ 2) := by
    simp [concentricCirclesQuarticWitness_def, pderiv_X]
    ring
  have hp1 : eval v (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ)
      concentricCirclesQuarticWitness)) =
      2 * v 1 * (2 * (v 0 ^ 2 + v 1 ^ 2) - 5 * v 2 ^ 2) := by
    simp [concentricCirclesQuarticWitness_def, pderiv_X]
    ring
  have hp2 : eval v (pderiv 2 (MvPolynomial.map (algebraMap ℝ ℂ)
      concentricCirclesQuarticWitness)) =
      2 * v 2 * (-5 * (v 0 ^ 2 + v 1 ^ 2) + 8 * v 2 ^ 2) := by
    simp [concentricCirclesQuarticWitness_def, pderiv_X]
    ring
  refine ⟨fun ⟨_, hd⟩ ↦ ?_, fun ⟨hv2, hsum⟩ ↦ ?_⟩
  · have h0 := hp0.symm.trans (hd 0)
    have h1 := hp1.symm.trans (hd 1)
    have h2 := hp2.symm.trans (hd 2)
    have hv2 : v 2 = 0 := by
      by_contra hv2_ne
      have hrel : -5 * (v 0 ^ 2 + v 1 ^ 2) + 8 * v 2 ^ 2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hv2_ne)
      have hfac : 2 * (v 0 ^ 2 + v 1 ^ 2) - 5 * v 2 ^ 2 ≠ 0 := fun hzero ↦ hv2_ne <|
        eq_zero_of_pow_eq_zero <| (mul_eq_zero.mp (show (-9 : ℂ) * v 2 ^ 2 = 0 by
          linear_combination 2 * hrel + 5 * hzero)).resolve_left (by norm_num)
      have hv0 : v 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hfac)).resolve_left two_ne_zero
      have hv1 : v 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hfac)).resolve_left two_ne_zero
      apply hv2_ne
      refine eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (show (8 : ℂ) * v 2 ^ 2 = 0 by
        rw [hv0, hv1] at hrel; linear_combination hrel)).resolve_left (by norm_num))
    refine ⟨hv2, ?_⟩
    rw [hv2] at h0 h1
    by_contra hsum_ne
    have hfac : 2 * (v 0 ^ 2 + v 1 ^ 2) - 5 * (0 : ℂ) ^ 2 ≠ 0 := by
      intro hz; apply hsum_ne; linear_combination hz / 2
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hfac)).resolve_left two_ne_zero
    have hv1 : v 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hfac)).resolve_left two_ne_zero
    exact hsum_ne (by simp [hv0, hv1])
  · refine ⟨by rw [hval, hv2, hsum]; ring, fun i ↦ ?_⟩
    match i with
    | 0 => rw [hp0, hv2, hsum]; ring
    | 1 => rw [hp1, hv2, hsum]; ring
    | 2 => rw [hp2, hv2]; ring

private theorem restrictProjLine_mul_real (F G : MvPolynomial (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    restrictProjLine (F * G) u w = restrictProjLine F u w * restrictProjLine G u w := by
  simp [restrictProjLine_def]

private theorem restrictProjLine_mul_complex (F G : MvPolynomial (Fin 3) ℂ) (u w : Fin 3 → ℂ) :
    restrictProjLine (F * G) u w = restrictProjLine F u w * restrictProjLine G u w := by
  simp [restrictProjLine_def]

private theorem concentricCircles_realFlexSet_empty :
    realFlexSet concentricCirclesQuarticWitness = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨hvF, _, w, hli, hpol, hhess⟩ :=
    (mem_realFlexSet_mk concentricCirclesQuarticWitness_isHomogeneous v hv).mp hp
  have hprod_eval : eval v unitCircleConic * eval v radiusTwoCircleConic = 0 := by
    simpa [concentricCirclesQuarticWitness_def, unitCircleConic, radiusTwoCircleConic] using hvF
  have hP0 : (restrictProjLine concentricCirclesQuarticWitness v w).eval 0 = 0 := by
    simpa using hvF
  have hP1 : (Polynomial.derivative
      (restrictProjLine concentricCirclesQuarticWitness v w)).eval 0 = 0 := by
    have h := eval_derivative_restrictProjLine concentricCirclesQuarticWitness v w 0
    simpa [hpol] using h
  have hP2 : (Polynomial.derivative (Polynomial.derivative
      (restrictProjLine concentricCirclesQuarticWitness v w))).eval 0 = 0 := by
    rw [eval_derivative_two_restrictProjLine_zero]; exact hhess
  have hmulP : restrictProjLine concentricCirclesQuarticWitness v w =
      restrictProjLine unitCircleConic v w * restrictProjLine radiusTwoCircleConic v w :=
    restrictProjLine_mul_real unitCircleConic radiusTwoCircleConic v w
  rcases mul_eq_zero.mp hprod_eval with hvC1 | hvC2
  · have hv2_ne : v 2 ≠ 0 := fun hv2 ↦ hv <| funext fun i ↦ by
      have hc : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        have h : v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 = 0 := by simpa [unitCircleConic] using hvC1
        rw [hv2] at h; linarith
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact match i with | 0 => hv0 | 1 => hv1 | 2 => hv2
    have hvC2_ne : eval v radiusTwoCircleConic ≠ 0 := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 = 0 := by simpa [unitCircleConic] using hvC1
      have h2 : eval v radiusTwoCircleConic = -3 * v 2 ^ 2 := by
        have hr : eval v radiusTwoCircleConic = v 0 ^ 2 + v 1 ^ 2 - 4 * v 2 ^ 2 := by
          simp [radiusTwoCircleConic]
        linarith
      rw [h2]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hv2_ne)
    set Q₁ := restrictProjLine unitCircleConic v w
    set Q₂ := restrictProjLine radiusTwoCircleConic v w
    have hQ₁0 : Q₁.eval 0 = 0 := by simpa [Q₁] using hvC1
    have hQ₂0 : Q₂.eval 0 ≠ 0 := by simpa [Q₂] using hvC2_ne
    have hQ₁1 : (Polynomial.derivative Q₁).eval 0 = 0 := by
      rw [hmulP, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hQ₁0, zero_mul, add_zero] at hP1
      exact (mul_eq_zero.mp hP1).resolve_right hQ₂0
    have hQ₁2 : (Polynomial.derivative (Polynomial.derivative Q₁)).eval 0 = 0 := by
      rw [hmulP, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_mul] at hP2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hQ₁0, hQ₁1, zero_mul,
        add_zero] at hP2
      exact (mul_eq_zero.mp hP2).resolve_right hQ₂0
    have hmem : Projectivization.mk ℝ v hv ∈ realFlexSet unitCircleConic := by
      rw [mem_realFlexSet_mk unitCircleConic_isHomogeneous]
      refine ⟨hvC1, fun hs ↦ ?_, w, hli, ?_, ?_⟩
      · have hm := embedReal_mem_projComplexSingularSet_of_isSingularPoint
          unitCircleConic_isHomogeneous hv hs
        rw [unitCircleConic_sing_empty] at hm; exact hm
      · have hd := eval_derivative_restrictProjLine unitCircleConic v w 0
        simpa [Q₁, hQ₁1] using hd.symm
      · rw [← eval_derivative_two_restrictProjLine_zero]; exact hQ₁2
    rw [realFlexSet_eq_empty_of_conic unitCircleConic_isHomogeneous unitCircleConic_sing_empty]
      at hmem
    exact hmem
  · have hv2_ne : v 2 ≠ 0 := fun hv2 ↦ hv <| funext fun i ↦ by
      have hc : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        have h : v 0 ^ 2 + v 1 ^ 2 - 4 * v 2 ^ 2 = 0 := by simpa [radiusTwoCircleConic] using hvC2
        rw [hv2] at h; linarith
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact match i with | 0 => hv0 | 1 => hv1 | 2 => hv2
    have hvC1_ne : eval v unitCircleConic ≠ 0 := by
      have h2 : v 0 ^ 2 + v 1 ^ 2 - 4 * v 2 ^ 2 = 0 := by simpa [radiusTwoCircleConic] using hvC2
      have h1 : eval v unitCircleConic = 3 * v 2 ^ 2 := by
        have hr : eval v unitCircleConic = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by simp [unitCircleConic]
        linarith
      rw [h1]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hv2_ne)
    set Q₁ := restrictProjLine unitCircleConic v w
    set Q₂ := restrictProjLine radiusTwoCircleConic v w
    have hQ₁0 : Q₁.eval 0 ≠ 0 := by simpa [Q₁] using hvC1_ne
    have hQ₂0 : Q₂.eval 0 = 0 := by simpa [Q₂] using hvC2
    have hQ₂1 : (Polynomial.derivative Q₂).eval 0 = 0 := by
      rw [hmulP, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hQ₂0, mul_zero, zero_add] at hP1
      exact (mul_eq_zero.mp hP1).resolve_left hQ₁0
    have hQ₂2 : (Polynomial.derivative (Polynomial.derivative Q₂)).eval 0 = 0 := by
      rw [hmulP, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_mul] at hP2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hQ₂0, hQ₂1, mul_zero,
        add_zero, zero_add] at hP2
      exact (mul_eq_zero.mp hP2).resolve_left hQ₁0
    have hmem : Projectivization.mk ℝ v hv ∈ realFlexSet radiusTwoCircleConic := by
      rw [mem_realFlexSet_mk radiusTwoCircleConic_isHomogeneous]
      refine ⟨hvC2, fun hs ↦ ?_, w, hli, ?_, ?_⟩
      · have hm := embedReal_mem_projComplexSingularSet_of_isSingularPoint
          radiusTwoCircleConic_isHomogeneous hv hs
        rw [radiusTwoCircleConic_sing_empty] at hm; exact hm
      · have hd := eval_derivative_restrictProjLine radiusTwoCircleConic v w 0
        simpa [Q₂, hQ₂1] using hd.symm
      · rw [← eval_derivative_two_restrictProjLine_zero]; exact hQ₂2
    rw [realFlexSet_eq_empty_of_conic radiusTwoCircleConic_isHomogeneous
      radiusTwoCircleConic_sing_empty] at hmem
    exact hmem

private theorem concentricCircles_nonSplitBitangentSet_empty :
    nonSplitBitangentSet concentricCirclesQuarticWitness = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ ?_
  rcases hℓ with ⟨u, w, hu, hw, hmemu, hmemw, hli, hFw, z, hzim, hzmult, hnsing⟩
  have hprod_w : eval w unitCircleConic * eval w radiusTwoCircleConic ≠ 0 := by
    simpa [concentricCirclesQuarticWitness_def, unitCircleConic, radiusTwoCircleConic] using hFw
  have hw1 : eval w unitCircleConic ≠ 0 := left_ne_zero_of_mul hprod_w
  have hw2 : eval w radiusTwoCircleConic ≠ 0 := right_ne_zero_of_mul hprod_w
  set P₁ : ℂ[X] := (restrictProjLine unitCircleConic u w).map (algebraMap ℝ ℂ)
  set P₂ : ℂ[X] := (restrictProjLine radiusTwoCircleConic u w).map (algebraMap ℝ ℂ)
  have hP₁_ne : P₁ ≠ 0 :=
    Polynomial.map_ne_zero (natDegree_restrictProjLine_eq unitCircleConic_isHomogeneous hw1).2
  have hP₂_ne : P₂ ≠ 0 :=
    Polynomial.map_ne_zero
      (natDegree_restrictProjLine_eq radiusTwoCircleConic_isHomogeneous hw2).2
  have hPmul : (restrictProjLine concentricCirclesQuarticWitness u w).map (algebraMap ℝ ℂ) =
      P₁ * P₂ := by
    rw [show concentricCirclesQuarticWitness = unitCircleConic * radiusTwoCircleConic from rfl,
      restrictProjLine_mul_real, Polynomial.map_mul]
  rw [hPmul, Polynomial.rootMultiplicity_mul (mul_ne_zero hP₁_ne hP₂_ne)] at hzmult
  set pz : Fin 3 → ℂ := fun i ↦ (u i : ℂ) + z * (w i : ℂ)
  have hpz_eq : ((algebraMap ℝ ℂ ∘ u) + z • (algebraMap ℝ ℂ ∘ w)) = pz := by
    ext i; simp [pz]
  have hpz_ne : pz ≠ 0 := fun hp0 ↦ hw <| funext fun i ↦ by
    have him := congr_arg Complex.im (congr_fun hp0 i)
    simp [pz] at him
    exact him.resolve_left hzim
  have hnot_both : ¬ (1 ≤ P₁.rootMultiplicity z ∧ 1 ≤ P₂.rootMultiplicity z) := by
    rintro ⟨hm1, hm2⟩
    have hz1 : P₁.eval z = 0 :=
      (Polynomial.rootMultiplicity_pos hP₁_ne).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hz2 : P₂.eval z = 0 :=
      (Polynomial.rootMultiplicity_pos hP₂_ne).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hm2)
    have hev1 : eval pz (MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic) = 0 := by
      have h := hz1; dsimp only [P₁] at h
      rwa [map_restrictProjLine, eval_restrictProjLine, hpz_eq] at h
    have hev2 : eval pz (MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic) = 0 := by
      have h := hz2; dsimp only [P₂] at h
      rwa [map_restrictProjLine, eval_restrictProjLine, hpz_eq] at h
    apply hnsing
    have hmap_mul : MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness =
        MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic *
          MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic := by
      simp [concentricCirclesQuarticWitness_def, unitCircleConic, radiusTwoCircleConic]
    refine ⟨by rw [hmap_mul, eval_mul, hev1, zero_mul], fun i ↦ ?_⟩
    rw [hmap_mul, pderiv_mul, eval_add, eval_mul, eval_mul, hev1, hev2]
    ring
  have hor : 2 ≤ P₁.rootMultiplicity z ∨ 2 ≤ P₂.rootMultiplicity z := by omega
  rcases hor with hm1 | hm2
  · have hmem : ℓ ∈ nonSplitBitangentSet unitCircleConic := by
      refine ⟨u, w, hu, hw, hmemu, hmemw, hli, hw1, z, hzim, hm1, fun hs ↦ ?_⟩
      have hm : Projectivization.mk ℂ pz hpz_ne ∈ projComplexSingularSet unitCircleConic :=
        (mem_projComplexSingularSet_mk unitCircleConic_isHomogeneous pz hpz_ne).mpr hs
      rw [unitCircleConic_sing_empty] at hm; exact hm
    rw [nonSplitBitangentSet_eq_empty_of_lt_four unitCircleConic_isHomogeneous (by omega)] at hmem
    exact hmem
  · have hmem : ℓ ∈ nonSplitBitangentSet radiusTwoCircleConic := by
      refine ⟨u, w, hu, hw, hmemu, hmemw, hli, hw2, z, hzim, hm2, fun hs ↦ ?_⟩
      have hm : Projectivization.mk ℂ pz hpz_ne ∈ projComplexSingularSet radiusTwoCircleConic :=
        (mem_projComplexSingularSet_mk radiusTwoCircleConic_isHomogeneous pz hpz_ne).mpr hs
      rw [radiusTwoCircleConic_sing_empty] at hm; exact hm
    rw [nonSplitBitangentSet_eq_empty_of_lt_four radiusTwoCircleConic_isHomogeneous (by omega)]
      at hmem
    exact hmem

/-- **Sharpness of `IsOrdinaryNode` in Schuh's formula** (standard Lean axioms only): the tacnodal
concentric-circles quartic $F = (X_0^2 + X_1^2 - X_2^2)(X_0^2 + X_1^2 - 4 X_2^2)$ ($d = 4$)
satisfies every hypothesis of `schuh_nodal_klein_formula` except `IsOrdinaryNode` (its two
complex singular points $[1 : \pm i : 0]$ are tacnodes rather than ordinary double points), has
$N(F) = 2$, $n_0(F) = 0$, $i(F) = 0$, $t_0(F) = 0$, and violates Schuh's identity
($4 + 0 + 2 \cdot 0 = 4 \neq 8 = 4 \cdot 3 - 2 \cdot 2 + 2 \cdot 0$). -/
theorem concentricCirclesQuarticWitness_sharpness :
    (2 ≤ (4 : ℕ)) ∧
    concentricCirclesQuarticWitness.IsHomogeneous 4 ∧
    (projComplexSingularSet concentricCirclesQuarticWitness).Finite ∧
    (¬ ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ projComplexSingularSet concentricCirclesQuarticWitness →
        IsOrdinaryNode (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness) v) ∧
    (∀ u w : Fin 3 → ℂ, LinearIndependent ℂ ![u, w] →
      ∃ z : ℂ,
        eval (u + z • w) (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness) ≠ 0) ∧
    (∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v concentricCirclesQuarticWitness = 0 →
        ¬ IsSingularPoint concentricCirclesQuarticWitness v →
          eval v (firstPolar w concentricCirclesQuarticWitness) = 0 →
            hessianQuad concentricCirclesQuarticWitness v w = 0 →
              cubicDirDeriv concentricCirclesQuarticWitness v w ≠ 0) ∧
    (∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint concentricCirclesQuarticWitness v →
        hessianQuad concentricCirclesQuarticWitness v w = 0 →
          cubicDirDeriv concentricCirclesQuarticWitness v w ≠ 0) ∧
    (∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ projComplexSingularSet concentricCirclesQuarticWitness →
        Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) →
          hessianQuad (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness) v
            (Projectivization.complexCoordConj v) ≠ 0) ∧
    HasGenericNonSplitBitangents concentricCirclesQuarticWitness ∧
    totalNodeCount concentricCirclesQuarticWitness = 2 ∧
    isolatedRealNodeCount concentricCirclesQuarticWitness = 0 ∧
    realFlexCount concentricCirclesQuarticWitness = 0 ∧
    nonSplitBitangentCount concentricCirclesQuarticWitness = 0 ∧
    ((4 : ℤ) + (realFlexCount concentricCirclesQuarticWitness : ℤ) +
        2 * (nonSplitBitangentCount concentricCirclesQuarticWitness : ℤ) ≠
      (4 : ℤ) * ((4 : ℤ) - 1) - 2 * (totalNodeCount concentricCirclesQuarticWitness : ℤ) +
        2 * (isolatedRealNodeCount concentricCirclesQuarticWitness : ℤ)) := by
  set vp : Fin 3 → ℂ := ![1, Complex.I, 0]
  set vm : Fin 3 → ℂ := ![1, -Complex.I, 0]
  have hvp : vp ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have hvm : vm ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  set pp := Projectivization.mk ℂ vp hvp
  set pm := Projectivization.mk ℂ vm hvm
  have hsing_eq : projComplexSingularSet concentricCirclesQuarticWitness = {pp, pm} := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    rw [mem_projComplexSingularSet_mk concentricCirclesQuarticWitness_isHomogeneous,
      concentricCircles_isSingular_complex_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, pp, pm,
      Projectivization.mk_eq_mk_iff']
    refine ⟨fun ⟨hv2, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv <| funext fun i ↦ by
        have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by
          rw [hv0] at hsum; ring_nf at hsum ⊢; exact hsum)
        exact match i with | 0 => hv0 | 1 => hv1 | 2 => hv2
      have hfac : (v 1 - Complex.I * v 0) * (v 1 + Complex.I * v 0) = 0 := by
        calc (v 1 - Complex.I * v 0) * (v 1 + Complex.I * v 0)
            = v 1 ^ 2 - Complex.I ^ 2 * v 0 ^ 2 := by ring
          _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Complex.I_sq]; ring
          _ = 0 := hsum
      rcases mul_eq_zero.mp hfac with hm | hp
      · left
        refine ⟨v 0, funext fun i ↦ ?_⟩
        have hv1 : v 1 = Complex.I * v 0 := sub_eq_zero.mp hm
        match i with
        | 0 => simp [vp]
        | 1 => simp [vp, hv1, mul_comm]
        | 2 => simp [vp, hv2]
      · right
        refine ⟨v 0, funext fun i ↦ ?_⟩
        have hv1 : v 1 = -(Complex.I * v 0) := eq_neg_of_add_eq_zero_left hp
        match i with
        | 0 => simp [vm]
        | 1 => simp [vm, hv1, mul_comm]
        | 2 => simp [vm, hv2]
    · rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
      · have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
        simp only [vp, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h0 h1 h2
        exact ⟨by simpa using h2.symm,
          by rw [← h0, ← h1]; ring_nf; rw [Complex.I_sq]; ring⟩
      · have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
        simp only [vm, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h0 h1 h2
        exact ⟨by simpa using h2.symm,
          by rw [← h0, ← h1]; ring_nf; rw [Complex.I_sq]; ring⟩
  have hp_ne : pp ≠ pm := by
    intro heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ vp vm hvp hvm).mp heq
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
    simp only [vp, vm, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [mul_one] at h0
    rw [h0] at h1
    have him := congr_arg Complex.im h1
    simp at him; linarith
  have hno_real_sing : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      ¬ IsSingularPoint concentricCirclesQuarticWitness v := by
    intro v hv hs
    have hmem := embedReal_mem_projComplexSingularSet_of_isSingularPoint
      concentricCirclesQuarticWitness_isHomogeneous hv hs
    rw [Projectivization.embedReal_mk,
      mem_projComplexSingularSet_mk concentricCirclesQuarticWitness_isHomogeneous,
      concentricCircles_isSingular_complex_iff] at hmem
    rcases hmem with ⟨hv2C, hsumC⟩
    have hv2 : v 2 = 0 := Complex.ofReal_eq_zero.mp hv2C
    have hsum : v 0 ^ 2 + v 1 ^ 2 = 0 := by
      have hre := congr_arg Complex.re hsumC
      simpa [sq] using hre
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun | 0 => hv0 | 1 => hv1 | 2 => hv2)
  have hiso_empty : isolatedRealNodeSet concentricCirclesQuarticWitness = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    exact hno_real_sing v hv
      ((mem_isolatedRealNodeSet_mk concentricCirclesQuarticWitness_isHomogeneous v hv).mp hp).1
  have hN : totalNodeCount concentricCirclesQuarticWitness = 2 := by
    rw [totalNodeCount_def, hsing_eq, Set.ncard_pair hp_ne]
  have hn0 : isolatedRealNodeCount concentricCirclesQuarticWitness = 0 := by
    rw [isolatedRealNodeCount_def, hiso_empty, Set.ncard_empty]
  have hi : realFlexCount concentricCirclesQuarticWitness = 0 := by
    rw [realFlexCount_def, concentricCircles_realFlexSet_empty, Set.ncard_empty]
  have ht0 : nonSplitBitangentCount concentricCirclesQuarticWitness = 0 := by
    rw [nonSplitBitangentCount_def, concentricCircles_nonSplitBitangentSet_empty, Set.ncard_empty]
  refine ⟨by omega, concentricCirclesQuarticWitness_isHomogeneous, ?_, ?_, ?_, ?_, ?_, ?_,
    hasGenericNonSplitBitangents_of_le_five concentricCirclesQuarticWitness_isHomogeneous
      (by omega), hN, hn0, hi, ht0, by rw [hN, hn0, hi, ht0]; norm_num⟩
  · rw [hsing_eq]; exact (Set.finite_singleton pm).insert pp
  · intro hord
    have hp_mem : pp ∈ projComplexSingularSet concentricCirclesQuarticWitness := by
      rw [hsing_eq]; exact Set.mem_insert _ _
    obtain ⟨_, hker⟩ := hord vp hvp hp_mem
    obtain ⟨c, hc⟩ := hker ![0, 0, 1] fun i ↦ by
      match i with
      | 0 => simp [Fin.sum_univ_three, concentricCirclesQuarticWitness_def, pderiv_X, vp]
      | 1 => simp [Fin.sum_univ_three, concentricCirclesQuarticWitness_def, pderiv_X, vp]
      | 2 => simp [concentricCirclesQuarticWitness_def, pderiv_X, vp]
    have h2 := congr_fun hc 2
    simp [vp] at h2
  · intro u w hli
    obtain ⟨z₁, hz₁⟩ := no_complex_line_of_projComplexSingularSet_eq_empty (le_refl 2)
      unitCircleConic_isHomogeneous unitCircleConic_sing_empty u w hli
    obtain ⟨z₂, hz₂⟩ := no_complex_line_of_projComplexSingularSet_eq_empty (le_refl 2)
      radiusTwoCircleConic_isHomogeneous radiusTwoCircleConic_sing_empty u w hli
    set Q₁ := restrictProjLine (MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic) u w
    set Q₂ := restrictProjLine (MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic) u w
    have hQ₁ : Q₁ ≠ 0 := fun h0 ↦ hz₁ (by
      have h := congr_arg (Polynomial.eval z₁) h0
      simpa [Q₁] using h)
    have hQ₂ : Q₂ ≠ 0 := fun h0 ↦ hz₂ (by
      have h := congr_arg (Polynomial.eval z₂) h0
      simpa [Q₂] using h)
    have hQmul : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
    by_contra hall
    push Not at hall
    apply hQmul
    apply Polynomial.funext
    intro z
    have hmul_eq : MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness =
        MvPolynomial.map (algebraMap ℝ ℂ) unitCircleConic *
          MvPolynomial.map (algebraMap ℝ ℂ) radiusTwoCircleConic := by
      simp [concentricCirclesQuarticWitness_def, unitCircleConic, radiusTwoCircleConic]
    rw [Polynomial.eval_zero, ← restrictProjLine_mul_complex, ← hmul_eq, eval_restrictProjLine]
    exact hall z
  · intro v w hli hvF hsm hpol hhess
    have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by
      have h := Fintype.linearIndependent_iff.mp hli (![1, 0] : Fin 2 → ℝ)
        (by simp [Fin.sum_univ_two, h0]) 0
      simp at h)
    have hmem : Projectivization.mk ℝ v hv_ne ∈ realFlexSet concentricCirclesQuarticWitness := by
      rw [mem_realFlexSet_mk concentricCirclesQuarticWitness_isHomogeneous]
      exact ⟨hvF, hsm, w, hli, hpol, hhess⟩
    rw [concentricCircles_realFlexSet_empty] at hmem
    exact False.elim hmem
  · intro v w hli hs _
    have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by
      have h := Fintype.linearIndependent_iff.mp hli (![1, 0] : Fin 2 → ℝ)
        (by simp [Fin.sum_univ_two, h0]) 0
      simp at h)
    exact False.elim (hno_real_sing v hv_ne hs)
  · intro v hv hp _
    rw [hsing_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hqp : hessianQuad (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness)
        vp (Projectivization.complexCoordConj vp) = 32 := by
      rw [hessianQuad_def, hessianBilin_eq_sum]
      simp [Fin.sum_univ_three, concentricCirclesQuarticWitness_def, pderiv_X, vp]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hqm : hessianQuad (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness)
        vm (Projectivization.complexCoordConj vm) = 32 := by
      rw [hessianQuad_def, hessianBilin_eq_sum]
      simp [Fin.sum_univ_three, concentricCirclesQuarticWitness_def, pderiv_X, vm]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hFC : (MvPolynomial.map (algebraMap ℝ ℂ) concentricCirclesQuarticWitness).IsHomogeneous
        4 := concentricCirclesQuarticWitness_isHomogeneous.map _
    rcases hp with hmk | hmk
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v vp hv hvp).mp hmk
      have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
      rw [← hc, map_smulₛₗ Projectivization.complexCoordConj c vp,
        hessianQuad_smul_left hFC, hessianQuad_smul_right, hqp]
      exact mul_ne_zero (pow_ne_zero _ hc0)
        (mul_ne_zero (pow_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hc0)) (by norm_num))
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v vm hv hvm).mp hmk
      have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
      rw [← hc, map_smulₛₗ Projectivization.complexCoordConj c vm,
        hessianQuad_smul_left hFC, hessianQuad_smul_right, hqm]
      exact mul_ne_zero (pow_ne_zero _ hc0)
        (mul_ne_zero (pow_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hc0)) (by norm_num))

/-- The smooth real undulation quartic
$F = X_0^4 + X_1^4 - X_2^4 \in \mathbb{R}[X_0, X_1, X_2]$ ($d = 4$). -/
@[expose] noncomputable def undulationQuarticWitness : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 4 + X 1 ^ 4 - X 2 ^ 4

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Real.KleinSchuh.undulationQuarticWitness`. -/
theorem undulationQuarticWitness_def :
    undulationQuarticWitness = X 0 ^ 4 + X 1 ^ 4 - X 2 ^ 4 := rfl

private theorem undulationQuarticWitness_isHomogeneous :
    undulationQuarticWitness.IsHomogeneous 4 :=
  ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 4).add
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 4)).sub
    (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 4)

private theorem undulationQuarticWitness_smooth (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness) v := by
  rintro ⟨_, hd⟩
  have hv0 : v 0 = 0 := by
    have h := hd 0
    have heq : eval v (pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness)) =
        4 * v 0 ^ 3 := by simp [undulationQuarticWitness_def, pderiv_X]
    rw [heq] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hv1 : v 1 = 0 := by
    have h := hd 1
    have heq : eval v (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness)) =
        4 * v 1 ^ 3 := by simp [undulationQuarticWitness_def, pderiv_X]
    rw [heq] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hv2 : v 2 = 0 := by
    have h := hd 2
    have heq : eval v (pderiv 2 (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness)) =
        -4 * v 2 ^ 3 := by simp [undulationQuarticWitness_def, pderiv_X]
    rw [heq] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))
  exact hv (funext fun | 0 => hv0 | 1 => hv1 | 2 => hv2)

private theorem undulationQuarticWitness_firstPolar (w v : Fin 3 → ℝ) :
    eval v (firstPolar w undulationQuarticWitness) =
      4 * (v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1 - v 2 ^ 3 * w 2) := by
  rw [eval_firstPolar, Fin.sum_univ_three]
  simp [undulationQuarticWitness_def, pderiv_X]
  ring

private theorem undulationQuarticWitness_firstPolar_complex (w v : Fin 3 → ℂ) :
    eval v (firstPolar w (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness)) =
      4 * (v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1 - v 2 ^ 3 * w 2) := by
  rw [eval_firstPolar, Fin.sum_univ_three]
  simp [undulationQuarticWitness_def, pderiv_X]
  ring

private theorem restrictProjLine_undulationQuarticWitness (v w : Fin 3 → ℝ) :
    restrictProjLine undulationQuarticWitness v w =
      Polynomial.C (v 0 ^ 4 + v 1 ^ 4 - v 2 ^ 4) +
      Polynomial.C (4 * (v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1 - v 2 ^ 3 * w 2)) * Polynomial.X +
      Polynomial.C (6 * (v 0 ^ 2 * w 0 ^ 2 + v 1 ^ 2 * w 1 ^ 2 - v 2 ^ 2 * w 2 ^ 2)) *
        Polynomial.X ^ 2 +
      Polynomial.C (4 * (v 0 * w 0 ^ 3 + v 1 * w 1 ^ 3 - v 2 * w 2 ^ 3)) *
        Polynomial.X ^ 3 +
      Polynomial.C (w 0 ^ 4 + w 1 ^ 4 - w 2 ^ 4) * Polynomial.X ^ 4 := by
  apply Polynomial.funext
  intro t
  rw [eval_restrictProjLine]
  simp [undulationQuarticWitness_def]
  ring

private theorem undulationQuarticWitness_hessianQuad (v w : Fin 3 → ℝ) :
    hessianQuad undulationQuarticWitness v w =
      12 * (v 0 ^ 2 * w 0 ^ 2 + v 1 ^ 2 * w 1 ^ 2 - v 2 ^ 2 * w 2 ^ 2) := by
  rw [← eval_derivative_two_restrictProjLine_zero, restrictProjLine_undulationQuarticWitness]
  simp [Polynomial.derivative_pow]
  ring

private theorem undulationQuarticWitness_cubicDirDeriv (v w : Fin 3 → ℝ) :
    cubicDirDeriv undulationQuarticWitness v w =
      24 * (v 0 * w 0 ^ 3 + v 1 * w 1 ^ 3 - v 2 * w 2 ^ 3) := by
  rw [← eval_derivative_three_restrictProjLine_zero, restrictProjLine_undulationQuarticWitness]
  simp [Polynomial.derivative_pow]
  ring

private theorem undulationQuarticWitness_realFlexCount :
    realFlexCount undulationQuarticWitness = 4 := by
  set u₁ : Fin 3 → ℝ := ![1, 0, 1]
  set u₂ : Fin 3 → ℝ := ![-1, 0, 1]
  set u₃ : Fin 3 → ℝ := ![0, 1, 1]
  set u₄ : Fin 3 → ℝ := ![0, -1, 1]
  have hu₁ : u₁ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 2)
  have hu₂ : u₂ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 2)
  have hu₃ : u₃ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 2)
  have hu₄ : u₄ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 2)
  set q₁ := Projectivization.mk ℝ u₁ hu₁
  set q₂ := Projectivization.mk ℝ u₂ hu₂
  set q₃ := Projectivization.mk ℝ u₃ hu₃
  set q₄ := Projectivization.mk ℝ u₄ hu₄
  have hno_real_sing : ∀ v : Fin 3 → ℝ, v ≠ 0 → ¬ IsSingularPoint undulationQuarticWitness v := by
    intro v hv hs
    have hvC : (fun i ↦ (v i : ℂ)) ≠ 0 := fun h0 ↦
      hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 i))
    have hmem := embedReal_mem_projComplexSingularSet_of_isSingularPoint
      undulationQuarticWitness_isHomogeneous hv hs
    rw [Projectivization.embedReal_mk,
      mem_projComplexSingularSet_mk undulationQuarticWitness_isHomogeneous] at hmem
    exact undulationQuarticWitness_smooth _ hvC hmem
  have hli_010 : ∀ a : ℝ, LinearIndependent ℝ ![![a, 0, 1], ![0, 1, 0]] := fun a ↦ by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h1 := congr_fun hg 1; have h2 := congr_fun hg 2
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h1 h2
    exact match i with | 0 => by linarith | 1 => by linarith
  have hli_100 : ∀ b : ℝ, LinearIndependent ℝ ![![0, b, 1], ![1, 0, 0]] := fun b ↦ by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h0 := congr_fun hg 0; have h2 := congr_fun hg 2
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h2
    exact match i with | 0 => by linarith | 1 => by linarith
  have hset : realFlexSet undulationQuarticWitness = {q₁, q₂, q₃, q₄} := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    rw [mem_realFlexSet_mk undulationQuarticWitness_isHomogeneous]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, q₁, q₂, q₃, q₄,
      Projectivization.mk_eq_mk_iff']
    refine ⟨fun ⟨hvF, _, w, hli, hpol, hhess⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hv_eq : v 0 ^ 4 + v 1 ^ 4 = v 2 ^ 4 := by
        have h : v 0 ^ 4 + v 1 ^ 4 - v 2 ^ 4 = 0 := by
          simpa [undulationQuarticWitness_def] using hvF
        linarith
      have hpol_eq : v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1 = v 2 ^ 3 * w 2 := by
        rw [undulationQuarticWitness_firstPolar] at hpol; linarith
      have hhess_eq : v 0 ^ 2 * w 0 ^ 2 + v 1 ^ 2 * w 1 ^ 2 = v 2 ^ 2 * w 2 ^ 2 := by
        rw [undulationQuarticWitness_hessianQuad] at hhess; linarith
      have hv2_ne : v 2 ≠ 0 := fun hv2 ↦ hv <| funext fun i ↦ by
        have h01 : (v 0 ^ 2) ^ 2 + (v 1 ^ 2) ^ 2 = 0 := by
          calc (v 0 ^ 2) ^ 2 + (v 1 ^ 2) ^ 2
              = v 0 ^ 4 + v 1 ^ 4 := by ring
            _ = v 2 ^ 4 := hv_eq
            _ = 0 := by rw [hv2]; norm_num
        have hv0_sq : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2)]
        have hv1_sq : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2)]
        exact match i with
        | 0 => eq_zero_of_pow_eq_zero hv0_sq
        | 1 => eq_zero_of_pow_eq_zero hv1_sq
        | 2 => hv2
      have hid : v 0 ^ 2 * v 1 ^ 2 * (v 1 * w 0 - v 0 * w 1) ^ 2 = 0 := by
        calc v 0 ^ 2 * v 1 ^ 2 * (v 1 * w 0 - v 0 * w 1) ^ 2
            = (v 0 ^ 4 + v 1 ^ 4) * (v 0 ^ 2 * w 0 ^ 2 + v 1 ^ 2 * w 1 ^ 2) -
                (v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1) ^ 2 := by ring
          _ = v 2 ^ 4 * (v 2 ^ 2 * w 2 ^ 2) - (v 2 ^ 3 * w 2) ^ 2 := by
                rw [hv_eq, hhess_eq, hpol_eq]
          _ = 0 := by ring
      have hv01 : v 0 = 0 ∨ v 1 = 0 := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨hv0, hv1⟩
        have hdet : v 1 * w 0 - v 0 * w 1 = 0 := eq_zero_of_pow_eq_zero <|
          (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (pow_ne_zero 2 hv0) (pow_ne_zero 2 hv1))
        set c := w 0 / v 0
        have hw0 : w 0 = c * v 0 := (div_mul_cancel₀ (w 0) hv0).symm
        have hw1 : w 1 = c * v 1 := by
          have h : v 0 * w 1 = v 0 * (c * v 1) := by
            calc v 0 * w 1 = v 1 * w 0 := by linarith
              _ = v 0 * (c * v 1) := by rw [hw0]; ring
          exact mul_left_cancel₀ hv0 h
        have hw2 : w 2 = c * v 2 := by
          have h : v 2 ^ 3 * w 2 = v 2 ^ 3 * (c * v 2) := by
            calc v 2 ^ 3 * w 2 = v 0 ^ 3 * w 0 + v 1 ^ 3 * w 1 := hpol_eq.symm
              _ = c * (v 0 ^ 4 + v 1 ^ 4) := by rw [hw0, hw1]; ring
              _ = v 2 ^ 3 * (c * v 2) := by rw [hv_eq]; ring
          exact mul_left_cancel₀ (pow_ne_zero 3 hv2_ne) h
        have hdep := Fintype.linearIndependent_iff.mp hli (![-c, 1] : Fin 2 → ℝ) (by
          ext i; simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
          match i with
          | 0 => rw [hw0]; ring
          | 1 => rw [hw1]; ring
          | 2 => rw [hw2]; ring) 1
        simp at hdep
      rcases hv01 with hv0 | hv1
      · have hdiff : (v 1 - v 2) * (v 1 + v 2) * (v 1 ^ 2 + v 2 ^ 2) = 0 := by
          calc (v 1 - v 2) * (v 1 + v 2) * (v 1 ^ 2 + v 2 ^ 2)
              = v 1 ^ 4 - v 2 ^ 4 := by ring
            _ = 0 := by rw [hv0] at hv_eq; linarith
        have hpos : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := fun hz ↦ hv2_ne (by
          nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)])
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos) with hm | hp
        · right; right; left
          refine ⟨v 2, funext fun i ↦ ?_⟩
          have hv1 : v 1 = v 2 := sub_eq_zero.mp hm
          match i with
          | 0 => simp [u₃, hv0]
          | 1 => simp [u₃, hv1]
          | 2 => simp [u₃]
        · right; right; right
          refine ⟨v 2, funext fun i ↦ ?_⟩
          have hv1 : v 1 = -v 2 := eq_neg_of_add_eq_zero_left hp
          match i with
          | 0 => simp [u₄, hv0]
          | 1 => simp [u₄, hv1]
          | 2 => simp [u₄]
      · have hdiff : (v 0 - v 2) * (v 0 + v 2) * (v 0 ^ 2 + v 2 ^ 2) = 0 := by
          calc (v 0 - v 2) * (v 0 + v 2) * (v 0 ^ 2 + v 2 ^ 2)
              = v 0 ^ 4 - v 2 ^ 4 := by ring
            _ = 0 := by rw [hv1] at hv_eq; linarith
        have hpos : v 0 ^ 2 + v 2 ^ 2 ≠ 0 := fun hz ↦ hv2_ne (by
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)])
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos) with hm | hp
        · left
          refine ⟨v 2, funext fun i ↦ ?_⟩
          have hv0 : v 0 = v 2 := sub_eq_zero.mp hm
          match i with
          | 0 => simp [u₁, hv0]
          | 1 => simp [u₁, hv1]
          | 2 => simp [u₁]
        · right; left
          refine ⟨v 2, funext fun i ↦ ?_⟩
          have hv0 : v 0 = -v 2 := eq_neg_of_add_eq_zero_left hp
          match i with
          | 0 => simp [u₂, hv0]
          | 1 => simp [u₂, hv1]
          | 2 => simp [u₂]
    · have hmem_mk : ∀ (u : Fin 3 → ℝ) (hu : u ≠ 0) (w : Fin 3 → ℝ),
          LinearIndependent ℝ ![u, w] → eval u undulationQuarticWitness = 0 →
            eval u (firstPolar w undulationQuarticWitness) = 0 →
              hessianQuad undulationQuarticWitness u w = 0 →
                (∃ c : ℝ, c • u = v) →
                  eval v undulationQuarticWitness = 0 ∧
                    ¬ IsSingularPoint undulationQuarticWitness v ∧
                    ∃ w' : Fin 3 → ℝ, LinearIndependent ℝ ![v, w'] ∧
                      eval v (firstPolar w' undulationQuarticWitness) = 0 ∧
                        hessianQuad undulationQuarticWitness v w' = 0 := by
        intro u hu w hli huF hupol huhess hc
        have hmem_u : Projectivization.mk ℝ u hu ∈ realFlexSet undulationQuarticWitness := by
          rw [mem_realFlexSet_mk undulationQuarticWitness_isHomogeneous]
          exact ⟨huF, hno_real_sing u hu, w, hli, hupol, huhess⟩
        have heq_mk : Projectivization.mk ℝ v hv = Projectivization.mk ℝ u hu :=
          (Projectivization.mk_eq_mk_iff' ℝ v u hv hu).mpr hc
        rw [← heq_mk] at hmem_u
        exact (mem_realFlexSet_mk undulationQuarticWitness_isHomogeneous v hv).mp hmem_u
      rcases hmem with hc | hc | hc | hc
      · exact hmem_mk u₁ hu₁ ![0, 1, 0] (hli_010 1)
          (by simp [undulationQuarticWitness_def, u₁])
          (by rw [undulationQuarticWitness_firstPolar]; simp [u₁])
          (by rw [undulationQuarticWitness_hessianQuad]; simp [u₁]) hc
      · exact hmem_mk u₂ hu₂ ![0, 1, 0] (hli_010 (-1))
          (by simp [undulationQuarticWitness_def, u₂]; norm_num)
          (by rw [undulationQuarticWitness_firstPolar]; simp [u₂])
          (by rw [undulationQuarticWitness_hessianQuad]; simp [u₂]) hc
      · exact hmem_mk u₃ hu₃ ![1, 0, 0] (hli_100 1)
          (by simp [undulationQuarticWitness_def, u₃])
          (by rw [undulationQuarticWitness_firstPolar]; simp [u₃])
          (by rw [undulationQuarticWitness_hessianQuad]; simp [u₃]) hc
      · exact hmem_mk u₄ hu₄ ![1, 0, 0] (hli_100 (-1))
          (by simp [undulationQuarticWitness_def, u₄]; norm_num)
          (by rw [undulationQuarticWitness_firstPolar]; simp [u₄])
          (by rw [undulationQuarticWitness_hessianQuad]; simp [u₄]) hc
  have h12 : q₁ ≠ q₂ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₁ u₂ hu₁ hu₂).mp h
    have h0 := congr_fun hc 0; have h2 := congr_fun hc 2
    simp only [u₁, u₂, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    linarith
  have h13 : q₁ ≠ q₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₁ u₃ hu₁ hu₃).mp h
    have h0 := congr_fun hc 0; have h2 := congr_fun hc 2
    simp only [u₁, u₃, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    linarith
  have h14 : q₁ ≠ q₄ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₁ u₄ hu₁ hu₄).mp h
    have h0 := congr_fun hc 0; have h2 := congr_fun hc 2
    simp only [u₁, u₄, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    linarith
  have h23 : q₂ ≠ q₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₂ u₃ hu₂ hu₃).mp h
    have h0 := congr_fun hc 0; have h2 := congr_fun hc 2
    simp only [u₂, u₃, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    linarith
  have h24 : q₂ ≠ q₄ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₂ u₄ hu₂ hu₄).mp h
    have h0 := congr_fun hc 0; have h2 := congr_fun hc 2
    simp only [u₂, u₄, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    linarith
  have h34 : q₃ ≠ q₄ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ u₃ u₄ hu₃ hu₄).mp h
    have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
    simp only [u₃, u₄, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    linarith
  rw [realFlexCount_def, hset]
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]),
    Set.ncard_pair h34]

private theorem cube_im_eq_zero_imp (ζ : ℂ) (h : (ζ ^ 3).im = 0) :
    ζ.im = 0 ∨ ((ζ ^ 4).re = -8 * ζ.re ^ 4 ∧ ζ.re ≠ 0 ∧ (ζ ^ 4).im ≠ 0) := by
  by_cases hy : ζ.im = 0
  · exact Or.inl hy
  · right
    have him3 : (ζ ^ 3).im = ζ.im * (3 * ζ.re ^ 2 - ζ.im ^ 2) := by
      have h3 : ζ ^ 3 = ζ * ζ * ζ := by ring
      rw [h3]; simp [Complex.mul_im, Complex.mul_re]; ring
    have hy2 : ζ.im ^ 2 = 3 * ζ.re ^ 2 := by
      have h0 := (mul_eq_zero.mp (him3.symm.trans h)).resolve_left hy
      linarith
    have hx : ζ.re ≠ 0 := fun hx0 ↦
      hy (eq_zero_of_pow_eq_zero (n := 2) (by rw [hx0] at hy2; ring_nf at hy2 ⊢; exact hy2))
    have hre4 : (ζ ^ 4).re = -8 * ζ.re ^ 4 := by
      have h4 : ζ ^ 4 = (ζ * ζ) * (ζ * ζ) := by ring
      rw [h4]; simp [Complex.mul_re, Complex.mul_im]
      nlinarith [hy2]
    have him4 : (ζ ^ 4).im = -8 * ζ.re ^ 3 * ζ.im := by
      have h4 : ζ ^ 4 = (ζ * ζ) * (ζ * ζ) := by ring
      rw [h4]; simp [Complex.mul_re, Complex.mul_im]
      linear_combination -4 * ζ.re * ζ.im * hy2
    refine ⟨hre4, hx, ?_⟩
    rw [him4]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) hy

private theorem cross_eq_zero_contradicts_li {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hli : LinearIndependent ℝ ![u, w])
    (ha₀ : u 1 * w 2 - u 2 * w 1 = 0)
    (ha₁ : u 2 * w 0 - u 0 * w 2 = 0)
    (ha₂ : u 0 * w 1 - u 1 * w 0 = 0) : False := by
  have hex : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  rcases hex with ⟨k, hwk⟩
  have hsum : ∑ m : Fin 2, (![w k, -u k] m) • (![u, w] m) = 0 := by
    ext i
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]
    match k, i with
    | 0, 0 => ring
    | 0, 1 => linarith
    | 0, 2 => linarith
    | 1, 0 => linarith
    | 1, 1 => ring
    | 1, 2 => linarith
    | 2, 0 => linarith
    | 2, 1 => linarith
    | 2, 2 => ring
  have h0 := Fintype.linearIndependent_iff.mp hli (![w k, -u k] : Fin 2 → ℝ) hsum 0
  exact hwk (by simpa using h0)

private theorem undulationQuarticWitness_nonSplitBitangentSet_empty :
    nonSplitBitangentSet undulationQuarticWitness = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ ?_
  rcases hℓ with ⟨u, w, _, hw, _, _, hli, _, z, hzim, hzmult, _⟩
  set P : ℂ[X] := (restrictProjLine undulationQuarticWitness u w).map (algebraMap ℝ ℂ)
  have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ P :=
    dvd_trans (pow_dvd_pow _ hzmult) (Polynomial.pow_rootMultiplicity_dvd P z)
  obtain ⟨Q, hPQ⟩ := hdvd
  have hPz : P.eval z = 0 := by rw [hPQ]; simp
  have hdPz : (Polynomial.derivative P).eval z = 0 := by
    rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp
  set p : Fin 3 → ℂ := fun i ↦ (u i : ℂ) + z * (w i : ℂ)
  have hp_eq_lin : ((algebraMap ℝ ℂ ∘ u) + z • (algebraMap ℝ ℂ ∘ w)) = p := by
    ext i; simp [p]
  have hw_coe : (algebraMap ℝ ℂ ∘ w) = (Complex.ofRealHom ∘ w) := rfl
  set F_C := MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness
  have hF_C_hom : F_C.IsHomogeneous 4 := undulationQuarticWitness_isHomogeneous.map _
  have hpF : eval p F_C = 0 := by
    have h := hPz; dsimp only [P] at h
    rwa [map_restrictProjLine, eval_restrictProjLine, hp_eq_lin] at h
  have hpw_pol : eval p (firstPolar (Complex.ofRealHom ∘ w) F_C) = 0 := by
    have h := hdPz; dsimp only [P] at h
    rwa [map_restrictProjLine, eval_derivative_restrictProjLine, hp_eq_lin, hw_coe] at h
  have hpu_pol : eval p (firstPolar (Complex.ofRealHom ∘ u) F_C) = 0 := by
    have heuler := eval_firstPolar_self hF_C_hom p
    rw [hpF, smul_zero] at heuler
    have hlin : eval p (firstPolar p F_C) =
        eval p (firstPolar (Complex.ofRealHom ∘ u) F_C) +
          z * eval p (firstPolar (Complex.ofRealHom ∘ w) F_C) := by
      simp only [eval_firstPolar, p, Function.comp_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, hpw_pol, mul_zero, add_zero] at heuler
    exact heuler
  have hp_eq : p 0 ^ 4 + p 1 ^ 4 = p 2 ^ 4 := by
    have h : p 0 ^ 4 + p 1 ^ 4 - p 2 ^ 4 = 0 := by
      simpa [F_C, undulationQuarticWitness_def] using hpF
    linear_combination h
  have hw_eq : p 0 ^ 3 * (w 0 : ℂ) + p 1 ^ 3 * (w 1 : ℂ) - p 2 ^ 3 * (w 2 : ℂ) = 0 := by
    rw [undulationQuarticWitness_firstPolar_complex] at hpw_pol
    exact (mul_eq_zero.mp hpw_pol).resolve_left (by norm_num)
  have hu_eq : p 0 ^ 3 * (u 0 : ℂ) + p 1 ^ 3 * (u 1 : ℂ) - p 2 ^ 3 * (u 2 : ℂ) = 0 := by
    rw [undulationQuarticWitness_firstPolar_complex] at hpu_pol
    exact (mul_eq_zero.mp hpu_pol).resolve_left (by norm_num)
  have hp2_ne : p 2 ≠ 0 := by
    intro hp2
    have hw2 : w 2 = 0 := by
      have him2 := congr_arg Complex.im hp2
      simp [p] at him2
      exact him2.resolve_left hzim
    have hu2 : u 2 = 0 := by
      have hre2 := congr_arg Complex.re hp2
      simpa [p, hw2] using hre2
    have hdet_ne : u 0 * w 1 - u 1 * w 0 ≠ 0 := fun hdet ↦
      cross_eq_zero_contradicts_li hw hli (by simp [hu2, hw2]) (by simp [hu2, hw2]) hdet
    have hdetC : ((u 0 * w 1 - u 1 * w 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet_ne
    have hu_eq' : p 0 ^ 3 * (u 0 : ℂ) + p 1 ^ 3 * (u 1 : ℂ) = 0 := by
      have h := hu_eq; rw [hp2, hu2] at h; simpa using h
    have hw_eq' : p 0 ^ 3 * (w 0 : ℂ) + p 1 ^ 3 * (w 1 : ℂ) = 0 := by
      have h := hw_eq; rw [hp2, hw2] at h; simpa using h
    have hp0_3 : p 0 ^ 3 = 0 := (mul_eq_zero.mp (show ((u 0 * w 1 - u 1 * w 0 : ℝ) : ℂ) *
        p 0 ^ 3 = 0 by
      push_cast; linear_combination (w 1 : ℂ) * hu_eq' - (u 1 : ℂ) * hw_eq')).resolve_left hdetC
    have hp1_3 : p 1 ^ 3 = 0 := (mul_eq_zero.mp (show ((u 0 * w 1 - u 1 * w 0 : ℝ) : ℂ) *
        p 1 ^ 3 = 0 by
      push_cast; linear_combination -(w 0 : ℂ) * hu_eq' + (u 0 : ℂ) * hw_eq')).resolve_left hdetC
    have hp0 : p 0 = 0 := eq_zero_of_pow_eq_zero hp0_3
    have hp1 : p 1 = 0 := eq_zero_of_pow_eq_zero hp1_3
    apply hw
    ext i
    have hi : p i = 0 := match i with | 0 => hp0 | 1 => hp1 | 2 => hp2
    have him := congr_arg Complex.im hi
    simp [p] at him
    exact him.resolve_left hzim
  set ξ : ℂ := p 0 / p 2
  set η : ℂ := p 1 / p 2
  have hξp : ξ * p 2 = p 0 := div_mul_cancel₀ _ hp2_ne
  have hηp : η * p 2 = p 1 := div_mul_cancel₀ _ hp2_ne
  have h4 : ξ ^ 4 + η ^ 4 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hp2_ne)
    calc (ξ ^ 4 + η ^ 4) * p 2 ^ 4
        = (ξ * p 2) ^ 4 + (η * p 2) ^ 4 := by ring
      _ = p 0 ^ 4 + p 1 ^ 4 := by rw [hξp, hηp]
      _ = 1 * p 2 ^ 4 := by rw [hp_eq, one_mul]
  have h3u : ξ ^ 3 * (u 0 : ℂ) + η ^ 3 * (u 1 : ℂ) - (u 2 : ℂ) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp2_ne)
    calc (ξ ^ 3 * (u 0 : ℂ) + η ^ 3 * (u 1 : ℂ) - (u 2 : ℂ)) * p 2 ^ 3
        = (ξ * p 2) ^ 3 * (u 0 : ℂ) + (η * p 2) ^ 3 * (u 1 : ℂ) - p 2 ^ 3 * (u 2 : ℂ) := by ring
      _ = 0 * p 2 ^ 3 := by rw [hξp, hηp, hu_eq, zero_mul]
  have h3w : ξ ^ 3 * (w 0 : ℂ) + η ^ 3 * (w 1 : ℂ) - (w 2 : ℂ) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp2_ne)
    calc (ξ ^ 3 * (w 0 : ℂ) + η ^ 3 * (w 1 : ℂ) - (w 2 : ℂ)) * p 2 ^ 3
        = (ξ * p 2) ^ 3 * (w 0 : ℂ) + (η * p 2) ^ 3 * (w 1 : ℂ) - p 2 ^ 3 * (w 2 : ℂ) := by ring
      _ = 0 * p 2 ^ 3 := by rw [hξp, hηp, hw_eq, zero_mul]
  set a₀ : ℝ := u 1 * w 2 - u 2 * w 1
  set a₁ : ℝ := u 2 * w 0 - u 0 * w 2
  set a₂ : ℝ := u 0 * w 1 - u 1 * w 0
  have hrelξ : (a₂ : ℂ) * ξ ^ 3 + (a₀ : ℂ) = 0 := by
    have h : (a₂ : ℂ) * ξ ^ 3 + (a₀ : ℂ) =
        (w 1 : ℂ) * (ξ ^ 3 * (u 0 : ℂ) + η ^ 3 * (u 1 : ℂ) - (u 2 : ℂ)) -
          (u 1 : ℂ) * (ξ ^ 3 * (w 0 : ℂ) + η ^ 3 * (w 1 : ℂ) - (w 2 : ℂ)) := by
      push_cast [a₀, a₂]; ring
    rw [h, h3u, h3w]; ring
  have hrelη : (a₂ : ℂ) * η ^ 3 + (a₁ : ℂ) = 0 := by
    have h : (a₂ : ℂ) * η ^ 3 + (a₁ : ℂ) =
        -(w 0 : ℂ) * (ξ ^ 3 * (u 0 : ℂ) + η ^ 3 * (u 1 : ℂ) - (u 2 : ℂ)) +
          (u 0 : ℂ) * (ξ ^ 3 * (w 0 : ℂ) + η ^ 3 * (w 1 : ℂ) - (w 2 : ℂ)) := by
      push_cast [a₁, a₂]; ring
    rw [h, h3u, h3w]; ring
  have ha₂_ne : a₂ ≠ 0 := fun ha₂ ↦ by
    have ha₀ : a₀ = 0 := by
      have h := hrelξ; rw [ha₂] at h; exact Complex.ofReal_eq_zero.mp (by simpa using h)
    have ha₁ : a₁ = 0 := by
      have h := hrelη; rw [ha₂] at h; exact Complex.ofReal_eq_zero.mp (by simpa using h)
    exact cross_eq_zero_contradicts_li hw hli ha₀ ha₁ ha₂
  have hξ3_im : (ξ ^ 3).im = 0 := by
    have him := congr_arg Complex.im hrelξ
    simp at him
    exact him.resolve_left ha₂_ne
  have hη3_im : (η ^ 3).im = 0 := by
    have him := congr_arg Complex.im hrelη
    simp at him
    exact him.resolve_left ha₂_ne
  have h4_re : (ξ ^ 4).re + (η ^ 4).re = 1 := by
    have h := congr_arg Complex.re h4; simpa using h
  have h4_im : (ξ ^ 4).im + (η ^ 4).im = 0 := by
    have h := congr_arg Complex.im h4; simpa using h
  have hξ_im : ξ.im = 0 ∧ η.im = 0 := by
    rcases cube_im_eq_zero_imp ξ hξ3_im with hξ0 | ⟨hξre, _, hξim4⟩
    · rcases cube_im_eq_zero_imp η hη3_im with hη0 | ⟨_, _, hηim4⟩
      · exact ⟨hξ0, hη0⟩
      · have hξ4_im : (ξ ^ 4).im = 0 := by
          have hξr : ξ = ((ξ.re : ℝ) : ℂ) := Complex.ext rfl hξ0
          rw [hξr, ← Complex.ofReal_pow, Complex.ofReal_im]
        exact False.elim (hηim4 (by linarith))
    · rcases cube_im_eq_zero_imp η hη3_im with hη0 | ⟨hηre, _, _⟩
      · have hη4_im : (η ^ 4).im = 0 := by
          have hηr : η = ((η.re : ℝ) : ℂ) := Complex.ext rfl hη0
          rw [hηr, ← Complex.ofReal_pow, Complex.ofReal_im]
        exact False.elim (hξim4 (by linarith))
      · have hposξ : 0 ≤ ξ.re ^ 4 := by positivity
        have hposη : 0 ≤ η.re ^ 4 := by positivity
        linarith
  have hξr : ξ = ((ξ.re : ℝ) : ℂ) := Complex.ext rfl hξ_im.1
  have hηr : η = ((η.re : ℝ) : ℂ) := Complex.ext rfl hξ_im.2
  set r : Fin 3 → ℝ := ![ξ.re, η.re, 1]
  have hpr : ∀ i : Fin 3, p i = p 2 * (r i : ℂ) := fun i ↦ by
    match i with
    | 0 => rw [← hξp, hξr]; simp [r, mul_comm]
    | 1 => rw [← hηp, hηr]; simp [r, mul_comm]
    | 2 => simp [r]
  have hp2_im : (p 2).im ≠ 0 := fun him0 ↦ by
    have hwr : ∀ i : Fin 3, w i = 0 := fun i ↦ by
      have him := congr_arg Complex.im (hpr i)
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, him0,
        zero_mul] at him
      have hp_im : (p i).im = z.im * w i := by simp [p]
      rw [hp_im] at him
      exact (mul_eq_zero.mp him).resolve_left hzim
    exact hw (funext hwr)
  have hdep := Fintype.linearIndependent_iff.mp hli
    (![(p 2).im, (p 2).im * z.re - (p 2).re * z.im] : Fin 2 → ℝ) (by
      ext i
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      have hre := congr_arg Complex.re (hpr i)
      have him := congr_arg Complex.im (hpr i)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at him
      have hp_re : (p i).re = u i + z.re * w i := by simp [p]
      have hp_im : (p i).im = z.im * w i := by simp [p]
      rw [hp_re] at hre
      rw [hp_im] at him
      linear_combination (p 2).im * hre - (p 2).re * him) 0
  exact hp2_im (by simpa using hdep)

/-- **Sharpness of `simple_real_flex` in Klein's formula** (standard Lean axioms only): the smooth
  quartic
$F = X_0^4 + X_1^4 - X_2^4$ ($d = 4$) satisfies every hypothesis of `klein_smooth_formula` except
simplicity of real flexes (its four real inflections $[\pm 1 : 0 : 1]$, $[0 : \pm 1 : 1]$ are
undulation points with $D^3 F = 0$), has $i(F) = 4$ and $t_0(F) = 0$, and violates Klein's
identity ($2 \cdot 0 + 4 = 4 \neq 8 = 4(4 - 2)$). -/
theorem undulationQuarticWitness_sharpness :
    (2 ≤ (4 : ℕ)) ∧
    undulationQuarticWitness.IsHomogeneous 4 ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) undulationQuarticWitness) v) ∧
    (¬ ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v undulationQuarticWitness = 0 → ¬ IsSingularPoint undulationQuarticWitness v →
        eval v (firstPolar w undulationQuarticWitness) = 0 →
          hessianQuad undulationQuarticWitness v w = 0 →
            cubicDirDeriv undulationQuarticWitness v w ≠ 0) ∧
    HasGenericNonSplitBitangents undulationQuarticWitness ∧
    realFlexCount undulationQuarticWitness = 4 ∧
    nonSplitBitangentCount undulationQuarticWitness = 0 ∧
    2 * nonSplitBitangentCount undulationQuarticWitness +
      realFlexCount undulationQuarticWitness ≠ 4 * (4 - 2) := by
  have hi := undulationQuarticWitness_realFlexCount
  have ht0 : nonSplitBitangentCount undulationQuarticWitness = 0 := by
    rw [nonSplitBitangentCount_def, undulationQuarticWitness_nonSplitBitangentSet_empty,
      Set.ncard_empty]
  refine ⟨by omega, undulationQuarticWitness_isHomogeneous, undulationQuarticWitness_smooth,
    ?_, hasGenericNonSplitBitangents_of_le_five undulationQuarticWitness_isHomogeneous (by omega),
    hi, ht0, by rw [hi, ht0]; norm_num⟩
  intro hflex
  have hli : LinearIndependent ℝ ![![(1 : ℝ), 0, 1], ![0, 1, 0]] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h1 := congr_fun hg 1; have h2 := congr_fun hg 2
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h1 h2
    exact match i with | 0 => by linarith | 1 => by linarith
  have hsm : ¬ IsSingularPoint undulationQuarticWitness ![1, 0, 1] := by
    rintro ⟨_, hd⟩
    have h0 := hd 0
    have heq : eval ![1, 0, 1] (pderiv 0 undulationQuarticWitness) = 4 := by
      simp [undulationQuarticWitness_def, pderiv_X]
    rw [heq] at h0; norm_num at h0
  apply hflex ![1, 0, 1] ![0, 1, 0] hli
    (by simp [undulationQuarticWitness_def])
    hsm
    (by rw [undulationQuarticWitness_firstPolar]; norm_num)
    (by rw [undulationQuarticWitness_hessianQuad]; norm_num)
  rw [undulationQuarticWitness_cubicDirDeriv]; norm_num

end StandardLeanAxiomsSharpnessWitnesses

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
