/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.KnotTheory.Vassiliev.LieAlgebraWeightSl2SoN.ChordDiagramDeframing
public import PaperLib.KnotTheory.Vassiliev.LieAlgebraWeightSl2SoN.MetrizedLieWeight
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway

import PaperLib.Combinatorics.ChordDiagram.Basic
import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
import PaperLib.Combinatorics.ChordDiagram.WeightSystem
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
import PaperLib.KnotTheory.Vassiliev.ChordDiagramFourTerm.VassilievFiltrationKontsevichWeightSystem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Matrix.Basis
import TauCeti.KnotTheory.Alexander
import TauCeti.KnotTheory.SeifertMatrix.Conway
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# $\mathfrak{gl}_N$ and $\mathfrak{sl}_2$ Casimir Weights, Chain Wheels, and Degree-2 Casson

This module specializes the general metrized Lie weight-system and deframing machinery to
$\mathfrak{gl}_N$ and $\mathfrak{sl}_2$, proving all results under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.glNTraceBilin`, `PaperLib.KnotTheory.Vassiliev.glNRep`:
  trace bilinear form and defining representation of $\mathfrak{gl}_N(\mathbb{k})$.
* `PaperLib.KnotTheory.Vassiliev.sl2TraceBilin`, `PaperLib.KnotTheory.Vassiliev.sl2Rep`:
  trace bilinear form and defining representation of $\mathfrak{sl}_2(\mathbb{k})$.
* `PaperLib.KnotTheory.Vassiliev.chainMatching`, `PaperLib.KnotTheory.Vassiliev.chainDiagram`:
  recursive chain / wheel chord diagrams of degree `n`.
* `PaperLib.KnotTheory.Vassiliev.sl2TraceWeight`, `PaperLib.KnotTheory.Vassiliev.sl2NormWeight`,
  `PaperLib.KnotTheory.Vassiliev.sl2NormFourTerm`,
  `PaperLib.KnotTheory.Vassiliev.cassonSl2DeframedWeight`: normalized and deframed
  $\mathfrak{sl}_2$ weight systems matching the Conway $c_2$ invariant.

## Main results

* `PaperLib.KnotTheory.Vassiliev.isMetricLieForm_glNTraceBilin`,
  `PaperLib.KnotTheory.Vassiliev.glN_casimirEnd`,
  `PaperLib.KnotTheory.Vassiliev.glN_metrizedLieWeightSystem_eq_pow_orbitCount`: metric form,
  scalar Casimir `N • 1`, and cycle-counting formula for $\mathfrak{gl}_N$.
* `PaperLib.KnotTheory.Vassiliev.isMetricLieForm_sl2TraceBilin`,
  `PaperLib.KnotTheory.Vassiliev.casimirEnd_sl2Rep`,
  `PaperLib.KnotTheory.Vassiliev.sl2_casimir_eq_gl2_sub_half_id`,
  `PaperLib.KnotTheory.Vassiliev.sl2_casimir_conjugation_neg_half`: $\mathfrak{sl}_2$ Casimir
  scalar `3 / 2` and Fierz conjugation identity.
* `PaperLib.KnotTheory.Vassiliev.sl2_chainMatching_succ`,
  `PaperLib.KnotTheory.Vassiliev.sl2_chainDiagram_closedForm`,
  `PaperLib.KnotTheory.Vassiliev.sl2CasimirWeight_wheelChmutovVarchenko_recur`:
  Chmutov–Varchenko chain-wheel recurrence and closed form for $\mathfrak{sl}_2$.
* `PaperLib.KnotTheory.Vassiliev.stevedoreSeifertMatrix_conwayPolynomial`,
  `PaperLib.KnotTheory.Vassiliev.cassonDegreeTwo_vassilievConwayA2`: degree-2 Conway `a_2`
  identification with the rescaled deframed $\mathfrak{sl}_2$ weight system and Seifert-matrix
  realizations.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472.
* S. Chmutov and A. Varchenko, *Remarks on the Vassiliev knot invariants coming from
  $\mathfrak{sl}_2$*, Topology **36** (1997), no. 1, 153–178.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, Chapter 6.

## Tags

Vassiliev invariant, chord diagram, gl_N, sl_2, Casimir, Chmutov-Varchenko, Conway polynomial
-/

public section

namespace PaperLib.KnotTheory.Vassiliev

open Equiv Finset TauCeti TauCeti.KnotTheory KnotTheory.ConcordanceTorusVassiliev
open LieAlgebra.SpecialLinear LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section GeneralLinearWeight

/-- The symmetric invariant trace bilinear form `(A, B) ↦ tr(A * B)` on `gl_N(𝕜)`. -/
noncomputable def glNTraceBilin (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    LinearMap.BilinForm 𝕜 (Matrix (Fin N) (Fin N) 𝕜) :=
  LinearMap.mk₂ 𝕜 (fun A B ↦ (A * B).trace)
    (fun A₁ A₂ B ↦ by rw [Matrix.add_mul, Matrix.trace_add])
    (fun c A B ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun A B₁ B₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add])
    (fun c A B ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Evaluation of `glNTraceBilin N 𝕜`. -/
theorem glNTraceBilin_apply (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A B : Matrix (Fin N) (Fin N) 𝕜) : glNTraceBilin N 𝕜 A B = (A * B).trace := by rfl

private lemma trace_mul_single_eq {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A : Matrix (Fin N) (Fin N) 𝕜) (j i : Fin N) :
    (A * Matrix.single j i (1 : 𝕜)).trace = A i j := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma trace_single_eq {N : ℕ} {𝕜 : Type*} [CommRing 𝕜] (a b : Fin N) (c : 𝕜) :
    (Matrix.single a b c).trace = if a = b then c else 0 := by
  rw [Matrix.trace]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hab
    · rfl

/-- `glNTraceBilin N 𝕜` is a nondegenerate, symmetric, ad-invariant metric Lie form over any
field `𝕜`. -/
theorem isMetricLieForm_glNTraceBilin (N : ℕ) (𝕜 : Type*) [Field 𝕜] :
    IsMetricLieForm (glNTraceBilin N 𝕜) := by
  rw [isMetricLieForm_iff]
  have hleft : (glNTraceBilin N 𝕜).SeparatingLeft := fun A hA ↦ by
    ext i j; have h := hA (Matrix.single j i (1 : 𝕜))
    rwa [glNTraceBilin_apply, trace_mul_single_eq] at h
  refine ⟨⟨fun A B ↦ Matrix.trace_mul_comm A B⟩,
    ⟨hleft, fun B hB ↦ hleft B fun A ↦ by
      rw [glNTraceBilin_apply, Matrix.trace_mul_comm]; exact hB A⟩,
    fun x y z ↦ ?_⟩
  simp only [glNTraceBilin_apply, Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  have hc1 : (y * (z * x)).trace = (x * y * z).trace := by
    rw [Matrix.trace_mul_comm y (z * x), mul_assoc z x y, Matrix.trace_mul_comm z (x * y)]
  have hc2 : (y * (x * z)).trace = (y * x * z).trace := by rw [← mul_assoc]
  rw [hc1, hc2]; ring

private lemma glNTraceBilin_dualBasis_stdBasis {N : ℕ} {𝕜 : Type*} [Field 𝕜]
    (p : Fin N × Fin N) :
    (glNTraceBilin N 𝕜).dualBasis (isMetricLieForm_glNTraceBilin N 𝕜).2.1
      (Matrix.stdBasis 𝕜 (Fin N) (Fin N)) p = Matrix.single p.2 p.1 (1 : 𝕜) := by
  let B := glNTraceBilin N 𝕜
  have hnd := (isMetricLieForm_glNTraceBilin N 𝕜).2.1
  let b := Matrix.stdBasis 𝕜 (Fin N) (Fin N)
  refine eq_of_sub_eq_zero (hnd.1 _ fun y ↦ ?_)
  rw [← b.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_smul, map_sub, LinearMap.sub_apply, smul_eq_mul]
  change (b.repr y) q *
    (B (B.dualBasis hnd b p) (b q) - B (Matrix.single p.2 p.1 (1 : 𝕜)) (b q)) = 0
  have h2 : B (Matrix.single p.2 p.1 (1 : 𝕜)) (b q) = if q = p then (1 : 𝕜) else 0 := by
    rw [glNTraceBilin_apply, Matrix.stdBasis_eq_single, Matrix.single_mul_single_eq_ite]
    by_cases hqp : q = p
    · subst hqp; simp
    · split_ifs with hpi
      · have hpj : p.2 ≠ q.2 := fun h ↦ hqp (Prod.ext hpi.symm h.symm)
        simp [hpj]
      · simp
  rw [LinearMap.BilinForm.apply_dualBasis_left hnd b p q, h2, sub_self, mul_zero]

/-- Defining `N`-dimensional representation of `gl_N(𝕜)` on `Fin N → 𝕜`. -/
noncomputable def glNRep (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    Matrix (Fin N) (Fin N) 𝕜 →ₗ[𝕜] Module.End 𝕜 (Fin N → 𝕜) :=
  Matrix.toLin'.toLinearMap

/-- Evaluation of `glNRep N 𝕜`. -/
theorem glNRep_apply (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : Matrix (Fin N) (Fin N) 𝕜) : glNRep N 𝕜 A = Matrix.toLin' A := by rfl

/-- `glNRep N 𝕜` is a Lie algebra endomorphism representation. -/
theorem isLieEndRep_glNRep (N : ℕ) (𝕜 : Type*) [Field 𝕜] :
    IsLieEndRep (glNRep N 𝕜) := by
  rw [isLieEndRep_iff]; intro A B
  simp only [glNRep_apply, Ring.lie_def, map_sub, Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The quadratic Casimir operator of `gl_N(𝕜)` in the defining representation equals `N • 1`. -/
theorem glN_casimirEnd (N : ℕ) (𝕜 : Type*) [Field 𝕜] :
    casimirEnd (isMetricLieForm_glNTraceBilin N 𝕜) (glNRep N 𝕜) =
      (N : 𝕜) • (1 : Module.End 𝕜 (Fin N → 𝕜)) := by
  let b := Matrix.stdBasis 𝕜 (Fin N) (Fin N)
  rw [casimirEnd_eq_sum_basis _ _ b]
  have hterm : ∀ p : Fin N × Fin N,
      glNRep N 𝕜 (b p) * glNRep N 𝕜 ((glNTraceBilin N 𝕜).dualBasis
        (isMetricLieForm_glNTraceBilin N 𝕜).2.1 b p) =
      Matrix.toLin' (Matrix.single p.1 p.1 (1 : 𝕜)) := fun ⟨i, j⟩ ↦ by
    rw [glNTraceBilin_dualBasis_stdBasis, glNRep_apply, glNRep_apply,
      Matrix.stdBasis_eq_single, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      Matrix.single_mul_single_same, mul_one]
  simp_rw [hterm, ← map_sum, Fintype.sum_prod_type]
  have hsum : (∑ i : Fin N, ∑ _j : Fin N, Matrix.single i i (1 : 𝕜)) =
      (N : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
    have hdiag : (∑ i : Fin N, Matrix.single i i (1 : 𝕜)) = 1 := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hcr; split_ifs with h
          · exact absurd h.1 hcr
          · rfl
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hrs, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hrs
        · rfl
    rw [hdiag, Nat.cast_smul_eq_nsmul]
  rw [hsum, map_smul, Matrix.toLin'_one, ← Module.End.one_eq_id]

private lemma list_range_succ_prod_single {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (a b : ℕ → Fin N) (m : ℕ) :
    ((List.range (m + 1)).map fun t ↦ Matrix.single (a t) (b t) (1 : 𝕜)).prod =
      (if ∀ t < m, b t = a (t + 1) then (1 : 𝕜) else 0) •
        Matrix.single (a 0) (b m) (1 : 𝕜) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, smul_mul_assoc, Matrix.single_mul_single_eq_ite, mul_one]
    by_cases h1 : ∀ t < m, b t = a (t + 1)
    · by_cases h2 : b m = a (m + 1)
      · have h3 : ∀ t < m + 1, b t = a (t + 1) := fun t ht ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl <;> [exact h1 t hlt; exact h2]
        split_ifs; rfl
      · have h3 : ¬∀ t < m + 1, b t = a (t + 1) := fun h ↦ h2 (h m (Nat.lt_succ_self m))
        split_ifs; simp only [smul_zero, zero_smul]
    · have h3 : ¬∀ t < m + 1, b t = a (t + 1) := fun h ↦
        h1 fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
      split_ifs <;> simp only [zero_smul]

private lemma finRotate_val_apply {n : ℕ} (y : Fin n) :
    (finRotate n y).1 = (y.1 + 1) % n := by
  rcases n with _ | m
  · exact Fin.elim0 y
  · by_cases hy : y = Fin.last m
    · subst hy; simp
    · have hlt : y.1 < m := lt_of_le_of_ne (Fin.is_le y) (fun h ↦ hy (Fin.ext h))
      rw [coe_finRotate_of_ne_last hy, Nat.mod_eq_of_lt (by omega)]

private lemma trace_finRange_prod_single {k N : ℕ} {𝕜 : Type*} [CommRing 𝕜] (hk : 0 < k)
    (p : PerfectMatching (Fin (2 * k))) (u : Fin (2 * k) → Fin N) :
    LinearMap.trace 𝕜 (Fin N → 𝕜) ((List.finRange (2 * k)).map fun x ↦
      Matrix.toLin' (Matrix.single (u x) (u (p.val x)) (1 : 𝕜))).prod =
      if ∀ x : Fin (2 * k), u ((finRotate (2 * k) * p.val) x) = u x then 1 else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have hfr : (List.finRange (2 * k)).map (fun x ↦ Matrix.toLin' (Matrix.single (u x)
      (u (p.val x)) (1 : 𝕜))) =
      ((List.range (m + 1)).map fun t ↦ Matrix.single (u ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩)
        (u (p.val ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩)) (1 : 𝕜)).map Matrix.toLin' := by
    rw [List.map_map]; apply List.ext_getElem
    · simp [List.length_map, List.length_finRange, List.length_range, hm]
    · intro j hj _
      simp only [List.length_map, List.length_finRange] at hj
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp_def]
      congr 2
      · exact congrArg u (Fin.ext (Nat.mod_eq_of_lt hj).symm)
      · exact congrArg (fun x ↦ u (p.val x)) (Fin.ext (Nat.mod_eq_of_lt hj).symm)
  have hprod_toLin : ∀ (L : List (Matrix (Fin N) (Fin N) 𝕜)),
      (L.map Matrix.toLin').prod = Matrix.toLin' L.prod := fun L ↦ by
    induction L with
    | nil => simp [Matrix.toLin'_one, Module.End.one_eq_id]
    | cons A L ihL =>
      simp only [List.map_cons, List.prod_cons, ihL, Matrix.toLin'_mul, Module.End.mul_eq_comp]
  rw [hfr, hprod_toLin, Matrix.trace_toLin'_eq, list_range_succ_prod_single, Matrix.trace_smul,
    smul_eq_mul, trace_single_eq]
  have hcond : ((∀ t < m, u (p.val ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        u ⟨(t + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) ∧
      u (p.val ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        u ⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩) ↔
      ∀ x : Fin (2 * k), u ((finRotate (2 * k) * p.val) x) = u x := by
    have hiff1 : ((∀ t < m, u (p.val ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩) =
          u ⟨(t + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) ∧
        u (p.val ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩) =
          u ⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩) ↔
        ∀ y : Fin (2 * k), u (p.val y) = u (finRotate (2 * k) y) := by
      have hrot : ∀ y : Fin (2 * k),
          finRotate (2 * k) y = ⟨(y.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
        fun y ↦ Fin.ext (finRotate_val_apply y)
      constructor
      · rintro ⟨hlt, hlast⟩ y
        rw [hrot y]
        by_cases hy : y.1 < m
        · have hy' : y = ⟨y.1 % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (Nat.mod_eq_of_lt y.2).symm
          calc u (p.val y) = u (p.val ⟨y.1 % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
                congr 2
            _ = u ⟨(y.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := hlt y.1 hy
        · have hym : y = ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : m < 2 * k)]; omega)
          have h0 : (⟨(y.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
              ⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [show y.1 = m by omega, ← hm]; simp)
          calc u (p.val y) = u (p.val ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
                congr 2
            _ = u ⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩ := hlast
            _ = u ⟨(y.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
                congr 1; exact h0.symm
      · intro hall; constructor
        · intro t ht
          have htlt : t < 2 * k := by omega
          have h1 : (⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨t, htlt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt htlt)
          rw [h1, ← hrot ⟨t, htlt⟩]; exact hall ⟨t, htlt⟩
        · have hmlt : m < 2 * k := by omega
          have h1 : (⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨m, hmlt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hmlt)
          have h2 : (⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
              finRotate (2 * k) ⟨m, hmlt⟩ := by
            rw [hrot]; apply Fin.ext; simp [← hm]
          rw [h1, h2]; exact hall ⟨m, hmlt⟩
    rw [hiff1]; constructor
    · intro h x; rw [Equiv.Perm.mul_apply]
      exact (h (p.val x)).symm.trans (congrArg u (p.apply_apply x))
    · intro h y
      have h1 := h (p.val y)
      rw [Equiv.Perm.mul_apply, p.apply_apply] at h1
      exact h1.symm
  by_cases h3 : ∀ x : Fin (2 * k), u ((finRotate (2 * k) * p.val) x) = u x
  · obtain ⟨h1, h2⟩ := hcond.mpr h3
    have h2s := h2.symm
    split_ifs; exact mul_one _
  · by_cases h1 : ∀ t < m, u (p.val ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        u ⟨(t + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    · have h2 : u ⟨0 % (2 * k), Nat.mod_lt _ (by omega)⟩ ≠
          u (p.val ⟨m % (2 * k), Nat.mod_lt _ (by omega)⟩) :=
        fun heq ↦ h3 (hcond.mp ⟨h1, heq.symm⟩)
      split_ifs; exact mul_zero _
    · split_ifs <;> exact zero_mul _

/-- **$\mathfrak{gl}_N$ cycle-counting weight formula:** for any degree `k > 0` chord diagram
`mk p`, `metrizedLieWeightSystem (isMetricLieForm_glNTraceBilin N 𝕜) (glNRep N 𝕜) (mk p)` equals
`(N : 𝕜) ^ orbitCount (p.val * finRotate (2 * k))` (and `N` when `k = 0`). -/
theorem glN_metrizedLieWeightSystem_eq_pow_orbitCount (N : ℕ) (𝕜 : Type*) [Field 𝕜]
    {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    metrizedLieWeightSystem (isMetricLieForm_glNTraceBilin N 𝕜) (glNRep N 𝕜)
      (Combinatorics.ChordDiagram.mk p) =
      if k = 0 then (N : 𝕜) else (N : 𝕜) ^ orbitCount (p.val * finRotate (2 * k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    rw [eq_emptyChordDiagram (Combinatorics.ChordDiagram.mk p),
      metrizedLieWeightSystem_empty, LinearMap.trace_one, Module.finrank_fin_fun]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    simp only [hk0, ↓reduceIte]
    let b := Matrix.stdBasis 𝕜 (Fin N) (Fin N)
    rw [metrizedLieWeightSystem_mk_eq _ _ b p (stdOrientAux p) (stdOrientAux_matching p),
      lieWeightSum_def]
    let Sq := {a : Fin (2 * k) // stdOrientAux p a = true}
    let eU : (Fin (2 * k) → Fin N) ≃ (Sq → Fin N × Fin N) :=
      { toFun := fun u ⟨a, _⟩ ↦ (u a, u (p.val a))
        invFun := fun g x ↦
          if hx : stdOrientAux p x = true then (g ⟨x, hx⟩).1
          else (g ⟨p.val x, by
            rw [stdOrientAux_matching]; cases h : stdOrientAux p x <;> simp_all⟩).2
        left_inv := fun u ↦ funext fun x ↦ by
          by_cases hx : stdOrientAux p x = true
          · simp [hx]
          · simp [hx, p.apply_apply]
        right_inv := fun g ↦ funext fun ⟨a, ha⟩ ↦ by
          have hpa : stdOrientAux p (p.val a) ≠ true := by
            rw [stdOrientAux_matching, ha]; decide
          ext <;> simp [ha, hpa, p.apply_apply] }
    rw [← Equiv.sum_comp eU]
    have hmap : ∀ u : Fin (2 * k) → Fin N,
        (List.finRange (2 * k)).map
          (chordEvalHom (isMetricLieForm_glNTraceBilin N 𝕜) (glNRep N 𝕜) b p
            (stdOrientAux p) (stdOrientAux_matching p) (eU u)) =
        (List.finRange (2 * k)).map fun x ↦
          Matrix.toLin' (Matrix.single (u x) (u (p.val x)) (1 : 𝕜)) := fun u ↦ by
      refine List.map_congr_left fun x _ ↦ ?_
      rw [chordEvalHom_apply]
      by_cases hx : stdOrientAux p x = true
      · simp only [hx, ↓reduceDIte, glNRep_apply]
        change Matrix.toLin' (Matrix.stdBasis 𝕜 (Fin N) (Fin N) (u x, u (p.val x))) = _
        rw [Matrix.stdBasis_eq_single]
      · simp only [hx, Bool.false_eq_true, ↓reduceDIte, glNRep_apply]
        rw [glNTraceBilin_dualBasis_stdBasis]
        change Matrix.toLin' (Matrix.single (u (p.val (p.val x))) (u (p.val x)) 1) = _
        rw [p.apply_apply]
    simp_rw [hmap, trace_finRange_prod_single hk p]
    let σ : Equiv.Perm (Fin (2 * k)) := finRotate (2 * k) * p.val
    simp only [Finset.sum_boole]
    have hcard_eq : (Finset.univ.filter fun u : Fin (2 * k) → Fin N ↦ ∀ x, u (σ x) = u x).card =
        N ^ orbitCount σ := by
      have h1 : (Finset.univ.filter fun u : Fin (2 * k) → Fin N ↦ ∀ x, u (σ x) = u x).card =
          Nat.card {u : Fin (2 * k) → Fin N // ∀ x, u (σ x) = u x} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let eQ : {u : Fin (2 * k) → Fin N // ∀ x, u (σ x) = u x} ≃
          (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin N) :=
        { toFun := fun ⟨u, hu⟩ ↦ Quotient.lift u fun x y hxy ↦ by
            obtain ⟨z, rfl⟩ := hxy
            have hz : ∀ (n : ℕ) (a : Fin (2 * k)), u ((σ ^ n) a) = u a := fun n ↦ by
              induction n with
              | zero => intro a; simp
              | succ n ihn => intro a; rw [pow_succ', Equiv.Perm.mul_apply, hu, ihn]
            have hzinv : ∀ (n : ℕ) (a : Fin (2 * k)), u ((σ⁻¹ ^ n) a) = u a := fun n ↦ by
              induction n with
              | zero => intro a; simp
              | succ n ihn =>
                intro a; rw [pow_succ, Equiv.Perm.mul_apply]
                have hinv : u (σ⁻¹ a) = u a := by simpa using (hu (σ⁻¹ a)).symm
                rw [ihn, hinv]
            rcases z with n | n
            · simpa using (hz n x).symm
            · simpa [zpow_negSucc, inv_pow] using (hzinv (n + 1) x).symm
          invFun := fun f ↦ ⟨fun x ↦ f (Quotient.mk _ x),
            fun x ↦ congrArg f (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩))⟩
          left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext rfl
          right_inv := fun f ↦ funext fun q ↦ by
            induction q using Quotient.inductionOn with | _ x => rfl }
      have : Finite (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
        Finite.of_surjective (Quotient.mk _) fun q ↦ q.exists_rep
      rw [h1, Nat.card_congr eQ, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin N),
        Fintype.card_fin, ← orbitCount_def]
    change ((Finset.univ.filter fun u : Fin (2 * k) → Fin N ↦ ∀ x, u (σ x) = u x).card : 𝕜) = _
    rw [hcard_eq, Nat.cast_pow]
    exact congrArg ((N : 𝕜) ^ ·) (orbitCount_mul_comm (finRotate (2 * k)) p.val)

end GeneralLinearWeight

section SpecialLinearTwo

/-- The symmetric invariant trace bilinear form `(x, y) ↦ tr(x.val * y.val)` on `sl_2(𝕜)`. -/
noncomputable def sl2TraceBilin (𝕜 : Type*) [CommRing 𝕜] :
    LinearMap.BilinForm 𝕜 (sl (Fin 2) 𝕜) :=
  LinearMap.mk₂ 𝕜 (fun x y ↦ (x.val * y.val).trace)
    (fun x₁ x₂ y ↦ by simp [Matrix.add_mul, Matrix.trace_add])
    (fun c x y ↦ by rw [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add])
    (fun c x y ↦ by rw [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Evaluation of `sl2TraceBilin 𝕜`. -/
theorem sl2TraceBilin_apply (𝕜 : Type*) [CommRing 𝕜] (x y : sl (Fin 2) 𝕜) :
    sl2TraceBilin 𝕜 x y = (x.val * y.val).trace := by rfl

/-- Over any field with `2 ≠ 0`, `sl2TraceBilin 𝕜` is a nondegenerate metric Lie form. -/
theorem isMetricLieForm_sl2TraceBilin (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    IsMetricLieForm (sl2TraceBilin 𝕜) := by
  rw [isMetricLieForm_iff]
  have hleft : (sl2TraceBilin 𝕜).SeparatingLeft := fun x hx ↦ by
    have h0 := hx (slFinTwoBasis 𝕜 0)
    have h1 := hx (slFinTwoBasis 𝕜 1)
    have h2 := hx (slFinTwoBasis 𝕜 2)
    simp only [sl2TraceBilin_apply, slFinTwoBasis_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two] at h0 h1 h2
    have hx10 : x.val 1 0 = 0 := by simpa using h0
    have hx01 : x.val 0 1 = 0 := by simpa using h1
    have hx11 : x.val 1 1 = -x.val 0 0 := val_one_one_eq_neg_val_zero_zero x
    have h2' : (2 : 𝕜) * x.val 0 0 = 0 := by
      have : x.val 0 0 - x.val 1 1 = 0 := by simpa using h2
      rw [hx11, sub_neg_eq_add, ← two_mul] at this; exact this
    have hx00 : x.val 0 0 = 0 := (mul_eq_zero.mp h2').resolve_left (NeZero.ne (2 : 𝕜))
    have hx11' : x.val 1 1 = 0 := by rw [hx11, hx00, neg_zero]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> assumption
  refine ⟨⟨fun x y ↦ Matrix.trace_mul_comm x.val y.val⟩,
    ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
      rw [sl2TraceBilin_apply, Matrix.trace_mul_comm]; exact hy x⟩,
    fun x y z ↦ ?_⟩
  simp only [sl2TraceBilin_apply, sl_bracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  have hc1 : (y.val * (z.val * x.val)).trace = (x.val * y.val * z.val).trace := by
    rw [Matrix.trace_mul_comm y.val (z.val * x.val), mul_assoc z.val x.val y.val,
      Matrix.trace_mul_comm z.val (x.val * y.val)]
  have hc2 : (y.val * (x.val * z.val)).trace = (y.val * x.val * z.val).trace := by
    rw [← mul_assoc]
  rw [hc1, hc2]; ring

private lemma sl2TraceBilin_dualBasis_eq {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    (i : Fin 3) (w : sl (Fin 2) 𝕜)
    (hw : ∀ j : Fin 3, sl2TraceBilin 𝕜 w (slFinTwoBasis 𝕜 j) = if j = i then 1 else 0) :
    (sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1
      (slFinTwoBasis 𝕜) i = w := by
  let B := sl2TraceBilin 𝕜
  have hnd := (isMetricLieForm_sl2TraceBilin 𝕜).2.1
  let b := slFinTwoBasis 𝕜
  refine eq_of_sub_eq_zero (hnd.1 _ fun y ↦ ?_)
  rw [← b.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, map_sub, LinearMap.sub_apply, smul_eq_mul]
  change (b.repr y) j * (B (B.dualBasis hnd b i) (b j) - B w (b j)) = 0
  rw [LinearMap.BilinForm.apply_dualBasis_left hnd b i j, hw j, sub_self, mul_zero]

private lemma sl2TraceBilin_dualBasis_zero (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    (sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) 0 =
      slFinTwoBasis 𝕜 1 :=
  sl2TraceBilin_dualBasis_eq 0 (slFinTwoBasis 𝕜 1) fun j ↦ by
    fin_cases j <;>
      simp [sl2TraceBilin_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
        Fin.sum_univ_two]

private lemma sl2TraceBilin_dualBasis_one (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    (sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) 1 =
      slFinTwoBasis 𝕜 0 :=
  sl2TraceBilin_dualBasis_eq 1 (slFinTwoBasis 𝕜 0) fun j ↦ by
    fin_cases j <;>
      simp [sl2TraceBilin_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
        Fin.sum_univ_two]

private lemma sl2TraceBilin_dualBasis_two (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    (sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) 2 =
      (2⁻¹ : 𝕜) • slFinTwoBasis 𝕜 2 :=
  sl2TraceBilin_dualBasis_eq 2 ((2⁻¹ : 𝕜) • slFinTwoBasis 𝕜 2) fun j ↦ by
    fin_cases j
    · simp [sl2TraceBilin_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
        Fin.sum_univ_two]
    · simp [sl2TraceBilin_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
        Fin.sum_univ_two]
    · dsimp only
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, sl2TraceBilin_apply]
      rw [show slFinTwoBasis 𝕜 (⟨2, by omega⟩ : Fin 3) = slFinTwoBasis 𝕜 2 from rfl,
        slFinTwoBasis_two, val_singleSubSingle]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.sub_apply, Fin.sum_univ_two]
      field_simp [NeZero.ne (2 : 𝕜)]; ring

/-- Defining 2-dimensional representation of `sl_2(𝕜)` on `Fin 2 → 𝕜`. -/
noncomputable def sl2Rep (𝕜 : Type*) [CommRing 𝕜] :
    sl (Fin 2) 𝕜 →ₗ[𝕜] Module.End 𝕜 (Fin 2 → 𝕜) :=
  (glNRep 2 𝕜).comp (sl (Fin 2) 𝕜).subtype

/-- Evaluation of `sl2Rep 𝕜`. -/
theorem sl2Rep_apply (𝕜 : Type*) [CommRing 𝕜] (x : sl (Fin 2) 𝕜) :
    sl2Rep 𝕜 x = Matrix.toLin' x.val := by rfl

/-- `sl2Rep 𝕜` is a Lie algebra endomorphism representation. -/
theorem isLieEndRep_sl2Rep (𝕜 : Type*) [Field 𝕜] : IsLieEndRep (sl2Rep 𝕜) := by
  rw [isLieEndRep_iff]; intro x y
  simp only [sl2Rep_apply, sl_bracket, map_sub, Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The quadratic Casimir operator of `sl_2(𝕜)` in the defining representation equals
`(3 / 2) • 1`. -/
theorem casimirEnd_sl2Rep (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    casimirEnd (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) =
      (3 / 2 : 𝕜) • (1 : Module.End 𝕜 (Fin 2 → 𝕜)) := by
  rw [casimirEnd_eq_sum_basis _ _ (slFinTwoBasis 𝕜), Fin.sum_univ_three,
    sl2TraceBilin_dualBasis_zero, sl2TraceBilin_dualBasis_one, sl2TraceBilin_dualBasis_two]
  ext v r
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul, sl2Rep_apply,
    slFinTwoBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.toLin'_apply', LinearMap.smul_apply]
  fin_cases v <;> fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply] <;>
    field_simp [NeZero.ne (2 : 𝕜)] <;> ring

/-- **$\mathfrak{sl}_2$ vs. $\mathfrak{gl}_2$ Casimir tensor identity:** for any `𝕜`-bilinear map
`Φ`, contracting `Φ` against the dual-basis Casimir tensor of `sl_2(𝕜)` equals the `gl_2(𝕜)`
Casimir contraction minus `(2⁻¹ : 𝕜) • Φ 1 1`. -/
theorem sl2_casimir_eq_gl2_sub_half_id {𝕜 M : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    [AddCommGroup M] [Module 𝕜 M]
    (Φ : Module.End 𝕜 (Fin 2 → 𝕜) →ₗ[𝕜] Module.End 𝕜 (Fin 2 → 𝕜) →ₗ[𝕜] M) :
    (∑ i : Fin 3, Φ (sl2Rep 𝕜 (slFinTwoBasis 𝕜 i))
        (sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1
          (slFinTwoBasis 𝕜) i))) =
      (∑ p : Fin 2 × Fin 2, Φ (glNRep 2 𝕜 (Matrix.stdBasis 𝕜 (Fin 2) (Fin 2) p))
        (glNRep 2 𝕜 ((glNTraceBilin 2 𝕜).dualBasis (isMetricLieForm_glNTraceBilin 2 𝕜).2.1
          (Matrix.stdBasis 𝕜 (Fin 2) (Fin 2)) p))) -
        (2⁻¹ : 𝕜) • Φ 1 1 := by
  rw [Fin.sum_univ_three, sl2TraceBilin_dualBasis_zero, sl2TraceBilin_dualBasis_one,
    sl2TraceBilin_dualBasis_two, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp_rw [glNTraceBilin_dualBasis_stdBasis, glNRep_apply, Matrix.stdBasis_eq_single,
    sl2Rep_apply, slFinTwoBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  let e00 : Module.End 𝕜 (Fin 2 → 𝕜) := Matrix.toLin' (Matrix.single 0 0 (1 : 𝕜))
  let e01 : Module.End 𝕜 (Fin 2 → 𝕜) := Matrix.toLin' (Matrix.single 0 1 (1 : 𝕜))
  let e10 : Module.End 𝕜 (Fin 2 → 𝕜) := Matrix.toLin' (Matrix.single 1 0 (1 : 𝕜))
  let e11 : Module.End 𝕜 (Fin 2 → 𝕜) := Matrix.toLin' (Matrix.single 1 1 (1 : 𝕜))
  have hid : (1 : Module.End 𝕜 (Fin 2 → 𝕜)) = e00 + e11 := by
    rw [Module.End.one_eq_id, ← Matrix.toLin'_one, ← map_add]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h22 : ((2⁻¹ : 𝕜) • slFinTwoBasis 𝕜 2).val =
      (2⁻¹ : 𝕜) • (Matrix.single 0 0 (1 : 𝕜) - Matrix.single 1 1 1) := by
    simp [slFinTwoBasis_two]
  have hsub : Matrix.toLin' (Matrix.single 0 0 (1 : 𝕜) - Matrix.single 1 1 1) = e00 - e11 :=
    map_sub _ _ _
  change Φ e01 e10 + Φ e10 e01 + Φ (Matrix.toLin' (Matrix.single 0 0 1 - Matrix.single 1 1 1))
      (Matrix.toLin' ((2⁻¹ : 𝕜) • slFinTwoBasis 𝕜 2).val) =
    (Φ e00 e00 + Φ e01 e10 + (Φ e10 e01 + Φ e11 e11)) - (2⁻¹ : 𝕜) • Φ 1 1
  rw [h22, hid, hsub, map_smul,
    show Matrix.toLin' (Matrix.single 0 0 (1 : 𝕜) - Matrix.single 1 1 1) = e00 - e11 from hsub]
  simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply]
  have hhalf : (2⁻¹ : 𝕜) • (Φ e00 e00 - Φ e11 e00 - (Φ e00 e11 - Φ e11 e11)) =
      (Φ e00 e00 + Φ e11 e11) -
        (2⁻¹ : 𝕜) • (Φ e00 e00 + Φ e11 e00 + (Φ e00 e11 + Φ e11 e11)) := by
    apply eq_sub_of_add_eq
    rw [← smul_add]
    have h2 : Φ e00 e00 - Φ e11 e00 - (Φ e00 e11 - Φ e11 e11) +
        (Φ e00 e00 + Φ e11 e00 + (Φ e00 e11 + Φ e11 e11)) =
        (2 : 𝕜) • (Φ e00 e00 + Φ e11 e11) := by
      rw [two_smul]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : 𝕜)), one_smul]
  rw [hhalf]; abel

/-- **$\mathfrak{sl}_2$ Fierz / conjugation identity:** for every endomorphism `f` of `Fin 2 → 𝕜`,
conjugating `f` by the dual-basis Casimir tensor of `sl_2(𝕜)` gives
`(tr f) • 1 - (2⁻¹) • f`. -/
theorem sl2_casimir_conjugation_neg_half {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    (f : Module.End 𝕜 (Fin 2 → 𝕜)) :
    (∑ i : Fin 3, sl2Rep 𝕜 (slFinTwoBasis 𝕜 i) * f *
        sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1
          (slFinTwoBasis 𝕜) i)) =
      (LinearMap.trace 𝕜 (Fin 2 → 𝕜) f) • (1 : Module.End 𝕜 (Fin 2 → 𝕜)) -
        (2⁻¹ : 𝕜) • f := by
  let Φ : Module.End 𝕜 (Fin 2 → 𝕜) →ₗ[𝕜] Module.End 𝕜 (Fin 2 → 𝕜) →ₗ[𝕜]
      Module.End 𝕜 (Fin 2 → 𝕜) :=
    LinearMap.mk₂ 𝕜 (fun X Y ↦ X * f * Y)
      (fun X₁ X₂ Y ↦ by simp [add_mul])
      (fun c X Y ↦ by simp)
      (fun X Y₁ Y₂ ↦ by simp [mul_add])
      (fun c X Y ↦ by simp)
  have h1 := sl2_casimir_eq_gl2_sub_half_id Φ
  have hgl : (∑ p : Fin 2 × Fin 2, Φ (glNRep 2 𝕜 (Matrix.stdBasis 𝕜 (Fin 2) (Fin 2) p))
      (glNRep 2 𝕜 ((glNTraceBilin 2 𝕜).dualBasis (isMetricLieForm_glNTraceBilin 2 𝕜).2.1
        (Matrix.stdBasis 𝕜 (Fin 2) (Fin 2)) p))) =
      (LinearMap.trace 𝕜 (Fin 2 → 𝕜) f) • (1 : Module.End 𝕜 (Fin 2 → 𝕜)) := by
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := LinearMap.toMatrix' f
    have hf : f = Matrix.toLin' M := (Matrix.toLin'_toMatrix' f).symm
    have htr : LinearMap.trace 𝕜 (Fin 2 → 𝕜) f = M.trace := by
      rw [hf, Matrix.trace_toLin'_eq]
    rw [htr, Fintype.sum_prod_type]
    simp_rw [Φ, LinearMap.mk₂_apply, glNTraceBilin_dualBasis_stdBasis, glNRep_apply,
      Matrix.stdBasis_eq_single, hf, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← map_sum]
    have hmat : (∑ i : Fin 2, ∑ j : Fin 2,
        Matrix.single i j (1 : 𝕜) * M * Matrix.single j i (1 : 𝕜)) =
        M.trace • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      simp only [Fin.sum_univ_two]
      ext r s
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul,
        Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp
    rw [hmat, map_smul, Matrix.toLin'_one, ← Module.End.one_eq_id]
  simpa [Φ] using h1.trans (congrArg (· - (2⁻¹ : 𝕜) • f) hgl)

end SpecialLinearTwo

section WheelChmutovVarchenko

private def chainFromSub (n : ℕ) (z : Fin (2 * (n + 1))) : Fin (2 * (n + 2)) :=
  if z.1 = 0 then ⟨1, by omega⟩ else ⟨z.1 + 2, by omega⟩

private def chainToSub (n : ℕ) (x : Fin (2 * (n + 2))) : Fin (2 * (n + 1)) :=
  if x.1 = 1 then ⟨0, by omega⟩ else ⟨x.1 - 2, by omega⟩

private lemma chainFromSub_ne_zero (n : ℕ) (z : Fin (2 * (n + 1))) :
    (chainFromSub n z).1 ≠ 0 := by
  dsimp only [chainFromSub]; split_ifs <;> dsimp only <;> omega

private lemma chainFromSub_ne_two (n : ℕ) (z : Fin (2 * (n + 1))) :
    (chainFromSub n z).1 ≠ 2 := by
  dsimp only [chainFromSub]; split_ifs <;> dsimp only <;> omega

private lemma chainToSub_fromSub (n : ℕ) (z : Fin (2 * (n + 1))) :
    chainToSub n (chainFromSub n z) = z := by
  dsimp only [chainToSub, chainFromSub]
  split_ifs with h1 h2 h3
  · exact Fin.ext h1.symm
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; omega)

private lemma chainFromSub_toSub (n : ℕ) (x : Fin (2 * (n + 2))) (hx0 : x.1 ≠ 0)
    (hx2 : x.1 ≠ 2) : chainFromSub n (chainToSub n x) = x := by
  dsimp only [chainFromSub, chainToSub]
  split_ifs with h1 h2 h3
  · exact Fin.ext h1.symm
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; omega)

private lemma chainFromSub_strictMono (n : ℕ) : StrictMono (chainFromSub n) := by
  intro a b hab
  dsimp only [chainFromSub]
  split_ifs <;> simp only [Fin.lt_def] at hab ⊢ <;> omega

private def chainFun : (n : ℕ) → Fin (2 * n) → Fin (2 * n)
  | 0, x => Fin.elim0 x
  | 1, x => ⟨1 - x.1, by omega⟩
  | n + 2, x =>
    if x.1 = 0 then ⟨2, by omega⟩
    else if x.1 = 2 then ⟨0, by omega⟩
    else chainFromSub n (chainFun (n + 1) (chainToSub n x))

private lemma chainFun_involutive : ∀ (n : ℕ), Function.Involutive (chainFun n)
  | 0, x => Fin.elim0 x
  | 1, x => Fin.ext (by dsimp [chainFun]; omega)
  | n + 2, x => by
    have ih := chainFun_involutive (n + 1)
    by_cases hx0 : x.1 = 0
    · dsimp only [chainFun]; simp only [hx0, ↓reduceIte]; exact Fin.ext hx0.symm
    · by_cases hx2 : x.1 = 2
      · dsimp only [chainFun]; simp only [hx2, ↓reduceIte]; exact Fin.ext hx2.symm
      · have h1 : chainFun (n + 2) x = chainFromSub n (chainFun (n + 1) (chainToSub n x)) := by
          dsimp only [chainFun]; simp [hx0, hx2]
        rw [h1]
        have hne0 := chainFromSub_ne_zero n (chainFun (n + 1) (chainToSub n x))
        have hne2 := chainFromSub_ne_two n (chainFun (n + 1) (chainToSub n x))
        have h2 : chainFun (n + 2) (chainFromSub n (chainFun (n + 1) (chainToSub n x))) =
            chainFromSub n (chainFun (n + 1) (chainToSub n
              (chainFromSub n (chainFun (n + 1) (chainToSub n x))))) := by
          dsimp only [chainFun]; simp [hne0, hne2]
        rw [h2, chainToSub_fromSub, ih, chainFromSub_toSub n x hx0 hx2]

private lemma chainFun_ne : ∀ (n : ℕ) (x : Fin (2 * n)), chainFun n x ≠ x
  | 0, x => Fin.elim0 x
  | 1, x => fun h ↦ by have := congrArg Fin.val h; dsimp [chainFun] at this; omega
  | n + 2, x => fun h ↦ by
    have ih := chainFun_ne (n + 1)
    dsimp only [chainFun] at h
    split_ifs at h with hx0 hx2
    · have := congrArg Fin.val h; dsimp only at this; omega
    · have := congrArg Fin.val h; dsimp only at this; omega
    · have h1 := congrArg (chainToSub n) h
      rw [chainToSub_fromSub] at h1
      exact ih (chainToSub n x) h1

/-- Recursive chain / wheel matching on `2 * n` points: for `n ≥ 1`, `chainMatching (n + 1)`
inserts a chord `0 ↔ 2` and maps `chainMatching n` via `0 ↦ 1` and `t ≥ 1 ↦ t + 2`. -/
noncomputable def chainMatching (n : ℕ) : PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.ofInvolutive (chainFun_involutive n) (chainFun_ne n)

/-- Degree-`n` chain chord diagram `ChordDiagram.mk (chainMatching n)`. -/
noncomputable def chainDiagram (n : ℕ) : Combinatorics.ChordDiagram n :=
  Combinatorics.ChordDiagram.mk (chainMatching n)

/-- The degree-`0` chain diagram is `emptyChordDiagram`. -/
@[simp] theorem chainDiagram_zero : chainDiagram 0 = emptyChordDiagram := by
  exact eq_emptyChordDiagram _

/-- The degree-`1` chain diagram is `singleChordDiagram`. -/
@[simp] theorem chainDiagram_one : chainDiagram 1 = singleChordDiagram := by
  exact eq_singleChordDiagram _

/-- The degree-`2` chain diagram is `crossedTwoChord`. -/
@[simp] theorem chainDiagram_two : chainDiagram 2 = crossedTwoChord := by
  have h2val : ∀ x : Fin 4, (chainMatching 2).val x = x + 2 := fun x ↦ by
    dsimp only [chainMatching]; rw [PerfectMatching.ofInvolutive_apply]
    fin_cases x <;> simp [chainFun, chainFromSub, chainToSub]
  have hfin4 : ∀ x : Fin 4, (finRotate 4).symm (finRotate 4 x + 2) = x + 2 := fun x ↦ by
    fin_cases x <;> decide
  have hrot : (chainMatching 2).cyclicShift = chainMatching 2 := by
    apply Subtype.ext; ext x
    rw [PerfectMatching.cyclicShift_val_apply, h2val, h2val, hfin4 x]
  have hiter : ∀ k : ℕ, (PerfectMatching.cyclicShift^[k]) (chainMatching 2) = chainMatching 2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hrot]
  have hnot : ¬ HasIsolatedChord (chainDiagram 2) := by
    intro h
    obtain ⟨p, hp_eq, i, hi⟩ := (hasIsolatedChord_def (chainDiagram 2)).mp h
    have heq : (chainMatching 2).CyclicEquiv 2 p :=
      (Combinatorics.ChordDiagram.mk_eq_iff).mp hp_eq.symm
    obtain ⟨k, hk⟩ := (PerfectMatching.cyclicEquiv_iff 2 _ _).mp heq
    rw [hiter k] at hk; subst hk
    rw [h2val i] at hi
    fin_cases i <;> cases hi
  rcases eq_parallelTwoChord_or_crossedTwoChord (chainDiagram 2) with hpar | hcr
  · exact absurd (hpar ▸ hasIsolatedChord_parallelTwoChord) hnot
  · exact hcr

private theorem chainMatching_succ_zero (n : ℕ) :
    (chainMatching (n + 2)).val ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
  simp [chainMatching, PerfectMatching.ofInvolutive_apply, chainFun]

private theorem chainMatching_succ_two (n : ℕ) :
    (chainMatching (n + 2)).val ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  simp [chainMatching, PerfectMatching.ofInvolutive_apply, chainFun]

private theorem chainMatching_succ_fromSub (n : ℕ) (z : Fin (2 * (n + 1))) :
    (chainMatching (n + 2)).val (chainFromSub n z) =
      chainFromSub n ((chainMatching (n + 1)).val z) := by
  dsimp only [chainMatching]
  rw [PerfectMatching.ofInvolutive_apply, PerfectMatching.ofInvolutive_apply]
  dsimp only [chainFun]
  simp only [chainFromSub_ne_zero n z, ↓reduceIte, chainFromSub_ne_two n z, chainToSub_fromSub]

/-- **Chmutov–Varchenko chain-wheel recurrence for `sl_2`:** for every `n ≥ 1`,
`w_{sl_2}(chainDiagram (n + 1)) = -(1 / 2) * w_{sl_2}(chainDiagram n)`. -/
theorem sl2_chainMatching_succ (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] {n : ℕ} (hn : 1 ≤ n) :
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram (n + 1)) =
      -(1 / 2 : 𝕜) * metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
        (chainDiagram n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let p := chainMatching (m + 2)
  let q := chainMatching (m + 1)
  change metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (Combinatorics.ChordDiagram.mk p) =
    -(1 / 2 : 𝕜) * metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (Combinatorics.ChordDiagram.mk q)
  rw [metrizedLieWeightSystem_mk_eq (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (slFinTwoBasis 𝕜) p (stdOrientAux p) (stdOrientAux_matching p),
    metrizedLieWeightSystem_mk_eq (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (slFinTwoBasis 𝕜) q (stdOrientAux q) (stdOrientAux_matching q),
    lieWeightSum_def, lieWeightSum_def]
  have hp0 : stdOrientAux p ⟨0, by omega⟩ = true := by
    rw [stdOrientAux_apply, chainMatching_succ_zero]
    exact decide_eq_true (Fin.lt_def.mpr (by dsimp only; omega))
  have hp2 : stdOrientAux p ⟨2, by omega⟩ = false := by
    rw [stdOrientAux_apply, chainMatching_succ_two]
    exact decide_eq_false (Fin.lt_def.not.mpr (by dsimp only; omega))
  have hord : ∀ z : Fin (2 * (m + 1)),
      stdOrientAux p (chainFromSub m z) = stdOrientAux q z := fun z ↦ by
    rw [stdOrientAux_apply, stdOrientAux_apply, chainMatching_succ_fromSub, decide_eq_decide]
    exact (chainFromSub_strictMono m).lt_iff_lt
  let Sp := {a : Fin (2 * (m + 2)) // stdOrientAux p a = true}
  let Sq := {z : Fin (2 * (m + 1)) // stdOrientAux q z = true}
  let eSq : (Sp → Fin 3) ≃ Fin 3 × (Sq → Fin 3) :=
    { toFun := fun f ↦ (f ⟨⟨0, by omega⟩, hp0⟩,
        fun z ↦ f ⟨chainFromSub m z.1, by rw [hord]; exact z.2⟩)
      invFun := fun ⟨i0, g⟩ ⟨a, ha⟩ ↦
        if ha0 : a.1 = 0 then i0
        else if ha2 : a.1 = 2 then False.elim (by
          have ha2' : stdOrientAux p ⟨2, by omega⟩ = true :=
            (Fin.ext ha2 : a = ⟨2, by omega⟩) ▸ ha
          rw [hp2] at ha2'; exact Bool.false_ne_true ha2')
        else g ⟨chainToSub m a, by
          rw [← hord, chainFromSub_toSub m a ha0 ha2]; exact ha⟩
      left_inv := fun f ↦ funext fun ⟨a, ha⟩ ↦ by
        by_cases ha0 : a.1 = 0
        · simp only [ha0, ↓reduceDIte]
          exact congrArg f (Subtype.ext (Fin.ext (by dsimp only; exact ha0.symm)))
        · have ha2 : a.1 ≠ 2 := fun h ↦ by
            have ha2' : stdOrientAux p ⟨2, by omega⟩ = true :=
              (Fin.ext h : a = ⟨2, by omega⟩) ▸ ha
            rw [hp2] at ha2'; exact Bool.false_ne_true ha2'
          simp only [ha0, ha2, ↓reduceDIte]
          exact congrArg f (Subtype.ext (chainFromSub_toSub m a ha0 ha2))
      right_inv := fun ⟨i0, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨z, hz⟩ ↦ by
        have hne0 := chainFromSub_ne_zero m z
        have hne2 := chainFromSub_ne_two m z
        simp only [hne0, hne2, ↓reduceDIte]
        exact congrArg g (Subtype.ext (chainToSub_fromSub m z))) }
  rw [← Equiv.sum_comp eSq.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfrp : List.finRange (2 * (m + 2)) = ⟨0, by omega⟩ :: chainFromSub m ⟨0, by omega⟩ ::
      ⟨2, by omega⟩ :: ((List.finRange (2 * m + 1)).map fun j ↦
        chainFromSub m ⟨j.1 + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro t ht _
      rcases t with _ | (_ | (_ | t)) <;> simp [chainFromSub]
  have hfrq : List.finRange (2 * (m + 1)) = ⟨0, by omega⟩ ::
      ((List.finRange (2 * m + 1)).map fun j ↦ ⟨j.1 + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro t ht _
      rcases t with _ | t <;> simp
  have hop_from : ∀ (i0 : Fin 3) (z : Fin (2 * (m + 1))),
      chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) p
        (stdOrientAux p) (stdOrientAux_matching p) (eSq.symm (i0, g)) (chainFromSub m z) =
      chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) q
        (stdOrientAux q) (stdOrientAux_matching q) g z := fun i0 z ↦ by
    rw [chordEvalHom_apply, chordEvalHom_apply]
    by_cases hz : stdOrientAux q z = true
    · have hfz : stdOrientAux p (chainFromSub m z) = true := by rw [hord]; exact hz
      simp only [hfz, hz, ↓reduceDIte]
      have hne0 := chainFromSub_ne_zero m z
      have hne2 := chainFromSub_ne_two m z
      simp only [eSq, Equiv.coe_fn_symm_mk, hne0, hne2, ↓reduceDIte]
      exact congrArg (fun x ↦ sl2Rep 𝕜 (slFinTwoBasis 𝕜 x))
        (congrArg g (Subtype.ext (chainToSub_fromSub m z)))
    · have hzf : stdOrientAux q z = false := Bool.eq_false_iff.mpr hz
      have hfz : stdOrientAux p (chainFromSub m z) = false := by rw [hord]; exact hzf
      simp only [hfz, hz, Bool.false_eq_true, ↓reduceDIte]
      have hne0 := chainFromSub_ne_zero m (q.val z)
      have hne2 := chainFromSub_ne_two m (q.val z)
      have hval : p.val (chainFromSub m z) = chainFromSub m (q.val z) :=
        chainMatching_succ_fromSub m z
      have hsub : ∀ (pf : stdOrientAux p (p.val (chainFromSub m z)) = true)
          (qf : stdOrientAux q (q.val z) = true),
          eSq.symm (i0, g) ⟨p.val (chainFromSub m z), pf⟩ = g ⟨q.val z, qf⟩ := fun pf qf ↦ by
        have hp1 : (⟨p.val (chainFromSub m z), pf⟩ : Sp) =
            ⟨chainFromSub m (q.val z), by rw [hord]; exact qf⟩ := Subtype.ext hval
        rw [hp1]
        simp only [eSq, Equiv.coe_fn_symm_mk, hne0, hne2, ↓reduceDIte]
        exact congrArg g (Subtype.ext (chainToSub_fromSub m (q.val z)))
      exact congrArg (fun idx ↦ sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis
        (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) idx)) (hsub _ _)
  let op0 : Module.End 𝕜 (Fin 2 → 𝕜) :=
    chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) q
      (stdOrientAux q) (stdOrientAux_matching q) g ⟨0, by omega⟩
  let tail : Module.End 𝕜 (Fin 2 → 𝕜) :=
    (((List.finRange (2 * m + 1)).map fun j ↦ ⟨j.1 + 1, by omega⟩).map
      (chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) q
        (stdOrientAux q) (stdOrientAux_matching q) g)).prod
  have hop0_tr : LinearMap.trace 𝕜 (Fin 2 → 𝕜) op0 = 0 := by
    have hq0_pos : stdOrientAux q ⟨0, by omega⟩ = true := by
      rw [stdOrientAux_apply, decide_eq_true_eq]
      exact Fin.pos_of_ne_zero (q.apply_ne ⟨0, by omega⟩)
    dsimp only [op0]; rw [chordEvalHom_apply]
    simp only [hq0_pos, ↓reduceDIte, sl2Rep_apply, Matrix.trace_toLin'_eq]
    exact (slFinTwoBasis 𝕜 (g ⟨⟨0, by omega⟩, hq0_pos⟩)).prop
  have hprod : ∀ i0 : Fin 3,
      ((List.finRange (2 * (m + 2))).map (chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜)
        (sl2Rep 𝕜) (slFinTwoBasis 𝕜) p (stdOrientAux p) (stdOrientAux_matching p)
        (eSq.symm (i0, g)))).prod =
      (sl2Rep 𝕜 (slFinTwoBasis 𝕜 i0) * op0 * sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis
        (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) i0)) * tail := fun i0 ↦ by
    rw [hfrp, List.map_cons, List.map_cons, List.map_cons, List.map_map,
      List.prod_cons, List.prod_cons, List.prod_cons]
    simp only [Function.comp_def]
    have htail_eq : ((List.finRange (2 * m + 1)).map fun j ↦
        chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) p
          (stdOrientAux p) (stdOrientAux_matching p) (eSq.symm (i0, g))
          (chainFromSub m ⟨j.1 + 1, by omega⟩)).prod = tail := by
      dsimp only [tail]; rw [List.map_map]; simp only [Function.comp_def]; congr 1
      exact List.map_congr_left fun j _ ↦ hop_from i0 ⟨j.1 + 1, by omega⟩
    have hc0 : chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) p
        (stdOrientAux p) (stdOrientAux_matching p) (eSq.symm (i0, g)) ⟨0, by omega⟩ =
        sl2Rep 𝕜 (slFinTwoBasis 𝕜 i0) := by
      rw [chordEvalHom_apply]; simp only [hp0, ↓reduceDIte]
      exact congrArg (fun x ↦ sl2Rep 𝕜 (slFinTwoBasis 𝕜 x)) (by simp [eSq])
    have hc2 : chordEvalHom (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) p
        (stdOrientAux p) (stdOrientAux_matching p) (eSq.symm (i0, g)) ⟨2, by omega⟩ =
        sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis (isMetricLieForm_sl2TraceBilin 𝕜).2.1
          (slFinTwoBasis 𝕜) i0) := by
      rw [chordEvalHom_apply]; simp only [hp2, Bool.false_eq_true, ↓reduceDIte]
      have hp20 : p.val ⟨2, by omega⟩ = ⟨0, by omega⟩ := chainMatching_succ_two m
      have hsub0 : ∀ pf : stdOrientAux p (p.val ⟨2, by omega⟩) = true,
          eSq.symm (i0, g) ⟨p.val ⟨2, by omega⟩, pf⟩ = i0 := fun pf ↦ by
        have : (⟨p.val ⟨2, by omega⟩, pf⟩ : Sp) = ⟨⟨0, by omega⟩, hp0⟩ := Subtype.ext hp20
        rw [this]; simp [eSq]
      exact congrArg (fun x ↦ sl2Rep 𝕜 ((sl2TraceBilin 𝕜).dualBasis
        (isMetricLieForm_sl2TraceBilin 𝕜).2.1 (slFinTwoBasis 𝕜) x)) (hsub0 _)
    rw [hc0, hc2, hop_from i0 ⟨0, by omega⟩, htail_eq, ← mul_assoc, ← mul_assoc]
  have hprod_q : ((List.finRange (2 * (m + 1))).map (chordEvalHom
      (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (slFinTwoBasis 𝕜) q
      (stdOrientAux q) (stdOrientAux_matching q) g)).prod = op0 * tail := by
    rw [hfrq, List.map_cons, List.prod_cons]
  simp_rw [hprod, ← map_sum, ← Finset.sum_mul]
  rw [sl2_casimir_conjugation_neg_half op0, hop0_tr, zero_smul, sub_mul, zero_mul, zero_sub,
    smul_mul_assoc, map_neg, map_smul, smul_eq_mul, ← hprod_q]
  ring

/-- Closed form on chain diagrams: `w_{sl_2}(chainDiagram n) = 3 * (-(1 / 2)) ^ (n - 1)` for all
`n ≥ 1`. -/
theorem sl2_chainDiagram_closedForm (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] {n : ℕ} (hn : 1 ≤ n) :
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram n) =
      3 * (-(1 / 2 : 𝕜)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    rw [zero_add, chainDiagram_one, metrizedLieWeightSystem_single, casimirEnd_sl2Rep,
      map_smul, LinearMap.trace_one, Module.finrank_fin_fun]
    simp; field_simp [NeZero.ne (2 : 𝕜)]
  | succ m ih =>
    rw [sl2_chainMatching_succ 𝕜 (by omega), ih (by omega)]
    simp only [Nat.add_sub_cancel, pow_succ']; ring

/-- **Chmutov–Varchenko `sl_2` weight-system theorem:** the `sl_2` defining-representation
weight system has scalar Casimir `(3 / 2) • 1` (hence is `(3 / 2)`-isolated-scaled), evaluates to
`2` and `3` on degree `0` and `1`, obeys the `-(1 / 2)` chain-wheel recurrence and closed form
`3 * (-(1 / 2)) ^ (n - 1)`, and takes values `9 / 2` on `parallelTwoChord` and `-(3 / 2)` on
`crossedTwoChord`. -/
theorem sl2CasimirWeight_wheelChmutovVarchenko_recur (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    IsIsolatedScaled (3 / 2 : 𝕜)
      (fun k ↦ metrizedLieWeightSystem (n := k) (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)) ∧
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram 0) = 2 ∧
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram 1) = 3 ∧
    (∀ n, 1 ≤ n →
      metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram (n + 1)) =
        -(1 / 2 : 𝕜) * metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
          (chainDiagram n)) ∧
    (∀ n, 1 ≤ n →
      metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) (chainDiagram n) =
        3 * (-(1 / 2 : 𝕜)) ^ (n - 1)) ∧
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) parallelTwoChord = 9 / 2 ∧
    metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) crossedTwoChord =
      -(3 / 2) := by
  have hiso : IsIsolatedScaled (3 / 2 : 𝕜)
      (fun k ↦ metrizedLieWeightSystem (n := k) (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)) :=
    metrizedLieWeightSystem_isIsolatedScaled (isMetricLieForm_sl2TraceBilin 𝕜) (casimirEnd_sl2Rep 𝕜)
  have h0 : metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (chainDiagram 0) = 2 := by
    rw [chainDiagram_zero, metrizedLieWeightSystem_empty, LinearMap.trace_one,
      Module.finrank_fin_fun]; norm_num
  have h1 : metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      (chainDiagram 1) = 3 := by
    simpa using sl2_chainDiagram_closedForm 𝕜 (n := 1) le_rfl
  have hpar : metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      parallelTwoChord = 9 / 2 := by
    obtain ⟨p0, hp0_eq, i0, hi0⟩ :=
      (hasIsolatedChord_def parallelTwoChord).mp hasIsolatedChord_parallelTwoChord
    have hsc := hiso p0 i0 hi0
    rw [hp0_eq] at hsc; dsimp only at hsc
    rw [hsc, eq_singleChordDiagram (Combinatorics.ChordDiagram.mk _), ← chainDiagram_one, h1]
    ring
  have hcr : metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)
      crossedTwoChord = -(3 / 2) := by
    rw [← chainDiagram_two, sl2_chainDiagram_closedForm 𝕜 (n := 2) (by omega)]; ring
  exact ⟨hiso, h0, h1, fun n hn ↦ sl2_chainMatching_succ 𝕜 hn,
    fun n hn ↦ sl2_chainDiagram_closedForm 𝕜 hn, hpar, hcr⟩

end WheelChmutovVarchenko

section DegreeTwoCasson

/-- The unnormalized `sl_2` defining-representation weight system (value `2` on
`emptyChordDiagram`). -/
noncomputable def sl2TraceWeight (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ) :
    Combinatorics.ChordDiagram n → 𝕜 :=
  metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜)

/-- Evaluation of `sl2TraceWeight 𝕜 n`. -/
theorem sl2TraceWeight_apply (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ)
    (d : Combinatorics.ChordDiagram n) :
    sl2TraceWeight 𝕜 n d =
      metrizedLieWeightSystem (isMetricLieForm_sl2TraceBilin 𝕜) (sl2Rep 𝕜) d := by rfl

/-- The dimension-normalized (`2⁻¹ •`) `sl_2` weight system (value `1` on `emptyChordDiagram`). -/
noncomputable def sl2NormWeight (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ) :
    Combinatorics.ChordDiagram n → 𝕜 :=
  fun d ↦ (2⁻¹ : 𝕜) * sl2TraceWeight 𝕜 n d

/-- Evaluation of `sl2NormWeight 𝕜 n`. -/
theorem sl2NormWeight_apply (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ)
    (d : Combinatorics.ChordDiagram n) :
    sl2NormWeight 𝕜 n d = (2⁻¹ : 𝕜) * sl2TraceWeight 𝕜 n d := by rfl

/-- Bundled `4T` weight system for `sl2NormWeight`. -/
noncomputable def sl2NormFourTerm (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ) :
    Combinatorics.WeightSystem n 𝕜 :=
  ⟨sl2NormWeight 𝕜 n, fun c₁ c₂ c₃ c₄ h ↦ by
    have h4 := metrizedLieWeightSystem_satisfies_fourTerm (n := n)
      (isMetricLieForm_sl2TraceBilin 𝕜) (isLieEndRep_sl2Rep 𝕜) h
    simp only [sl2NormWeight_apply, sl2TraceWeight_apply]
    rw [← mul_sub, ← mul_add, ← mul_sub, h4, mul_zero]⟩

/-- Evaluation of `sl2NormFourTerm 𝕜 n`. -/
@[simp] theorem sl2NormFourTerm_apply (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] (n : ℕ)
    (d : Combinatorics.ChordDiagram n) :
    (sl2NormFourTerm 𝕜 n).1 d = sl2NormWeight 𝕜 n d := by rfl

/-- `sl2NormFourTerm 𝕜` is `(3 / 2)`-isolated-scaled. -/
theorem isIsolatedScaled_sl2NormWeight (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    IsIsolatedScaled (3 / 2 : 𝕜) (fun k ↦ (sl2NormFourTerm 𝕜 k).1) := by
  rw [isIsolatedScaled_iff]
  intro n p i hi
  dsimp only
  have hiso := (sl2CasimirWeight_wheelChmutovVarchenko_recur 𝕜).1 p i hi
  dsimp only at hiso
  simp only [sl2NormFourTerm_apply, sl2NormWeight_apply, sl2TraceWeight_apply]
  rw [hiso]; ring

/-- Deframed normalized `sl_2` unframed weight system rescaled by `-(3⁻¹)` to match the Casson /
Conway `c_2` normalization (`1` on `crossedTwoChord`, `0` on `parallelTwoChord`). -/
noncomputable def cassonSl2DeframedWeight (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] [NeZero (3 : 𝕜)]
    (n : ℕ) : UnframedWeightSystem n 𝕜 :=
  (-((Units.mk0 (3 : 𝕜) (NeZero.ne (3 : 𝕜)))⁻¹ : 𝕜)) •
    deframeToUnframed (sl2NormFourTerm 𝕜) (isIsolatedScaled_sl2NormWeight 𝕜) n

/-- Evaluation of `cassonSl2DeframedWeight 𝕜 n`. -/
@[simp] theorem cassonSl2DeframedWeight_apply (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)]
    [NeZero (3 : 𝕜)] (n : ℕ) (d : Combinatorics.ChordDiagram n) :
    (cassonSl2DeframedWeight 𝕜 n).1 d =
      -(3⁻¹ : 𝕜) * (deframeWeightSystem (3 / 2 : 𝕜) (sl2NormFourTerm 𝕜) n).1 d := by
  change (-((Units.mk0 (3 : 𝕜) (NeZero.ne (3 : 𝕜)))⁻¹ : 𝕜)) *
    (deframeToUnframed _ _ n).1 d = _
  rw [Units.val_mk0, deframeToUnframed_apply, deframeWeightSystem_apply]

private lemma deframe_two_term_zero {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (p : PerfectMatching (Fin (2 * 2))) :
    (-c) ^ (2 - (∅ : Finset p.toRibbonGraph.Edge).card) *
      w (∅ : Finset p.toRibbonGraph.Edge).card
        (Combinatorics.ChordDiagram.mk (subMatchingEdge p ∅)) =
      c ^ 2 * w 0 emptyChordDiagram := by
  have haux : ∀ (k : ℕ) (_hk : k = 0) (q : PerfectMatching (Fin (2 * k))),
      (-c) ^ (2 - k) * w k (Combinatorics.ChordDiagram.mk q) =
        c ^ 2 * w 0 emptyChordDiagram := by
    rintro k rfl q; rw [eq_emptyChordDiagram (Combinatorics.ChordDiagram.mk q)]; simp
  exact haux _ Finset.card_empty _

private lemma deframe_two_term_one {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (p : PerfectMatching (Fin (2 * 2)))
    (e : p.toRibbonGraph.Edge) :
    (-c) ^ (2 - ({e} : Finset p.toRibbonGraph.Edge).card) *
      w ({e} : Finset p.toRibbonGraph.Edge).card
        (Combinatorics.ChordDiagram.mk (subMatchingEdge p {e})) =
      -c * w 1 singleChordDiagram := by
  have haux : ∀ (k : ℕ) (_hk : k = 1) (q : PerfectMatching (Fin (2 * k))),
      (-c) ^ (2 - k) * w k (Combinatorics.ChordDiagram.mk q) =
        -c * w 1 singleChordDiagram := by
    rintro k rfl q; rw [eq_singleChordDiagram (Combinatorics.ChordDiagram.mk q)]; simp
  exact haux _ (Finset.card_singleton e) _

private lemma deframe_two_univ_term {R : Type*} [CommRing R] (c : R)
    {w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R}
    (p : PerfectMatching (Fin (2 * 2))) (S : Finset p.toRibbonGraph.Edge)
    (hS : S = Finset.univ) (hc : S.card = 2) :
    (-c) ^ (2 - S.card) * w S.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p S)) =
      w 2 (Combinatorics.ChordDiagram.mk p) := by
  subst hS
  have hdu : edgeDarts p (Finset.univ : Finset p.toRibbonGraph.Edge) = Finset.univ := by
    ext i; rw [mem_edgeDarts_iff]; simp
  let eU := (edgeDarts p (Finset.univ : Finset p.toRibbonGraph.Edge)).orderIsoOfFin
    (card_edgeDarts p Finset.univ)
  have heU : ∀ x : Fin (2 * (Finset.univ : Finset p.toRibbonGraph.Edge).card),
      (eU x).1 = ⟨x.1, by omega⟩ := fun x ↦ by
    let f : Fin (2 * (Finset.univ : Finset p.toRibbonGraph.Edge).card) →
        ↥(edgeDarts p Finset.univ) :=
      fun t ↦ ⟨⟨t.1, by omega⟩, by simp [hdu]⟩
    exact finset_orderIsoOfFin_eq_of_strictMono
      (card_edgeDarts p Finset.univ) f (fun _ _ h ↦ Fin.lt_def.mpr h) x
  have haux : ∀ (k : ℕ) (_hk : k = 2) (q : PerfectMatching (Fin (2 * k)))
      (_hq : ∀ j : Fin (2 * k), (q.val j).1 = (p.val ⟨j.1, by omega⟩).1),
      (-c) ^ (2 - k) * w k (Combinatorics.ChordDiagram.mk q) =
        w 2 (Combinatorics.ChordDiagram.mk p) := by
    rintro k rfl q hq; simp only [Nat.sub_self, pow_zero, one_mul]
    congr 2; apply Subtype.ext; ext j; exact hq j
  refine haux _ hc (subMatchingEdge p Finset.univ) fun j ↦ ?_
  have hv := subMatchingEdge_val p Finset.univ j
  rw [heU, heU] at hv
  exact congrArg Fin.val hv

private lemma deframeExpFun_two_mk {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (p : PerfectMatching (Fin (2 * 2))) :
    deframeExpFun c w 2 (Combinatorics.ChordDiagram.mk p) =
      c ^ 2 * w 0 emptyChordDiagram - 2 * c * w 1 singleChordDiagram +
        w 2 (Combinatorics.ChordDiagram.mk p) := by
  rw [deframeExpFun_mk]
  let E := p.toRibbonGraph.Edge
  have hcardE : (Finset.univ : Finset E).card = 2 := by
    simpa [PaperLib.RibbonGraph.edgeCount_def] using p.toRibbonGraph_edgeCount (k := 2)
  obtain ⟨e₀, e₁, hne, huniv⟩ := Finset.card_eq_two.mp hcardE
  have hpow : (Finset.univ : Finset (Finset E)) =
      ({∅, {e₀}, {e₁}, {e₀, e₁}} : Finset (Finset E)) := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsub : ∀ x ∈ S, x = e₀ ∨ x = e₁ := fun x _ ↦ by
      have : x ∈ ({e₀, e₁} : Finset E) := huniv ▸ Finset.mem_univ x
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    by_cases h0 : e₀ ∈ S <;> by_cases h1 : e₁ ∈ S
    · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hsub x, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
    · right; left; ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ (hsub x hx).resolve_right (fun h ↦ h1 (h ▸ hx)),
        fun h ↦ h ▸ h0⟩
    · right; right; left; ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ (hsub x hx).resolve_left (fun h ↦ h0 (h ▸ hx)),
        fun h ↦ h ▸ h1⟩
    · left; ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; rcases hsub x hx with rfl | rfl <;> contradiction
  rw [hpow]
  have hne01 : ({e₀} : Finset E) ≠ {e₁} := fun h ↦ hne (Finset.singleton_injective h)
  have hne001 : ({e₀} : Finset E) ≠ {e₀, e₁} := fun h ↦ by
    have : e₁ ∈ ({e₀} : Finset E) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [hne.symm] at this
  have hne101 : ({e₁} : Finset E) ≠ {e₀, e₁} := fun h ↦ by
    have : e₀ ∈ ({e₁} : Finset E) := h ▸ Finset.mem_insert_self _ _
    simp [hne] at this
  have hne_emp : (∅ : Finset E) ∉ ({{e₀}, {e₁}, {e₀, e₁}} : Finset (Finset E)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(Finset.singleton_ne_empty e₀).symm, (Finset.singleton_ne_empty e₁).symm, fun h ↦ ?_⟩
    have : e₀ ∈ (∅ : Finset E) := h ▸ Finset.mem_insert_self _ _
    simp at this
  rw [Finset.sum_insert hne_emp,
    Finset.sum_insert (by simp [hne01, hne001]),
    Finset.sum_insert (by simp [hne101]), Finset.sum_singleton]
  have hs2 : ({e₀, e₁} : Finset E).card = 2 := Finset.card_pair hne
  rw [deframe_two_term_zero, deframe_two_term_one, deframe_two_term_one,
    deframe_two_univ_term c p {e₀, e₁} huniv.symm hs2]
  ring

/-- The deframed normalized `sl_2` weight system vanishes on `parallelTwoChord`. -/
theorem deframeWeightSystem_sl2Norm_parallelTwoChord (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    (deframeWeightSystem (3 / 2 : 𝕜) (sl2NormFourTerm 𝕜) 2).1 parallelTwoChord = 0 := by
  have hrec := sl2CasimirWeight_wheelChmutovVarchenko_recur 𝕜
  rw [deframeWeightSystem_apply]
  change deframeExpFun (3 / 2 : 𝕜) (fun k ↦ (sl2NormFourTerm 𝕜 k).1) 2
      (Combinatorics.ChordDiagram.mk parallelMatching2) = 0
  rw [deframeExpFun_two_mk]
  simp only [sl2NormFourTerm_apply, sl2NormWeight_apply, sl2TraceWeight_apply]
  rw [← chainDiagram_zero, ← chainDiagram_one, hrec.2.1, hrec.2.2.1]
  have hp : parallelTwoChord = Combinatorics.ChordDiagram.mk parallelMatching2 := rfl
  rw [← hp, hrec.2.2.2.2.2.1]; field_simp [NeZero.ne (2 : 𝕜)]; ring

/-- The deframed normalized `sl_2` weight system evaluates to `-3` on `crossedTwoChord`. -/
theorem deframeWeightSystem_sl2Norm_crossedTwoChord (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)] :
    (deframeWeightSystem (3 / 2 : 𝕜) (sl2NormFourTerm 𝕜) 2).1 crossedTwoChord = -3 := by
  have hrec := sl2CasimirWeight_wheelChmutovVarchenko_recur 𝕜
  rw [deframeWeightSystem_apply]
  change deframeExpFun (3 / 2 : 𝕜) (fun k ↦ (sl2NormFourTerm 𝕜 k).1) 2
      (Combinatorics.ChordDiagram.mk crossedMatching2) = -3
  rw [deframeExpFun_two_mk]
  simp only [sl2NormFourTerm_apply, sl2NormWeight_apply, sl2TraceWeight_apply]
  rw [← chainDiagram_zero, ← chainDiagram_one, hrec.2.1, hrec.2.2.1]
  have hc : crossedTwoChord = Combinatorics.ChordDiagram.mk crossedMatching2 := rfl
  rw [← hc, hrec.2.2.2.2.2.2]; field_simp [NeZero.ne (2 : 𝕜)]; ring

/-- Exact Conway polynomial `1 - 2 * X^2` of the stevedore knot Seifert matrix. -/
theorem stevedoreSeifertMatrix_conwayPolynomial :
    stevedoreSeifertMatrix.conwayPolynomial = 1 - 2 * Polynomial.X ^ 2 := by
  symm; rw [Matrix.conwayPolynomial_eq_iff,
    Matrix.seifertConwayDeterminant_eq_map_alexander (g := 1) stevedoreSeifertMatrix rfl,
    alexander_stevedoreSeifertMatrix]
  have hmd : ∀ k : ℤ, AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom 2)
      (T k : ℤ[T;T⁻¹]) = T (2 * k) := fun k ↦ by
    simp only [T, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      nsmulAddMonoidHom_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [map_sub, map_add, map_mul, map_mul, map_neg, map_ofNat, map_ofNat, hmd, hmd]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hsq : (T (-1 : ℤ) - T (1 : ℤ) : ℤ[T;T⁻¹]) ^ 2 = T (-2) - 2 + T 2 := by
    rw [sub_sq, sq, sq, mul_assoc (2 : ℤ[T;T⁻¹]), ← T_add, ← T_add, ← T_add]
    norm_num
  rw [hsq]; norm_num; ring

/-- **Degree-2 Casson / Conway `a_2` / deframed `sl_2` weight-system theorem:**
the `-(3⁻¹)`-rescaled deframed normalized `sl_2` weight system vanishes on `parallelTwoChord`,
evaluates to `1` on `crossedTwoChord`, and equals `conwayC2WeightSystem 𝕜`; in degree `2` of the
Vassiliev filtration, `cassonKnotInvariant` lies in
`vassilievFiltration 2 ℤ \ vassilievFiltration 1 ℤ`, evaluates to `1` on the 2-singular trefoil
diagram, and realizes `a_2 = 1, -1, -2` on the trefoil, figure-eight, and stevedore Seifert
matrices. -/
theorem cassonDegreeTwo_vassilievConwayA2 (𝕜 : Type*) [Field 𝕜] [NeZero (2 : 𝕜)]
    [NeZero (3 : 𝕜)] :
    (deframeWeightSystem (3 / 2 : 𝕜) (sl2NormFourTerm 𝕜) 2).1 parallelTwoChord = 0 ∧
    (deframeWeightSystem (3 / 2 : 𝕜) (sl2NormFourTerm 𝕜) 2).1 crossedTwoChord = -3 ∧
    (cassonSl2DeframedWeight 𝕜 2).1 parallelTwoChord = 0 ∧
    (cassonSl2DeframedWeight 𝕜 2).1 crossedTwoChord = 1 ∧
    cassonSl2DeframedWeight 𝕜 2 = conwayC2WeightSystem 𝕜 ∧
    cassonKnotInvariant ∈ vassilievFiltration 2 ℤ ∧
    cassonKnotInvariant ∉ vassilievFiltration 1 ℤ ∧
    vassilievExtend cassonKnotInvariant ([.sing (0 : Fin 1), .sing 0, .pos 0] :
      SingularBraidWord 1) = 1 ∧
    trefoilSeifertMatrix.conwayPolynomial.coeff 2 = 1 ∧
    figureEightSeifertMatrix.conwayPolynomial.coeff 2 = -1 ∧
    stevedoreSeifertMatrix.conwayPolynomial.coeff 2 = -2 := by
  have hpar0 := deframeWeightSystem_sl2Norm_parallelTwoChord 𝕜
  have hcr3 := deframeWeightSystem_sl2Norm_crossedTwoChord 𝕜
  have hcpar : (cassonSl2DeframedWeight 𝕜 2).1 parallelTwoChord = 0 := by
    rw [cassonSl2DeframedWeight_apply, hpar0, mul_zero]
  have hccr : (cassonSl2DeframedWeight 𝕜 2).1 crossedTwoChord = 1 := by
    rw [cassonSl2DeframedWeight_apply, hcr3]
    field_simp [NeZero.ne (3 : 𝕜)]
  have heq : cassonSl2DeframedWeight 𝕜 2 = conwayC2WeightSystem 𝕜 := by
    have hu := unframedWeightSystem_two_eq_smul 𝕜 (cassonSl2DeframedWeight 𝕜 2)
    rw [hccr, one_smul] at hu; exact hu
  have htref : trefoilSeifertMatrix.conwayPolynomial.coeff 2 = 1 := by
    rw [conwayPolynomial_trefoilSeifertMatrix]; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hfig : figureEightSeifertMatrix.conwayPolynomial.coeff 2 = -1 := by
    rw [conwayPolynomial_figureEightSeifertMatrix]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hstev : stevedoreSeifertMatrix.conwayPolynomial.coeff 2 = -2 := by
    rw [stevedoreSeifertMatrix_conwayPolynomial]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  exact ⟨hpar0, hcr3, hcpar, hccr, heq, cassonKnotInvariant_mem_vassilievFiltration_two,
    cassonKnotInvariant_not_mem_vassilievFiltration_one,
    vassilievExtend_cassonKnotInvariant_trefoilSing, htref, hfig, hstev⟩

end DegreeTwoCasson

end PaperLib.KnotTheory.Vassiliev
end
