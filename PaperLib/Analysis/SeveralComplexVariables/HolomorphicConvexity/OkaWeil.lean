/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.ContinuousMap.Algebra
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact
import PaperLib.Analysis.Complex.PolynomialHull.Stolzenberg
import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.CousinExtension
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# The Oka--Weil Approximation Theorem

This module formalizes the Oka--Weil polynomial approximation theorem on finite-dimensional complex
coordinate spaces `ι → ℂ` (`[Finite ι]`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): every holomorphic function on an open neighborhood of a compact
polynomially convex subset `K ⊆ ι → ℂ` can be approximated uniformly on `K` by multivariate
polynomials.

The proof proceeds in four stages:
1. **Polynomial polyhedron neighborhoods** (`exists_open_polynomialPolyhedron_subset`): every
   compact polynomially convex set `K` inside an open set `U` is enclosed in an open polynomial
   polyhedron `Ω = {z | (∀ j, ‖z j‖ < R) ∧ ∀ k, ‖eval z (P k)‖ < 1} ⊆ U`.
2. **Open-set polynomial convexity and pseudoconvexity of polyhedra and polynomial pullbacks**
   (`isOpen_polySublevel`, `polynomialHull_subset_polySublevel`, `isOpen_preimage_polySublevel`,
   `polynomialHull_subset_preimage_polySublevel`, `isHolomorphicallyConvex_preimage_polySublevel`,
   `isPseudoconvex_preimage_polySublevel`): polynomial sublevel polyhedra and their preimages under
   polynomial maps are open, satisfy `TauCeti.polynomialHull L ⊆ D` for every compact `L ⊆ D`,
   and are therefore holomorphically convex and pseudoconvex.
3. **Hyperplane extension and inductive Oka lift to the unit polydisc**
   (`exists_differentiableOn_hyperplane_extension_of_isPseudoconvex`,
   `exists_differentiableOn_polydisc_extension`): transporting Cousin hyperplane extension on
   pseudoconvex domains and inducting along polynomial shear embeddings lifts any holomorphic
   function on `{z ∈ 𝔻^n | ∀ k, ‖P_k(z)‖ < 1}` to a holomorphic function on `𝔻^n × 𝔻^N`.
4. **Taylor truncation, Runge approximation, and sharpness**
   (`oka_weil`, `oka_weil_tendstoUniformlyOn`, `oka_weil_mem_closure`,
   `oka_weil_mem_topologicalClosure`, `oka_weil_runge`,
   `closedUnitBall_isPolynomiallyConvex_exp_approx`,
   `unitCircleSlice_not_isPolynomiallyConvex`, `one_le_sup_inv_sub_eval_unitCircleSlice`):
   rescaling to `𝔻^n`, applying the Oka lift and Cauchy--Taylor polydisc uniform convergence
   yields polynomial approximation, uniform-algebra density in `C(K, ℂ)`, and Runge approximation,
   paired with positive unit-polydisc and negative unit-circle sharpness results.

## Main results

* `PaperLib.SeveralComplexVariables.exists_open_polynomialPolyhedron_subset`: open polynomial
  polyhedron enclosing a compact polynomially convex set inside an open neighborhood.
* `PaperLib.SeveralComplexVariables.isOpen_polySublevel`,
  `PaperLib.SeveralComplexVariables.polynomialHull_subset_polySublevel`,
  `PaperLib.SeveralComplexVariables.isOpen_preimage_polySublevel`,
  `PaperLib.SeveralComplexVariables.polynomialHull_subset_preimage_polySublevel`,
  `PaperLib.SeveralComplexVariables.isHolomorphicallyConvex_polySublevel`,
  `PaperLib.SeveralComplexVariables.isPseudoconvex_polySublevel`,
  `PaperLib.SeveralComplexVariables.isHolomorphicallyConvex_preimage_polySublevel`,
  `PaperLib.SeveralComplexVariables.isPseudoconvex_preimage_polySublevel`: open-set polynomial
  convexity and pseudoconvexity of polynomial polyhedra and polynomial pullbacks.
* `PaperLib.SeveralComplexVariables.exists_differentiableOn_hyperplane_extension_of_isPseudoconvex`,
  `PaperLib.SeveralComplexVariables.exists_differentiableOn_polydisc_extension`: hyperplane
  extension on pseudoconvex domains in `ℂ × (Fin k → ℂ)` and Oka's lift to `𝔻^n × 𝔻^N`.
* `PaperLib.SeveralComplexVariables.oka_weil`,
  `PaperLib.SeveralComplexVariables.oka_weil_tendstoUniformlyOn`,
  `PaperLib.SeveralComplexVariables.polyRestrictionSubalgebra`,
  `PaperLib.SeveralComplexVariables.oka_weil_mem_closure`,
  `PaperLib.SeveralComplexVariables.oka_weil_mem_topologicalClosure`,
  `PaperLib.SeveralComplexVariables.oka_weil_runge`: the Oka--Weil approximation theorem,
  uniform-algebra closure in `C(K, ℂ)`, and Runge approximation on polynomially convex domains.
* `PaperLib.SeveralComplexVariables.closedUnitBall_isPolynomiallyConvex_exp_approx`,
  `PaperLib.SeveralComplexVariables.unitCircleSlice_not_isPolynomiallyConvex`,
  `PaperLib.SeveralComplexVariables.one_le_sup_inv_sub_eval_unitCircleSlice`: non-vacuity and
  necessity of polynomial convexity.

## References

* A. Weil, *L'intégrale de Cauchy et les fonctions de plusieurs variables*, Math. Ann. **111**
  (1935), 178–182, `doi:10.1007/bf01472212`.
* K. Oka, *Sur les fonctions analytiques de plusieurs variables. I. Domaines convexes par rapport
  aux fonctions rationnelles*, J. Sci. Hiroshima Univ. Ser. A **6** (1936), 245–255,
  `doi:10.32917/hmj/1558749869`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Theorem 2.7.7, `doi:10.1016/s0924-6509(08)x7016-3`.
* E. L. Stout, *Polynomial Convexity*, Birkhäuser, 2007, Theorem 1.5.1,
  `doi:10.1007/978-0-8176-4538-0`, ISBN 978-0-8176-4537-3.
-/

public section

noncomputable section

open Filter Metric MvPolynomial Set Topology
open scoped ContinuousMap

namespace PaperLib.SeveralComplexVariables

/-! ### Polynomial Polyhedra and Pseudoconvexity -/

section Polyhedra

/-- **Open polynomial polyhedron neighborhood**: for any finite type `ι`, compact polynomially
convex set `K ⊆ ι → ℂ`, and open neighborhood `U ⊇ K`, there exist `R > 0`, `N : ℕ`, and
polynomials `P : Fin N → MvPolynomial ι ℂ` such that the open polynomial polyhedron
`{z | (∀ j, ‖z j‖ < R) ∧ ∀ k, ‖MvPolynomial.eval z (P k)‖ < 1}` satisfies `K ⊆ Ω ⊆ U`. -/
theorem exists_open_polynomialPolyhedron_subset {ι : Type*} [Finite ι]
    {K U : Set (ι → ℂ)} (hKc : IsCompact K) (hKpoly : TauCeti.IsPolynomiallyConvex K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (R : ℝ) (N : ℕ) (P : Fin N → MvPolynomial ι ℂ),
      0 < R ∧
      K ⊆ {z : ι → ℂ | (∀ j, ‖z j‖ < R) ∧ ∀ k, ‖MvPolynomial.eval z (P k)‖ < 1} ∧
      {z : ι → ℂ | (∀ j, ‖z j‖ < R) ∧ ∀ k, ‖MvPolynomial.eval z (P k)‖ < 1} ⊆ U := by
  classical
  have := Fintype.ofFinite ι
  by_cases hKne : K.Nonempty
  · obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_ball (0 : ι → ℂ)
    let R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hKball : K ⊆ ball (0 : ι → ℂ) R :=
      hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
    let L : Set (ι → ℂ) := closedBall (0 : ι → ℂ) R \ U
    have hLc : IsCompact L := (isCompact_closedBall (0 : ι → ℂ) R).diff hU
    by_cases hLne : L.Nonempty
    · have hsep : ∀ z ∈ L, ∃ Q : MvPolynomial ι ℂ,
          (∀ w ∈ K, ‖eval w Q‖ < 1) ∧ 1 < ‖eval z Q‖ := by
        intro z hzL
        have hz_notK : z ∉ K := fun hzK ↦ hzL.2 (hKU hzK)
        have hz_notHull : z ∉ TauCeti.polynomialHull K := fun hzH ↦
          hz_notK ((TauCeti.isPolynomiallyConvex_iff.mp hKpoly) hzH)
        exact TauCeti.exists_norm_eval_lt_one_lt_of_notMem_polynomialHull hz_notHull
      choose Q hQK hQz using hsep
      let V : L → Set (ι → ℂ) := fun z ↦ {y | 1 < ‖eval y (Q z.val z.property)‖}
      have hV_open : ∀ z : L, IsOpen (V z) := fun z ↦
        isOpen_lt continuous_const (MvPolynomial.continuous_eval (Q z.val z.property)).norm
      have hL_cover : L ⊆ ⋃ z : L, V z := fun z hz ↦
        mem_iUnion.mpr ⟨⟨z, hz⟩, hQz z hz⟩
      obtain ⟨t, ht⟩ := hLc.elim_finite_subcover V hV_open hL_cover
      let e := t.equivFin
      refine ⟨R, t.card, fun k ↦ Q (e.symm k).val.val (e.symm k).val.property, hR, ?_, ?_⟩
      · intro w hw
        refine ⟨fun j ↦ ?_, fun k ↦ hQK _ (e.symm k).val.property w hw⟩
        have hw_ball : ‖w‖ < R := mem_ball_zero_iff.mp (hKball hw)
        exact (norm_le_pi_norm w j).trans_lt hw_ball
      · intro z hz
        have hz_norm : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR.le).mpr fun j ↦ (hz.1 j).le
        by_contra hzU
        have hzL : z ∈ L := ⟨mem_closedBall_zero_iff.mpr hz_norm, hzU⟩
        obtain ⟨y, hyt, hyz⟩ := mem_iUnion₂.mp (ht hzL)
        have hlt := hz.2 (e ⟨y, hyt⟩)
        simp only [Equiv.symm_apply_apply] at hlt
        exact absurd hyz (not_lt.mpr hlt.le)
    · rw [not_nonempty_iff_eq_empty] at hLne
      refine ⟨R, 0, Fin.elim0, hR, ?_, ?_⟩
      · intro w hw
        refine ⟨fun j ↦ ?_, fun k ↦ Fin.elim0 k⟩
        exact (norm_le_pi_norm w j).trans_lt (mem_ball_zero_iff.mp (hKball hw))
      · intro z hz
        have hz_norm : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR.le).mpr fun j ↦ (hz.1 j).le
        by_contra hzU
        have hzL : z ∈ L := ⟨mem_closedBall_zero_iff.mpr hz_norm, hzU⟩
        rw [hLne] at hzL
        exact hzL
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨1, 1, fun _ ↦ MvPolynomial.C (2 : ℂ), zero_lt_one, empty_subset _, fun z hz ↦ ?_⟩
    have h2 : ‖eval z (MvPolynomial.C (2 : ℂ))‖ < 1 := hz.2 0
    simp only [eval_C] at h2
    norm_num at h2

private lemma continuous_of_coord_mvPolynomial {k m : ℕ} {Φ : (Fin k → ℂ) → (Fin m → ℂ)}
    (hΦ : ∀ i : Fin m, ∃ P : MvPolynomial (Fin k) ℂ, ∀ z, Φ z i = eval z P) :
    Continuous Φ := by
  choose P hP using hΦ
  refine continuous_pi fun i ↦ ?_
  have heq : (fun z ↦ Φ z i) = fun z ↦ eval z (P i) := funext fun z ↦ hP i z
  rw [heq]
  exact MvPolynomial.continuous_eval (P i)

/-- Every polynomial sublevel polyhedron `{z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}` is open. -/
theorem isOpen_polySublevel {m M : ℕ} (Q : Fin M → MvPolynomial (Fin m) ℂ) :
    IsOpen {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} := by
  have heq : {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} =
      ⋂ r : Fin M, {z : Fin m → ℂ | ‖eval z (Q r)‖ < 1} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun r ↦
    isOpen_lt (MvPolynomial.continuous_eval (Q r)).norm continuous_const

/-- For any polynomial sublevel polyhedron `D = {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}` and
any compact subset `L ⊆ D`, the polynomial hull of `L` is contained in `D`. -/
theorem polynomialHull_subset_polySublevel {m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) {L : Set (Fin m → ℂ)}
    (hL : L ⊆ {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}) (hLc : IsCompact L) :
    TauCeti.polynomialHull L ⊆ {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} := by
  intro z hz r
  by_cases hLne : L.Nonempty
  · obtain ⟨w₀, hw₀L, hw₀max⟩ := hLc.exists_isMaxOn hLne
      (MvPolynomial.continuous_eval (Q r)).norm.continuousOn
    have hbd : ∀ w ∈ L, ‖eval w (Q r)‖ ≤ ‖eval w₀ (Q r)‖ := fun w hw ↦ hw₀max hw
    have hz_le : ‖eval z (Q r)‖ ≤ ‖eval w₀ (Q r)‖ :=
      (TauCeti.mem_polynomialHull_iff.mp hz) (Q r) ‖eval w₀ (Q r)‖ hbd
    exact hz_le.trans_lt (hL hw₀L r)
  · rw [not_nonempty_iff_eq_empty] at hLne
    subst hLne
    rw [TauCeti.polynomialHull_empty] at hz
    exact False.elim hz

/-- The preimage of a polynomial sublevel polyhedron under a polynomial map
`Φ : (Fin k → ℂ) → (Fin m → ℂ)` is open. -/
theorem isOpen_preimage_polySublevel {k m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) (Φ : (Fin k → ℂ) → (Fin m → ℂ))
    (hΦ : ∀ i : Fin m, ∃ P : MvPolynomial (Fin k) ℂ, ∀ z, Φ z i = eval z P) :
    IsOpen (Φ ⁻¹' {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}) :=
  (isOpen_polySublevel Q).preimage (continuous_of_coord_mvPolynomial hΦ)

/-- For a polynomial map `Φ : (Fin k → ℂ) → (Fin m → ℂ)` and a polynomial sublevel polyhedron
`D = {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}`, every compact subset `L ⊆ Φ ⁻¹' D` satisfies
`TauCeti.polynomialHull L ⊆ Φ ⁻¹' D`. -/
theorem polynomialHull_subset_preimage_polySublevel {k m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) (Φ : (Fin k → ℂ) → (Fin m → ℂ))
    (hΦ : ∀ i : Fin m, ∃ P : MvPolynomial (Fin k) ℂ, ∀ z, Φ z i = eval z P)
    {L : Set (Fin k → ℂ)}
    (hL : L ⊆ Φ ⁻¹' {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}) (hLc : IsCompact L) :
    TauCeti.polynomialHull L ⊆ Φ ⁻¹' {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} := by
  have hΦ_cont : Continuous Φ := continuous_of_coord_mvPolynomial hΦ
  have hL'_cpct : IsCompact (Φ '' L) := hLc.image hΦ_cont
  have hL'_sub : Φ '' L ⊆ {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} :=
    image_subset_iff.mpr hL
  have hL'_hull := polynomialHull_subset_polySublevel Q hL'_sub hL'_cpct
  choose P hP using hΦ
  intro ξ hξ
  refine hL'_hull (TauCeti.mem_polynomialHull_iff.mpr fun R c hc ↦ ?_)
  let Rcomp : MvPolynomial (Fin k) ℂ := MvPolynomial.bind₁ P R
  have hRcomp : ∀ z : Fin k → ℂ, eval z Rcomp = eval (Φ z) R := fun z ↦ by
    have h1 := MvPolynomial.aeval_bind₁ (R := ℂ) (S := ℂ) z P R
    have h2 : (fun i ↦ (MvPolynomial.aeval z) (P i)) = Φ z := funext fun i ↦ by
      change eval z (P i) = Φ z i
      exact (hP i z).symm
    change (MvPolynomial.aeval z) Rcomp = (MvPolynomial.aeval (Φ z)) R
    rw [h1, h2]
  have hc' : ∀ y ∈ L, ‖eval y Rcomp‖ ≤ c := fun y hy ↦ by
    rw [hRcomp y]
    exact hc (Φ y) (mem_image_of_mem Φ hy)
  have hξ' := (TauCeti.mem_polynomialHull_iff.mp hξ) Rcomp c hc'
  rwa [hRcomp ξ] at hξ'

/-- Every polynomial sublevel polyhedron `D = {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}` is
holomorphically convex. -/
theorem isHolomorphicallyConvex_polySublevel {m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) :
    Complex.IsHolomorphicallyConvex {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} :=
  Complex.isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset
    (isOpen_polySublevel Q) fun _ hL hLc ↦ polynomialHull_subset_polySublevel Q hL hLc

/-- Every polynomial sublevel polyhedron `D = {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}` is
pseudoconvex. -/
theorem isPseudoconvex_polySublevel {m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) :
    Complex.IsPseudoconvex {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1} :=
  Complex.isPseudoconvex_of_isOpen_of_polynomialHull_subset
    (isOpen_polySublevel Q) fun _ hL hLc ↦ polynomialHull_subset_polySublevel Q hL hLc

/-- The preimage of a polynomial sublevel polyhedron under a polynomial map
`Φ : (Fin k → ℂ) → (Fin m → ℂ)` is holomorphically convex. -/
theorem isHolomorphicallyConvex_preimage_polySublevel {k m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) (Φ : (Fin k → ℂ) → (Fin m → ℂ))
    (hΦ : ∀ i : Fin m, ∃ P : MvPolynomial (Fin k) ℂ, ∀ z, Φ z i = eval z P) :
    Complex.IsHolomorphicallyConvex (Φ ⁻¹' {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}) :=
  Complex.isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset
    (isOpen_preimage_polySublevel Q Φ hΦ)
    fun _ hL hLc ↦ polynomialHull_subset_preimage_polySublevel Q Φ hΦ hL hLc

/-- The preimage of a polynomial sublevel polyhedron under a polynomial map
`Φ : (Fin k → ℂ) → (Fin m → ℂ)` is pseudoconvex. -/
theorem isPseudoconvex_preimage_polySublevel {k m M : ℕ}
    (Q : Fin M → MvPolynomial (Fin m) ℂ) (Φ : (Fin k → ℂ) → (Fin m → ℂ))
    (hΦ : ∀ i : Fin m, ∃ P : MvPolynomial (Fin k) ℂ, ∀ z, Φ z i = eval z P) :
    Complex.IsPseudoconvex (Φ ⁻¹' {z : Fin m → ℂ | ∀ r, ‖eval z (Q r)‖ < 1}) :=
  Complex.isPseudoconvex_of_isOpen_of_polynomialHull_subset
    (isOpen_preimage_polySublevel Q Φ hΦ)
    fun _ hL hLc ↦ polynomialHull_subset_preimage_polySublevel Q Φ hΦ hL hLc

end Polyhedra

/-! ### Hyperplane Extension and Inductive Lift to the Unit Polydisc -/

section PolydiscExtension

private def prodFinCLE (k : ℕ) : (ℂ × (Fin k → ℂ)) ≃L[ℂ] (Fin (k + 1) → ℂ) where
  toFun p := Fin.cons p.fst p.snd
  map_add' p q := by ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; rfl
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; rfl
  invFun z := (z 0, Fin.tail z)
  left_inv p := by ext <;> simp
  right_inv z := Fin.cons_self_tail z
  continuous_toFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)

private lemma prodFinCLE_apply {k : ℕ} (p : ℂ × (Fin k → ℂ)) :
    prodFinCLE k p = Fin.cons p.fst p.snd := rfl

private lemma prodFinCLE_symm_apply {k : ℕ} (z : Fin (k + 1) → ℂ) :
    (prodFinCLE k).symm z = (z 0, Fin.tail z) := rfl

/-- **Holomorphic extension from a coordinate hyperplane in a pseudoconvex domain**: for every
`k : ℕ`, pseudoconvex open set `D ⊆ ℂ × (Fin k → ℂ)`, and holomorphic function `h` on the
hyperplane slice `S = {z' : Fin k → ℂ | ((0 : ℂ), z') ∈ D}`, there exists a holomorphic function
`F : (ℂ × (Fin k → ℂ)) → ℂ` on `D` satisfying `F (0, z') = h z'` for all `z' ∈ S`. -/
theorem exists_differentiableOn_hyperplane_extension_of_isPseudoconvex {k : ℕ}
    {D : Set (ℂ × (Fin k → ℂ))} (hD : Complex.IsPseudoconvex D)
    {h : (Fin k → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h {z' : Fin k → ℂ | ((0 : ℂ), z') ∈ D}) :
    ∃ F : (ℂ × (Fin k → ℂ)) → ℂ,
      DifferentiableOn ℂ F D ∧
      ∀ z' : Fin k → ℂ, ((0 : ℂ), z') ∈ D → F ((0 : ℂ), z') = h z' := by
  let e := prodFinCLE k
  have heD : Complex.IsPseudoconvex (e '' D) :=
    (Complex.isPseudoconvex_image_continuousLinearEquiv e).mpr hD
  have hslice_eq : {z' : Fin k → ℂ | Fin.cons (0 : ℂ) z' ∈ e '' D} =
      {z' : Fin k → ℂ | ((0 : ℂ), z') ∈ D} := by
    ext z'
    change e ((0 : ℂ), z') ∈ e '' D ↔ ((0 : ℂ), z') ∈ D
    exact e.injective.mem_set_image
  rw [← hslice_eq] at hh
  obtain ⟨G, hG_diff, hG_eq⟩ := exists_differentiableOn_slice_extension_of_isPseudoconvex heD hh
  refine ⟨fun p ↦ G (e p), ?_, fun z' hz' ↦ ?_⟩
  · exact hG_diff.comp e.differentiable.differentiableOn (mapsTo_image e D)
  · have hmem : Fin.cons (0 : ℂ) z' ∈ e '' D := ⟨((0 : ℂ), z'), hz', rfl⟩
    exact hG_eq z' hmem

private def prodFinAppendCLE (n m : ℕ) :
    ((Fin n → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (n + m) → ℂ) where
  toFun p := Fin.append p.fst p.snd
  map_add' p q := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  invFun z := (fun j ↦ z (Fin.castAdd m j), fun j ↦ z (Fin.natAdd n j))
  left_inv p := by
    ext j <;> simp [Fin.append_left, Fin.append_right]
  right_inv z := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  continuous_toFun := by
    refine continuous_pi fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply (Fin.castAdd m j)).prodMk
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))

private lemma prodFinAppendCLE_apply {n m : ℕ} (p : (Fin n → ℂ) × (Fin m → ℂ)) :
    prodFinAppendCLE n m p = Fin.append p.fst p.snd := rfl

private lemma prodFinAppendCLE_symm_apply {n m : ℕ} (z : Fin (n + m) → ℂ) :
    (prodFinAppendCLE n m).symm z =
      (fun j ↦ z (Fin.castAdd m j), fun j ↦ z (Fin.natAdd n j)) := rfl

private def leftProdFinCLE (n m : ℕ) :
    (ℂ × ((Fin n → ℂ) × (Fin m → ℂ))) ≃L[ℂ] (Fin (n + (m + 1)) → ℂ) :=
  (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr (prodFinAppendCLE n m) |>.trans (prodFinCLE (n + m))

private lemma leftProdFinCLE_symm_apply {n m : ℕ} (ξ : Fin (n + (m + 1)) → ℂ) :
    (leftProdFinCLE n m).symm ξ =
      (ξ 0, (fun j ↦ (Fin.tail ξ) (Fin.castAdd m j),
        fun j ↦ (Fin.tail ξ) (Fin.natAdd n j))) := rfl

private lemma eval_mvPolynomial_differentiable {ι : Type*} [Finite ι] (P : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun z : ι → ℂ ↦ eval z P) := by
  have := Fintype.ofFinite ι
  exact differentiableOn_univ.mp
    ((AnalyticOnNhd.eval_mvPolynomial P).differentiableOn.mono (subset_univ _))

private lemma exists_differentiableOn_polydisc_extension_aux {n N : ℕ}
    (P : Fin N → MvPolynomial (Fin n) ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f
      {z : Fin n → ℂ | (∀ j, ‖z j‖ < 1) ∧ ∀ k, ‖eval z (P k)‖ < 1}) :
    ∀ m : ℕ, (hm : m ≤ N) →
      ∃ F : ((Fin n → ℂ) × (Fin m → ℂ)) → ℂ,
        DifferentiableOn ℂ F
          {p : (Fin n → ℂ) × (Fin m → ℂ) |
            (∀ j, ‖p.fst j‖ < 1) ∧ (∀ r : Fin m, ‖p.snd r‖ < 1) ∧
            ∀ k : Fin N, m ≤ k.val → ‖eval p.fst (P k)‖ < 1} ∧
        ∀ z : Fin n → ℂ, (∀ j, ‖z j‖ < 1) → (∀ k, ‖eval z (P k)‖ < 1) →
          F (z, fun r : Fin m ↦ eval z (P ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) = f z := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun p ↦ f p.fst, ?_, fun z _ _ ↦ rfl⟩
    refine hf.comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin 0 → ℂ)).differentiableOn ?_
    intro p hp
    exact ⟨hp.1, fun k ↦ hp.2.2 k (Nat.zero_le _)⟩
  | succ m ih =>
    intro hm
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    obtain ⟨Fm, hFm_diff, hFm_eq⟩ := ih hm_le
    let k₀ : Fin N := ⟨m, hm⟩
    let Dm1 : Set ((Fin n → ℂ) × (Fin (m + 1) → ℂ)) :=
      {p | (∀ j, ‖p.fst j‖ < 1) ∧ (∀ r : Fin (m + 1), ‖p.snd r‖ < 1) ∧
        ∀ k : Fin N, m + 1 ≤ k.val → ‖eval p.fst (P k)‖ < 1}
    let Ψ : ℂ × ((Fin n → ℂ) × (Fin m → ℂ)) → (Fin n → ℂ) × (Fin (m + 1) → ℂ) :=
      fun ⟨ζ, z, w'⟩ ↦ (z, Fin.snoc w' (ζ + eval z (P k₀)))
    let Ψinv : (Fin n → ℂ) × (Fin (m + 1) → ℂ) → ℂ × ((Fin n → ℂ) × (Fin m → ℂ)) :=
      fun ⟨z, w⟩ ↦ (w (Fin.last m) - eval z (P k₀), z, Fin.init w)
    have hΨ_inv : ∀ q, Ψ (Ψinv q) = q := fun ⟨z, w⟩ ↦ by
      simp only [Ψ, Ψinv]
      ext1
      · rfl
      · simp only [sub_add_cancel, Fin.snoc_init_self]
    let Dtilde : Set (ℂ × ((Fin n → ℂ) × (Fin m → ℂ))) := Ψ ⁻¹' Dm1
    let e₁ := prodFinAppendCLE n (m + 1)
    let e₂ := leftProdFinCLE n m
    let Q : Fin (n + (m + 1) + (N - (m + 1))) → MvPolynomial (Fin (n + (m + 1))) ℂ :=
      Fin.append
        (fun i : Fin (n + (m + 1)) ↦ MvPolynomial.X i)
        (fun r : Fin (N - (m + 1)) ↦
          MvPolynomial.rename (Fin.castAdd (m + 1))
            (P ⟨m + 1 + r.val, by omega⟩))
    let DQ : Set (Fin (n + (m + 1)) → ℂ) := {ξ | ∀ r, ‖eval ξ (Q r)‖ < 1}
    have he₁_eq : e₁ '' Dm1 = DQ := by
      ext ξ
      constructor
      · rintro ⟨⟨z, w⟩, hzw, rfl⟩ r
        refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) r
        · simp only [Q, Fin.append_left, eval_X, e₁, prodFinAppendCLE_apply]
          refine Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_) i
          · simpa only [Fin.append_left] using hzw.1 j
          · simpa only [Fin.append_right] using hzw.2.1 t
        · simp only [Q, Fin.append_right, eval_rename]
          have hcomp : ((e₁ (z, w)) ∘ Fin.castAdd (m + 1)) = z := by
            ext j
            simp only [Function.comp_apply, e₁, prodFinAppendCLE_apply, Fin.append_left]
          rw [hcomp]
          exact hzw.2.2 ⟨m + 1 + s.val, by omega⟩ (Nat.le_add_right _ _)
      · intro hξ
        refine ⟨e₁.symm ξ, ?_, e₁.apply_symm_apply ξ⟩
        have hz : ∀ j, ‖(e₁.symm ξ).fst j‖ < 1 := fun j ↦ by
          have h := hξ (Fin.castAdd (N - (m + 1)) (Fin.castAdd (m + 1) j))
          simpa only [Q, Fin.append_left, eval_X, e₁, prodFinAppendCLE_symm_apply] using h
        have hw : ∀ t : Fin (m + 1), ‖(e₁.symm ξ).snd t‖ < 1 := fun t ↦ by
          have h := hξ (Fin.castAdd (N - (m + 1)) (Fin.natAdd n t))
          simpa only [Q, Fin.append_left, eval_X, e₁, prodFinAppendCLE_symm_apply] using h
        refine ⟨hz, hw, fun k hk ↦ ?_⟩
        let s : Fin (N - (m + 1)) := ⟨k.val - (m + 1), by omega⟩
        have hs : (⟨m + 1 + s.val, by omega⟩ : Fin N) = k := by
          ext; dsimp [s]; omega
        have h := hξ (Fin.natAdd (n + (m + 1)) s)
        simp only [Q, Fin.append_right, eval_rename, hs] at h
        have hcomp : (ξ ∘ Fin.castAdd (m + 1)) = (e₁.symm ξ).fst := by
          ext j; simp only [Function.comp_apply, e₁, prodFinAppendCLE_symm_apply]
        rwa [hcomp] at h
    let Φ : (Fin (n + (m + 1)) → ℂ) → (Fin (n + (m + 1)) → ℂ) :=
      fun ξ ↦ e₁ (Ψ (e₂.symm ξ))
    have hΦ_poly : ∀ i : Fin (n + (m + 1)),
        ∃ R : MvPolynomial (Fin (n + (m + 1))) ℂ, ∀ ξ, Φ ξ i = eval ξ R := by
      intro i
      refine Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_) i
      · refine ⟨MvPolynomial.X (Fin.castAdd m j).succ, fun ξ ↦ ?_⟩
        simp only [Φ, e₁, e₂, prodFinAppendCLE_apply, leftProdFinCLE_symm_apply, Ψ,
          Fin.append_left, eval_X, Fin.tail]
      · by_cases ht : t = Fin.last m
        · subst ht
          refine ⟨MvPolynomial.X 0 +
              MvPolynomial.rename (fun j : Fin n ↦ (Fin.castAdd m j).succ) (P k₀),
            fun ξ ↦ ?_⟩
          simp only [Φ, e₁, e₂, prodFinAppendCLE_apply, leftProdFinCLE_symm_apply, Ψ,
            Fin.append_right, Fin.snoc_last, eval_add, eval_X, eval_rename, Fin.tail]
          rfl
        · have ht_lt : t.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt)
            (fun h ↦ ht (Fin.ext h))
          let t' : Fin m := ⟨t.val, ht_lt⟩
          have ht_eq : t = t'.castSucc := Fin.ext rfl
          refine ⟨MvPolynomial.X (Fin.natAdd n t').succ, fun ξ ↦ ?_⟩
          rw [ht_eq]
          simp only [Φ, e₁, e₂, prodFinAppendCLE_apply, leftProdFinCLE_symm_apply, Ψ,
            Fin.append_right, Fin.snoc_castSucc, eval_X, Fin.tail]
    have he₂_Dtilde : e₂ '' Dtilde = Φ ⁻¹' DQ := by
      rw [← he₁_eq]
      ext ξ
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Ψ p, hp, by simp only [Φ, ContinuousLinearEquiv.symm_apply_apply]⟩
      · intro hξ
        refine ⟨e₂.symm ξ, ?_, e₂.apply_symm_apply ξ⟩
        obtain ⟨q, hq, hq_eq⟩ := hξ
        have hq' : Ψ (e₂.symm ξ) = q := e₁.injective hq_eq.symm
        change Ψ (e₂.symm ξ) ∈ Dm1
        rwa [hq']
    have hDtilde_pc : Complex.IsPseudoconvex Dtilde := by
      have he₂_pc : Complex.IsPseudoconvex (e₂ '' Dtilde) := by
        rw [he₂_Dtilde]
        exact isPseudoconvex_preimage_polySublevel Q Φ hΦ_poly
      exact (Complex.isPseudoconvex_image_continuousLinearEquiv e₂).mp he₂_pc
    have hslice : {p : (Fin n → ℂ) × (Fin m → ℂ) | ((0 : ℂ), p) ∈ Dtilde} =
        {p : (Fin n → ℂ) × (Fin m → ℂ) |
          (∀ j, ‖p.fst j‖ < 1) ∧ (∀ r : Fin m, ‖p.snd r‖ < 1) ∧
          ∀ k : Fin N, m ≤ k.val → ‖eval p.fst (P k)‖ < 1} := by
      ext ⟨z, w'⟩
      simp only [Dtilde, mem_preimage, Ψ, zero_add, mem_ofPred_eq, Dm1]
      constructor
      · rintro ⟨hz, hw, hk⟩
        refine ⟨hz, fun r ↦ ?_, fun k hmk ↦ ?_⟩
        · simpa only [Fin.snoc_castSucc] using hw r.castSucc
        · rcases eq_or_lt_of_le hmk with hmk_eq | hlt
          · have hk_eq : k = k₀ := Fin.ext hmk_eq.symm
            subst hk_eq
            simpa only [Fin.snoc_last] using hw (Fin.last m)
          · exact hk k hlt
      · rintro ⟨hz, hw', hk⟩
        refine ⟨hz, fun r ↦ ?_, fun k hk1 ↦ hk k (Nat.le_of_succ_le hk1)⟩
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simpa only [Fin.snoc_last] using hk k₀ (le_refl m)
        · simpa only [Fin.snoc_castSucc] using hw' r'
    have hFm_diff' : DifferentiableOn ℂ Fm {p | ((0 : ℂ), p) ∈ Dtilde} := by
      rwa [hslice]
    let eApp := prodFinAppendCLE n m
    let eMid : (ℂ × ((Fin n → ℂ) × (Fin m → ℂ))) ≃L[ℂ] (ℂ × (Fin (n + m) → ℂ)) :=
      (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr eApp
    let DMid : Set (ℂ × (Fin (n + m) → ℂ)) := eMid '' Dtilde
    have hDMid_pc : Complex.IsPseudoconvex DMid :=
      (Complex.isPseudoconvex_image_continuousLinearEquiv eMid).mpr hDtilde_pc
    let hMid : (Fin (n + m) → ℂ) → ℂ := fun w ↦ Fm (eApp.symm w)
    have hslice_mid : {w : Fin (n + m) → ℂ | ((0 : ℂ), w) ∈ DMid} =
        eApp '' {p : (Fin n → ℂ) × (Fin m → ℂ) | ((0 : ℂ), p) ∈ Dtilde} := by
      ext w
      constructor
      · rintro ⟨⟨ζ, p⟩, hp, hζp⟩
        have hζ : ζ = 0 := congrArg Prod.fst hζp
        have hp_eq : eApp p = w := congrArg Prod.snd hζp
        subst hζ
        exact ⟨p, hp, hp_eq⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨((0 : ℂ), p), hp, rfl⟩
    have hhMid_diff :
        DifferentiableOn ℂ hMid {w : Fin (n + m) → ℂ | ((0 : ℂ), w) ∈ DMid} := by
      rw [hslice_mid]
      refine hFm_diff'.comp eApp.symm.differentiable.differentiableOn ?_
      rintro w ⟨p, hp, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hp
    obtain ⟨FMid, hFMid_diff, hFMid_eq⟩ :=
      exists_differentiableOn_hyperplane_extension_of_isPseudoconvex (D := DMid)
        hDMid_pc hhMid_diff
    let Ftilde : (ℂ × ((Fin n → ℂ) × (Fin m → ℂ))) → ℂ := fun p ↦ FMid (eMid p)
    have hFtilde_diff : DifferentiableOn ℂ Ftilde Dtilde :=
      hFMid_diff.comp eMid.differentiable.differentiableOn (mapsTo_image eMid Dtilde)
    have hFtilde_eq : ∀ p, ((0 : ℂ), p) ∈ Dtilde → Ftilde ((0 : ℂ), p) = Fm p := by
      intro p hp
      have hmem : ((0 : ℂ), eApp p) ∈ DMid := ⟨((0 : ℂ), p), hp, rfl⟩
      have h1 := hFMid_eq (eApp p) hmem
      have heMid_zero : eMid ((0 : ℂ), p) = ((0 : ℂ), eApp p) := rfl
      simpa only [Ftilde, heMid_zero, hMid, ContinuousLinearEquiv.symm_apply_apply] using h1
    have hΨinv_diff : Differentiable ℂ Ψinv := by
      have h1 : Differentiable ℂ (fun q : (Fin n → ℂ) × (Fin (m + 1) → ℂ) ↦
          q.snd (Fin.last m) - eval q.fst (P k₀)) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (Fin.last m)).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (m + 1) → ℂ))).differentiable.sub
          ((eval_mvPolynomial_differentiable (P k₀)).comp
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin (m + 1) → ℂ)).differentiable)
      have h2 : Differentiable ℂ (fun q : (Fin n → ℂ) × (Fin (m + 1) → ℂ) ↦ q.fst) :=
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin (m + 1) → ℂ)).differentiable
      have h3 : Differentiable ℂ (fun q : (Fin n → ℂ) × (Fin (m + 1) → ℂ) ↦ Fin.init q.snd) := by
        refine differentiable_pi.mpr fun r ↦ ?_
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) r.castSucc).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (m + 1) → ℂ))).differentiable
      exact h1.prodMk (h2.prodMk h3)
    refine ⟨fun q ↦ Ftilde (Ψinv q), ?_, fun z hz hP ↦ ?_⟩
    · refine hFtilde_diff.comp hΨinv_diff.differentiableOn fun q hq ↦ ?_
      change Ψ (Ψinv q) ∈ Dm1
      rwa [hΨ_inv q]
    · let w : Fin (m + 1) → ℂ := fun r ↦ eval z (P ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
      let w' : Fin m → ℂ := fun r ↦ eval z (P ⟨r.val, lt_of_lt_of_le r.isLt hm_le⟩)
      have hinit : Fin.init w = w' := by ext r; rfl
      have hlast : w (Fin.last m) = eval z (P k₀) := rfl
      have hΨinv_eq : Ψinv (z, w) = ((0 : ℂ), (z, w')) := by
        simp only [Ψinv, hlast, sub_self, hinit]
      have hmem_slice : ((0 : ℂ), (z, w')) ∈ Dtilde := by
        change (z, w') ∈ {p : (Fin n → ℂ) × (Fin m → ℂ) | ((0 : ℂ), p) ∈ Dtilde}
        rw [hslice]
        exact ⟨hz, fun r ↦ hP _, fun k _ ↦ hP k⟩
      change Ftilde (Ψinv (z, w)) = f z
      rw [hΨinv_eq, hFtilde_eq (z, w') hmem_slice]
      exact hFm_eq z hz hP

/-- **Inductive Oka extension to the unit polydisc**: for any `n N : ℕ`, polynomials
`P : Fin N → MvPolynomial (Fin n) ℂ`, and holomorphic function `f` on the analytic polyhedron
`Ω̃ = {z ∈ 𝔻^n | ∀ k, ‖eval z (P k)‖ < 1}`, there exists a holomorphic function
`F : ((Fin n → ℂ) × (Fin N → ℂ)) → ℂ` on `𝔻^n × 𝔻^N` such that
`F (z, fun k ↦ eval z (P k)) = f z` for all `z ∈ Ω̃`. -/
theorem exists_differentiableOn_polydisc_extension {n N : ℕ}
    (P : Fin N → MvPolynomial (Fin n) ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f
      {z : Fin n → ℂ | (∀ j, ‖z j‖ < 1) ∧ ∀ k, ‖eval z (P k)‖ < 1}) :
    ∃ F : ((Fin n → ℂ) × (Fin N → ℂ)) → ℂ,
      DifferentiableOn ℂ F
        ({z : Fin n → ℂ | ∀ j, ‖z j‖ < 1} ×ˢ {w : Fin N → ℂ | ∀ k, ‖w k‖ < 1}) ∧
      ∀ z : Fin n → ℂ, (∀ j, ‖z j‖ < 1) → (∀ k, ‖eval z (P k)‖ < 1) →
        F (z, fun k ↦ eval z (P k)) = f z := by
  obtain ⟨F, hF_diff, hF_eq⟩ := exists_differentiableOn_polydisc_extension_aux P hf N (le_refl N)
  refine ⟨F, hF_diff.mono fun p hp ↦
    ⟨hp.1, hp.2, fun k hk ↦ False.elim (Nat.not_le_of_lt k.isLt hk)⟩, fun z hz hP ↦ ?_⟩
  have hfn : (fun r : Fin N ↦ eval z (P ⟨r.val, r.isLt⟩)) = fun r : Fin N ↦ eval z (P r) := by
    ext r; rfl
  rw [← hfn]
  exact hF_eq z hz hP

end PolydiscExtension

/-! ### The Oka--Weil Approximation Theorem and Applications -/

section OkaWeilMain

private def coordEquivCLE {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) :
    (Fin n → ℂ) ≃L[ℂ] (ι → ℂ) where
  toFun w i := w (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z j := z (e j)
  left_inv w := by ext j; simp
  right_inv z := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
  continuous_invFun := continuous_pi fun j ↦ continuous_apply (e j)

private lemma coordEquivCLE_apply {ι : Type*} {n : ℕ} (e : Fin n ≃ ι)
    (w : Fin n → ℂ) (i : ι) :
    coordEquivCLE e w i = w (e.symm i) := rfl

private lemma coordEquivCLE_symm_apply {ι : Type*} {n : ℕ} (e : Fin n ≃ ι)
    (z : ι → ℂ) (j : Fin n) :
    (coordEquivCLE e).symm z j = z (e j) := rfl

/-- **The Oka--Weil approximation theorem**: let `ι` be a finite type, let `K ⊆ ι → ℂ` be a
compact polynomially convex subset, let `U ⊆ ι → ℂ` be an open neighborhood of `K`, and let
`f : (ι → ℂ) → ℂ` be complex differentiable on `U`. Then for every `ε > 0`, there exists a
multivariate polynomial `q : MvPolynomial ι ℂ` such that `‖f z - MvPolynomial.eval z q‖ < ε`
for all `z ∈ K`. -/
theorem oka_weil {ι : Type*} [Finite ι] {K U : Set (ι → ℂ)}
    (hKc : IsCompact K) (hKpoly : TauCeti.IsPolynomiallyConvex K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial ι ℂ, ∀ z ∈ K, ‖f z - eval z q‖ < ε := by
  classical
  have := Fintype.ofFinite ι
  by_cases hKne : K.Nonempty
  · by_cases hι : IsEmpty ι
    · obtain ⟨w₀, hw₀⟩ := hKne
      refine ⟨MvPolynomial.C (f w₀), fun z _ ↦ ?_⟩
      have hzw : z = w₀ := Subsingleton.elim z w₀
      rw [hzw, eval_C, sub_self, norm_zero]
      exact hε
    · rw [not_isEmpty_iff] at hι
      let n : ℕ := Fintype.card ι
      let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
      let E := coordEquivCLE e
      obtain ⟨R, N, P, hR, hKΩ, hΩU⟩ :=
        exists_open_polynomialPolyhedron_subset hKc hKpoly hU hKU
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      let Ptilde : Fin N → MvPolynomial (Fin n) ℂ := fun k ↦
        MvPolynomial.bind₁
          (fun i : ι ↦ MvPolynomial.C (R : ℂ) * MvPolynomial.X (e.symm i)) (P k)
      have hPtilde_eval : ∀ k ztilde,
          eval ztilde (Ptilde k) = eval (E ((R : ℂ) • ztilde)) (P k) := fun k ztilde ↦ by
        have h1 := MvPolynomial.aeval_bind₁ (R := ℂ) (S := ℂ) ztilde
          (fun i : ι ↦ MvPolynomial.C (R : ℂ) * MvPolynomial.X (e.symm i)) (P k)
        have h2 : (fun i ↦ (MvPolynomial.aeval ztilde)
            (MvPolynomial.C (R : ℂ) * MvPolynomial.X (e.symm i))) =
            E ((R : ℂ) • ztilde) := by
          ext i
          simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, E,
            coordEquivCLE_apply, Pi.smul_apply, smul_eq_mul]
        change (MvPolynomial.aeval ztilde) (Ptilde k) =
          (MvPolynomial.aeval (E ((R : ℂ) • ztilde))) (P k)
        rw [h1, h2]
      let Ωtilde : Set (Fin n → ℂ) :=
        {ztilde | (∀ j, ‖ztilde j‖ < 1) ∧ ∀ k, ‖eval ztilde (Ptilde k)‖ < 1}
      let ftilde : (Fin n → ℂ) → ℂ := fun ztilde ↦ f (E ((R : ℂ) • ztilde))
      have hrescale_diff : Differentiable ℂ (fun ztilde : Fin n → ℂ ↦ E ((R : ℂ) • ztilde)) :=
        E.differentiable.comp (differentiable_id.const_smul (R : ℂ))
      have hftilde_diff : DifferentiableOn ℂ ftilde Ωtilde := by
        refine hf.comp hrescale_diff.differentiableOn fun ztilde hzt ↦ hΩU ⟨fun i ↦ ?_, fun k ↦ ?_⟩
        · rw [coordEquivCLE_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR.le]
          calc R * ‖ztilde (e.symm i)‖ < R * 1 := mul_lt_mul_of_pos_left (hzt.1 (e.symm i)) hR
            _ = R := mul_one R
        · rw [← hPtilde_eval k ztilde]
          exact hzt.2 k
      obtain ⟨F, hF_diff, hF_eq⟩ := exists_differentiableOn_polydisc_extension Ptilde hftilde_diff
      let appCLE := prodFinAppendCLE n N
      let G : (Fin (n + N) → ℂ) → ℂ := fun ξ ↦ F (appCLE.symm ξ)
      have hG_diff : DifferentiableOn ℂ G {ξ : Fin (n + N) → ℂ | ∀ a, ‖ξ a‖ < 1} := by
        refine hF_diff.comp appCLE.symm.differentiable.differentiableOn fun ξ hξ ↦ ?_
        refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
        · exact hξ (Fin.castAdd N j)
        · exact hξ (Fin.natAdd n k)
      let Ktilde : Set (Fin n → ℂ) := (fun z ↦ (R : ℂ)⁻¹ • E.symm z) '' K
      have hKtilde_cpct : IsCompact Ktilde :=
        hKc.image (E.symm.continuous.const_smul (R : ℂ)⁻¹)
      have hKtilde_ne : Ktilde.Nonempty := hKne.image _
      have hKtilde_sub : Ktilde ⊆ Ωtilde := by
        rintro ztilde ⟨z, hzK, rfl⟩
        have hzΩ := hKΩ hzK
        have hrescale : E ((R : ℂ) • ((R : ℂ)⁻¹ • E.symm z)) = z := by
          rw [smul_smul, mul_inv_cancel₀ hR_ne, one_smul, E.apply_symm_apply]
        refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hR.le, E, coordEquivCLE_symm_apply]
          rw [inv_mul_lt_iff₀ hR, mul_one]
          exact hzΩ.1 (e j)
        · rw [hPtilde_eval k, hrescale]
          exact hzΩ.2 k
      let Φ : (Fin n → ℂ) → (Fin (n + N) → ℂ) :=
        fun ztilde ↦ appCLE (ztilde, fun k ↦ eval ztilde (Ptilde k))
      have hΦ_cont : Continuous Φ :=
        appCLE.continuous.comp
          (continuous_id.prodMk (continuous_pi fun k ↦ MvPolynomial.continuous_eval (Ptilde k)))
      have hΦK_cpct : IsCompact (Φ '' Ktilde) := hKtilde_cpct.image hΦ_cont
      have hΦK_ne : (Φ '' Ktilde).Nonempty := hKtilde_ne.image Φ
      have hΦK_sub : Φ '' Ktilde ⊆ {ξ : Fin (n + N) → ℂ | ∀ a, ‖ξ a‖ < 1} := by
        rintro ξ ⟨ztilde, hzt, rfl⟩ a
        have hztΩ := hKtilde_sub hzt
        refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) a
        · simpa only [Φ, appCLE, prodFinAppendCLE_apply, Fin.append_left] using hztΩ.1 j
        · simpa only [Φ, appCLE, prodFinAppendCLE_apply, Fin.append_right] using hztΩ.2 k
      obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ := hΦK_cpct.exists_isMaxOn hΦK_ne continuous_norm.continuousOn
      let r₀ : ℝ := ‖ξ₀‖
      have hr₀_lt : r₀ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (hΦK_sub hξ₀_mem)
      let r : ℝ := (r₀ + 1) / 2
      let ρ : ℝ := (r + 1) / 2
      have hr₀_le_r : r₀ < r := by dsimp only [r]; linarith
      have hr_lt_one : r < 1 := by dsimp only [r]; linarith
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg ξ₀) hr₀_le_r
      have hr_lt_ρ : r < ρ := by dsimp only [ρ]; linarith
      have hρ_lt_one : ρ < 1 := by dsimp only [ρ]; linarith
      let Bρ : Set (Fin (n + N) → ℂ) := univ.pi fun _ ↦ closedBall (0 : ℂ) ρ
      have hBρ_sub : Bρ ⊆ {ξ : Fin (n + N) → ℂ | ∀ a, ‖ξ a‖ < 1} := fun ξ hξ a ↦
        (mem_closedBall_zero_iff.mp (hξ a (mem_univ a))).trans_lt hρ_lt_one
      have hG_diff_Bρ : DifferentiableOn ℂ G Bρ := hG_diff.mono hBρ_sub
      have hG_cont_Bρ : ContinuousOn G Bρ := hG_diff_Bρ.continuousOn
      have hG_slice : ∀ ξ ∈ Bρ, ∀ a : Fin (n + N), ξ a ∈ ball (0 : ℂ) ρ →
          DifferentiableAt ℂ (fun t : ℂ ↦ G (Function.update ξ a t)) (ξ a) := by
        intro ξ hξ a ha
        have hξ_open : ξ ∈ {η : Fin (n + N) → ℂ | ∀ b, ‖η b‖ < 1} := hBρ_sub hξ
        have hopen : IsOpen {η : Fin (n + N) → ℂ | ∀ b, ‖η b‖ < 1} := by
          have heq : {η : Fin (n + N) → ℂ | ∀ b, ‖η b‖ < 1} =
              ⋂ b : Fin (n + N), {η | ‖η b‖ < 1} := by ext η; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun b ↦
            isOpen_lt (continuous_apply b).norm continuous_const
        have hG_at : DifferentiableAt ℂ G ξ := hG_diff.differentiableAt (hopen.mem_nhds hξ_open)
        have hupd : DifferentiableAt ℂ (fun t : ℂ ↦ Function.update ξ a t) (ξ a) := by
          refine differentiableAt_pi.mpr fun b ↦ ?_
          by_cases hb : b = a
          · subst hb
            simpa only [Function.update_self] using differentiableAt_fun_id
          · simp only [Function.update_of_ne hb]
            exact differentiableAt_const (ξ b)
        rw [← Function.update_eq_self a ξ] at hG_at
        exact hG_at.comp (ξ a) hupd
      let Tρ : Set (Fin (n + N) → ℂ) := univ.pi fun _ ↦ sphere (0 : ℂ) ρ
      have hTρ_cpct : IsCompact Tρ := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 ρ
      have hTρ_sub : Tρ ⊆ Bρ := fun ξ hξ a ha ↦ sphere_subset_closedBall (hξ a ha)
      have hG_bdd : ∃ M : ℝ, ∀ ξ ∈ Tρ, ‖G ξ‖ ≤ M := by
        obtain ⟨M, hM⟩ := (hTρ_cpct.image_of_continuousOn
          (hG_cont_Bρ.mono hTρ_sub).norm).bddAbove
        exact ⟨M, fun ξ hξ ↦ hM (mem_image_of_mem _ hξ)⟩
      obtain ⟨M, hGM⟩ := hG_bdd
      have htend := TauCeti.tendstoUniformlyOn_torusIntegral_cauchyCoeff
        (P := Unit) (S := (univ : Set Unit)) (f := fun _ ↦ G)
        (c := (0 : Fin (n + N) → ℂ)) (R := fun _ ↦ ρ) (r := fun _ ↦ r) (M := M)
        (fun _ ↦ hr_lt_ρ) (fun _ _ ↦ hG_cont_Bρ) (fun _ _ ξ hξ a ha ↦ hG_slice ξ hξ a ha)
        (fun _ _ ξ hξ ↦ hGM ξ hξ)
      rw [Metric.tendstoUniformlyOn_iff] at htend
      obtain ⟨A, hA⟩ := (htend ε hε).exists
      let coeff : (Fin (n + N) → ℕ) → ℂ := fun α ↦
        (2 * ↑Real.pi * Complex.I)⁻¹ ^ (n + N) •
          ∯ (z : Fin (n + N) → ℂ) in T((0 : Fin (n + N) → ℂ), fun _ ↦ ρ),
            (∏ i, (z i - 0) ^ (α i + 1))⁻¹ • G z
      let Q : MvPolynomial (Fin (n + N)) ℂ :=
        ∑ α ∈ A, MvPolynomial.C (coeff α) * ∏ a : Fin (n + N), MvPolynomial.X a ^ α a
      let coordPoly : Fin (n + N) → MvPolynomial ι ℂ :=
        Fin.append (fun j ↦ MvPolynomial.C ((R : ℂ)⁻¹) * MvPolynomial.X (e j)) P
      refine ⟨MvPolynomial.bind₁ coordPoly Q, fun z hzK ↦ ?_⟩
      let ztilde : Fin n → ℂ := (R : ℂ)⁻¹ • E.symm z
      have hzt_mem : ztilde ∈ Ktilde := ⟨z, hzK, rfl⟩
      have hΦzt_mem : Φ ztilde ∈ Φ '' Ktilde := mem_image_of_mem Φ hzt_mem
      have hΦzt_norm : ‖Φ ztilde‖ ≤ r₀ := hξ₀_max hΦzt_mem
      have hΦzt_ball : Φ ztilde ∈ univ.pi fun _ : Fin (n + N) ↦ closedBall (0 : ℂ) r :=
        fun a _ ↦ mem_closedBall_zero_iff.mpr
          ((norm_le_pi_norm (Φ ztilde) a).trans (hΦzt_norm.trans hr₀_le_r.le))
      have happrox : dist (G (0 + Φ ztilde))
          (∑ α ∈ A, (∏ a : Fin (n + N), (Φ ztilde a) ^ α a) • coeff α) < ε :=
        hA ((), Φ ztilde) ⟨mem_univ (), hΦzt_ball⟩
      have hG_eq_f : G (0 + Φ ztilde) = f z := by
        rw [zero_add]
        have hG_val : G (Φ ztilde) = F (ztilde, fun k ↦ eval ztilde (Ptilde k)) := by
          simp only [G, Φ, appCLE, ContinuousLinearEquiv.symm_apply_apply]
        have hrescale : E ((R : ℂ) • ztilde) = z := by
          simp only [ztilde, smul_smul, mul_inv_cancel₀ hR_ne, one_smul, E.apply_symm_apply]
        have hzt_Ω := hKtilde_sub hzt_mem
        rw [hG_val, hF_eq ztilde hzt_Ω.1 hzt_Ω.2]
        simp only [ftilde, hrescale]
      have hq_eval : eval z (MvPolynomial.bind₁ coordPoly Q) =
          ∑ α ∈ A, (∏ a : Fin (n + N), (Φ ztilde a) ^ α a) • coeff α := by
        have h1 := MvPolynomial.aeval_bind₁ (R := ℂ) (S := ℂ) z coordPoly Q
        have hcoord : (fun a ↦ (MvPolynomial.aeval z) (coordPoly a)) = Φ ztilde := by
          ext a
          refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) a
          · simp only [coordPoly, Fin.append_left, map_mul, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply, Φ, appCLE, prodFinAppendCLE_apply,
              ztilde, Pi.smul_apply, smul_eq_mul, E, coordEquivCLE_symm_apply]
          · have hrescale : E ((R : ℂ) • ztilde) = z := by
              simp only [ztilde, smul_smul, mul_inv_cancel₀ hR_ne, one_smul, E.apply_symm_apply]
            simp only [coordPoly, Fin.append_right, Φ, appCLE, prodFinAppendCLE_apply]
            change eval z (P k) = eval ztilde (Ptilde k)
            rw [hPtilde_eval k ztilde, hrescale]
        change (MvPolynomial.aeval z) (MvPolynomial.bind₁ coordPoly Q) = _
        rw [h1, hcoord]
        simp only [Q, map_sum, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          map_prod, map_pow, aeval_X, smul_eq_mul, mul_comm]
      rw [dist_eq_norm, hG_eq_f, ← hq_eval] at happrox
      exact happrox
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, fun _ hz ↦ False.elim hz⟩

/-- **Sequential uniform approximation on compact polynomially convex sets**: under the
hypotheses of `oka_weil`, there exists a sequence of multivariate polynomials converging
uniformly on `K` to `f`. -/
theorem oka_weil_tendstoUniformlyOn {ι : Type*} [Finite ι] {K U : Set (ι → ℂ)}
    (hKc : IsCompact K) (hKpoly : TauCeti.IsPolynomiallyConvex K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ q : ℕ → MvPolynomial ι ℂ,
      TendstoUniformlyOn (fun m z ↦ eval z (q m)) f atTop K := by
  have hstep : ∀ m : ℕ, ∃ q : MvPolynomial ι ℂ, ∀ z ∈ K, ‖f z - eval z q‖ < (m + 1 : ℝ)⁻¹ :=
    fun m ↦ oka_weil hKc hKpoly hU hKU hf (by positivity)
  choose q hq using hstep
  refine ⟨q, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨M, fun m hm z hz ↦ ?_⟩
  rw [dist_eq_norm]
  refine (hq m z hz).trans_le ?_
  have hm' : (M + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
  have hinv : (m + 1 : ℝ)⁻¹ ≤ (M + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hm'
  rw [one_div] at hM
  exact hinv.trans hM.le

/-- Evaluation homomorphism of multivariate polynomials into `C(K, ℂ)`. -/
private def polyEvalToContinuousMap {ι : Type*} (K : Set (ι → ℂ)) :
    MvPolynomial ι ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun P := ⟨fun z ↦ eval z.val P, (MvPolynomial.continuous_eval P).comp continuous_subtype_val⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

/-- The `ℂ`-subalgebra of `C(K, ℂ)` consisting of restrictions of multivariate polynomials on
`ι → ℂ` to `K`. -/
def polyRestrictionSubalgebra (ι : Type*) (K : Set (ι → ℂ)) :
    Subalgebra ℂ C(K, ℂ) :=
  (polyEvalToContinuousMap K).range

/-- Membership characterization for `polyRestrictionSubalgebra`. -/
theorem mem_polyRestrictionSubalgebra_iff {ι : Type*} {K : Set (ι → ℂ)} {g : C(K, ℂ)} :
    g ∈ polyRestrictionSubalgebra ι K ↔ ∃ P : MvPolynomial ι ℂ, ∀ z : K, g z = eval z.val P := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, fun _ ↦ rfl⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, by ext z; exact (hP z).symm⟩

/-- **Closure form of the Oka--Weil theorem**: if `K ⊆ ι → ℂ` (`ι` finite) is compact and
polynomially convex and `f` is holomorphic on an open neighborhood `U ⊇ K`, then the restriction
`f|_K : C(K, ℂ)` belongs to the closure of `polyRestrictionSubalgebra ι K` in `C(K, ℂ)`. -/
theorem oka_weil_mem_closure {ι : Type*} [Finite ι] {K U : Set (ι → ℂ)}
    (hKc : IsCompact K) (hKpoly : TauCeti.IsPolynomiallyConvex K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    (⟨fun z : K ↦ f z.val, (hf.continuousOn.mono hKU).comp_continuous continuous_subtype_val
      fun z ↦ z.property⟩ : C(K, ℂ)) ∈
      closure (polyRestrictionSubalgebra ι K : Set C(K, ℂ)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨q, hq⟩ := oka_weil_tendstoUniformlyOn hKc hKpoly hU hKU hf
  let fK : C(K, ℂ) := ⟨fun z : K ↦ f z.val,
    (hf.continuousOn.mono hKU).comp_continuous continuous_subtype_val fun z ↦ z.property⟩
  have htend : Tendsto (fun m ↦ polyEvalToContinuousMap K (q m)) atTop (𝓝 fK) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    rw [Metric.tendstoUniformly_iff]
    rw [Metric.tendstoUniformlyOn_iff] at hq
    intro ε hε
    filter_upwards [hq ε hε] with m hm x
    exact hm x.val x.property
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun m ↦ ⟨q m, rfl⟩)

/-- **Uniform-algebra topological-closure form of the Oka--Weil theorem**: when `[CompactSpace K]`,
`f|_K` lies in `(polyRestrictionSubalgebra ι K).topologicalClosure`. -/
theorem oka_weil_mem_topologicalClosure {ι : Type*} [Finite ι] {K U : Set (ι → ℂ)}
    [CompactSpace K] (hKpoly : TauCeti.IsPolynomiallyConvex K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    (⟨fun z : K ↦ f z.val, (hf.continuousOn.mono hKU).comp_continuous continuous_subtype_val
      fun z ↦ z.property⟩ : C(K, ℂ)) ∈
      (polyRestrictionSubalgebra ι K).topologicalClosure :=
  oka_weil_mem_closure (isCompact_iff_compactSpace.mpr ‹_›) hKpoly hU hKU hf

/-- **Runge approximation on polynomially convex domains**: if `Ω ⊆ ι → ℂ` (`ι` finite) is an
open set satisfying `TauCeti.polynomialHull K ⊆ Ω` for every compact `K ⊆ Ω`, then every
holomorphic function `f` on `Ω` can be approximated uniformly on any compact `K ⊆ Ω` by
multivariate polynomials. -/
theorem oka_weil_runge {ι : Type*} [Finite ι] {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hpoly : ∀ ⦃K : Set (ι → ℂ)⦄, K ⊆ Ω → IsCompact K → TauCeti.polynomialHull K ⊆ Ω)
    {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {K : Set (ι → ℂ)} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial ι ℂ, ∀ z ∈ K, ‖f z - eval z q‖ < ε := by
  let Khat : Set (ι → ℂ) := TauCeti.polynomialHull K
  have hKhat_cpct : IsCompact Khat := Complex.isCompact_polynomialHull hKc
  have hKhat_poly : TauCeti.IsPolynomiallyConvex Khat :=
    TauCeti.isPolynomiallyConvex_polynomialHull K
  have hKhat_sub : Khat ⊆ Ω := hpoly hKΩ hKc
  obtain ⟨q, hq⟩ := oka_weil hKhat_cpct hKhat_poly hΩ hKhat_sub hf hε
  exact ⟨q, fun z hz ↦ hq z (TauCeti.subset_polynomialHull K hz)⟩

/-- **Positive non-vacuity check for Oka--Weil**: for `n ≥ 1`, the closed unit polydisc
`closedBall (0 : Fin n → ℂ) 1` is nonempty, compact, and polynomially convex, and
`z ↦ Complex.exp (z 0)` on `ball (0 : Fin n → ℂ) 2` is uniformly approximable on
`closedBall (0 : Fin n → ℂ) 1` by multivariate polynomials. -/
theorem closedUnitBall_isPolynomiallyConvex_exp_approx {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    (closedBall (0 : Fin n → ℂ) 1).Nonempty ∧
    IsCompact (closedBall (0 : Fin n → ℂ) 1) ∧
    TauCeti.IsPolynomiallyConvex (closedBall (0 : Fin n → ℂ) 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ q : MvPolynomial (Fin n) ℂ,
      ∀ z ∈ closedBall (0 : Fin n → ℂ) 1, ‖Complex.exp (z i₀) - eval z q‖ < ε := by
  intro i₀
  have hKc : IsCompact (closedBall (0 : Fin n → ℂ) 1) := isCompact_closedBall 0 1
  have hKpoly : TauCeti.IsPolynomiallyConvex (closedBall (0 : Fin n → ℂ) 1) :=
    TauCeti.isPolynomiallyConvex_closedBall 0 1
  refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, hKc, hKpoly, fun {ε} hε ↦ ?_⟩
  have hf : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ Complex.exp (z i₀))
      (ball (0 : Fin n → ℂ) 2) :=
    (Complex.differentiable_exp.comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i₀).differentiable).differentiableOn
  exact oka_weil hKc hKpoly isOpen_ball (closedBall_subset_ball one_lt_two) hf hε

/-- **Necessity of polynomial convexity (hull obstruction)**: for `n ≥ 1`, the unit circle slice
`K₀ = {z : Fin n → ℂ | ‖z i₀‖ = 1 ∧ ∀ j ≠ i₀, z j = 0}` is compact and contained in the open
set `U₀ = {z | z i₀ ≠ 0}` on which `z ↦ (z i₀)⁻¹` is holomorphic, yet `K₀` is not polynomially
convex (`0 ∈ TauCeti.polynomialHull K₀ \ K₀`). -/
theorem unitCircleSlice_not_isPolynomiallyConvex {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let K₀ : Set (Fin n → ℂ) := {z | ‖z i₀‖ = 1 ∧ ∀ j, j ≠ i₀ → z j = 0}
    let U₀ : Set (Fin n → ℂ) := {z | z i₀ ≠ 0}
    IsCompact K₀ ∧ IsOpen U₀ ∧ K₀ ⊆ U₀ ∧
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ (z i₀)⁻¹) U₀ ∧
    ¬ TauCeti.IsPolynomiallyConvex K₀ ∧
    (0 : Fin n → ℂ) ∈ TauCeti.polynomialHull K₀ \ K₀ := by
  intro i₀ K₀ U₀
  let φ : ℂ → (Fin n → ℂ) := fun ζ ↦ Pi.single i₀ ζ
  have hφ_cont : Continuous φ :=
    (LinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i₀).continuous_of_finiteDimensional
  have hK₀_eq : K₀ = φ '' sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨hz0, hzj⟩
      refine ⟨z i₀, mem_sphere_zero_iff_norm.mpr hz0, ?_⟩
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [φ]
      · simp [φ, Pi.single_eq_of_ne hj, hzj j hj]
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨by simpa [φ] using mem_sphere_zero_iff_norm.mp hζ, fun j hj ↦ ?_⟩
      simp [φ, Pi.single_eq_of_ne hj]
  have hK₀_cpct : IsCompact K₀ := by
    rw [hK₀_eq]
    exact (isCompact_sphere 0 1).image hφ_cont
  have hU₀_open : IsOpen U₀ := isOpen_ne.preimage (continuous_apply i₀)
  have hK₀_sub : K₀ ⊆ U₀ := fun z hz ↦ by
    have hnorm : ‖z i₀‖ = 1 := hz.1
    intro hzero
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hf₀_diff : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ (z i₀)⁻¹) U₀ := fun z hz ↦
    ((differentiableAt_inv hz).comp z
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ)
        i₀).differentiableAt).differentiableWithinAt
  have h0_mem : (0 : Fin n → ℂ) ∈ TauCeti.polynomialHull K₀ := by
    refine TauCeti.mem_polynomialHull_iff.mpr fun P c hc ↦ ?_
    let p : ℂ → ℂ := fun ζ ↦ eval (φ ζ) P
    have hp_diff : Differentiable ℂ p :=
      (eval_mvPolynomial_differentiable P).comp
        (LinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i₀).toContinuousLinearMap.differentiable
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) 1) isBounded_ball hp_diff.diffContOnCl (C := c)
      (fun ζ hζ ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
        exact hc (φ ζ) (hK₀_eq ▸ mem_image_of_mem φ hζ))
      (z := (0 : ℂ))
      (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_self zero_le_one)
    have hφ0 : φ 0 = 0 := by ext j; simp [φ]
    simpa only [p, hφ0] using hmax
  have h0_not : (0 : Fin n → ℂ) ∉ K₀ := fun h0 ↦ by
    have h1 := h0.1
    simp only [Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1
  have hnot_poly : ¬ TauCeti.IsPolynomiallyConvex K₀ := fun hpoly ↦
    h0_not ((TauCeti.isPolynomiallyConvex_iff.mp hpoly) h0_mem)
  exact ⟨hK₀_cpct, hU₀_open, hK₀_sub, hf₀_diff, hnot_poly, h0_mem, h0_not⟩

/-- **Necessity of polynomial convexity (uniform approximation obstruction)**: for `n ≥ 1`, on
`K₀ = {z : Fin n → ℂ | ‖z i₀‖ = 1 ∧ ∀ j ≠ i₀, z j = 0}`, every multivariate polynomial
`q : MvPolynomial (Fin n) ℂ` satisfies `1 ≤ sSup ((fun z ↦ ‖(z i₀)⁻¹ - eval z q‖) '' K₀)`
(witnessed by an explicit point `z ∈ K₀` with `1 ≤ ‖(z i₀)⁻¹ - eval z q‖`). -/
theorem one_le_sup_inv_sub_eval_unitCircleSlice {n : ℕ} (hn : 1 ≤ n)
    (q : MvPolynomial (Fin n) ℂ) :
    let i₀ : Fin n := ⟨0, hn⟩
    let K₀ : Set (Fin n → ℂ) := {z | ‖z i₀‖ = 1 ∧ ∀ j, j ≠ i₀ → z j = 0}
    (∃ z ∈ K₀, 1 ≤ ‖(z i₀)⁻¹ - eval z q‖) ∧
      1 ≤ sSup ((fun z ↦ ‖(z i₀)⁻¹ - eval z q‖) '' K₀) := by
  intro i₀ K₀
  obtain ⟨hK₀_cpct, hU₀_open, hK₀_sub, hf₀_diff, _⟩ := unitCircleSlice_not_isPolynomiallyConvex hn
  let φ : ℂ → (Fin n → ℂ) := fun ζ ↦ Pi.single i₀ ζ
  have hK₀_ne : K₀.Nonempty := ⟨φ 1, by
    refine ⟨by simp [φ], fun j hj ↦ by simp [φ, Pi.single_eq_of_ne hj]⟩⟩
  have hcont : ContinuousOn (fun z : Fin n → ℂ ↦ ‖(z i₀)⁻¹ - eval z q‖) K₀ :=
    (hf₀_diff.continuousOn.mono hK₀_sub).sub
      (MvPolynomial.continuous_eval q).continuousOn |>.norm
  obtain ⟨zmax, hzmax_mem, hzmax_max⟩ := hK₀_cpct.exists_isMaxOn hK₀_ne hcont
  let M : ℝ := ‖(zmax i₀)⁻¹ - eval zmax q‖
  let Q : ℂ → ℂ := fun ζ ↦ 1 - ζ * eval (φ ζ) q
  have hQ_diff : Differentiable ℂ Q :=
    (differentiable_const 1).sub
      (differentiable_id.mul ((eval_mvPolynomial_differentiable q).comp
        (LinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i₀).toContinuousLinearMap.differentiable))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) 1) isBounded_ball hQ_diff.diffContOnCl (C := M)
    (fun ζ hζ ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
      have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm
      have hφζ_mem : φ ζ ∈ K₀ :=
        ⟨by simpa [φ] using hζ_norm, fun j hj ↦ by simp [φ, Pi.single_eq_of_ne hj]⟩
      have hQ_eq : Q ζ = ζ * ((φ ζ i₀)⁻¹ - eval (φ ζ) q) := by
        simp only [Q, φ, Pi.single_eq_same]
        rw [mul_sub, mul_inv_cancel₀ hζ_ne]
      rw [hQ_eq, norm_mul, hζ_norm, one_mul]
      exact hzmax_max hφζ_mem)
    (z := (0 : ℂ)) (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_self zero_le_one)
  have hQ0 : ‖Q 0‖ = 1 := by simp [Q]
  rw [hQ0] at hmax
  refine ⟨⟨zmax, hzmax_mem, hmax⟩, ?_⟩
  have hbdd : BddAbove ((fun z ↦ ‖(z i₀)⁻¹ - eval z q‖) '' K₀) :=
    (hK₀_cpct.image_of_continuousOn hcont).bddAbove
  exact hmax.trans (le_csSup hbdd (mem_image_of_mem _ hzmax_mem))

end OkaWeilMain

end PaperLib.SeveralComplexVariables
