/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Moduli.PrestableStrata
public import PaperLib.AlgebraicGeometry.Toric.PiecewisePolyLogChow.ComplexPiecewisePolynomial
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.Toric.PiecewisePolynomial
import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine

/-!
# Brion–Courant Stanley–Reisner Isomorphism, Logarithmic Chow Rings, and Tautological Bidegrees

On every regular finite fan `Φ`, this module establishes the Brion–Courant Stanley–Reisner
isomorphism `brionCourantSmoothFanStanleyReisnerIso : StanleyReisnerRing ℤ (fanFaceComplex Φ) ≃+*
StrictPiecewisePolynomial Φ` sending Stanley–Reisner coordinate generators to Courant ray-indicator
generators and preserving polynomial degree.

Over subdivision posets, it constructs the filtered colimit logarithmic Chow rings
`LogarithmicChowRing Φ` and `ComplexLogarithmicChowRing K` with injective stage pullback embeddings,
proves first Chern additivity `strictPiecewiseLinear_firstChern_additivity` on `SupportFunction Φ`,
and endows the decorated logarithmic tautological space `LogTautologicalSpace g n K` with its
internal bidegree `(edgeCount, polyDegree)` direct-sum decomposition (for `[Finite J]`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Toric.fanFaceComplex`: simplicial face complex of a finite fan `Φ`
  on its ray set `Φ.Ray`.
* `PaperLib.AlgebraicGeometry.Toric.brionCourantRingHom`,
  `PaperLib.AlgebraicGeometry.Toric.brionCourantSmoothFanStanleyReisnerIso`: Brion–Courant
  evaluation homomorphism and Stanley–Reisner ring isomorphism on regular fans.
* `PaperLib.AlgebraicGeometry.Toric.fanSubdivisionPullbackHom`,
  `PaperLib.AlgebraicGeometry.Toric.LogarithmicChowRing`,
  `PaperLib.AlgebraicGeometry.Toric.logarithmicChowColimitPullbackRingHom`,
  `PaperLib.AlgebraicGeometry.Toric.logarithmicChowBaseHom`,
  `PaperLib.AlgebraicGeometry.Toric.strictPiecewiseLinearFirstChernHom`,
  `PaperLib.AlgebraicGeometry.Toric.ComplexLogarithmicChowRing`,
  `PaperLib.AlgebraicGeometry.Toric.complexLogarithmicChowPullbackRingHom`: logarithmic Chow
  colimits and strict piecewise-linear first Chern map.
* `PaperLib.AlgebraicGeometry.Toric.LogTautologicalSpace`,
  `PaperLib.AlgebraicGeometry.Toric.logTautologicalPure`,
  `PaperLib.AlgebraicGeometry.Toric.logTautologicalEvalPairing`,
  `PaperLib.AlgebraicGeometry.Toric.logTautologicalBidegree`: decorated logarithmic tautological
  space, evaluation pairing, and bidegree submodules.

## Main results

* `PaperLib.AlgebraicGeometry.Toric.ker_brionCourantRingHom`,
  `PaperLib.AlgebraicGeometry.Toric.brionCourantRingHom_surjective`,
  `PaperLib.AlgebraicGeometry.Toric.brionCourantSmoothFanStanleyReisnerIso_homogeneous`: kernel,
  surjectivity, and degree preservation for the Brion–Courant isomorphism.
* `PaperLib.AlgebraicGeometry.Toric.logarithmicChowColimitPullbackRingHom_injective`,
  `PaperLib.AlgebraicGeometry.Toric.logarithmicChowBaseHom_injective`,
  `PaperLib.AlgebraicGeometry.Toric.strictPiecewiseLinear_firstChern_additivity`,
  `PaperLib.AlgebraicGeometry.Toric.strictPiecewiseLinearFirstChernHom_injective`,
  `PaperLib.AlgebraicGeometry.Toric.complexLogarithmicChowPullbackRingHom_injective`: injectivity
  of logarithmic Chow embeddings and additivity of first Chern classes.
* `PaperLib.AlgebraicGeometry.Toric.isInternal_logTautologicalBidegree`: internal direct-sum
  decomposition of `LogTautologicalSpace g n K` by bidegree `(edgeCount, polyDegree)`.

## References

* [W. Bruns and J. Herzog, *Cohen–Macaulay rings*][brunsHerzog1998] (1998), Cambridge Studies in
  Advanced Mathematics 39, Ch. 5, ISBN 0-521-56674-6.
* W. Fulton, *Introduction to Toric Varieties* (1993), Annals of Mathematics Studies 131,
  §§3.3–3.4, ISBN 0-691-00049-2.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties* (2011), Graduate Studies in
  Mathematics 124, Ch. 12, ISBN 978-0-8218-4819-7.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics 211,
  Ch. XVI, ISBN 978-0-387-95385-4.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.LogChowDoubleRamif CategoryTheory TauCeti.Toric

namespace PaperLib.AlgebraicGeometry.Toric

universe u v w

/-! ### 1. Brion–Courant Stanley–Reisner isomorphism on regular fans -/

section BrionCourant

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The simplicial face complex of a finite fan `Φ` on its ray set `Φ.Ray`. -/
def fanFaceComplex (Φ : Fan i) : LowerSet (Set Φ.Ray) where
  carrier := {S : Set Φ.Ray | ∃ σ : Φ.cones, ∀ ρ ∈ S, ρ.toCone ≤ σ}
  lower' := fun _ _ hTS ⟨σ, hσ⟩ ↦ ⟨σ, fun ρ hρ ↦ hσ ρ (hTS hρ)⟩

/-- Membership in `fanFaceComplex Φ` holds iff all rays in `S` lie in a common cone of `Φ`. -/
@[grind =] theorem mem_fanFaceComplex_iff (Φ : Fan i) {S : Set Φ.Ray} :
    S ∈ fanFaceComplex Φ ↔ ∃ σ : Φ.cones, ∀ ρ ∈ S, ρ.toCone ≤ σ := Iff.rfl

/-- Ring homomorphism `ℤ[x_ρ : ρ ∈ Φ.Ray] →+* StrictPiecewisePolynomial Φ` sending `X ρ` to the
Courant ray-indicator generator `Φ.courantPiecewisePoly hΦ ρ`. -/
noncomputable def brionCourantRingHom (Φ : Fan i) (hΦ : Φ.IsRegular) :
    MvPolynomial Φ.Ray ℤ →+* Fan.StrictPiecewisePolynomial Φ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Fan.StrictPiecewisePolynomial Φ))
    (Φ.courantPiecewisePoly hΦ)

/-- Evaluation of `brionCourantRingHom` on a variable `MvPolynomial.X ρ`. -/
@[simp, grind =] theorem brionCourantRingHom_X (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    brionCourantRingHom Φ hΦ (MvPolynomial.X ρ) = Φ.courantPiecewisePoly hΦ ρ := by
  rw [brionCourantRingHom, MvPolynomial.eval₂Hom_X']

private lemma squarefreeMonomial_eq_prod {R : Type*} [CommSemiring R] {ι : Type*}
    (S : Finset ι) : MvPolynomial.squarefreeMonomial R S = ∏ a ∈ S, MvPolynomial.X a := by
  classical
  rw [MvPolynomial.squarefreeMonomial_eq_monomial]
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm]

private lemma strictPP_finset_prod_apply {Φ : Fan i} {ι : Type*} (s : Finset ι)
    (F : ι → Fan.StrictPiecewisePolynomial Φ) (y : Φ.support) :
    (∏ a ∈ s, F a) y = ∏ a ∈ s, F a y :=
  map_prod ({ toFun := fun g : Fan.StrictPiecewisePolynomial Φ ↦ g y
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl } : Fan.StrictPiecewisePolynomial Φ →+* ℝ) F s

private lemma strictPP_finset_sum_apply {Φ : Fan i} {ι : Type*} (s : Finset ι)
    (F : ι → Fan.StrictPiecewisePolynomial Φ) (y : Φ.support) :
    (∑ a ∈ s, F a) y = ∑ a ∈ s, F a y :=
  map_sum ({ toFun := fun g : Fan.StrictPiecewisePolynomial Φ ↦ g y
             map_zero' := rfl
             map_add' := fun _ _ ↦ rfl } : Fan.StrictPiecewisePolynomial Φ →+ ℝ) F s

private lemma sum_smul_rayGenerator_mem (Φ : Fan i) [Fintype Φ.Ray] (σ : Φ.cones)
    [DecidablePred (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
    (t : {ρ : Φ.Ray // ρ.toCone ≤ σ} → ℝ) (ht : ∀ ρ, 0 ≤ t ρ) :
    (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, t ρ • i (Φ.rayGenerator ρ.1)) ∈ σ.1 :=
  Submodule.sum_mem σ.1 fun ρ _ ↦ σ.1.smul_mem (ht ρ) (Φ.rayGenerator_mem_of_le ρ.2)

private lemma courant_apply_sum_smul (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsRegular)
    (σ : Φ.cones) [DecidablePred (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
    (t : {ρ : Φ.Ray // ρ.toCone ≤ σ} → ℝ) (ht : ∀ ρ, 0 ≤ t ρ) (ν : Φ.Ray) :
    let x := ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, t ρ • i (Φ.rayGenerator ρ.1)
    Φ.courantPiecewisePoly hΦ ν
        ⟨x, Φ.subset_support σ.2 (sum_smul_rayGenerator_mem Φ σ t ht)⟩ =
      if h : ν.toCone ≤ σ then t ⟨ν, h⟩ else 0 := by
  classical
  intro x
  have hx := sum_smul_rayGenerator_mem Φ σ t ht
  split_ifs with hν
  · obtain ⟨l, hl⟩ := (Φ.courantSupportFunction hΦ ν).exists_character σ.1 σ.2
    have hval : Φ.courantPiecewisePoly hΦ ν ⟨x, Φ.subset_support σ.2 hx⟩ =
        Φ.lattice.realCharacter l x := by
      rw [Fan.courantPiecewisePoly_apply, ← Fan.SupportFunction.toFun_eq_coe]
      exact hl x hx
    rw [hval, map_sum]
    calc
      ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, Φ.lattice.realCharacter l (t ρ • i (Φ.rayGenerator ρ.1))
          = ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ},
              t ρ * Φ.courantPiecewisePoly hΦ ν
                ⟨i (Φ.rayGenerator ρ.1), Φ.rayGenerator_mem_support ρ.1⟩ := by
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [map_smul, smul_eq_mul, Fan.courantPiecewisePoly_apply,
              ← Fan.SupportFunction.toFun_eq_coe, hl _ (Φ.rayGenerator_mem_of_le ρ.2)]
      _ = ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, t ρ * (if ρ = ⟨ν, hν⟩ then 1 else 0) := by
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            by_cases hρν : ρ = ⟨ν, hν⟩
            · subst hρν
              rw [Φ.courantPiecewisePoly_apply_self hΦ ν, mul_one, ite_eq_left rfl, mul_one]
            · have hne : ρ.1 ≠ ν := fun h ↦ hρν (Subtype.ext h)
              rw [Φ.courantPiecewisePoly_apply_of_ne hΦ hne, mul_zero,
                ite_eq_right (fun h ↦ False.elim (hρν h)), mul_zero]
      _ = t ⟨ν, hν⟩ := by simp
  · exact Φ.courantPiecewisePoly_apply_eq_zero_of_not_le hΦ hν hx

private lemma brionCourant_apply_eval {Φ : Fan i} (hΦ : Φ.IsRegular)
    (P : MvPolynomial Φ.Ray ℤ) (y : Φ.support) :
    brionCourantRingHom Φ hΦ P y =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun ρ ↦ Φ.courantPiecewisePoly hΦ ρ y) P := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    rw [brionCourantRingHom, MvPolynomial.eval₂Hom_C, eq_intCast,
      Fan.StrictPiecewisePolynomial.intCast_apply, MvPolynomial.eval₂_C, eq_intCast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p ρ hp => simp [map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private lemma brionCourant_restrict_monomial {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (d : ι →₀ ℕ) (c : ℤ) :
    let π : MvPolynomial ι ℤ →+* MvPolynomial {a : ι // p a} ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun a ↦ if h : p a then MvPolynomial.X ⟨a, h⟩ else 0)
    π (MvPolynomial.monomial d c) =
      if ∀ a ∈ d.support, p a then
        MvPolynomial.monomial (d.comapDomain Subtype.val Subtype.coe_injective.injOn) c
      else 0 := by
  classical
  intro π
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  split_ifs with hall
  · let msub : {a : ι // p a} →₀ ℕ := d.comapDomain Subtype.val Subtype.coe_injective.injOn
    have hprod : (∏ a ∈ d.support, π (MvPolynomial.X a ^ d a)) = MvPolynomial.monomial msub 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
      refine Finset.prod_bij (fun a ha ↦ ⟨a, hall a ha⟩)
        (fun a ha ↦ by simpa [msub, Finsupp.mem_support_iff] using Finsupp.mem_support_iff.1 ha)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b hb ↦ ⟨b.1, by simpa [msub] using hb, Subtype.ext rfl⟩)
        fun a ha ↦ by
          have hpa : p a := hall a ha
          rw [map_pow]; simp only [π, MvPolynomial.eval₂Hom_X', msub, Finsupp.comapDomain_apply,
            hpa, ↓reduceDIte]
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  · push Not at hall; obtain ⟨a, ha, hna⟩ := hall
    have hzero : π (MvPolynomial.X a ^ d a) = 0 := by
      rw [map_pow]; simp only [π, MvPolynomial.eval₂Hom_X', hna, ↓reduceDIte]
      exact zero_pow (Finsupp.mem_support_iff.1 ha)
    rw [Finset.prod_eq_zero ha hzero, mul_zero]

private lemma stanleyReisnerIdeal_le_ker_brionCourant (Φ : Fan i) (hΦ : Φ.IsRegular) :
    MvPolynomial.stanleyReisnerIdeal ℤ (fanFaceComplex Φ) ≤
      RingHom.ker (brionCourantRingHom Φ hΦ) := by
  rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.span_le]
  rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]; ext ⟨x, hx⟩
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
  have hnot : ¬ ∀ ρ ∈ S, ρ.toCone ≤ (⟨σ, hσ⟩ : Φ.cones) := fun hall ↦
    hS ⟨⟨σ, hσ⟩, fun ρ hρ ↦ hall ρ hρ⟩
  push Not at hnot; obtain ⟨ρ₀, hρ₀, hnot_le⟩ := hnot
  rw [squarefreeMonomial_eq_prod, map_prod, strictPP_finset_prod_apply]
  refine Finset.prod_eq_zero hρ₀ ?_
  rw [brionCourantRingHom_X]
  exact Φ.courantPiecewisePoly_apply_eq_zero_of_not_le hΦ hnot_le hxσ

/-- The kernel of `brionCourantRingHom Φ hΦ` equals `stanleyReisnerIdeal ℤ (fanFaceComplex Φ)`. -/
theorem ker_brionCourantRingHom (Φ : Fan i) (hΦ : Φ.IsRegular) :
    RingHom.ker (brionCourantRingHom Φ hΦ) =
      MvPolynomial.stanleyReisnerIdeal ℤ (fanFaceComplex Φ) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  refine le_antisymm ?_ (stanleyReisnerIdeal_le_ker_brionCourant Φ hΦ)
  intro P hP; rw [RingHom.mem_ker] at hP
  let P' := MvPolynomial.faceTruncate ℤ (fanFaceComplex Φ) P
  have hsub_mem : P - P' ∈ MvPolynomial.stanleyReisnerIdeal ℤ (fanFaceComplex Φ) := by
    rw [← Submodule.restrictScalars_mem ℤ, ← MvPolynomial.ker_faceTruncate, LinearMap.mem_ker,
      map_sub, MvPolynomial.faceTruncate_faceTruncate, sub_self]
  have hsub_ker := stanleyReisnerIdeal_le_ker_brionCourant Φ hΦ hsub_mem
  have hP' : brionCourantRingHom Φ hΦ P' = 0 := by
    rw [RingHom.mem_ker, map_sub, hP, zero_sub, neg_eq_zero] at hsub_ker; exact hsub_ker
  rw [← Submodule.restrictScalars_mem ℤ, ← MvPolynomial.ker_faceTruncate, LinearMap.mem_ker]
  by_contra hnz
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hnz
  have hm_face : (m.support : Set Φ.Ray) ∈ fanFaceComplex Φ := by
    have hr : P' ∈ MvPolynomial.faceSupportedSubmodule ℤ (fanFaceComplex Φ) :=
      MvPolynomial.range_faceTruncate ℤ (fanFaceComplex Φ) ▸ ⟨P, rfl⟩
    exact (MvPolynomial.mem_faceSupportedSubmodule_iff ℤ).1 hr m hm
  obtain ⟨σ, hσ⟩ := (mem_fanFaceComplex_iff Φ).1 hm_face
  let Rσ := {ρ : Φ.Ray // ρ.toCone ≤ σ}
  let π : MvPolynomial Φ.Ray ℤ →+* MvPolynomial Rσ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun ρ ↦ if h : ρ.toCone ≤ σ then MvPolynomial.X ⟨ρ, h⟩ else 0)
  have hπ_zero : π P' = 0 := by
    apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    rw [map_zero]
    apply mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero; intro t ht
    rw [MvPolynomial.eval_map]
    let x := ∑ ρ : Rσ, t ρ • i (Φ.rayGenerator ρ.1)
    have hx := sum_smul_rayGenerator_mem Φ σ t ht
    have h0 := DFunLike.congr_fun hP' ⟨x, Φ.subset_support σ.2 hx⟩
    rw [brionCourant_apply_eval, Fan.StrictPiecewisePolynomial.zero_apply] at h0; rw [← h0]
    clear h0 hP' hP
    induction P' using MvPolynomial.induction_on with
    | C k =>
      simp only [π]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p ν hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, hp]; congr 1
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
      have hval := courant_apply_sum_smul Φ hΦ σ t ht ν
      dsimp only at hval; rw [hval]
      split_ifs with hν
      · simp
      · simp
  let mσ : Rσ →₀ ℕ := m.comapDomain Subtype.val Subtype.coe_injective.injOn
  have hcoeff : (π P').coeff mσ = P'.coeff m := by
    conv_lhs => rw [P'.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ d ∈ P'.support,
        (π (MvPolynomial.monomial d (P'.coeff d))).coeff mσ =
          if d = m then P'.coeff m else 0 := by
      intro d _
      rw [brionCourant_restrict_monomial (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
      by_cases hall : ∀ a ∈ d.support, a.toCone ≤ σ
      · rw [ite_eq_left hall]
        by_cases hdm : d = m
        · subst hdm; rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hdm, MvPolynomial.coeff_monomial, ite_eq_right]
          intro hcomap; apply hdm; ext ρ
          by_cases hρ : ρ.toCone ≤ σ
          · exact congrArg (fun f : Rσ →₀ ℕ ↦ f ⟨ρ, hρ⟩) hcomap
          · have h1 : d ρ = 0 := not_not.1 fun h0 ↦ hρ (hall ρ (Finsupp.mem_support_iff.2 h0))
            have h2 : m ρ = 0 := not_not.1 fun h0 ↦ hρ (hσ ρ (Finsupp.mem_support_iff.2 h0))
            exact h1.trans h2.symm
      · rw [ite_eq_right hall, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hdm : d = m
        · subst hdm; exact absurd hσ hall
        · rw [ite_eq_right hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hm]
  rw [hπ_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact MvPolynomial.mem_support_iff.1 hm hcoeff.symm

private lemma brionCourant_subst_eq_on_cone (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsRegular)
    (σ : Φ.cones) [DecidablePred (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
    (P : MvPolynomial (N →+ ℤ) ℤ) :
    let Rσ := {ρ : Φ.Ray // ρ.toCone ≤ σ}
    let subst : MvPolynomial (N →+ ℤ) ℤ →+* MvPolynomial Rσ ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun m ↦ ∑ ρ : Rσ, MvPolynomial.C (m (Φ.rayGenerator ρ.1)) * MvPolynomial.X ρ)
    ∀ (x : V) (hx : x ∈ σ.1),
      brionCourantRingHom Φ hΦ (MvPolynomial.rename Subtype.val (subst P))
        ⟨x, Φ.subset_support σ.2 hx⟩ = evalCharacterPoly Φ.lattice P x := by
  classical
  intro Rσ subst x hx
  have hlin : ∀ (m : N →+ ℤ),
      (∑ ρ : Rσ, (m (Φ.rayGenerator ρ.1) : ℝ) *
        Φ.courantPiecewisePoly hΦ ρ.1 ⟨x, Φ.subset_support σ.2 hx⟩) =
        Φ.lattice.realCharacter m x := by
    intro m
    choose l hl using fun ρ : Rσ ↦ (Φ.courantSupportFunction hΦ ρ.1).exists_character σ.1 σ.2
    let L : N →+ ℤ := ∑ ρ : Rσ, m (Φ.rayGenerator ρ.1) • l ρ
    have hL_x : Φ.lattice.realCharacter L x =
        ∑ ρ : Rσ, (m (Φ.rayGenerator ρ.1) : ℝ) *
          Φ.courantPiecewisePoly hΦ ρ.1 ⟨x, Φ.subset_support σ.2 hx⟩ := by
      simp only [L, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Fan.courantPiecewisePoly_apply, ← Fan.SupportFunction.toFun_eq_coe, hl ρ x hx]
    have hx_hull : x ∈ PointedCone.hull ℝ
        ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ σ}) := by
      rwa [Φ.hull_rayGenerator_eq_cone σ]
    have hker : ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ σ}) ⊆
        LinearMap.ker (Φ.lattice.realCharacter L - Φ.lattice.realCharacter m) := by
      rintro _ ⟨ν, hν, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      simp only [L, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
      have hstep : ∀ ρ : Rσ, (m (Φ.rayGenerator ρ.1) : ℝ) *
          Φ.lattice.realCharacter (l ρ) (i (Φ.rayGenerator ν)) =
          if ρ = ⟨ν, hν⟩ then (m (Φ.rayGenerator ν) : ℝ) else 0 := fun ρ ↦ by
        rw [← hl ρ _ (Φ.rayGenerator_mem_of_le hν)]
        by_cases hρν : ρ = ⟨ν, hν⟩
        · subst hρν
          rw [Fan.SupportFunction.toFun_eq_coe, ← Fan.courantPiecewisePoly_apply,
            Φ.courantPiecewisePoly_apply_self hΦ ν, mul_one, ite_eq_left rfl]
        · have hne : ρ.1 ≠ ν := fun h ↦ hρν (Subtype.ext h)
          rw [Fan.SupportFunction.toFun_eq_coe, ← Fan.courantPiecewisePoly_apply,
            Φ.courantPiecewisePoly_apply_of_ne hΦ hne.symm, mul_zero,
            ite_eq_right (fun h ↦ False.elim (hρν h))]
      calc
        ∑ ρ : Rσ, (m (Φ.rayGenerator ρ.1) : ℝ) *
            Φ.lattice.realCharacter (l ρ) (i (Φ.rayGenerator ν))
            = ∑ ρ : Rσ, if ρ = ⟨ν, hν⟩ then (m (Φ.rayGenerator ν) : ℝ) else 0 :=
              Finset.sum_congr rfl fun ρ _ ↦ hstep ρ
        _ = (m (Φ.rayGenerator ν) : ℝ) := by simp
        _ = Φ.lattice.realCharacter m (i (Φ.rayGenerator ν)) :=
          (Φ.lattice.realCharacter_apply m _).symm
    exact hL_x.symm.trans
      (sub_eq_zero.1 (Submodule.span_le.2 hker (PointedCone.hull_le_span ℝ _ hx_hull)))
  induction P using MvPolynomial.induction_on with
  | C k =>
    simp only [subst, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C, brionCourantRingHom,
      evalCharacterPoly_C]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, map_mul, Fan.StrictPiecewisePolynomial.mul_apply, map_mul,
      Pi.mul_apply, hp, evalCharacterPoly_X, ← hlin m]
    congr 1
    simp only [subst, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
      MvPolynomial.rename_C, MvPolynomial.rename_X]
    rw [strictPP_finset_sum_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Fan.StrictPiecewisePolynomial.mul_apply, brionCourantRingHom_X,
      brionCourantRingHom, MvPolynomial.eval₂Hom_C, eq_intCast,
      Fan.StrictPiecewisePolynomial.intCast_apply]

private lemma brionCourant_zeroAt_vanish (Φ : Fan i) (σ : Φ.cones)
    (Qσ : MvPolynomial {ρ : Φ.Ray // ρ.toCone ≤ σ} ℤ) (ρ₀ : {ρ : Φ.Ray // ρ.toCone ≤ σ})
    (hzero : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ} ↦ if ρ = ρ₀ then 0 else MvPolynomial.X ρ) Qσ = 0) :
    ∀ d ∈ Qσ.support, d ρ₀ ≠ 0 := by
  classical
  let Rσ := {ρ : Φ.Ray // ρ.toCone ≤ σ}
  let zmap : MvPolynomial Rσ ℤ →+* MvPolynomial Rσ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun ρ : Rσ ↦ if ρ = ρ₀ then 0 else MvPolynomial.X ρ)
  intro d hd hd0
  have hcoeff : (zmap Qσ).coeff d = Qσ.coeff d := by
    conv_lhs => rw [Qσ.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ m ∈ Qσ.support,
        (zmap (MvPolynomial.monomial m (Qσ.coeff m))).coeff d =
          if m = d then Qσ.coeff d else 0 := by
      intro m _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
      by_cases hm0 : m ρ₀ = 0
      · have hprod : (∏ ρ ∈ m.support, zmap (MvPolynomial.X ρ ^ m ρ)) =
            MvPolynomial.monomial m 1 := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
          refine Finset.prod_congr rfl fun ρ hρ ↦ ?_
          have hne : ρ ≠ ρ₀ := fun h ↦ by subst h; exact Finsupp.mem_support_iff.1 hρ hm0
          rw [map_pow]; simp [zmap, hne]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        split_ifs with hmd
        · subst hmd; rfl
        · rfl
      · have hm_supp : ρ₀ ∈ m.support := Finsupp.mem_support_iff.2 hm0
        have hz : zmap (MvPolynomial.X ρ₀ ^ m ρ₀) = 0 := by
          rw [map_pow]; simp [zmap, zero_pow hm0]
        rw [Finset.prod_eq_zero hm_supp hz, mul_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
        exact (ite_eq_right fun h : m = d ↦ False.elim (hm0 (h ▸ hd0))).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hd]
  change zmap Qσ = 0 at hzero
  rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact MvPolynomial.mem_support_iff.1 hd hcoeff.symm

/-- `brionCourantRingHom Φ hΦ` is surjective for every regular finite fan `Φ`. -/
theorem brionCourantRingHom_surjective (Φ : Fan i) (hΦ : Φ.IsRegular) :
    Function.Surjective (brionCourantRingHom Φ hΦ) := by
  classical
  intro g
  by_cases hcones : Φ.cones = ∅
  · refine ⟨0, Fan.StrictPiecewisePolynomial.ext fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨σ, hσ, _⟩ := Φ.mem_support.1 hx; rw [hcones] at hσ; exact hσ.elim
  · let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
    let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
    let rayFin : Φ.cones → Finset Φ.Ray := fun σ ↦ Finset.univ.filter fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ
    have hray_lt : ∀ {τ σ : Φ.cones}, τ ≤ σ → τ ≠ σ → (rayFin τ).card < (rayFin σ).card := by
      intro τ σ hτσ hne
      refine Finset.card_lt_card ⟨fun ρ hρ ↦ ?_, fun hsub ↦ hne (le_antisymm hτσ ?_)⟩
      · simp only [rayFin, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢; exact hρ.trans hτσ
      · rw [Φ.le_iff_forall_ray_le]; intro ρ hρ
        have hmem : ρ ∈ rayFin τ := hsub (by simp [rayFin, hρ])
        simpa [rayFin] using hmem
    have hstep : ∀ (k : ℕ) (S : Finset Φ.cones) (Q : MvPolynomial Φ.Ray ℤ),
        (Finset.univ \ S).card = k →
        (∀ υ ∈ S, ∀ τ : Φ.cones, τ ≤ υ → τ ∈ S) →
        (∀ υ ∈ S, ∀ (x : V) (hx : x ∈ υ.1),
          brionCourantRingHom Φ hΦ Q ⟨x, Φ.subset_support υ.2 hx⟩ =
            g ⟨x, Φ.subset_support υ.2 hx⟩) →
        ∃ Q' : MvPolynomial Φ.Ray ℤ, brionCourantRingHom Φ hΦ Q' = g := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro S Q hk hdown hagree
        by_cases hk0 : k = 0
        · subst hk0
          have hSuniv : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun σ ↦ by
            by_contra hns
            have hmem : σ ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hns⟩
            have hpos := Finset.card_pos.2 ⟨σ, hmem⟩; omega
          refine ⟨Q, Fan.StrictPiecewisePolynomial.ext fun ⟨x, hx⟩ ↦ ?_⟩
          obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
          exact hagree ⟨σ, hσ⟩ (hSuniv ▸ Finset.mem_univ _) x hxσ
        · have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.1 (hk ▸ Nat.pos_of_ne_zero hk0)
          obtain ⟨σ, hσ_mem, hσ_min⟩ := Finset.exists_min_image (Finset.univ \ S)
            (fun υ ↦ (rayFin υ).card) hne
          have hσS : σ ∉ S := (Finset.mem_sdiff.1 hσ_mem).2
          have hproper : ∀ τ : Φ.cones, τ ≤ σ → τ ≠ σ → τ ∈ S := fun τ hτσ hne' ↦ by
            by_contra hτS
            have hle := hσ_min τ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hτS⟩)
            have hlt := hray_lt hτσ hne'; omega
          let hdiff := g - brionCourantRingHom Φ hΦ Q
          obtain ⟨P, hP⟩ := hdiff.exists_poly σ.1 σ.2
          have hP' : ∀ (x : V) (hx : x ∈ σ.1),
              hdiff ⟨x, Φ.subset_support σ.2 hx⟩ = evalCharacterPoly Φ.lattice P x :=
            fun x hx ↦ hP x hx
          obtain ⟨δQ, hδσ, hδS⟩ : ∃ δQ : MvPolynomial Φ.Ray ℤ,
              (∀ (x : V) (hx : x ∈ σ.1),
                brionCourantRingHom Φ hΦ δQ ⟨x, Φ.subset_support σ.2 hx⟩ =
                  hdiff ⟨x, Φ.subset_support σ.2 hx⟩) ∧
              (∀ υ ∈ S, ∀ (x : V) (hx : x ∈ υ.1),
                brionCourantRingHom Φ hΦ δQ ⟨x, Φ.subset_support υ.2 hx⟩ = 0) := by
            by_cases hbot : σ.1 = ⊥
            · have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun υ hυS ↦ by
                have hbot_le : σ ≤ υ := by
                  change σ.1 ≤ υ.1; rw [hbot]; exact bot_le
                exact hσS (hdown υ hυS σ hbot_le)
              refine ⟨MvPolynomial.C P.constantCoeff, fun x hx ↦ ?_, fun υ hυS ↦ by
                rw [hS_empty] at hυS; simp at hυS⟩
              have hx0 : x = 0 := by
                have hmem : x ∈ (⊥ : PointedCone ℝ V) := hbot ▸ hx
                rwa [Submodule.mem_bot] at hmem
              subst hx0
              rw [hP' 0 hx, brionCourant_apply_eval, MvPolynomial.eval₂_C, eq_intCast]
              rw [evalCharacterPoly_apply]
              clear hP' hP
              induction P using MvPolynomial.induction_on with
              | C k => simp
              | add p q hp hq => rw [map_add, Int.cast_add, MvPolynomial.eval₂_add, hp, hq]
              | mul_X p m hp =>
                rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, Int.cast_zero,
                  MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_zero, mul_zero]
            · let Rσ := {ρ : Φ.Ray // ρ.toCone ≤ σ}
              let subst : MvPolynomial (N →+ ℤ) ℤ →+* MvPolynomial Rσ ℤ :=
                MvPolynomial.eval₂Hom MvPolynomial.C
                  (fun m ↦ ∑ ρ : Rσ, MvPolynomial.C (m (Φ.rayGenerator ρ.1)) * MvPolynomial.X ρ)
              let Qσ := subst P
              refine ⟨MvPolynomial.rename Subtype.val Qσ, fun x hx ↦ ?_, fun υ hυS x hx ↦ ?_⟩
              · rw [brionCourant_subst_eq_on_cone Φ hΦ σ P x hx, hP' x hx]
              · have hnot_le : ¬ σ ≤ υ := fun hσυ ↦ hσS (hdown υ hυS σ hσυ)
                rw [Φ.le_iff_forall_ray_le] at hnot_le
                push Not at hnot_le; obtain ⟨ρ₀, hρ₀σ, hρ₀υ⟩ := hnot_le
                have hzero : MvPolynomial.eval₂Hom MvPolynomial.C
                    (fun ρ : Rσ ↦ if ρ = ⟨ρ₀, hρ₀σ⟩ then 0 else MvPolynomial.X ρ) Qσ = 0 := by
                  apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
                  rw [map_zero]
                  apply mvPolynomial_eq_zero_of_forall_nonneg_eval_eq_zero; intro t ht
                  rw [MvPolynomial.eval_map]
                  obtain ⟨τ₀, hτ₀σ, hτ₀_rays⟩ := Φ.exists_cone_rays_eq
                    ((Φ.isRegular_iff.1 hΦ σ.1 σ.2).isSimplicial Φ.lattice)
                    (S := {ν : Φ.Ray | ν.toCone ≤ σ ∧ ν ≠ ρ₀}) fun ν hν ↦ hν.1
                  have hτ₀_ne : τ₀ ≠ σ := fun h ↦ by
                    have := (hτ₀_rays ρ₀).1 (h ▸ hρ₀σ); exact this.2 rfl
                  have hτ₀S : τ₀ ∈ S := hproper τ₀ hτ₀σ hτ₀_ne
                  let t' : Rσ → ℝ := fun ρ ↦ if ρ = ⟨ρ₀, hρ₀σ⟩ then 0 else t ρ
                  have ht' : ∀ ρ : Rσ, 0 ≤ t' ρ := fun ρ ↦ by
                    dsimp only [t']; split_ifs <;> [exact le_rfl; exact ht ρ]
                  let x' := ∑ ρ : Rσ, t' ρ • i (Φ.rayGenerator ρ.1)
                  have hx'τ : x' ∈ τ₀.1 := by
                    refine Submodule.sum_mem τ₀.1 fun ρ _ ↦ ?_
                    dsimp only [t']; split_ifs with hρ
                    · rw [zero_smul]; exact zero_mem _
                    · have hne' : ρ.1 ≠ ρ₀ := fun h ↦ hρ (Subtype.ext h)
                      exact τ₀.1.smul_mem (ht ρ)
                        (Φ.rayGenerator_mem_of_le ((hτ₀_rays ρ.1).2 ⟨ρ.2, hne'⟩))
                  have hx'σ : x' ∈ σ.1 := hτ₀σ hx'τ
                  have hdiff0 : hdiff ⟨x', Φ.subset_support τ₀.2 hx'τ⟩ = 0 := by
                    simp [hdiff, hagree τ₀ hτ₀S x' hx'τ]
                  have hQσ_x' : brionCourantRingHom Φ hΦ (MvPolynomial.rename Subtype.val Qσ)
                      ⟨x', Φ.subset_support σ.2 hx'σ⟩ = 0 := by
                    rw [brionCourant_subst_eq_on_cone Φ hΦ σ P x' hx'σ, ← hP' x' hx'σ]; exact hdiff0
                  rw [brionCourant_apply_eval] at hQσ_x'
                  clear hdiff0 hP' hP hagree
                  have hcomp :
                      (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) t).comp
                        (MvPolynomial.eval₂Hom MvPolynomial.C
                          (fun ρ : Rσ ↦ if ρ = ⟨ρ₀, hρ₀σ⟩ then 0 else MvPolynomial.X ρ)) =
                      (MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
                        (fun ρ : Φ.Ray ↦
                          Φ.courantPiecewisePoly hΦ ρ ⟨x', Φ.subset_support σ.2 hx'σ⟩)).comp
                          (MvPolynomial.rename Subtype.val).toRingHom := by
                    refine MvPolynomial.ringHom_ext (fun k ↦ by simp) (fun ρ ↦ ?_)
                    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
                      RingHom.coe_coe, MvPolynomial.eval₂Hom_X', MvPolynomial.rename_X]
                    have hval' : Φ.courantPiecewisePoly hΦ ρ.1
                        ⟨x', Φ.subset_support σ.2 hx'σ⟩ = t' ρ := by
                      have h := courant_apply_sum_smul Φ hΦ σ t' ht' ρ.1
                      dsimp only at h; rw [h]
                      split_ifs with h_le
                      · rfl
                      · exact absurd ρ.2 h_le
                    rw [hval']; dsimp only [t']
                    split_ifs <;> simp
                  have hcompQ := RingHom.congr_fun hcomp Qσ
                  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                    MvPolynomial.coe_eval₂Hom] at hcompQ
                  exact hcompQ.trans hQσ_x'
                have hall_ne := brionCourant_zeroAt_vanish Φ σ Qσ ⟨ρ₀, hρ₀σ⟩ hzero
                rw [brionCourant_apply_eval, Qσ.as_sum, map_sum, MvPolynomial.eval₂_sum]
                refine Finset.sum_eq_zero fun d hd ↦ ?_
                have hdρ : d ⟨ρ₀, hρ₀σ⟩ ≠ 0 := hall_ne d hd
                rw [MvPolynomial.rename_monomial, MvPolynomial.eval₂_monomial]
                have hprod_zero : (d.mapDomain Subtype.val).prod
                    (fun ν e ↦ Φ.courantPiecewisePoly hΦ ν ⟨x, Φ.subset_support υ.2 hx⟩ ^ e) =
                      0 := by
                  rw [Finsupp.prod]
                  have hdρ_dom : d.mapDomain Subtype.val ρ₀ = d ⟨ρ₀, hρ₀σ⟩ := by
                    rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single ⟨ρ₀, hρ₀σ⟩]
                    · simp
                    · intro b _ hne
                      rw [Finsupp.single_apply]
                      refine ite_eq_right fun h ↦ absurd (Subtype.ext h) hne
                    · intro hnot
                      simp [Finsupp.notMem_support_iff.1 hnot]
                  refine Finset.prod_eq_zero (i := ρ₀) ?_ ?_
                  · rw [Finsupp.mem_support_iff, hdρ_dom]; exact hdρ
                  · rw [hdρ_dom, Φ.courantPiecewisePoly_apply_eq_zero_of_not_le hΦ hρ₀υ hx,
                      zero_pow hdρ]
                rw [hprod_zero, mul_zero]
          have hcard_lt : (Finset.univ \ insert σ S).card < k := by
            have hsub : (Finset.univ \ insert σ S).card + 1 = (Finset.univ \ S).card := by
              rw [Finset.sdiff_insert, Finset.card_erase_add_one hσ_mem]
            omega
          refine ih _ hcard_lt (insert σ S) (Q + δQ) rfl ?_ ?_
          · intro υ hυ τ hτυ
            rcases Finset.mem_insert.1 hυ with hυσ | hυS
            · rw [hυσ] at hτυ
              by_cases hτeq : τ = σ
              · exact hτeq ▸ Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hproper τ hτυ hτeq)
            · exact Finset.mem_insert_of_mem (hdown υ hυS τ hτυ)
          · intro υ hυ x hx
            rw [map_add, Fan.StrictPiecewisePolynomial.add_apply]
            rcases Finset.mem_insert.1 hυ with rfl | hυS
            · rw [hδσ x hx]; simp [hdiff]
            · rw [hδS υ hυS x hx, add_zero]; exact hagree υ hυS x hx
    exact hstep (Finset.univ : Finset Φ.cones).card ∅ 0 (by simp) (by simp) (by simp)

/-- **Brion–Courant isomorphism** on any regular finite fan `Φ`:
`StanleyReisnerRing ℤ (fanFaceComplex Φ) ≃+* StrictPiecewisePolynomial Φ` sending coordinate
generators to Courant ray-indicator piecewise-linear functions. -/
noncomputable def brionCourantSmoothFanStanleyReisnerIso (Φ : Fan i) (hΦ : Φ.IsRegular) :
    MvPolynomial.StanleyReisnerRing ℤ (fanFaceComplex Φ) ≃+* Fan.StrictPiecewisePolynomial Φ :=
  (Ideal.quotEquivOfEq (ker_brionCourantRingHom Φ hΦ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (brionCourantRingHom_surjective Φ hΦ))

/-- Image of Stanley–Reisner generator `X ρ` under `brionCourantSmoothFanStanleyReisnerIso` is
the Courant generator `Φ.courantPiecewisePoly hΦ ρ`. -/
@[simp] theorem brionCourantSmoothFanStanleyReisnerIso_var (Φ : Fan i) (hΦ : Φ.IsRegular)
    (ρ : Φ.Ray) :
    brionCourantSmoothFanStanleyReisnerIso Φ hΦ
        (MvPolynomial.stanleyReisnerVar ℤ (fanFaceComplex Φ) ρ) =
      Φ.courantPiecewisePoly hΦ ρ := by
  rw [brionCourantSmoothFanStanleyReisnerIso, RingEquiv.trans_apply,
    MvPolynomial.stanleyReisnerVar_def, MvPolynomial.stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk, brionCourantRingHom_X]

/-- Inverse image of Courant generator `Φ.courantPiecewisePoly hΦ ρ` under
`brionCourantSmoothFanStanleyReisnerIso` is `stanleyReisnerVar ℤ (fanFaceComplex Φ) ρ`. -/
@[simp] theorem brionCourantSmoothFanStanleyReisnerIso_symm_courant (Φ : Fan i)
    (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (brionCourantSmoothFanStanleyReisnerIso Φ hΦ).symm (Φ.courantPiecewisePoly hΦ ρ) =
      MvPolynomial.stanleyReisnerVar ℤ (fanFaceComplex Φ) ρ := by
  apply (brionCourantSmoothFanStanleyReisnerIso Φ hΦ).injective
  simp

/-- `brionCourantSmoothFanStanleyReisnerIso` preserves homogeneous degree `d`. -/
theorem brionCourantSmoothFanStanleyReisnerIso_homogeneous (Φ : Fan i) (hΦ : Φ.IsRegular)
    {P : MvPolynomial Φ.Ray ℤ} {d : ℕ} (hP : P.IsHomogeneous d) :
    brionCourantSmoothFanStanleyReisnerIso Φ hΦ
        (MvPolynomial.stanleyReisnerMk ℤ (fanFaceComplex Φ) P) ∈
      strictPiecewisePolyHomogeneousSubmodule Φ d := by
  have heq : brionCourantSmoothFanStanleyReisnerIso Φ hΦ
      (MvPolynomial.stanleyReisnerMk ℤ (fanFaceComplex Φ) P) = brionCourantRingHom Φ hΦ P := by
    rw [brionCourantSmoothFanStanleyReisnerIso, RingEquiv.trans_apply,
      MvPolynomial.stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [heq, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hm_deg := hP (MvPolynomial.mem_support_iff.1 hm)
  rw [MvPolynomial.monomial_eq, map_mul, brionCourantRingHom, MvPolynomial.eval₂Hom_C, eq_intCast,
    Finsupp.prod, map_prod]
  change ((P.coeff m : ℤ) : Fan.StrictPiecewisePolynomial Φ) * _ ∈ _
  rw [← zsmul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_strictPiecewisePolyHomogeneousSubmodule_iff]
  intro σ hσ
  choose l hl using fun ρ : Φ.Ray ↦ (Φ.courantSupportFunction hΦ ρ).exists_character σ hσ
  refine ⟨∏ ρ ∈ m.support, (MvPolynomial.X (l ρ)) ^ m ρ, ?_, fun x hx ↦ ?_⟩
  · have hsum : (∑ ρ ∈ m.support, 1 * m ρ) = d := by
      rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
      simpa [one_mul] using hm_deg
    rw [← hsum]
    refine MvPolynomial.IsHomogeneous.prod m.support _ _ fun ρ _ ↦
      (MvPolynomial.isHomogeneous_X ℤ _).pow (m ρ)
  · rw [map_prod, strictPP_finset_prod_apply]
    conv_rhs => rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    rw [map_pow, Fan.StrictPiecewisePolynomial.pow_apply, MvPolynomial.eval₂Hom_X',
      Fan.courantPiecewisePoly_apply, map_pow, Pi.pow_apply, evalCharacterPoly_X]
    congr 1; rw [← Fan.SupportFunction.toFun_eq_coe]; exact hl ρ x hx

end BrionCourant

/-! ### 2. Logarithmic Chow colimits and strict piecewise-linear first Chern additivity -/

section LogarithmicChowAndFirstChern

section FanLogChow

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every finite fan `Φ` has a trivial subdivision, making `FanSubdivision Φ` nonempty. -/
instance instNonemptyFanSubdivision {Φ : Fan i} : Nonempty (FanSubdivision Φ) :=
  ⟨⟨Φ, Fan.IsSubdivision.refl Φ⟩⟩

/-- `FanSubdivision Φ` is directed upwards by common intersection refinement. -/
instance instIsDirectedFanSubdivision {Φ : Fan i} : IsDirected (FanSubdivision Φ) (· ≤ ·) :=
  (subdivisionPoset_filteredCommonRefinement (RationalConeComplex.ofFan Φ) Φ).2

/-- Pullback transition ring homomorphism on strict piecewise polynomials for `Ψ₁ ≤ Ψ₂` in
`FanSubdivision Φ`. -/
noncomputable def fanSubdivisionPullbackHom {Φ : Fan i} {Ψ₁ Ψ₂ : FanSubdivision Φ} (h : Ψ₁ ≤ Ψ₂) :
    Fan.StrictPiecewisePolynomial Ψ₁.fan →+* Fan.StrictPiecewisePolynomial Ψ₂.fan :=
  Fan.StrictPiecewisePolynomial.comap h.toFanHom

/-- Definitional expansion of `fanSubdivisionPullbackHom`. -/
theorem fanSubdivisionPullbackHom_def {Φ : Fan i} {Ψ₁ Ψ₂ : FanSubdivision Φ} (h : Ψ₁ ≤ Ψ₂) :
    fanSubdivisionPullbackHom h = Fan.StrictPiecewisePolynomial.comap h.toFanHom := by
  unfold fanSubdivisionPullbackHom; rfl

/-- Evaluation of `fanSubdivisionPullbackHom` as `StrictPiecewisePolynomial.comap`. -/
theorem fanSubdivisionPullbackHom_apply {Φ : Fan i} {Ψ₁ Ψ₂ : FanSubdivision Φ}
    (h : Ψ₁ ≤ Ψ₂) (x : Fan.StrictPiecewisePolynomial Ψ₁.fan) :
    fanSubdivisionPullbackHom h x = Fan.StrictPiecewisePolynomial.comap h.toFanHom x := by
  unfold fanSubdivisionPullbackHom; rfl

/-- Directed system of strict piecewise polynomial rings over `FanSubdivision Φ`. -/
instance instDirectedSystemFanSubdivision {Φ : Fan i} :
    DirectedSystem (fun Ψ : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ψ.fan)
      (fun _ _ h x ↦ fanSubdivisionPullbackHom h x) :=
  Fan.directedSystem_of_ringHom _ _
    (fun Ψ x ↦ by
      change Fan.StrictPiecewisePolynomial.comap (Fan.IsSubdivision.refl Ψ.fan).toFanHom x = x
      rw [Fan.IsSubdivision.toFanHom_refl, Fan.StrictPiecewisePolynomial.comap_id,
        RingHom.id_apply])
    (fun {Ψ₁ Ψ₂ Ψ₃} h₁₂ h₂₃ x ↦ by
      change Fan.StrictPiecewisePolynomial.comap h₂₃.toFanHom
          (Fan.StrictPiecewisePolynomial.comap h₁₂.toFanHom x) =
        Fan.StrictPiecewisePolynomial.comap (Fan.IsSubdivision.trans h₂₃ h₁₂).toFanHom x
      rw [Fan.IsSubdivision.toFanHom_trans h₂₃ h₁₂, Fan.StrictPiecewisePolynomial.comap_comp,
        RingHom.comp_apply])

/-- The **logarithmic Chow ring** `logCH*(X_Φ) := varinjlim_{Ψ ≤ Φ} PP*(Ψ)` of a finite fan `Φ`,
realized as the filtered colimit of strict piecewise polynomial rings over all subdivisions of
`Φ`. -/
abbrev LogarithmicChowRing (Φ : Fan i) : Type _ :=
  Fan.DirectedRingColimit (R := fun Ψ : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ψ.fan)
    (fun _ _ h ↦ fanSubdivisionPullbackHom h)

/-- Canonical stage pullback ring homomorphism `PP*(Ψ) →+* LogarithmicChowRing Φ` for any
subdivision `Ψ : FanSubdivision Φ`. -/
noncomputable def logarithmicChowColimitPullbackRingHom (Φ : Fan i) (Ψ : FanSubdivision Φ) :
    Fan.StrictPiecewisePolynomial Ψ.fan →+* LogarithmicChowRing Φ :=
  Fan.DirectedRingColimit.of (R := fun Ω : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ω.fan)
    (fun _ _ h ↦ fanSubdivisionPullbackHom h) Ψ

/-- Definitional expansion of `logarithmicChowColimitPullbackRingHom`. -/
theorem logarithmicChowColimitPullbackRingHom_def (Φ : Fan i) (Ψ : FanSubdivision Φ) :
    logarithmicChowColimitPullbackRingHom Φ Ψ =
      Fan.DirectedRingColimit.of
        (R := fun Ω : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ω.fan)
        (fun _ _ h ↦ fanSubdivisionPullbackHom h) Ψ := by
  unfold logarithmicChowColimitPullbackRingHom; rfl

/-- Colimit transition law for `logarithmicChowColimitPullbackRingHom` along `Ψ₁ ≤ Ψ₂`. -/
@[simp] theorem logarithmicChowColimitPullbackRingHom_map (Φ : Fan i)
    {Ψ₁ Ψ₂ : FanSubdivision Φ} (h : Ψ₁ ≤ Ψ₂) (x : Fan.StrictPiecewisePolynomial Ψ₁.fan) :
    logarithmicChowColimitPullbackRingHom Φ Ψ₂ (fanSubdivisionPullbackHom h x) =
      logarithmicChowColimitPullbackRingHom Φ Ψ₁ x :=
  Fan.DirectedRingColimit.of_map
    (R := fun Ω : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ω.fan)
    (fun _ _ h' ↦ fanSubdivisionPullbackHom h') h x

/-- Stage pullback `logarithmicChowColimitPullbackRingHom Φ Ψ` is injective. -/
theorem logarithmicChowColimitPullbackRingHom_injective (Φ : Fan i) (Ψ : FanSubdivision Φ) :
    Function.Injective (logarithmicChowColimitPullbackRingHom Φ Ψ) :=
  Fan.DirectedRingColimit.of_injective_of_transition_injective
    (R := fun Ω : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ω.fan)
    (fun _ _ h ↦ fanSubdivisionPullbackHom h)
    (fun _ _ h ↦ Fan.IsSubdivision.comap_strictPiecewisePolynomial_injective h) Ψ

/-- Base pullback embedding `PP*(Φ) →+* LogarithmicChowRing Φ`. -/
noncomputable def logarithmicChowBaseHom (Φ : Fan i) :
    Fan.StrictPiecewisePolynomial Φ →+* LogarithmicChowRing Φ :=
  logarithmicChowColimitPullbackRingHom Φ ⟨Φ, Fan.IsSubdivision.refl Φ⟩

/-- Definitional expansion of `logarithmicChowBaseHom`. -/
theorem logarithmicChowBaseHom_def (Φ : Fan i) :
    logarithmicChowBaseHom Φ =
      logarithmicChowColimitPullbackRingHom Φ ⟨Φ, Fan.IsSubdivision.refl Φ⟩ := by
  unfold logarithmicChowBaseHom; rfl

/-- Base embedding `logarithmicChowBaseHom Φ` is injective. -/
theorem logarithmicChowBaseHom_injective (Φ : Fan i) :
    Function.Injective (logarithmicChowBaseHom Φ) :=
  logarithmicChowColimitPullbackRingHom_injective Φ ⟨Φ, Fan.IsSubdivision.refl Φ⟩

/-- Strict piecewise-linear **first Chern homomorphism** `PL(Φ) →+ LogarithmicChowRing Φ` sending
each integral support function `ψ : SupportFunction Φ` to its logarithmic Chow class. -/
noncomputable def strictPiecewiseLinearFirstChernHom (Φ : Fan i) :
    Fan.SupportFunction Φ →+ LogarithmicChowRing Φ :=
  (logarithmicChowBaseHom Φ).toAddMonoidHom.comp Fan.SupportFunction.toStrictPiecewisePolynomial

/-- Definitional expansion of `strictPiecewiseLinearFirstChernHom`. -/
theorem strictPiecewiseLinearFirstChernHom_def (Φ : Fan i) (ψ : Fan.SupportFunction Φ) :
    strictPiecewiseLinearFirstChernHom Φ ψ =
      logarithmicChowBaseHom Φ ψ.toStrictPiecewisePolynomial := by
  unfold strictPiecewiseLinearFirstChernHom; rfl

/-- First Chern additivity for strict piecewise-linear functions in `PL(Φ)`. -/
@[simp] theorem strictPiecewiseLinear_firstChern_additivity (Φ : Fan i)
    (ψ₁ ψ₂ : Fan.SupportFunction Φ) :
    strictPiecewiseLinearFirstChernHom Φ (ψ₁ + ψ₂) =
      strictPiecewiseLinearFirstChernHom Φ ψ₁ + strictPiecewiseLinearFirstChernHom Φ ψ₂ :=
  map_add (strictPiecewiseLinearFirstChernHom Φ) ψ₁ ψ₂

/-- The strict piecewise-linear first Chern map `strictPiecewiseLinearFirstChernHom Φ` is
injective. -/
theorem strictPiecewiseLinearFirstChernHom_injective (Φ : Fan i) :
    Function.Injective (strictPiecewiseLinearFirstChernHom Φ) :=
  (logarithmicChowBaseHom_injective Φ).comp
    (Fan.SupportFunction.toStrictPiecewisePolynomial_injective Φ)

/-- Every integral support function defines a degree-`1` homogeneous strict piecewise polynomial. -/
theorem toStrictPiecewisePolynomial_mem_degreeOne (Φ : Fan i) (ψ : Fan.SupportFunction Φ) :
    ψ.toStrictPiecewisePolynomial ∈ strictPiecewisePolyHomogeneousSubmodule Φ 1 := by
  rw [mem_strictPiecewisePolyHomogeneousSubmodule_iff]
  intro σ hσ; obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  exact ⟨MvPolynomial.X m, MvPolynomial.isHomogeneous_X ℤ m, fun x hx ↦ by
    rw [Fan.SupportFunction.toStrictPiecewisePolynomial_apply, evalCharacterPoly_X,
      ← Fan.SupportFunction.toFun_eq_coe, hm x hx]⟩

/-- Pullback of a support function along a subdivision `Ψ ≤ Φ` agrees with its logarithmic first
Chern class in `LogarithmicChowRing Φ`. -/
theorem strictPiecewiseLinearFirstChernHom_comap {Ψ Φ : Fan i} (h : Ψ.IsSubdivision Φ)
    (ψ : Fan.SupportFunction Φ) :
    logarithmicChowColimitPullbackRingHom Φ ⟨Ψ, h⟩
        (Fan.SupportFunction.comap h.toFanHom ψ).toStrictPiecewisePolynomial =
      strictPiecewiseLinearFirstChernHom Φ ψ := by
  rw [← Fan.StrictPiecewisePolynomial.comap_toStrictPiecewisePolynomial]
  exact Fan.DirectedRingColimit.of_map (R :=
    fun Ω : FanSubdivision Φ ↦ Fan.StrictPiecewisePolynomial Ω.fan)
    (fun _ _ h' ↦ fanSubdivisionPullbackHom h') (α := ⟨Φ, Fan.IsSubdivision.refl Φ⟩)
    (β := ⟨Ψ, h⟩) h ψ.toStrictPiecewisePolynomial

end FanLogChow

section ComplexLogChow

variable {J : Type u} [Category.{v} J]

/-- `ComplexSubdivision K` is directed upwards by cellwise common refinement. -/
instance instIsDirectedComplexSubdivision {K : RationalConeComplex.{u, v, w} J} :
    IsDirected (ComplexSubdivision K) (· ≤ ·) :=
  (subdivisionPoset_filteredCommonRefinement K
    (TauCeti.Toric.Fan.ofCone (isIntegralLattice_intCast 1) (isToricCone_bot _))).1

/-- Directed system of piecewise polynomial rings over `ComplexSubdivision K`. -/
instance instDirectedSystemComplexSubdivision {K : RationalConeComplex.{u, v, w} J} :
    DirectedSystem (fun S : ComplexSubdivision K ↦ PiecewisePolynomialRing S.toRationalConeComplex)
      (fun _ _ h x ↦ ComplexSubdivision.pullbackRingHom h x) :=
  Fan.directedSystem_of_ringHom _ _
    (fun _ _ ↦ by rw [ComplexSubdivision.pullbackRingHom_id, RingHom.id_apply])
    (fun _ _ _ _ _ _ ↦ by
      rw [← RingHom.comp_apply, ComplexSubdivision.pullbackRingHom_comp])

variable (K : RationalConeComplex.{u, v, w} J)

/-- The **complex logarithmic Chow ring** `logCH*(K) := varinjlim_{S} PP*(S)` of a rational
cone complex `K`, realized as the directed colimit over `ComplexSubdivision K`. -/
abbrev ComplexLogarithmicChowRing : Type _ :=
  Fan.DirectedRingColimit
    (R := fun S : ComplexSubdivision K ↦ PiecewisePolynomialRing S.toRationalConeComplex)
    (fun _ _ h ↦ ComplexSubdivision.pullbackRingHom h)

/-- Canonical stage pullback ring homomorphism `PP*(S) →+* ComplexLogarithmicChowRing K`. -/
noncomputable def complexLogarithmicChowPullbackRingHom (S : ComplexSubdivision K) :
    PiecewisePolynomialRing S.toRationalConeComplex →+* ComplexLogarithmicChowRing K :=
  Fan.DirectedRingColimit.of
    (R := fun Ω : ComplexSubdivision K ↦ PiecewisePolynomialRing Ω.toRationalConeComplex)
    (fun _ _ h ↦ ComplexSubdivision.pullbackRingHom h) S

/-- Definitional expansion of `complexLogarithmicChowPullbackRingHom`. -/
theorem complexLogarithmicChowPullbackRingHom_def (S : ComplexSubdivision K) :
    complexLogarithmicChowPullbackRingHom K S =
      Fan.DirectedRingColimit.of
        (R := fun Ω : ComplexSubdivision K ↦ PiecewisePolynomialRing Ω.toRationalConeComplex)
        (fun _ _ h ↦ ComplexSubdivision.pullbackRingHom h) S := by
  unfold complexLogarithmicChowPullbackRingHom; rfl

/-- Colimit transition law for `complexLogarithmicChowPullbackRingHom` along `S₁ ≤ S₂`. -/
@[simp] theorem complexLogarithmicChowPullbackRingHom_map {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (f : PiecewisePolynomialRing S₁.toRationalConeComplex) :
    complexLogarithmicChowPullbackRingHom K S₂ (ComplexSubdivision.pullbackRingHom h f) =
      complexLogarithmicChowPullbackRingHom K S₁ f :=
  Fan.DirectedRingColimit.of_map
    (R := fun Ω : ComplexSubdivision K ↦ PiecewisePolynomialRing Ω.toRationalConeComplex)
    (fun _ _ h' ↦ ComplexSubdivision.pullbackRingHom h') h f

/-- Stage pullback `complexLogarithmicChowPullbackRingHom K S` is injective. -/
theorem complexLogarithmicChowPullbackRingHom_injective (S : ComplexSubdivision K) :
    Function.Injective (complexLogarithmicChowPullbackRingHom K S) :=
  Fan.DirectedRingColimit.of_injective_of_transition_injective
    (R := fun Ω : ComplexSubdivision K ↦ PiecewisePolynomialRing Ω.toRationalConeComplex)
    (fun _ _ h ↦ ComplexSubdivision.pullbackRingHom h)
    (fun _ _ h ↦ ComplexSubdivision.pullbackRingHom_injective h) S

end ComplexLogChow

end LogarithmicChowAndFirstChern

/-! ### 3. Decorated logarithmic tautological bidegree space and non-degenerate witnesses -/

section LogTautologicalPairingAndWitnesses

/-- The **decorated logarithmic tautological space** `𝒮*_{g,n} ⊗_ℤ PP*(K)` pairing prestable
decorated dual graphs (`StrataSpace g n`) with piecewise polynomials on a rational cone complex
`K`. -/
abbrev LogTautologicalSpace (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) : Type _ :=
  TensorProduct ℤ (StrataSpace g n) (PiecewisePolynomialRing K)

/-- Pure decorated logarithmic tautological class `[s] ⊗ f` in `LogTautologicalSpace g n K`. -/
noncomputable def logTautologicalPure (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (s : DecoratedStratum g n)
    (f : PiecewisePolynomialRing K) : LogTautologicalSpace g n K :=
  stratumBasis s ⊗ₜ[ℤ] f

/-- Definitional expansion of `logTautologicalPure`. -/
theorem logTautologicalPure_def (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (s : DecoratedStratum g n)
    (f : PiecewisePolynomialRing K) :
    logTautologicalPure g n K s f = stratumBasis s ⊗ₜ[ℤ] f := by
  unfold logTautologicalPure; rfl

/-- Pointwise evaluation functional on `LogTautologicalSpace g n K` pairing stratum coefficient `s`
with piecewise-polynomial evaluation at `p : K.realization`. -/
noncomputable def logTautologicalEvalPairing (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (s : DecoratedStratum g n) (p : K.realization) :
    LogTautologicalSpace g n K →ₗ[ℤ] ℝ :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun f ↦ (x s : ℝ) * f p
          map_add' := fun f₁ f₂ ↦ by simp; ring
          map_smul' := fun z f ↦ by simp; ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun f ↦ by simp; ring
      map_smul' := fun z x ↦ LinearMap.ext fun f ↦ by simp; ring }

/-- Evaluation of `logTautologicalEvalPairing` on a pure tensor `x ⊗ₜ[ℤ] f`. -/
@[simp] theorem logTautologicalEvalPairing_tmul (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (s : DecoratedStratum g n) (p : K.realization)
    (x : StrataSpace g n) (f : PiecewisePolynomialRing K) :
    logTautologicalEvalPairing g n K s p (x ⊗ₜ[ℤ] f) = (x s : ℝ) * f p := by
  change TensorProduct.lift _ (x ⊗ₜ[ℤ] f) = _
  rw [TensorProduct.lift.tmul]; rfl

private noncomputable def strataEdgeFilter (g n p : ℕ) : StrataSpace g n →ₗ[ℚ] StrataSpace g n where
  toFun x := x.filter fun s ↦ s.edgeCount = p
  map_add' x y := by ext s; simp [Finsupp.filter_apply]
  map_smul' r x := by ext s; simp [Finsupp.filter_apply]

private lemma strataEdgeFilter_mem (g n p : ℕ) (x : StrataSpace g n) :
    strataEdgeFilter g n p x ∈ strataSubspaceByEdges g n p := by
  intro s hs; rw [strataEdgeFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hs
  by_contra hne; exact hs (ite_eq_right fun h ↦ absurd h hne)

private lemma strataEdgeFilter_of_mem {g n p k : ℕ} {x : StrataSpace g n}
    (hx : x ∈ strataSubspaceByEdges g n k) :
    strataEdgeFilter g n p x = if p = k then x else 0 := by
  ext s; rw [strataEdgeFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
  by_cases hsp : s.edgeCount = p <;> by_cases hpk : p = k
  · rw [ite_eq_left hsp, ite_eq_left hpk]
  · rw [ite_eq_left hsp, ite_eq_right hpk, Finsupp.zero_apply]
    by_contra h0; exact hpk (hsp.symm.trans (hx s h0))
  · rw [ite_eq_right hsp, ite_eq_left hpk]
    by_contra h0; exact hsp ((hx s (Ne.symm h0)).trans hpk.symm)
  · rw [ite_eq_right hsp, ite_eq_right hpk, Finsupp.zero_apply]

private lemma strata_eq_sum_edgeFilter (g n : ℕ) (x : StrataSpace g n) :
    (∑ p ∈ x.support.image DecoratedStratum.edgeCount, strataEdgeFilter g n p x) = x := by
  classical
  ext s
  have hsum : (∑ p ∈ x.support.image DecoratedStratum.edgeCount, strataEdgeFilter g n p x) s =
      ∑ p ∈ x.support.image DecoratedStratum.edgeCount, strataEdgeFilter g n p x s := by
    induction (x.support.image DecoratedStratum.edgeCount) using Finset.induction_on with
    | empty => simp
    | @insert a S ha _ => simp [Finset.sum_insert ha]
  rw [hsum]
  by_cases hs : s ∈ x.support
  · have hm : s.edgeCount ∈ x.support.image DecoratedStratum.edgeCount :=
      Finset.mem_image_of_mem _ hs
    have hterm : ∀ p ∈ x.support.image DecoratedStratum.edgeCount,
        strataEdgeFilter g n p x s = if p = s.edgeCount then x s else 0 := fun p _ ↦ by
      rw [strataEdgeFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
      split_ifs with h1 h2 h2 <;>
        [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hm]
  · rw [Finsupp.notMem_support_iff.1 hs]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [strataEdgeFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
      Finsupp.notMem_support_iff.1 hs, ite_self]

/-- Bidegree `(p, q) : ℕ × ℕ` submodule of `LogTautologicalSpace g n K`, spanned over `ℚ` by
pure tensors of `p`-edge decorated strata and degree-`q` homogeneous piecewise polynomials. -/
noncomputable def logTautologicalBidegree (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (d : ℕ × ℕ) :
    Submodule ℚ (LogTautologicalSpace g n K) :=
  Submodule.span ℚ
    {z : LogTautologicalSpace g n K | ∃ s ∈ strataSubspaceByEdges g n d.1,
      ∃ f ∈ piecewisePolyHomogeneousSubmodule K d.2, z = s ⊗ₜ[ℤ] f}

/-- Definitional expansion of `logTautologicalBidegree`. -/
theorem logTautologicalBidegree_def (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (d : ℕ × ℕ) :
    logTautologicalBidegree g n K d =
      Submodule.span ℚ
        {z : LogTautologicalSpace g n K | ∃ s ∈ strataSubspaceByEdges g n d.1,
          ∃ f ∈ piecewisePolyHomogeneousSubmodule K d.2, z = s ⊗ₜ[ℤ] f} := by
  unfold logTautologicalBidegree; rfl

/-- Any pure tensor `s ⊗ₜ[ℤ] f` of a `d.1`-edge stratum combination and degree-`d.2` piecewise
polynomial belongs to `logTautologicalBidegree g n K d`. -/
theorem tmul_mem_logTautologicalBidegree {g n : ℕ} {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {d : ℕ × ℕ} {s : StrataSpace g n}
    {f : PiecewisePolynomialRing K} (hs : s ∈ strataSubspaceByEdges g n d.1)
    (hf : f ∈ piecewisePolyHomogeneousSubmodule K d.2) :
    s ⊗ₜ[ℤ] f ∈ logTautologicalBidegree g n K d :=
  Submodule.subset_span ⟨s, hs, f, hf, rfl⟩

/-- Any pure logarithmic tautological class `[s] ⊗ f` with `s.edgeCount = d.1` and degree-`d.2`
homogeneous `f` belongs to `logTautologicalBidegree g n K d`. -/
theorem logTautologicalPure_mem_logTautologicalBidegree {g n : ℕ} {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {d : ℕ × ℕ} {s : DecoratedStratum g n}
    {f : PiecewisePolynomialRing K} (hs : s.edgeCount = d.1)
    (hf : f ∈ piecewisePolyHomogeneousSubmodule K d.2) :
    logTautologicalPure g n K s f ∈ logTautologicalBidegree g n K d := by
  rw [logTautologicalPure_def]
  exact tmul_mem_logTautologicalBidegree (stratumBasis_mem_strataSubspaceByEdges_iff.mpr hs) hf

private noncomputable def bidegreeProj (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (p q : ℕ) :
    LogTautologicalSpace g n K →ₗ[ℚ] LogTautologicalSpace g n K where
  toFun := TensorProduct.map ((strataEdgeFilter g n p).restrictScalars ℤ)
    (piecewisePolyHomogeneousComponent K q)
  map_add' x y := map_add _ x y
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul']; simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]

private lemma bidegreeProj_mem {g n p q : ℕ} {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {k₁ k₂ : ℕ}
    {z : LogTautologicalSpace g n K} (hz : z ∈ logTautologicalBidegree g n K (k₁, k₂)) :
    bidegreeProj g n K p q z = if (p, q) = (k₁, k₂) then z else 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [map_add, ha, hb]; split_ifs <;> simp) (fun r a _ ha ↦ by
    rw [map_smul, ha]; split_ifs <;> simp) hz
  rintro _ ⟨s, hs, f, hf, rfl⟩
  change strataEdgeFilter g n p s ⊗ₜ[ℤ] piecewisePolyHomogeneousComponent K q f = _
  rw [strataEdgeFilter_of_mem hs, piecewisePolyHomogeneousComponent_of_mem K hf]
  by_cases h1 : p = k₁ <;> by_cases h2 : q = k₂ <;> simp [h1, h2]

/-- Over `[Finite J]`, `LogTautologicalSpace g n K` admits an internal direct-sum decomposition by
bidegree `(edgeCount, polyDegree) : ℕ × ℕ`. -/
theorem isInternal_logTautologicalBidegree (g n : ℕ) {J : Type u} [Category.{v} J] [Finite J]
    (K : RationalConeComplex.{u, v, w} J) :
    DirectSum.IsInternal (logTautologicalBidegree g n K) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro ⟨p, q⟩; rw [disjoint_iff_inf_le]; intro z ⟨hzpq, hzne⟩
    have hkill : (⨆ d' ≠ (p, q), logTautologicalBidegree g n K d') ≤
        LinearMap.ker (bidegreeProj g n K p q) := by
      refine iSup₂_le fun d' hd' w hw ↦ ?_
      rw [LinearMap.mem_ker, bidegreeProj_mem hw,
        ite_eq_right (fun h ↦ False.elim (hd' h.symm))]
    have hker := hkill hzne
    rw [LinearMap.mem_ker, bidegreeProj_mem hzpq, ite_eq_left rfl] at hker
    exact hker
  · rw [eq_top_iff]; intro z hz; clear hz
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul s f =>
      obtain ⟨D, hsum_f⟩ := piecewisePoly_eq_sum_homogeneousComponent K f
      have hsum_s := strata_eq_sum_edgeFilter g n s
      rw [← hsum_s, ← hsum_f]
      rw [TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun q _ ↦ Submodule.mem_iSup_of_mem (p, q) ?_
      exact Submodule.subset_span ⟨strataEdgeFilter g n p s, strataEdgeFilter_mem g n p s,
        piecewisePolyHomogeneousComponent K q f, piecewisePolyHomogeneousComponent_mem K q f, rfl⟩

/-- Non-degenerate Brion–Courant and `PL(ℙ¹)` first Chern witness on `projectiveLineFan`. -/
private theorem projectiveLine_brionCourant_witness :
    let F := fanFaceComplex projectiveLineFan
    let iso := brionCourantSmoothFanStanleyReisnerIso projectiveLineFan
      isRegular_projectiveLineFan
    iso (MvPolynomial.stanleyReisnerVar ℤ F projectiveLinePosRay) *
        iso (MvPolynomial.stanleyReisnerVar ℤ F projectiveLineNegRay) = 0 ∧
      strictPiecewiseLinearFirstChernHom projectiveLineFan
          (projectiveLineFan.courantSupportFunction isRegular_projectiveLineFan
            projectiveLinePosRay) ≠ 0 ∧
      strictPiecewiseLinearFirstChernHom projectiveLineFan
          (projectiveLineFan.courantSupportFunction isRegular_projectiveLineFan
            projectiveLinePosRay) ≠
        strictPiecewiseLinearFirstChernHom projectiveLineFan
          (projectiveLineFan.courantSupportFunction isRegular_projectiveLineFan
            projectiveLineNegRay) := by
  intro F iso
  refine ⟨?_, ?_, ?_⟩
  · simp only [iso, F, brionCourantSmoothFanStanleyReisnerIso_var]
    ext ⟨x, hx⟩
    rw [Fan.StrictPiecewisePolynomial.mul_apply, Fan.StrictPiecewisePolynomial.zero_apply]
    obtain ⟨σ, hσ, hxσ⟩ := projectiveLineFan.mem_support.1 hx
    rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · have hnot : ¬ projectiveLinePosRay.toCone ≤
          (⟨⊥, projectiveLineFan.bot_mem affineRayCone_mem_projectiveLineFan⟩ :
            projectiveLineFan.cones) := fun h ↦
        Fan.Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay
          (le_antisymm h bot_le)
      rw [projectiveLineFan.courantPiecewisePoly_apply_eq_zero_of_not_le
        isRegular_projectiveLineFan hnot hxσ, zero_mul]
    · have hnot : ¬ projectiveLineNegRay.toCone ≤
          (⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ : projectiveLineFan.cones) := by
        intro h
        have hmem : (-1 : Fin 1 → ℝ) ∈ affineRayCone := by
          have := h (projectiveLineFan.rayGenerator_mem projectiveLineNegRay)
          simpa [rayGenerator_projectiveLineNegRay, intCast_finOne_one] using this
        rw [mem_affineRayCone_iff] at hmem; norm_num at hmem
      rw [projectiveLineFan.courantPiecewisePoly_apply_eq_zero_of_not_le
        isRegular_projectiveLineFan hnot hxσ, mul_zero]
    · have hnot : ¬ projectiveLinePosRay.toCone ≤
          (⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ : projectiveLineFan.cones) := by
        intro h
        have hmem : (1 : Fin 1 → ℝ) ∈ negativeRayCone := by
          have := h (projectiveLineFan.rayGenerator_mem projectiveLinePosRay)
          simpa [rayGenerator_projectiveLinePosRay, intCast_finOne_one] using this
        rw [mem_negativeRayCone_iff] at hmem; norm_num at hmem
      rw [projectiveLineFan.courantPiecewisePoly_apply_eq_zero_of_not_le
        isRegular_projectiveLineFan hnot hxσ, zero_mul]
  · intro h0
    have hinj := strictPiecewiseLinearFirstChernHom_injective projectiveLineFan
    have hsf := hinj (h0.trans (map_zero _).symm)
    have hv := DFunLike.congr_fun hsf
      ⟨((Int.castAddHom ℝ).compLeft (Fin 1)) (projectiveLineFan.rayGenerator projectiveLinePosRay),
        projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay⟩
    rw [projectiveLineFan.courantSupportFunction_apply_self isRegular_projectiveLineFan
      projectiveLinePosRay, Fan.SupportFunction.zero_apply] at hv
    exact one_ne_zero hv
  · intro heq
    have hsf := strictPiecewiseLinearFirstChernHom_injective projectiveLineFan heq
    have hv := DFunLike.congr_fun hsf
      ⟨((Int.castAddHom ℝ).compLeft (Fin 1)) (projectiveLineFan.rayGenerator projectiveLinePosRay),
        projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay⟩
    rw [projectiveLineFan.courantSupportFunction_apply_self isRegular_projectiveLineFan
      projectiveLinePosRay,
      projectiveLineFan.courantSupportFunction_apply_of_ne isRegular_projectiveLineFan
        projectiveLinePosRay_ne_negRay] at hv
    exact one_ne_zero hv

/-- Non-degenerate bidegree-`(1, 1)` logarithmic tautological witness pairing
`twoVertexTreeGraph 2 Finset.univ` (`ne = 1`) with the degree-`1` Courant generator on
`projectiveLineFan`. -/
private theorem twoVertexTree_logTautological_witness :
    let K := RationalConeComplex.ofFan projectiveLineFan
    let f : PiecewisePolynomialRing K :=
      (piecewisePolynomialRingOfFanEquiv projectiveLineFan).symm
        (projectiveLineFan.courantPiecewisePoly isRegular_projectiveLineFan projectiveLinePosRay)
    let z := logTautologicalPure 0 2 K
      (DecoratedStratum.mk (twoVertexTreeGraph 2 Finset.univ)) f
    z ≠ 0 ∧ z ∈ logTautologicalBidegree 0 2 K (1, 1) ∧
      IsRegularCone (orthantRealMap (twoVertexTreeGraph 2 Finset.univ).graph.toDualGraph.Edge)
        (tropicalCurveCellCone (twoVertexTreeGraph 2 Finset.univ).graph.toDualGraph) := by
  intro K f z
  refine ⟨?_, ?_, isRegularCone_tropicalCurveCellCone _⟩
  · intro hz0
    let p := (ofFanRealizationEquiv projectiveLineFan).symm
      ⟨((Int.castAddHom ℝ).compLeft (Fin 1)) (projectiveLineFan.rayGenerator projectiveLinePosRay),
        projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay⟩
    have hv := congrArg
      (logTautologicalEvalPairing 0 2 K (DecoratedStratum.mk (twoVertexTreeGraph 2 Finset.univ)) p)
      hz0
    dsimp only [K, z, f, p] at hv
    rw [map_zero, logTautologicalPure_def, logTautologicalEvalPairing_tmul, stratumBasis_def,
      Finsupp.single_eq_same, Rat.cast_one, one_mul,
      piecewisePolynomialRingOfFanEquiv_symm_apply, Equiv.apply_symm_apply,
      projectiveLineFan.courantPiecewisePoly_apply_self isRegular_projectiveLineFan
        projectiveLinePosRay] at hv
    exact one_ne_zero hv
  · refine logTautologicalPure_mem_logTautologicalBidegree rfl ?_
    rw [mem_piecewisePolyHomogeneousSubmodule_iff]
    dsimp only [K]
    intro σ
    obtain ⟨m, hm⟩ := (projectiveLineFan.courantSupportFunction isRegular_projectiveLineFan
      projectiveLinePosRay).exists_character σ.1 σ.2
    exact ⟨MvPolynomial.X m, MvPolynomial.isHomogeneous_X ℤ m, fun x hx ↦ by
      dsimp only [f]
      have hchart : ofFanRealizationEquiv projectiveLineFan
          ((RationalConeComplex.ofFan projectiveLineFan).realizationChart σ ⟨x, hx⟩) =
          ⟨x, projectiveLineFan.subset_support σ.2 hx⟩ :=
        ofFanRealizationEquiv_chart projectiveLineFan σ ⟨x, hx⟩
      rw [piecewisePolynomialRingOfFanEquiv_symm_apply, hchart,
        Fan.courantPiecewisePoly_apply, ← Fan.SupportFunction.toFun_eq_coe]
      exact (hm (x : Fin 1 → ℝ) hx).trans
        (evalCharacterPoly_X projectiveLineFan.lattice m (x : Fin 1 → ℝ)).symm⟩

end LogTautologicalPairingAndWitnesses

end PaperLib.AlgebraicGeometry.Toric
