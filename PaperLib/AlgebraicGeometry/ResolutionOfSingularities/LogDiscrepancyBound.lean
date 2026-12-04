/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.FormallyEtale

import PaperLib.AlgebraicGeometry.Cohomology.AffineDifferentials
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Logarithmic Differential Form Bounds on Log Discrepancies

Under standard Lean axioms, this module establishes the classical logarithmic differential-form
lower bound on divisorial log discrepancies over smooth algebraic varieties, together with the
underlying commutative-algebraic determinant divisibility bound for Kähler differentials.

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.pow_sum_sub_one_dvd_det_kaehler`:
  determinant divisibility bound for Kähler differential matrices over any commutative ring.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.dvr_addVal_det_ge_sum_sub_one`:
  normalized discrete valuation lower bound on the differential Jacobian determinant over a DVR.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.sum_ord_le_logDiscrepancy_of_etale_chart`:
  logarithmic differential-form lower bound $\sum_{i \in S} \mathrm{ord}_w(p^\# y_i) \le a(w; Y, 0)$
  on any affine étale chart with nonvanishing Jacobian determinant at $p(w)$.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.one_le_logDiscrepancy_of_smooth`:
  nonnegativity of discrepancies ($1 \le a(w; Y, 0)$) for every divisorial valuation over a smooth
  algebraic variety over a perfect field.

## References

- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics, vol. 134, Cambridge University Press, 1998, ISBN `978-0-521-63277-5`,
  DOI `10.1017/CBO9780511662560`, Lemma 2.29 and Corollary 2.31.
- R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, Example 9.1.18 and Proposition 9.2.32.
-/

public section

universe u

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

noncomputable section

open scoped BigOperators TensorProduct
open IsDiscreteValuationRing (addVal)
open PaperLib.AlgebraicGeometry.Divisor (restrictSheafIsoSheafRestrictOpen
  isLocallyPrincipal_of_isCanonicalDivisor_of_smooth isCanonicalDivisor_zero_spec_polynomial)
open Scheme (rationalFunctionsEquiv)
open SchemeWeilDivisor (sheaf sheafι sections sectionMk mem_sections mem_sections_iff
  sheafι_app_mem sheafι_app_sectionMk sheafι_app_injective restrictOpen coeff_restrictOpen
  orderAt_apply isLocallyPrincipal_iff sheafLift isIso_sheafLift sheafLift_ι
  rationalFunctionsEquiv_symm_mem_sections)

/-! ### Part 1: Determinant Divisibility and DVR Valuation Bounds for Kähler Differentials -/

private lemma pow_card_dvd_det_of_row_eq_smul_and_rows_eq {R : Type*} [CommRing R] {n : ℕ}
    (r₀ : Fin n → R) (π : R) (c : Fin n → R) (v : Fin n → Fin n → R) {i₀ : Fin n} (c₀ : R)
    (T : Finset (Fin n)) (hi₀ : i₀ ∉ T) (B : Matrix (Fin n) (Fin n) R) (hB₀ : B i₀ = c₀ • r₀)
    (hBT : ∀ i ∈ T, B i = c i • r₀ + π • v i) : π ^ T.card ∣ B.det := by
  classical
  induction T using Finset.induction_on generalizing B with
  | empty => simp
  | @insert j T' hj ih =>
    have hi₀j : i₀ ≠ j := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self j T')
    have hupd : B.updateRow j (c j • r₀ + π • v j) = B := by
      ext i k; by_cases hij : i = j
      · subst i; simp [hBT j (Finset.mem_insert_self j T')]
      · simp [Matrix.updateRow_ne hij]
    rw [Finset.card_insert_of_notMem hj, pow_succ', ← hupd, Matrix.det_updateRow_add]
    have hzero : (B.updateRow j (c j • r₀)).det = 0 := by
      rw [Matrix.det_updateRow_smul]
      have hupd2 : (B.updateRow j r₀).updateRow i₀ (c₀ • r₀) = B.updateRow j r₀ := by
        ext i k; by_cases hi : i = i₀
        · subst i; simp [Matrix.updateRow_ne hi₀j, hB₀]
        · simp [Matrix.updateRow_ne hi]
      rw [← hupd2, Matrix.det_updateRow_smul,
        Matrix.det_zero_of_row_eq hi₀j (by simp [Matrix.updateRow_ne hi₀j.symm]),
        mul_zero, mul_zero]
    rw [hzero, zero_add, Matrix.det_updateRow_smul]
    exact mul_dvd_mul_left _ (ih (fun h ↦ hi₀ (Finset.mem_insert_of_mem h))
      (B.updateRow j (v j)) (by rw [Matrix.updateRow_ne hi₀j, hB₀]) fun i hi ↦ by
        rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi hj)]
        exact hBT i (Finset.mem_insert_of_mem hi))

private lemma pow_card_sub_one_dvd_det_of_rows_eq {R : Type*} [CommRing R] {n : ℕ}
    (r₀ : Fin n → R) (π : R) (c : Fin n → R) (v : Fin n → Fin n → R) (T : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (hAT : ∀ i ∈ T, A i = c i • r₀ + π • v i) :
    π ^ (T.card - 1) ∣ A.det := by
  classical
  induction T using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i₀ T' hi₀ ih =>
    rw [Finset.card_insert_of_notMem hi₀, Nat.add_sub_cancel]
    have hupd : A.updateRow i₀ (c i₀ • r₀ + π • v i₀) = A := by
      ext i k; by_cases hi : i = i₀
      · subst i; simp [hAT i₀ (Finset.mem_insert_self i₀ T')]
      · simp [Matrix.updateRow_ne hi]
    rw [← hupd, Matrix.det_updateRow_add]
    refine dvd_add (pow_card_dvd_det_of_row_eq_smul_and_rows_eq r₀ π c v (c i₀) T' hi₀
      (A.updateRow i₀ (c i₀ • r₀)) (by simp) fun i hi ↦ by
        rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi hi₀)]
        exact hAT i (Finset.mem_insert_of_mem hi)) ?_
    rw [Matrix.det_updateRow_smul]; by_cases hT' : T' = ∅
    · subst hT'; simp
    · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT')
      rw [show T'.card = 1 + (T'.card - 1) by omega, pow_add, pow_one]
      exact mul_dvd_mul_left _ (ih (A.updateRow i₀ (v i₀)) fun i hi ↦ by
        rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi hi₀)]
        exact hAT i (Finset.mem_insert_of_mem hi))

/-- **Determinant Divisibility for Kähler Differentials**: over any commutative ring homomorphism
$K \to V$ with a $V$-basis $b$ of $\Omega^1_{V/K}$, if elements $y_i \in V$ ($i \in S$) factor as
$y_i = \pi^{a_i} u_i$, then $\pi^{(\sum_{i \in S} a_i) - 1}$ divides the determinant of the
differential matrix $(b.\mathrm{repr}(d y_i)_j)_{i,j}$. -/
theorem pow_sum_sub_one_dvd_det_kaehler {K V : Type u} [CommRing K] [CommRing V] [Algebra K V]
    {n : ℕ} (b : Module.Basis (Fin n) V (KaehlerDifferential K V))
    (y : Fin n → V) (π : V) (S : Finset (Fin n)) (a : Fin n → ℕ) (u : Fin n → V)
    (hy : ∀ i ∈ S, y i = π ^ (a i) * u i) :
    π ^ ((∑ i ∈ S, a i) - 1) ∣
      (Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D K V (y i)) j).det := by
  classical
  let M : Matrix (Fin n) (Fin n) V :=
    Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D K V (y i)) j
  let S' : Finset (Fin n) := S.filter fun i ↦ 1 ≤ a i
  have hsum_eq : ∑ i ∈ S, a i = ∑ i ∈ S', a i :=
    (Finset.sum_subset (Finset.filter_subset _ S) fun i hiS hiS' ↦ by
      simp only [Finset.mem_filter, not_and, not_le] at hiS'; have := hiS' hiS; omega).symm
  by_cases hS' : S' = ∅
  · rw [hsum_eq, hS', Finset.sum_empty, Nat.zero_sub, pow_zero]; exact one_dvd _
  · let r₀ : Fin n → V := fun j ↦ b.repr (KaehlerDifferential.D K V π) j
    let c : Fin n → V := fun i ↦ (a i : V) * u i
    let v : Fin n → Fin n → V := fun i j ↦ b.repr (KaehlerDifferential.D K V (u i)) j
    let M' : Matrix (Fin n) (Fin n) V :=
      Matrix.of fun i j ↦ if i ∈ S' then (c i • r₀ + π • v i) j else M i j
    let d : Fin n → V := fun i ↦ if i ∈ S' then π ^ (a i - 1) else 1
    have hD_eq : ∀ i ∈ S', KaehlerDifferential.D K V (y i) = π ^ (a i - 1) •
        (c i • KaehlerDifferential.D K V π + π • KaehlerDifferential.D K V (u i)) := fun i hi ↦ by
      have ⟨hiS, ha1⟩ := Finset.mem_filter.mp hi
      rw [hy i hiS, Derivation.leibniz, Derivation.leibniz_pow,
        show π ^ a i = π ^ (a i - 1) * π by
          conv_lhs => rw [show a i = (a i - 1) + 1 by omega, pow_succ],
        ← Nat.cast_smul_eq_nsmul V (a i), smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        add_comm]
      congr 1; congr 1; simp only [c]; ring
    have hM_eq : M = Matrix.diagonal d * M' := by
      ext i j; simp only [Matrix.diagonal_mul, d, M']; by_cases hi : i ∈ S'
      · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Matrix.of_apply, M]
        rw [hD_eq i hi, map_smul, map_add, map_smul, map_smul]; rfl
      · simp [hi]
    have hdetM : M.det = π ^ (∑ i ∈ S', (a i - 1)) * M'.det := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal]; congr 1; rw [← Finset.prod_pow_eq_pow_sum]
      simp only [d, Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext i; simp
    have hcard : 1 ≤ S'.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
    have hadd : ∑ i ∈ S', a i = (∑ i ∈ S', (a i - 1)) + S'.card :=
      (Finset.sum_congr (g := fun i ↦ (a i - 1) + 1) rfl fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; omega).trans (by rw [Finset.sum_add_distrib]; simp)
    rw [show (∑ i ∈ S, a i) - 1 = (∑ i ∈ S', (a i - 1)) + (S'.card - 1) by omega, pow_add, hdetM]
    exact mul_dvd_mul_left _
      (pow_card_sub_one_dvd_det_of_rows_eq r₀ π c v S' M' fun i hi ↦ by ext j; simp [M', hi])

/-- **DVR Differential Determinant Valuation Bound**: over a discrete valuation ring $V$ equipped
with a $K$-algebra structure and a $V$-basis $b$ of $\Omega^1_{V/K}$, for any finite set of
indices $S$ with $y_i \neq 0$ ($i \in S$) whose differential matrix
$M_{i,j} = b.\mathrm{repr}(d y_i)_j$ has $\det M \neq 0$, the normalized discrete valuation
satisfies $\sum_{i \in S} v_V(y_i) \le 1 + v_V(\det M)$. -/
theorem dvr_addVal_det_ge_sum_sub_one {K V : Type u} [Field K] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra K V] {n : ℕ}
    (b : Module.Basis (Fin n) V (KaehlerDifferential K V))
    (y : Fin n → V) (S : Finset (Fin n)) (hy : ∀ i ∈ S, y i ≠ 0)
    (hdet : (Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D K V (y i)) j).det ≠ 0) :
    ∑ i ∈ S, (IsDiscreteValuationRing.addVal V (y i)).toNat ≤
      1 + (IsDiscreteValuationRing.addVal V
        (Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D K V (y i)) j).det).toNat := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hfac : ∀ i : Fin n, ∃ (a : ℕ) (u : V),
      (i ∈ S → y i = π ^ a * u ∧ a = (IsDiscreteValuationRing.addVal V (y i)).toNat) := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨a, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hy i hi) hπ
      exact ⟨a, (u : V), fun _ ↦ ⟨by rw [hu, mul_comm],
        by rw [IsDiscreteValuationRing.addVal_def (y i) u hπ a hu, ENat.toNat_natCast]⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hi⟩
  choose a u hau using hfac
  obtain ⟨w, hw⟩ := pow_sum_sub_one_dvd_det_kaehler b y π S a u fun i hi ↦ (hau i hi).1
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact hdet hw
  have hv_le : (∑ i ∈ S, a i) - 1 ≤ (IsDiscreteValuationRing.addVal V
      (Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D K V (y i)) j).det).toNat := by
    rw [hw, AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_eq_mul, mul_one,
      ENat.toNat_add (ENat.natCast_ne_top _) (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hw0),
      ENat.toNat_natCast]
    exact Nat.le_add_right _ _
  have : ∑ i ∈ S, (IsDiscreteValuationRing.addVal V (y i)).toNat = ∑ i ∈ S, a i :=
    Finset.sum_congr rfl fun i hi ↦ (hau i hi).2.symm
  omega

/-! ### Part 2: Kähler Differential Bases on Formally Étale Charts and Top Exterior Powers -/

private lemma pderiv_extend_X {K R : Type u} [CommRing K] [CommRing R] [Algebra K R] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) K) R] [IsScalarTower K (MvPolynomial (Fin n) K) R]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) R] (i j : Fin n) :
    (((Algebra.linearMap (MvPolynomial (Fin n) K) R).compDer
        (MvPolynomial.pderiv j)).extendOfFormallyEtale R).liftKaehlerDifferential
      (KaehlerDifferential.D K R (algebraMap (MvPolynomial (Fin n) K) R (MvPolynomial.X i))) =
      if i = j then 1 else 0 := by
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.extendOfFormallyEtale_algebraMap]
  change algebraMap (MvPolynomial (Fin n) K) R ((MvPolynomial.pderiv j) (MvPolynomial.X i)) = _
  rw [MvPolynomial.pderiv_X]; by_cases hij : i = j <;> simp [hij]

private def formallyEtaleKaehlerBasis {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    {n : ℕ} [Algebra (MvPolynomial (Fin n) K) R] [IsScalarTower K (MvPolynomial (Fin n) K) R]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) R] :
    Module.Basis (Fin n) R (KaehlerDifferential K R) := by
  let P := MvPolynomial (Fin n) K; let e_img : Fin n → KaehlerDifferential K R :=
    fun i ↦ KaehlerDifferential.D K R (algebraMap P R (MvPolynomial.X i))
  refine Module.Basis.mk (v := e_img) (Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_)
    fun ω hω ↦ ?_
  · have h0 := congrArg (((Algebra.linearMap P R).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale R).liftKaehlerDifferential hg
    simpa only [map_sum, map_smul, map_zero, e_img, P, pderiv_extend_X, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
  · clear hω; have : Subsingleton (KaehlerDifferential P R) :=
      Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    obtain ⟨t, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map K P R ω).mp
      (Subsingleton.elim _ _)
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul r η =>
      rw [← (KaehlerDifferential.mvPolynomialBasis K (Fin n)).sum_repr η, TensorProduct.tmul_sum,
        map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [KaehlerDifferential.mvPolynomialBasis_apply, ← TensorProduct.smul_tmul,
        KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma formallyEtaleKaehlerBasis_apply {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    {n : ℕ} [Algebra (MvPolynomial (Fin n) K) R] [IsScalarTower K (MvPolynomial (Fin n) K) R]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) R] (i : Fin n) :
    formallyEtaleKaehlerBasis (K := K) (R := R) (n := n) i =
      KaehlerDifferential.D K R (algebraMap (MvPolynomial (Fin n) K) R (MvPolynomial.X i)) := by
  simp [formallyEtaleKaehlerBasis]

private lemma formallyEtaleKaehlerBasis_repr_D {K R : Type u} [CommRing K] [CommRing R]
    [Algebra K R] {n : ℕ} [Algebra (MvPolynomial (Fin n) K) R]
    [IsScalarTower K (MvPolynomial (Fin n) K) R]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) R] (r : R) (j : Fin n) :
    (formallyEtaleKaehlerBasis (K := K) (R := R) (n := n)).repr (KaehlerDifferential.D K R r) j =
      (((Algebra.linearMap (MvPolynomial (Fin n) K) R).compDer
        (MvPolynomial.pderiv j)).extendOfFormallyEtale R) r := by
  let b := formallyEtaleKaehlerBasis (K := K) (R := R) (n := n)
  let δj : Derivation K R R := ((Algebra.linearMap (MvPolynomial (Fin n) K) R).compDer
    (MvPolynomial.pderiv j)).extendOfFormallyEtale R
  have h := congrArg δj.liftKaehlerDifferential (b.sum_repr (KaehlerDifferential.D K R r))
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at h
  simpa only [map_smul, b, formallyEtaleKaehlerBasis_apply, δj, pderiv_extend_X, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h

private lemma exteriorPower_ιMulti_matrix {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] {n : ℕ} (v w : Fin n → M) (A : Matrix (Fin n) (Fin n) R)
    (hvw : ∀ i, v i = ∑ k, A i k • w k) :
    exteriorPower.ιMulti R n v = A.det • exteriorPower.ιMulti R n w := by
  classical
  let f : M [⋀^Fin n]→ₗ[R] ↥(⋀[R]^n M) := exteriorPower.ιMulti R n
  rw [show v = fun i ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)), A i k • w k from funext hvw]
  change f.toMultilinearMap (fun i ↦ ∑ k ∈ Finset.univ, A i k • w k) = _
  rw [MultilinearMap.map_sum_finset]
  simp_rw [show ∀ g : Fin n → Fin n, f.toMultilinearMap (fun i ↦ A i (g i) • w (g i)) =
    (∏ i, A i (g i)) • f (w ∘ g) from fun g ↦ f.toMultilinearMap.map_smul_univ _ (w ∘ g)]
  let imgPerm := Finset.image (fun σ : Equiv.Perm (Fin n) ↦ σ.toFun) Finset.univ
  have hsum_sub : ∑ g ∈ Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin n))),
        (∏ i, A i (g i)) • f (w ∘ g) = ∑ g ∈ imgPerm, (∏ i, A i (g i)) • f (w ∘ g) :=
    (Finset.sum_subset (fun _ _ ↦ Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _)
      fun g _ hg ↦ by
        have hnotinj : ¬ Function.Injective g := fun hinj ↦ hg <| Finset.mem_image.mpr
          ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
        simp only [Function.Injective, not_forall] at hnotinj
        obtain ⟨i, j, hij, hne⟩ := hnotinj
        rw [f.map_eq_zero_of_eq (w ∘ g) (congrArg w hij) hne, smul_zero]).symm
  rw [hsum_sub, Finset.sum_image (g := fun σ : Equiv.Perm (Fin n) ↦ σ.toFun)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))]
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), (∏ i, A i (σ.toFun i)) • f (w ∘ σ.toFun) =
    (Equiv.Perm.sign σ • ∏ i, A i (σ i)) • f w from fun σ ↦ by
      change (∏ i, A i (σ i)) • f (w ∘ σ) = _; rw [f.map_perm w σ, smul_comm, smul_assoc],
    ← Finset.sum_smul]
  congr 1; rw [← Matrix.det_transpose, Matrix.det_apply]; rfl

private lemma exteriorPower_exists_smul_ιMulti {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) (ω : ↥(⋀[R]^n M)) :
    ∃ a : R, ω = a • exteriorPower.ιMulti R n b := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨a + c, (add_smul a c _).symm⟩)
    (by rintro r _ _ ⟨a, rfl⟩; exact ⟨r * a, by rw [mul_smul]⟩)
    (show ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) by
      rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top)
  rintro _ ⟨v, rfl⟩
  exact ⟨(Matrix.of fun i k ↦ b.repr (v i) k).det,
    exteriorPower_ιMulti_matrix v b _ fun i ↦ (b.sum_repr (v i)).symm⟩

private lemma exteriorPower_ιMulti_ne_zero {R : Type u} [CommRing R] [Nontrivial R] {M : Type u}
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    exteriorPower.ιMulti R n b ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h0
  rw [map_zero, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, b.det_self] at h1
  exact one_ne_zero h1

/-! ### Part 3: Codimension-One DVR Valuation Bridge and Étale Charts -/

private lemma ord_algebraMap_stalk_eq_addVal {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W]
    [IsLocallyNoetherian W] (w : CodimensionOnePoint W) {a : W.presheaf.stalk w.1} (ha : a ≠ 0) :
    W.ord (algebraMap (W.presheaf.stalk w.1) W.functionField a) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1) a).toNat : ℤ) := by
  let V := W.presheaf.stalk w.1
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ0 : algebraMap V W.functionField π ≠ 0 := fun h0 ↦
    hπ.ne_zero (IsFractionRing.injective V W.functionField (h0.trans (map_zero _).symm))
  have hord_pos : 1 ≤ W.ord (algebraMap V W.functionField π) w.1 := by
    have := Scheme.ord_algebraMap_nonneg (X := W) (x := w.1) hπ.ne_zero; by_contra hlt
    obtain ⟨b, hb⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (show 0 ≤ W.ord (algebraMap V W.functionField π)⁻¹ w.1 by rw [Scheme.ord_inv]; omega)
    exact hπ.not_isUnit (IsUnit.of_mul_eq_one b (IsFractionRing.injective V W.functionField
      (by rw [map_mul, hb, map_one, mul_inv_cancel₀ hπ0])))
  have hupow : ∀ (k : ℕ) (u : Vˣ), W.ord (algebraMap V W.functionField ((u : V) * π ^ k)) w.1 =
      (k : ℤ) * W.ord (algebraMap V W.functionField π) w.1 := fun k u ↦ by
    have hu0 : algebraMap V W.functionField (u : V) ≠ 0 := fun h0 ↦
      Units.ne_zero u (IsFractionRing.injective V W.functionField (h0.trans (map_zero _).symm))
    rw [map_mul, map_pow, W.ord_mul hu0 (pow_ne_zero k hπ0),
      Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit, zero_add, W.ord_pow]
  have hord1 : W.ord (algebraMap V W.functionField π) w.1 = 1 := by
    obtain ⟨g, hg⟩ := SchemeWeilDivisor.exists_orderAt_eq w 1
    rw [SchemeWeilDivisor.orderAt_apply] at hg
    obtain ⟨r, hr⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (hg.symm ▸ zero_le_one)
    have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero] at hr; exact Units.ne_zero _ hr.symm
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
    have h1 := hupow k u; rw [← hu, hr, hg] at h1; by_cases hk : k = 0
    · simp [hk] at h1
    · have : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [IsDiscreteValuationRing.addVal_def a u hπ k hu, ENat.toNat_natCast, hu, hupow, hord1, mul_one]

private def openSectionsTopIso {X : Scheme.{u}} (U : X.Opens) : Γ(X, U) ≅ Γ(U.toScheme, ⊤) :=
  X.presheaf.mapIso (eqToIso (by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι])).op ≪≫ U.ι.appIso ⊤

private lemma appLE_comp_openSectionsTopIso {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (U : X.Opens) :
    ((X ↘ Spec (.of K)).appLE ⊤ U le_top) ≫ (openSectionsTopIso U).hom =
      (U.ι ≫ (X ↘ Spec (.of K))).appLE ⊤ ⊤ le_top := by
  rw [show (openSectionsTopIso U).hom = U.ι.appLE U ⊤ (fun y _ ↦ y.2) by
    simp only [openSectionsTopIso, Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom,
      Scheme.Hom.appIso_hom]
    have hImg : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
      rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
    rw [← Category.assoc,
      show X.presheaf.map (eqToIso hImg).op.hom = X.presheaf.map (eqToHom hImg).op from rfl,
      U.ι.naturality (eqToHom hImg).op, Category.assoc, ← Functor.map_comp]; rfl]
  exact Scheme.Hom.appLE_comp_appLE U.ι (X ↘ Spec (.of K)) ⊤ U ⊤ le_top (fun y _ ↦ y.2)

private lemma exists_affineOpen_etale_chart_le {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (Ω : X.Opens) {x : X} (hx : x ∈ Ω)
    (hΩ_sm : Smooth (Ω.ι ≫ (X ↘ Spec (.of K)))) :
    ∃ (V : X.affineOpens) (_ : V.1 ≤ Ω) (_ : x ∈ V.1) (m : ℕ)
      (c : MvPolynomial (Fin m) K →+* Γ(X, V.1)),
      (∀ a : K, c (MvPolynomial.C a) = ((X.baseRingToStructurePresheaf K).app (op V.1)).hom a) ∧
      (let _ := c.toAlgebra; Algebra.Etale (MvPolynomial (Fin m) K) Γ(X, V.1)) := by
  obtain ⟨U, hU, hxU, hU_sub⟩ := exists_isAffineOpen_mem_and_subset hx
  have hU_le : U ≤ Ω := hU_sub; have _ := hΩ_sm; have hsm : (((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom).Smooth := by
    let fU : U.toScheme ⟶ Spec (.of K) := U.ι ≫ (X ↘ Spec (.of K)); have : Smooth fU := by
      rw [show fU = X.homOfLE hU_le ≫ (Ω.ι ≫ (X ↘ Spec (.of K))) by
        rw [← Category.assoc, X.homOfLE_ι]]; infer_instance
    have : IsAffine U.toScheme := hU; let eU := openSectionsTopIso U
    have hsm_fU : (((Scheme.ΓSpecIso (.of K)).inv ≫ fU.appLE ⊤ ⊤ le_top).hom).Smooth := by
      rw [CommRingCat.hom_comp]
      exact RingHom.Smooth.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
          (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv).isStandardSmooth.smooth
        (fU.smooth_appLE (isAffineOpen_top _) (isAffineOpen_top U.toScheme) le_top)
    rw [show ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom =
        (eU.inv.hom).comp (((Scheme.ΓSpecIso (.of K)).inv ≫ fU.appLE ⊤ ⊤ le_top).hom) by
      rw [← CommRingCat.hom_comp, Category.assoc, ← appLE_comp_openSectionsTopIso U,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    exact RingHom.Smooth.comp hsm_fU (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      eU.symm.commRingCatIsoToRingEquiv).isStandardSmooth.smooth
  obtain ⟨s, hs, hstd⟩ := hsm.locally_isStandardSmooth
  obtain ⟨r, hxr⟩ := Opens.mem_iSup.mp ((hU.iSup_basicOpen_eq_self_iff.mpr (by simpa using hs)).symm
    ▸ hxU : x ∈ (⨆ r : s, X.basicOpen r.1 : X.Opens))
  let V : X.affineOpens := ⟨X.basicOpen r.1, hU.basicOpen r.1⟩
  have := hU.isLocalization_basicOpen r.1; let e : Localization.Away r.1 ≃+* Γ(X, V.1) :=
    (IsLocalization.algEquiv (.powers r.1) _ _).toRingEquiv
  have hstd' := RingHom.isStandardSmooth_respectsIso.left _ e (hstd r.1 r.2)
  rw [show e.toRingHom.comp ((algebraMap Γ(X, U) (Localization.Away r.1)).comp
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom)) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ V.1 le_top).hom by
    rw [← RingHom.comp_assoc, show e.toRingHom.comp (algebraMap Γ(X, U) (Localization.Away r.1)) =
        (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom from
        RingHom.ext fun a ↦ (IsLocalization.algEquiv (.powers r.1) _ _).commutes a,
      ← X.baseRingToStructurePresheaf_app_eq_appLE K,
      ← X.baseRingToStructurePresheaf_app_eq_appLE K, ← CommRingCat.hom_comp,
      ← (X.baseRingToStructurePresheaf K).naturality]; rfl] at hstd'
  obtain ⟨m, φ, hφC, hφ⟩ := hstd'.exists_etale_mvPolynomial
  refine ⟨V, (X.basicOpen_le r.1).trans hU_le, hxr, m, φ, fun a ↦ ?_,
    let _ := φ.toAlgebra; (RingHom.etale_algebraMap (R := MvPolynomial (Fin m) K)).mp hφ⟩
  simpa only [RingHom.comp_apply, X.baseRingToStructurePresheaf_app_eq_appLE K] using
    congrFun (congrArg DFunLike.coe hφC) a

private lemma varietyDim_eq_of_etale_chart {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens) [Nonempty U.1] {n : ℕ}
    (c : MvPolynomial (Fin n) K →+* Γ(X, U.1))
    (hcC : ∀ a : K, c (MvPolynomial.C a) = ((X.baseRingToStructurePresheaf K).app (op U.1)).hom a)
    (hcet : let _ := c.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) K) Γ(X, U.1)) :
    X.varietyDim K = n := by
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(X, U.1) := c.toAlgebra
  have hK_std : RingHom.IsStandardSmoothOfRelativeDimension n
      (((X.baseRingToStructurePresheaf K).app (op U.1)).hom) := by
    have h1 : RingHom.IsStandardSmoothOfRelativeDimension n
        (algebraMap K (MvPolynomial (Fin n) K)) := by
      rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]; infer_instance
    have h2 : RingHom.IsStandardSmoothOfRelativeDimension n
        (c.comp (algebraMap K (MvPolynomial (Fin n) K))) := by
      simpa only [zero_add, RingHom.algebraMap_toAlgebra] using
        (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
          ((RingHom.etale_algebraMap (R := MvPolynomial (Fin n) K)).mpr hcet)).comp h1
    rwa [show c.comp (algebraMap K (MvPolynomial (Fin n) K)) =
      ((X.baseRingToStructurePresheaf K).app (op U.1)).hom from RingHom.ext hcC] at h2
  let _ : Scheme.Over U.1.toScheme (Spec (.of K)) := ⟨U.1.ι ≫ (X ↘ Spec (.of K))⟩
  have := TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (X ↘ Spec (.of K)) (Scheme.topologicalKrullDim_eq_varietyDim K)
  have : SmoothOfRelativeDimension (X.varietyDim K) (U.1.toScheme ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension (X.varietyDim K) (U.1.ι ≫ (X ↘ Spec (.of K)))
    have : SmoothOfRelativeDimension 0 U.1.ι := inferInstance
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 (X.varietyDim K) U.1.ι _
  have : SmoothOfRelativeDimension n (U.1.toScheme ↘ Spec (.of K)) := by
    let fU : U.1.toScheme ⟶ Spec (.of K) := U.1.ι ≫ (X ↘ Spec (.of K))
    have : IsAffine U.1.toScheme := U.2; let eU := openSectionsTopIso U.1
    refine ⟨fun _ ↦ ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top _, trivial, le_top, ?_⟩⟩
    change RingHom.IsStandardSmoothOfRelativeDimension n (fU.appLE ⊤ ⊤ le_top).hom
    rw [show (fU.appLE ⊤ ⊤ le_top).hom = (eU.hom.hom).comp
        ((((X.baseRingToStructurePresheaf K).app (op U.1)).hom).comp
          (Scheme.ΓSpecIso (.of K)).hom.hom)
      by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
        X.baseRingToStructurePresheaf_app_eq_appLE K, ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp, appLE_comp_openSectionsTopIso U.1]]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
        eU.commRingCatIsoToRingEquiv hK_std)
  let x₀ : U.1.toScheme := Classical.arbitrary U.1
  exact (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply K (X.varietyDim K) x₀).symm.trans
    (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply K n x₀)

private lemma varietyDim_eq_of_isBirational {K : Type u} [Field K] {W Y : Scheme.{u}}
    [Scheme.Over W (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral W]
    [LocallyOfFiniteType (W ↘ Spec (.of K))] [IsIntegral Y]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (p : W ⟶ Y) [p.IsOver (Spec (.of K))]
    [IsBirational p] : W.varietyDim K = Y.varietyDim K := by
  have := Scheme.varietyDim_le_of_isDominant K p
  let ΩY : Y.Opens := p.maxIsoOpen; let ΩW : W.Opens := p ⁻¹ᵁ ΩY
  have : Nonempty ΩY := ⟨⟨genericPoint Y, by
    obtain ⟨y, hy⟩ := (inferInstance : IsBirational p).dense_maxIsoOpen.nonempty
    exact ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_open ΩY.isOpen hy⟩⟩
  have : Nonempty ΩW := inferInstance
  have : IsIntegral ΩY.toScheme := isIntegral_of_isOpenImmersion ΩY.ι
  have : IsIntegral ΩW.toScheme := isIntegral_of_isOpenImmersion ΩW.ι
  let _ : ΩY.toScheme.Over (Spec (.of K)) := ⟨ΩY.ι ≫ (Y ↘ Spec (.of K))⟩
  let _ : ΩW.toScheme.Over (Spec (.of K)) := ⟨ΩW.ι ≫ (W ↘ Spec (.of K))⟩
  have : ΩY.ι.IsOver (Spec (.of K)) := ⟨rfl⟩; have : ΩW.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (ΩY.toScheme ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType ΩY.ι _ inferInstance inferInstance
  have : LocallyOfFiniteType (ΩW.toScheme ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType ΩW.ι _ inferInstance inferInstance
  let pΩ : ΩW.toScheme ⟶ ΩY.toScheme := p ∣_ ΩY
  have : IsIso pΩ := p.isIso_morphismRestrict_maxIsoOpen
  have hpΩ_over : pΩ.IsOver (Spec (.of K)) := ⟨by
    change (p ∣_ ΩY) ≫ (ΩY.ι ≫ (Y ↘ Spec (.of K))) = ΩW.ι ≫ (W ↘ Spec (.of K))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over p (Spec (.of K))]⟩
  have : (inv pΩ).IsOver (Spec (.of K)) := ⟨by
    change inv pΩ ≫ (ΩW.ι ≫ (W ↘ Spec (.of K))) = ΩY.ι ≫ (Y ↘ Spec (.of K))
    rw [IsIso.inv_comp_eq]; exact (comp_over pΩ (Spec (.of K))).symm⟩
  have := Scheme.varietyDim_eq_of_isOpenImmersion K ΩW.ι
  have := Scheme.varietyDim_eq_of_isOpenImmersion K ΩY.ι
  have := Scheme.varietyDim_le_of_isDominant K (inv pΩ); omega

/-! ### Part 4: Exterior Differentials, Divisorial Sheaf Bridge, and Jacobian Order Identity -/

private abbrev extDiffMod (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials K)

private def canonicalSheafObjIsoExtDiff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
    (canonicalSheaf K X).obj ≅ extDiffMod K X n :=
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  ((SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoDeterminant K X n)) ≪≫ eqToIso (by
    change ((FiniteLocallyFreeSheaf.determinant X n).obj
      (fixedRankRelativeDifferentials K X n)).obj = extDiffMod K X n
    rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj])

private def sheafWedge {Y : Scheme.{u}} (M : Y.Modules) (b : ℕ) (W : Y.Opens)
    (m : Fin b → Γ(M, W)) : Γ(((SheafOfModules.exteriorPower Y.sheaf b).obj M : Y.Modules), W) :=
  (SheafOfModules.exteriorPowerIso b M).inv.val.app (.op W)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) b).obj M.val)).app (.op W)
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (.op W)) m))

private lemma sheafWedge_map {Y : Scheme.{u}} (M : Y.Modules) (b : ℕ) {U V : Y.Opens}
    (j : V ⟶ U) (m : Fin b → Γ(M, U)) :
    (Scheme.Modules.presheaf ((SheafOfModules.exteriorPower Y.sheaf b).obj M)).map j.op
        (sheafWedge M b U m) = sheafWedge M b V (fun i ↦ M.presheaf.map j.op (m i)) := by
  let ε := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) b).obj M.val) ≫
    (SheafOfModules.forget _).map (SheafOfModules.exteriorPowerIso b M).inv
  exact (PresheafOfModules.naturality_apply ε j.op (ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (.op U)) m)).symm.trans <|
    congrArg (fun y ↦ ε.app (.op V) y)
      (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk b M.val j.op m)

private lemma restrictExteriorPowerIso_hom_app_sheafWedge {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (b : ℕ) (W : Y.Opens) (m : Fin b → Γ(M.restrict f, W)) :
    ((restrictExteriorPowerIso f b).hom.app M).val.app (.op W)
        (sheafWedge (M.restrict f) b W m) = sheafWedge M b (f ''ᵁ W) m := by
  rw [restrictExteriorPowerIso_hom_app]
  exact SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Y.sheaf) (R := X.sheaf) (Scheme.Modules.restrictRingCatSheafHom f) b M (.op W) m

private def affineExtDiffEquiv (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (b : ℕ) (U : X.affineOpens) :
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    ↥(⋀[Γ(X, U.1)]^b Ω[Γ(X, U.1)⁄K]) ≃ₗ[Γ(X, U.1)] Γ(extDiffMod K X b, U.1) :=
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : U.2.fromSpec.IsOver (Spec (.of K)) := isOver_fromSpec K X U
  let _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let M : ModuleCat.{u} Γ(X, U.1) := ModuleCat.of Γ(X, U.1) Ω[Γ(X, U.1)⁄K]
  let eIso := tilde.isoTop (M.exteriorPower b) ≪≫ moduleSpecΓFunctor.mapIso
    (tildeExteriorPowerIso b M ≪≫
      (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).mapIso
        ((relativeDifferentialsSpecIso K Γ(X, U.1)).symm ≪≫
          (relativeDifferentialsRestrictIso K U.2.fromSpec).symm) ≪≫
      (restrictExteriorPowerIso U.2.fromSpec b).app (X.relativeDifferentials K))
  eIso.toLinearEquiv.trans ((extDiffMod K X b).fromSpecSectionsEquiv U.2).symm

private lemma affineExtDiffEquiv_ιMulti_D (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (b : ℕ) (U : X.affineOpens) (a : Fin b → Γ(X, U.1)) :
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    affineExtDiffEquiv K X b U
        (exteriorPower.ιMulti Γ(X, U.1) b (fun i ↦ KaehlerDifferential.D K Γ(X, U.1) (a i))) =
      sheafWedge (X.relativeDifferentials K) b U.1
        (fun i ↦ (X.universalDerivation K).d (X := op U.1) (a i)) := by
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : U.2.fromSpec.IsOver (Spec (.of K)) := isOver_fromSpec K X U
  have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let M : ModuleCat.{u} Γ(X, U.1) := ModuleCat.of Γ(X, U.1) Ω[Γ(X, U.1)⁄K]
  let φ : tilde M ⟶ (X.relativeDifferentials K).restrict U.2.fromSpec :=
    (relativeDifferentialsSpecIso K Γ(X, U.1)).inv ≫
      (relativeDifferentialsRestrictIso K U.2.fromSpec).inv
  have hImg : U.2.fromSpec ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  have ha (i : Fin b) :
      (U.2.fromSpec.appIso ⊤).inv (algebraMap Γ(X, U.1) Γ(Spec Γ(X, U.1), ⊤) (a i)) =
        X.presheaf.map (homOfLE hImg.le).op (a i) := by
    have h0 := ConcreteCategory.congr_hom (U.2.presheaf_map_fromSpec_appIso_hom ⊤) (a i)
    simp only [ConcreteCategory.comp_apply] at h0
    exact (congrArg (U.2.fromSpec.appIso ⊤).inv h0.symm).trans (Iso.hom_inv_id_apply _ _)
  have hφ (i : Fin b) :
      φ.val.app (.op ⊤) (tilde.toOpen M ⊤ (KaehlerDifferential.D K Γ(X, U.1) (a i))) =
        (X.relativeDifferentials K).presheaf.map (homOfLE hImg.le).op
          ((X.universalDerivation K).d (X := op U.1) (a i)) := by
    change (relativeDifferentialsRestrictIso K U.2.fromSpec).inv.app ⊤
      ((relativeDifferentialsSpecIso K Γ(X, U.1)).inv.val.app (.op ⊤)
        (tilde.toOpen M ⊤ (KaehlerDifferential.D K Γ(X, U.1) (a i)))) = _
    rw [relativeDifferentialsSpecIso_inv_app_toOpen, relativeDifferentialsRestrictIso_inv_app_d, ha]
    exact (X.universalDerivation K).d_map (homOfLE hImg.le).op (a i)
  dsimp only [affineExtDiffEquiv]
  refine (LinearEquiv.trans_apply ..).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  refine Eq.trans ?_ (Scheme.Modules.fromSpecSectionsEquiv_apply _ _ _).symm
  let f3 := ((SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).map φ).val.app (.op ⊤)
  let f4 := ((restrictExteriorPowerIso U.2.fromSpec b).hom.app
    (X.relativeDifferentials K)).val.app (.op ⊤)
  exact (((congrArg f4 ((congrArg f3 (tildeExteriorPowerIso_hom_toOpen_mk b M ⊤
    (fun i ↦ KaehlerDifferential.D K Γ(X, U.1) (a i)))).trans
    (SheafOfModules.exteriorPower_map_val_app_mk b φ (.op ⊤) _))).trans
    (restrictExteriorPowerIso_hom_app_sheafWedge U.2.fromSpec (X.relativeDifferentials K) b ⊤
      _)).trans (congrArg (sheafWedge (X.relativeDifferentials K) b (U.2.fromSpec ''ᵁ ⊤))
    (funext hφ))).trans (sheafWedge_map (X.relativeDifferentials K) b (homOfLE hImg.le) _).symm

private def extDiffRestrictIso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (j : X' ⟶ X)
    [IsOpenImmersion j] [j.IsOver (Spec (.of K))] (n : ℕ) :
    (extDiffMod K X n).restrict j ≅ extDiffMod K X' n :=
  ((restrictExteriorPowerIso j n).app (X.relativeDifferentials K)).symm ≪≫
    (SheafOfModules.exteriorPower X'.sheaf n).mapIso (relativeDifferentialsRestrictIso K j)

private lemma extDiffRestrictIso_hom_app_sheafWedge (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (j : X' ⟶ X)
    [IsOpenImmersion j] [j.IsOver (Spec (.of K))] (n : ℕ) (Q : X'.Opens)
    (a : Fin n → Γ(X, j ''ᵁ Q)) :
    (extDiffRestrictIso K j n).hom.app Q (((extDiffMod K X n).restrictAppIso j Q).inv
        (sheafWedge (X.relativeDifferentials K) n (j ''ᵁ Q)
          (fun i ↦ (X.universalDerivation K).d (X := op (j ''ᵁ Q)) (a i)))) =
      sheafWedge (X'.relativeDifferentials K) n Q
        (fun i ↦ (X'.universalDerivation K).d (X := op Q) ((j.appIso Q).hom (a i))) := by
  let M := X.relativeDifferentials K
  let x := sheafWedge (M.restrict j) n Q (fun i ↦ (X.universalDerivation K).d (a i))
  have hstep1 : (((restrictExteriorPowerIso j n).inv.app M).val.app (.op Q))
      (((extDiffMod K X n).restrictAppIso j Q).inv
        (sheafWedge M n (j ''ᵁ Q) (fun i ↦ (X.universalDerivation K).d (a i)))) = x := by
    have h0 := restrictExteriorPowerIso_hom_app_sheafWedge j M n Q
      (fun i ↦ (X.universalDerivation K).d (a i))
    change (((restrictExteriorPowerIso j n).inv.app M).val.app (.op Q))
      (sheafWedge M n (j ''ᵁ Q) (fun i ↦ (X.universalDerivation K).d (a i))) = x
    rw [← h0]; change (((restrictExteriorPowerIso j n).hom.app M ≫
      (restrictExteriorPowerIso j n).inv.app M).val.app (.op Q)) x = x
    rw [Iso.hom_inv_id_app]; rfl
  change ((SheafOfModules.exteriorPower X'.sheaf n).map
      (relativeDifferentialsRestrictIso K j).hom).val.app (.op Q)
    ((((restrictExteriorPowerIso j n).inv.app M).val.app (.op Q))
      (((extDiffMod K X n).restrictAppIso j Q).inv
        (sheafWedge M n (j ''ᵁ Q) (fun i ↦ (X.universalDerivation K).d (a i))))) = _
  rw [hstep1]
  exact (SheafOfModules.exteriorPower_map_val_app_mk n (relativeDifferentialsRestrictIso K j).hom
    (.op Q) _).trans (congrArg (sheafWedge (X'.relativeDifferentials K) n Q)
    (funext fun i ↦ relativeDifferentialsRestrictIso_hom_app_d K j Q (a i)))

private lemma modulesHom_naturality_apply {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app f V (M.presheaf.map i.op s) =
      N.presheaf.map i.op (Scheme.Modules.Hom.app f U s) :=
  PresheafOfModules.naturality_apply f.val i.op s

private lemma isDominant_of_openImmersion {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)

private lemma localEquation_of_iso_extDiff {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    {D : SchemeWeilDivisor X} (hD : D.IsLocallyPrincipal) {n : ℕ}
    (Φ : sheaf D ≅ extDiffMod K X n) (U : X.affineOpens) [Nonempty U.1]
    (c : MvPolynomial (Fin n) K →+* Γ(X, U.1))
    (hcC : ∀ a : K, c (MvPolynomial.C a) = ((X.baseRingToStructurePresheaf K).app (op U.1)).hom a)
    (hcet : let _ := c.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) K) Γ(X, U.1)) :
    let η : Γ(extDiffMod K X n, U.1) := sheafWedge (X.relativeDifferentials K) n U.1
      (fun i ↦ (X.universalDerivation K).d (X := op U.1) (c (MvPolynomial.X i)))
    let g := Scheme.rationalFunctionsEquiv U.1 ((sheafι D).app U.1 (Φ.inv.app U.1 η))
    g ≠ 0 ∧ ∀ y : CodimensionOnePoint X, y.1 ∈ U.1 → X.ord g y.1 = -D y := by
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(X, U.1) := c.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(X, U.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcC a).symm
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(X, U.1) := inferInstance
  let η : Γ(extDiffMod K X n, U.1) := sheafWedge (X.relativeDifferentials K) n U.1
    (fun i ↦ (X.universalDerivation K).d (X := op U.1) (c (MvPolynomial.X i)))
  let g := Scheme.rationalFunctionsEquiv U.1 ((sheafι D).app U.1 (Φ.inv.app U.1 η))
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have := (X.germToFunctionField U.1).hom.domain_nontrivial
    have hη0 : η = 0 := (ConcreteCategory.bijective_of_isIso (Φ.inv.app U.1)).injective <|
      (sheafι_app_injective D U.1 <| ((Scheme.rationalFunctionsEquiv U.1).injective
        (h0.trans (map_zero _).symm)).trans (map_zero _).symm).trans (map_zero _).symm
    dsimp only [η] at hη0
    rw [← affineExtDiffEquiv_ιMulti_D K X n U (fun i ↦ c (MvPolynomial.X i))] at hη0
    refine exteriorPower_ιMulti_ne_zero
      (formallyEtaleKaehlerBasis (K := K) (R := Γ(X, U.1)) (n := n)) ?_
    rw [show ⇑(formallyEtaleKaehlerBasis (K := K) (R := Γ(X, U.1)) (n := n)) =
      fun i ↦ KaehlerDifferential.D K Γ(X, U.1) (c (MvPolynomial.X i)) from
      funext formallyEtaleKaehlerBasis_apply]
    exact (affineExtDiffEquiv K X n U).injective (hη0.trans (map_zero _).symm)
  refine ⟨hg_ne, fun y hyU ↦ le_antisymm ?_
    ((mem_sections.mp (sheafι_app_mem D U.1 (Φ.inv.app U.1 η)) y hyU).resolve_left hg_ne)⟩
  obtain ⟨U', hyU', f', hf'⟩ := isLocallyPrincipal_iff.mp hD y.1
  obtain ⟨r, hr_le, hxr⟩ := U.2.exists_basicOpen_le (V := U') ⟨y.1, hyU'⟩ hyU
  let U₀ : X.affineOpens := ⟨X.basicOpen r, U.2.basicOpen r⟩
  have hU₀_le_U : U₀.1 ≤ U.1 := X.basicOpen_le r; have : Nonempty U₀.1 := ⟨⟨y.1, hxr⟩⟩
  let _ : Algebra K Γ(X, U₀.1) := ((X.baseRingToStructurePresheaf K).app (op U₀.1)).hom.toAlgebra
  let res : Γ(X, U.1) →+* Γ(X, U₀.1) := (X.presheaf.map (homOfLE hU₀_le_U).op).hom
  let _ : Algebra Γ(X, U.1) Γ(X, U₀.1) := res.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(X, U₀.1) := (res.comp c).toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(X, U₀.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change ((X.baseRingToStructurePresheaf K).app (op U₀.1)).hom a = res (c (MvPolynomial.C a))
      rw [hcC a]; simpa [res] using congrArg (fun f ↦ f.hom a)
        ((X.baseRingToStructurePresheaf K).naturality (homOfLE hU₀_le_U).op)
  have : IsScalarTower (MvPolynomial (Fin n) K) Γ(X, U.1) Γ(X, U₀.1) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := U.2.isLocalization_basicOpen r; have _ : Algebra.FormallyEtale Γ(X, U.1) Γ(X, U₀.1) :=
    Algebra.FormallyEtale.of_isLocalization (.powers r)
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(X, U₀.1) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) Γ(X, U.1) Γ(X, U₀.1)
  let t : Γ(sheaf D, U₀.1) := sectionMk _ (rationalFunctionsEquiv_symm_mem_sections (D := D)
    (U := U₀.1) (c := ((Additive.toMul f' : X.functionFieldˣ)⁻¹ : X.functionField)) fun z hz ↦ by
      rw [Scheme.ord_inv, ← orderAt_apply, ← hf' z (hr_le hz)])
  obtain ⟨a, ha⟩ := exteriorPower_exists_smul_ιMulti
    (formallyEtaleKaehlerBasis (K := K) (R := Γ(X, U₀.1)) (n := n))
    ((affineExtDiffEquiv K X n U₀).symm (Φ.hom.app U₀.1 t))
  have hs_eq : t = a • ((sheaf D).presheaf.map (homOfLE hU₀_le_U).op (Φ.inv.app U.1 η)) := by
    have hη_res : (extDiffMod K X n).presheaf.map (homOfLE hU₀_le_U).op η =
        affineExtDiffEquiv K X n U₀ (exteriorPower.ιMulti Γ(X, U₀.1) n
          (formallyEtaleKaehlerBasis (K := K) (R := Γ(X, U₀.1)) (n := n))) := by
      refine (sheafWedge_map (X.relativeDifferentials K) n (homOfLE hU₀_le_U) _).trans ?_
      rw [show (fun i ↦ (X.relativeDifferentials K).presheaf.map (homOfLE hU₀_le_U).op
          ((X.universalDerivation K).d (X := op U.1) (c (MvPolynomial.X i)))) =
        fun i ↦ (X.universalDerivation K).d (X := op U₀.1) (res (c (MvPolynomial.X i))) from
        funext fun i ↦ ((X.universalDerivation K).d_map (homOfLE hU₀_le_U).op _).symm,
        ← affineExtDiffEquiv_ιMulti_D K X n U₀ (fun i ↦ res (c (MvPolynomial.X i)))]
      exact congrArg (affineExtDiffEquiv K X n U₀ ∘ exteriorPower.ιMulti Γ(X, U₀.1) n)
        (funext fun i ↦ (formallyEtaleKaehlerBasis_apply i).symm)
    have h1 := congrArg (Φ.inv.app U₀.1) (show Φ.hom.app U₀.1 t =
      a • ((extDiffMod K X n).presheaf.map (homOfLE hU₀_le_U).op η) by
      rw [hη_res, ← map_smul, ← ha, LinearEquiv.apply_symm_apply])
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, Scheme.Modules.Hom.app_smul] at h1
    exact h1.trans (congrArg (a • ·) (modulesHom_naturality_apply Φ.inv (homOfLE hU₀_le_U) η))
  have hq_eq : ((Additive.toMul f' : X.functionFieldˣ)⁻¹ : X.functionField) =
      X.germToFunctionField U₀.1 a * g := by
    have h1 := congrArg (fun s ↦ rationalFunctionsEquiv U₀.1 ((sheafι D).app U₀.1 s)) hs_eq
    rwa [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply, Scheme.Modules.Hom.app_smul, map_smul,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      modulesHom_naturality_apply (sheafι D) (homOfLE hU₀_le_U) _,
      Scheme.rationalFunctionsEquiv_map (homOfLE hU₀_le_U)] at h1
  have ha_ne : X.germToFunctionField U₀.1 a ≠ 0 := fun h0 ↦
    inv_ne_zero (Units.ne_zero _) (by rwa [h0, zero_mul] at hq_eq)
  have hord := congrArg (fun q ↦ X.ord q y.1) hq_eq
  rw [Scheme.ord_inv, ← orderAt_apply, ← hf' y (hr_le hxr), X.ord_mul ha_ne hg_ne] at hord
  have := Scheme.ord_germToFunctionField_nonneg a (show y.1 ∈ U₀.1 from hxr)
  change -D y = X.ord (X.germToFunctionField U₀.1 a) y.1 + X.ord g y.1 at hord
  change X.ord g y.1 ≤ -D y; omega

private def mkRatFunApp {U : Scheme.{u}} [IsIntegral U] (M : U.Modules) (W : U.Opens) [Nonempty W]
    (fn : Γ(M, W) → U.functionField) (hadd : ∀ s t, fn (s + t) = fn s + fn t)
    (hsmul : ∀ (r : Γ(U, W)) (s : Γ(M, W)), fn (r • s) = U.germToFunctionField W r * fn s) :
    M.val.obj (op W) ⟶ (Scheme.rationalFunctions U).val.obj (op W) :=
  ModuleCat.ofHom
    { toFun := fun s ↦ (rationalFunctionsEquiv W).symm (fn s)
      map_add' := fun s t ↦ (congrArg _ (hadd s t)).trans (map_add _ _ _)
      map_smul' := fun r s ↦ (congrArg (rationalFunctionsEquiv W).symm
        (hsmul (id r : Γ(U, W)) (id s : Γ(M, W)))).trans
          (_root_.map_smul (rationalFunctionsEquiv W).symm (id r : Γ(U, W)) (fn s)) }

private def openImmersionDivisorIso {U X : Scheme.{u}} [IsIntegral U] [IsNormalScheme U]
    [IsLocallyNoetherian U] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (D : SchemeWeilDivisor X) (D_U : SchemeWeilDivisor U)
    (hD : ∀ u : CodimensionOnePoint U, ∃ x : CodimensionOnePoint X, j u.1 = x.1 ∧ D_U u = D x) :
    { e : (sheaf D).restrict j ≅ sheaf D_U //
      ∀ (W : U.Opens) [Nonempty W] [Nonempty (j ''ᵁ W)] (s : Γ((sheaf D).restrict j, W)),
        have := isDominant_of_openImmersion j
        rationalFunctionsEquiv W ((sheafι D_U).app W (e.hom.app W s)) = j.functionFieldMap
          (rationalFunctionsEquiv (j ''ᵁ W) ((sheafι D).app (j ''ᵁ W)
            (((sheaf D).restrictAppIso j W).hom s))) } := by
  have := isDominant_of_openImmersion j
  have hne_img (W : U.Opens) [Nonempty W] : Nonempty (j ''ᵁ W) :=
    ⟨⟨j (Classical.arbitrary W).1, ⟨(Classical.arbitrary W).1, (Classical.arbitrary W).2, rfl⟩⟩⟩
  let rfn (W : U.Opens) [Nonempty W] (s : Γ((sheaf D).restrict j, W)) :=
    have := hne_img W; j.functionFieldMap (rationalFunctionsEquiv (j ''ᵁ W)
      ((sheafι D).app (j ''ᵁ W) (((sheaf D).restrictAppIso j W).hom s)))
  let appHom (W : U.Opens) [Nonempty W] :
      ((sheaf D).restrict j).val.obj (op W) ⟶ (Scheme.rationalFunctions U).val.obj (op W) :=
    mkRatFunApp ((sheaf D).restrict j) W (rfn W) (fun _ _ ↦ by simp only [rfn, map_add])
      fun r s ↦ by
        have := hne_img W; dsimp only [rfn]
        have hgerm : j.functionFieldMap (X.germToFunctionField (j ''ᵁ W) ((j.appIso W).inv r)) =
            U.germToFunctionField W r :=
          (ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap (j ''ᵁ W)) _).trans
            (by simp only [CommRingCat.comp_apply]
                rw [show j.app (j ''ᵁ W) ((j.appIso W).inv r) = U.presheaf.map
                  (eqToHom (j.preimage_image_eq W)).op r from congr($(j.appIso_inv_app W) r)]
                exact U.presheaf.germ_res_apply _ (genericPoint U) _ r)
        rw [Scheme.Modules.smul_restrictAppIso_hom_apply, Scheme.Modules.Hom.app_smul, map_smul,
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hgerm]
  have happ (W : U.Opens) [Nonempty W] (s : Γ((sheaf D).restrict j, W)) :
      rationalFunctionsEquiv W (appHom W s) = rfn W s :=
    (rationalFunctionsEquiv W).apply_symm_apply (rfn W s)
  let φ := Scheme.rationalFunctionsHom ((sheaf D).restrict j) appHom fun {W V} _ _ i s ↦ by
    have := hne_img W; have := hne_img V; apply (rationalFunctionsEquiv V).injective
    rw [happ V, Scheme.rationalFunctionsEquiv_map (X := U) i (appHom W s), happ W]
    dsimp only [rfn]; congr 1
    let k : j ''ᵁ V ⟶ j ''ᵁ W := homOfLE (j.image_mono (leOfHom i))
    rw [Scheme.Modules.map_restrictAppIso_hom_apply j (sheaf D) i.op s,
      modulesHom_naturality_apply (sheafι D) k _, Scheme.rationalFunctionsEquiv_map k]
  have hφ_eval (W : U.Opens) [Nonempty W] (s) : rationalFunctionsEquiv W (φ.app W s) = rfn W s :=
    (congrArg (rationalFunctionsEquiv W) (Scheme.rationalFunctionsHom_app _ _ _ W s)).trans
      (happ W s)
  have hφ (W : U.Opens) (s) : φ.app W s ∈ sections D_U W := mem_sections.mpr fun u hu ↦ by
    have : Nonempty W := ⟨⟨u.1, hu⟩⟩; have := hne_img W; rw [hφ_eval W s]
    obtain ⟨x, hjx, hcoeff⟩ := hD u
    rcases mem_sections.mp (sheafι_app_mem D (j ''ᵁ W)
      (((sheaf D).restrictAppIso j W).hom s)) x ⟨u.1, hu, hjx⟩ with hq0 | hord
    · exact Or.inl (by simp [rfn, hq0])
    · right; dsimp only [rfn]; rw [Scheme.ord_functionFieldMap j _ u.1, hjx]
      change -D_U u ≤ X.ord _ x.1; rw [hcoeff]; exact hord
  have : IsIso (sheafLift D_U φ hφ) := isIso_sheafLift D_U φ hφ
    (Scheme.rationalFunctionsHom_app_injective _ _ _ fun W _ s₁ s₂ hs ↦ by
      have := hne_img W
      exact (ConcreteCategory.bijective_of_isIso ((sheaf D).restrictAppIso j W).hom).1
        (sheafι_app_injective D (j ''ᵁ W) ((rationalFunctionsEquiv (j ''ᵁ W)).injective
          ((ConcreteCategory.bijective_of_isIso j.functionFieldMap).1
            (show rfn W s₁ = rfn W s₂ by rw [← happ W s₁, ← happ W s₂, hs])))))
    fun W t ht ↦ by
      rcases isEmpty_or_nonempty W with hWempty | _
      · have := Scheme.subsingleton_rationalFunctions W ((Opens.not_nonempty_iff_eq_bot W).mp
          fun hne ↦ not_nonempty_iff.mpr hWempty hne.to_subtype)
        exact ⟨0, Subsingleton.elim _ _⟩
      · have := hne_img W; let q_U := rationalFunctionsEquiv W t
        let q_X := (IsBirational.functionFieldRingEquiv j).symm q_U
        have hq_map := IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply j q_U
        have ht_X : (rationalFunctionsEquiv (j ''ᵁ W)).symm q_X ∈ sections D (j ''ᵁ W) := by
          rw [mem_sections_iff, LinearEquiv.apply_symm_apply]; by_cases hq0 : q_U = 0
          · exact Or.inl (by simp [q_X, hq0])
          · right; intro x ⟨w, hwW, hjw⟩; have hjw' : j w = x.1 := hjw
            let u : CodimensionOnePoint U :=
              ⟨w, (coheight_eq_of_isOpenImmersion j (x := w)).symm.trans (hjw'.symm ▸ x.2)⟩
            obtain ⟨x', hjx', hcoeff'⟩ := hD u; change -D x ≤ X.ord q_X x.1
            rw [show D x = D_U u from (Subtype.ext (hjx'.symm.trans hjw')) ▸ hcoeff'.symm,
              show X.ord q_X x.1 = U.ord q_U w by
                rw [← hq_map, Scheme.ord_functionFieldMap j q_X w, hjw']]
            exact ((mem_sections_iff.mp ht).resolve_left hq0) u hwW
        refine ⟨((sheaf D).restrictAppIso j W).inv (sectionMk _ ht_X),
          (rationalFunctionsEquiv W).injective ?_⟩
        rw [hφ_eval W]; dsimp only [rfn]; rw [Iso.inv_hom_id_apply, sheafι_app_sectionMk,
          LinearEquiv.apply_symm_apply, hq_map]
  refine ⟨asIso (sheafLift D_U φ hφ), fun W _ _ s ↦ ?_⟩
  simpa only [asIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    hφ_eval W s] using congrArg (rationalFunctionsEquiv W) (ConcreteCategory.congr_hom
      (congrArg (fun f ↦ f.app W) (sheafLift_ι D_U φ hφ)) s)

private lemma aut_sheaf_rationalFunctionsMul {Ω : Scheme.{u}} [IsIntegral Ω] [IsNormalScheme Ω]
    [IsNoetherian Ω] {D : SchemeWeilDivisor Ω} (hD : D.IsLocallyPrincipal)
    (ψ : sheaf D ≅ sheaf D) :
    ∃ c₀ : Ω.functionFieldˣ,
      (∀ (Q : Ω.Opens) [Nonempty Q] (s : Γ(sheaf D, Q)),
        rationalFunctionsEquiv Q ((sheafι D).app Q (ψ.hom.app Q s)) =
          (c₀ : Ω.functionField) * rationalFunctionsEquiv Q ((sheafι D).app Q s)) ∧
      (∀ v : CodimensionOnePoint Ω, Ω.ord (c₀ : Ω.functionField) v.1 = 0) := by
  obtain ⟨c₀, hc₀⟩ := hD.exists_rationalFunctionsMul_eq (ψ.hom ≫ sheafι D)
  obtain ⟨c₁, hc₁⟩ := hD.exists_rationalFunctionsMul_eq (ψ.inv ≫ sheafι D)
  have hmul_of : ∀ {φ : sheaf D ⟶ sheaf D} {c}
      (_ : φ ≫ sheafι D = sheafι D ≫ Scheme.rationalFunctionsMul Ω c)
      (Q : Ω.Opens) [Nonempty Q] (s : Γ(sheaf D, Q)),
      rationalFunctionsEquiv Q ((sheafι D).app Q (φ.app Q s)) =
        c * rationalFunctionsEquiv Q ((sheafι D).app Q s) := fun h Q _ s ↦ by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app] using
      congrArg (fun f ↦ rationalFunctionsEquiv Q (f.app Q s)) h
  have hprod : c₁ * c₀ = 1 := by
    obtain ⟨U₀, s₀, hs₀⟩ := hD.exists_sheafι_app_ne_zero
    have : Nonempty U₀ := by
      by_contra hne; have := Scheme.subsingleton_rationalFunctions U₀
        ((Opens.not_nonempty_iff_eq_bot U₀).mp fun h ↦ hne h.to_subtype)
      exact hs₀ (Subsingleton.elim _ _)
    have hq0 : rationalFunctionsEquiv U₀ ((sheafι D).app U₀ s₀) ≠ 0 :=
      fun h ↦ hs₀ ((rationalFunctionsEquiv U₀).injective (h.trans (map_zero _).symm))
    have h1 := hmul_of hc₁ U₀ (ψ.hom.app U₀ s₀); rw [show ψ.inv.app U₀ (ψ.hom.app U₀ s₀) = s₀ by
      change (ψ.hom ≫ ψ.inv).app U₀ s₀ = s₀; rw [Iso.hom_inv_id]; rfl,
      hmul_of hc₀ U₀ s₀, ← mul_assoc] at h1
    exact mul_right_cancel₀ hq0 (h1.symm.trans (one_mul _).symm)
  have hc₀_ne : c₀ ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ one_ne_zero)
  have hc₁_ne : c₁ ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ one_ne_zero)
  refine ⟨Units.mk0 c₀ hc₀_ne, hmul_of hc₀, fun v ↦ ?_⟩
  obtain ⟨U, hvU, f, hf⟩ := isLocallyPrincipal_iff.mp hD v.1; have : Nonempty U := ⟨⟨v.1, hvU⟩⟩
  let s := sectionMk _ (rationalFunctionsEquiv_symm_mem_sections (D := D) (U := U)
    (c := ((Additive.toMul f : Ω.functionFieldˣ)⁻¹ : Ω.functionField)) fun z hz ↦ by
      rw [Scheme.ord_inv, ← orderAt_apply, ← hf z hz])
  have hord_of : ∀ {φ : sheaf D ⟶ sheaf D} {c} (_ : c ≠ 0)
      (_ : φ ≫ sheafι D = sheafι D ≫ Scheme.rationalFunctionsMul Ω c), 0 ≤ Ω.ord c v.1 :=
    fun {φ} _ hc h ↦ by
      have hs_val : rationalFunctionsEquiv U ((sheafι D).app U s) =
          ((Additive.toMul f : Ω.functionFieldˣ)⁻¹ : Ω.functionField) := by
        rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
      have hf_ne : ((Additive.toMul f : Ω.functionFieldˣ)⁻¹ : Ω.functionField) ≠ 0 :=
        inv_ne_zero (Units.ne_zero _)
      have hm := (mem_sections.mp (sheafι_app_mem D U (φ.app U s)) v hvU).resolve_left
        (by rw [hmul_of h U s, hs_val]; exact mul_ne_zero hc hf_ne)
      rw [hmul_of h U s, hs_val, Ω.ord_mul hc hf_ne, Scheme.ord_inv, ← orderAt_apply,
        ← hf v hvU] at hm; omega
  have := hord_of hc₀_ne hc₀; have := hord_of hc₁_ne hc₁
  have : Ω.ord c₁ v.1 + Ω.ord c₀ v.1 = 0 := by
    rw [← Ω.ord_mul hc₁_ne hc₀_ne, hprod]; exact congrFun (Scheme.ord_one (X := Ω)) v.1
  change Ω.ord c₀ v.1 = 0; omega

private lemma baseRing_appLE {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of K))] (U : Y.Opens) (V : X.Opens) (hVU : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V hVU).hom (((Y.baseRingToStructurePresheaf K).app (op U)).hom a) =
      ((X.baseRingToStructurePresheaf K).app (op V)).hom a := by
  have h1 := Scheme.Hom.appLE_comp_appLE f (Y ↘ Spec (.of K)) ⊤ U V le_top hVU
  have h2 : (f ≫ (Y ↘ Spec (.of K))).appLE ⊤ V le_top = (X ↘ Spec (.of K)).appLE ⊤ V le_top := by
    congr 1; exact comp_over f (Spec (.of K))
  rw [X.baseRingToStructurePresheaf_app_eq_appLE K, Y.baseRingToStructurePresheaf_app_eq_appLE K]
  exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·) (h1.trans h2)) a

private lemma res_comp_appIso_hom {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {U : Y.Opens} {Q : X.Opens} (hQU : j ''ᵁ Q ≤ U) :
    Y.presheaf.map (homOfLE hQU).op ≫ (j.appIso Q).hom =
      j.appLE U Q (fun z hz ↦ hQU ⟨z, hz, rfl⟩) := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.appIso_hom]
  rw [← Category.assoc, j.naturality (homOfLE hQU).op, Category.assoc, ← Functor.map_comp]; rfl

private lemma kaehler_D_map_sum {K R S : Type u} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] {n : ℕ}
    {x : R} {u : Fin n → R} {a : Fin n → R}
    (hx : KaehlerDifferential.D K R x = ∑ k : Fin n, a k • KaehlerDifferential.D K R (u k)) :
    KaehlerDifferential.D K S (algebraMap R S x) =
      ∑ k : Fin n, algebraMap R S (a k) • KaehlerDifferential.D K S (algebraMap R S (u k)) := by
  rw [← KaehlerDifferential.map_D K K R S, hx, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [(KaehlerDifferential.map K K R S).map_smul, ← IsScalarTower.algebraMap_smul S (a k),
      KaehlerDifferential.map_D]

private lemma eval_restrict_extDiff_iso {K : Type u} [Field K] {Ω X : Scheme.{u}}
    [Scheme.Over Ω (Spec (.of K))] [Scheme.Over X (Spec (.of K))] [IsIntegral Ω] [IsNormalScheme Ω]
    [IsLocallyNoetherian Ω] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    (j : Ω ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of K))]
    {D : SchemeWeilDivisor X} {D_Ω : SchemeWeilDivisor Ω} {n : ℕ}
    (e : (sheaf D).restrict j ≅ sheaf D_Ω)
    (he : ∀ (W : Ω.Opens) [Nonempty W] [Nonempty (j ''ᵁ W)] (s : Γ((sheaf D).restrict j, W)),
      have := isDominant_of_openImmersion j
      rationalFunctionsEquiv W ((sheafι D_Ω).app W (e.hom.app W s)) = j.functionFieldMap
        (rationalFunctionsEquiv (j ''ᵁ W) ((sheafι D).app (j ''ᵁ W)
          (((sheaf D).restrictAppIso j W).hom s))))
    (Φ : sheaf D ≅ extDiffMod K X n) (U : X.Opens) [Nonempty U]
    (Q : Ω.Opens) [Nonempty Q] [Nonempty (j ''ᵁ Q)] (hQU : j ''ᵁ Q ≤ U) (a : Fin n → Γ(X, U)) :
    let Ψ := e.symm ≪≫ (Scheme.Modules.restrictFunctor j).mapIso Φ ≪≫ extDiffRestrictIso K j n
    have := isDominant_of_openImmersion j
    rationalFunctionsEquiv Q ((sheafι D_Ω).app Q (Ψ.inv.app Q
      (sheafWedge (Ω.relativeDifferentials K) n Q (fun i ↦ (Ω.universalDerivation K).d (X := op Q)
        ((j.appIso Q).hom (X.presheaf.map (homOfLE hQU).op (a i))))))) =
      j.functionFieldMap (rationalFunctionsEquiv U ((sheafι D).app U (Φ.inv.app U
        (sheafWedge (X.relativeDifferentials K) n U
          (fun i ↦ (X.universalDerivation K).d (X := op U) (a i)))))) := by
  intro Ψ _
  let η_U := sheafWedge (X.relativeDifferentials K) n U
    (fun i ↦ (X.universalDerivation K).d (X := op U) (a i))
  let s_U := (sheaf D).presheaf.map (homOfLE hQU).op (Φ.inv.app U η_U)
  let s_Ω := e.hom.app Q (((sheaf D).restrictAppIso j Q).inv s_U)
  let η_Q := sheafWedge (Ω.relativeDifferentials K) n Q (fun i ↦
    (Ω.universalDerivation K).d (X := op Q)
      ((j.appIso Q).hom (X.presheaf.map (homOfLE hQU).op (a i))))
  have hΨ_s : Ψ.hom.app Q s_Ω = η_Q := by
    have hnat : Φ.hom.app (j ''ᵁ Q) s_U = (extDiffMod K X n).presheaf.map (homOfLE hQU).op η_U := by
      simpa only [show Φ.hom.app U (Φ.inv.app U η_U) = η_U by
        change (Φ.inv ≫ Φ.hom).app U η_U = η_U; rw [Iso.inv_hom_id]; rfl] using
        modulesHom_naturality_apply Φ.hom (homOfLE hQU) (Φ.inv.app U η_U)
    have h1 : (extDiffRestrictIso K j n).hom.app Q
        (((Scheme.Modules.restrictFunctor j).map Φ.hom).app Q
          (((sheaf D).restrictAppIso j Q).inv s_U)) = η_Q := by
      change (extDiffRestrictIso K j n).hom.app Q
        (((extDiffMod K X n).restrictAppIso j Q).inv (Φ.hom.app (j ''ᵁ Q) s_U)) = η_Q
      rw [hnat, (sheafWedge_map (X.relativeDifferentials K) n (homOfLE hQU) _).trans <|
        congrArg (sheafWedge (X.relativeDifferentials K) n (j ''ᵁ Q)) (funext fun i ↦
          ((X.universalDerivation K).d_map (homOfLE hQU).op (a i)).symm)]
      exact extDiffRestrictIso_hom_app_sheafWedge K j n Q _
    have heinv : e.inv.app Q s_Ω = ((sheaf D).restrictAppIso j Q).inv s_U := by
      change (e.hom ≫ e.inv).app Q _ = _; rw [Iso.hom_inv_id]; rfl
    simpa [Ψ, heinv] using h1
  rw [show Ψ.inv.app Q η_Q = s_Ω by
    rw [← hΨ_s]; change (Ψ.hom ≫ Ψ.inv).app Q s_Ω = s_Ω; rw [Iso.hom_inv_id]; rfl, he Q]
  simp only [Iso.inv_hom_id_apply, s_U]
  rw [modulesHom_naturality_apply (sheafι D) (homOfLE hQU) _,
    Scheme.rationalFunctionsEquiv_map (homOfLE hQU)]

private lemma jacobian_order_identity {K : Type u} [Field K] [PerfectField K] {Y W : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] [Scheme.Over W (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [hY_sm : Y.IsSmoothVarietyOver K] [IsIntegral W] [IsNormalScheme W]
    [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of K))] (p : W ⟶ Y) [p.IsOver (Spec (.of K))]
    [IsModification p] {K_Y : SchemeWeilDivisor Y} {K_W : SchemeWeilDivisor W}
    (hcomp : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    (w : CodimensionOnePoint W) (U : Y.affineOpens) (hwU : p (w : W) ∈ U.1)
    {n : ℕ} (c : MvPolynomial (Fin n) K →+* Γ(Y, U.1))
    (hcC : ∀ a : K, c (MvPolynomial.C a) = ((Y.baseRingToStructurePresheaf K).app (op U.1)).hom a)
    (hcet : let _ := c.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) K) Γ(Y, U.1)) :
    ∃ (V_W : W.affineOpens) (hVW_le : V_W.1 ≤ p ⁻¹ᵁ U.1) (_ : w.1 ∈ V_W.1)
      (c_W : MvPolynomial (Fin n) K →+* Γ(W, V_W.1))
      (_ : ∀ a : K, c_W (MvPolynomial.C a) =
        ((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom a)
      (_ : let _ := c_W.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) K) Γ(W, V_W.1))
      (A : Matrix (Fin n) (Fin n) Γ(W, V_W.1)),
      (let _ : Algebra K Γ(W, V_W.1) :=
          ((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom.toAlgebra
       ∀ i : Fin n,
         KaehlerDifferential.D K Γ(W, V_W.1)
           ((p.appLE U.1 V_W.1 hVW_le).hom (c (MvPolynomial.X i))) =
           ∑ k : Fin n, A i k • KaehlerDifferential.D K Γ(W, V_W.1) (c_W (MvPolynomial.X k))) ∧
      have : Nonempty V_W.1 := ⟨⟨w.1, ‹w.1 ∈ V_W.1›⟩⟩
      W.germToFunctionField V_W.1 A.det ≠ 0 ∧
      SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w =
        1 + (W.ord (W.germToFunctionField V_W.1 A.det) w.1 : ℝ) := by
  have : Smooth (Y ↘ Spec (.of K)) := hY_sm.toSmooth; have : Nonempty U.1 := ⟨⟨p w.1, hwU⟩⟩
  let W_sm : W.Opens := (W ↘ Spec (.of K)).smoothLocus
  let _ : W_sm.toScheme.Over (Spec (.of K)) := ⟨W_sm.ι ≫ (W ↘ Spec (.of K))⟩
  have : Smooth (W_sm.toScheme ↘ Spec (.of K)) :=
    Scheme.Hom.smooth_smoothLocus_ι_comp (W ↘ Spec (.of K))
  have hw_sm : w.1 ∈ W_sm := by
    change w.1 ∈ (W_sm : Set W); rw [(W ↘ Spec (.of K)).smoothLocus_eq_regularLocus_of_perfectField]
    exact CodimensionOnePoint.mem_regularLocus_of_isNormalScheme w
  have : Nonempty W_sm := ⟨⟨w.1, hw_sm⟩⟩; have : W_sm.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsIntegral W_sm.toScheme := isIntegral_of_isOpenImmersion W_sm.ι
  have : LocallyOfFiniteType (W_sm.toScheme ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType W_sm.ι _ inferInstance inferInstance
  let Ω0 : W.Opens := W_sm ⊓ p ⁻¹ᵁ U.1; have hΩ0_sm : Smooth (Ω0.ι ≫ (W ↘ Spec (.of K))) := by
    rw [show Ω0.ι ≫ (W ↘ Spec (.of K)) = W.homOfLE inf_le_left ≫ (W_sm.toScheme ↘ Spec (.of K)) by
      change _ = W.homOfLE inf_le_left ≫ (W_sm.ι ≫ (W ↘ Spec (.of K)))
      rw [← Category.assoc, W.homOfLE_ι]]; infer_instance
  obtain ⟨V_W, hVW_Ω0, hwVW, m, c_W0, hcW0C, hcW0et⟩ :=
    exists_affineOpen_etale_chart_le Ω0 ⟨hw_sm, hwU⟩ hΩ0_sm
  have hVW_sm : V_W.1 ≤ W_sm := hVW_Ω0.trans inf_le_left; have : Nonempty V_W.1 := ⟨⟨w.1, hwVW⟩⟩
  have hVW_le : V_W.1 ≤ p ⁻¹ᵁ U.1 := hVW_Ω0.trans inf_le_right
  let V_Wa : W_sm.toScheme.affineOpens := ⟨W_sm.ι ⁻¹ᵁ V_W.1,
    V_W.2.preimage_of_isOpenImmersion W_sm.ι (by rwa [Scheme.Opens.opensRange_ι])⟩
  have hImg_VW' : W_sm.ι ''ᵁ V_Wa.1 = V_W.1 := by
    ext z; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨⟨z, hVW_sm h⟩, h, rfl⟩⟩
  have : Nonempty V_Wa.1 := ⟨⟨⟨w.1, hw_sm⟩, hwVW⟩⟩
  let eVW := W.presheaf.mapIso (eqToIso hImg_VW').op ≪≫ W_sm.ι.appIso V_Wa.1
  have heVW_hom : eVW.hom = W_sm.ι.appLE V_W.1 V_Wa.1 (fun _ h ↦ h) := by
    simp only [eVW, Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appIso_hom]
    rw [← Category.assoc,
      show W.presheaf.map (eqToIso hImg_VW').op.hom = W.presheaf.map (eqToHom hImg_VW').op from rfl,
      W_sm.ι.naturality (eqToHom hImg_VW').op, Category.assoc, ← Functor.map_comp]; rfl
  let c_W'0 : MvPolynomial (Fin m) K →+* Γ(W_sm.toScheme, V_Wa.1) := eVW.hom.hom.comp c_W0
  have hcW'0C (a : K) : c_W'0 (MvPolynomial.C a) =
      ((W_sm.toScheme.baseRingToStructurePresheaf K).app (op V_Wa.1)).hom a := by
    simp only [c_W'0, RingHom.comp_apply, hcW0C a, heVW_hom]
    exact baseRing_appLE W_sm.ι V_W.1 V_Wa.1 (fun _ h ↦ h) a
  have hcW'0et : let _ := c_W'0.toAlgebra;
      Algebra.Etale (MvPolynomial (Fin m) K) Γ(W_sm.toScheme, V_Wa.1) := by
    let _ := c_W0.toAlgebra; let _ := c_W'0.toAlgebra
    exact (RingHom.etale_algebraMap (R := MvPolynomial (Fin m) K)).mp <|
      RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mpr <|
        RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ eVW.commRingCatIsoToRingEquiv
          (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
            ((RingHom.etale_algebraMap (R := MvPolynomial (Fin m) K)).mpr hcW0et))
  have hdimY := varietyDim_eq_of_etale_chart U c hcC hcet
  have hdimWsm := varietyDim_eq_of_etale_chart V_Wa c_W'0 hcW'0C hcW'0et
  cases show m = n by
    rw [← hdimWsm, Scheme.varietyDim_eq_of_isOpenImmersion K W_sm.ι,
      varietyDim_eq_of_isBirational p, hdimY]
  have := TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (Y ↘ Spec (.of K)) (by rw [Scheme.topologicalKrullDim_eq_varietyDim K, hdimY])
  have := TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (W_sm.toScheme ↘ Spec (.of K)) (by rw [Scheme.topologicalKrullDim_eq_varietyDim K, hdimWsm])
  let Φ_Y : sheaf K_Y ≅ extDiffMod K Y n :=
    Classical.choice ((SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth K K_Y).mp hcomp.1) ≪≫
      canonicalSheafObjIsoExtDiff K Y n
  let K_W_sm := restrictOpen W_sm K_W; let eWsm_div := restrictSheafIsoSheafRestrictOpen W_sm K_W
  let Φ_W : sheaf K_W_sm ≅ extDiffMod K W_sm.toScheme n :=
    eWsm_div.symm ≪≫ Classical.choice hcomp.2.1 ≪≫ canonicalSheafObjIsoExtDiff K W_sm.toScheme n
  have hKY_lp := isLocallyPrincipal_of_isCanonicalDivisor_of_smooth K hcomp.1
  have hKWsm_lp := isLocallyPrincipal_of_isCanonicalDivisor_of_smooth K
    ((SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth K K_W_sm).mpr
      ⟨eWsm_div.symm ≪≫ Classical.choice hcomp.2.1⟩)
  let η_U : Γ(extDiffMod K Y n, U.1) := sheafWedge (Y.relativeDifferentials K) n U.1
    (fun i ↦ (Y.universalDerivation K).d (X := op U.1) (c (MvPolynomial.X i)))
  let g_Y := rationalFunctionsEquiv U.1 ((sheafι K_Y).app U.1 (Φ_Y.inv.app U.1 η_U))
  obtain ⟨hgY_ne, hgY_ord⟩ := localEquation_of_iso_extDiff hKY_lp Φ_Y U c hcC hcet
  let η_VW : Γ(extDiffMod K W_sm.toScheme n, V_Wa.1) :=
    sheafWedge (W_sm.toScheme.relativeDifferentials K) n V_Wa.1
      (fun i ↦ (W_sm.toScheme.universalDerivation K).d (X := op V_Wa.1) (c_W'0 (MvPolynomial.X i)))
  let g_Wsm := rationalFunctionsEquiv V_Wa.1 ((sheafι K_W_sm).app V_Wa.1 (Φ_W.inv.app V_Wa.1 η_VW))
  obtain ⟨hgWsm_ne, hgWsm_ord⟩ :=
    localEquation_of_iso_extDiff hKWsm_lp Φ_W V_Wa c_W'0 hcW'0C hcW'0et
  have hpull_KY : SchemeRealWeilDivisor.pullbackRCartier p (WeilDivisor.toRealWeilDivisor K_Y + 0)
      hRC_Y w = -(W.ord (p.functionFieldMap g_Y) w.1 : ℝ) := by
    let C_Y := hKY_lp.cartierDivisorOfIsNormalScheme
    have hcoeff := Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
      (Scheme.CartierDivisor.pullback p C_Y) w hwU _
      (Scheme.CartierDivisor.pullback_restrict_of_restrict_eq_rationalUnitClass p C_Y U.1 _
        (hKY_lp.cartierDivisorOfIsNormalScheme_restrict U.1
          (Additive.ofMul (Units.mk0 g_Y hgY_ne)⁻¹) fun y hy ↦ by
            rw [orderAt_apply]; change K_Y y = Y.ord g_Y⁻¹ y.1
            rw [Scheme.ord_inv, hgY_ord y hy, neg_neg])).symm
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq p hRC_Y
      (show Scheme.RealCartierDivisor.toSchemeRealWeilDivisor ((1 : ℝ) ⊗ₜ[ℤ] C_Y) =
        WeilDivisor.toRealWeilDivisor K_Y + 0 by simp [C_Y])]
    simp only [Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul,
      WeilDivisor.toRealWeilDivisor_apply]
    change (WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_Y).toWeilDivisor w : ℝ) = _
    rw [hcoeff]; change (W.ord (p.functionFieldMap g_Y⁻¹) w.1 : ℝ) = _
    rw [map_inv₀, Scheme.ord_inv, Int.cast_neg]
  let g_W := (IsBirational.functionFieldRingEquiv W_sm.ι).symm g_Wsm
  have hgW_map : W_sm.ι.functionFieldMap g_W = g_Wsm :=
    IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply W_sm.ι g_Wsm
  have hgW_ne : g_W ≠ 0 := fun h0 ↦ (show g_Wsm ≠ 0 from hgWsm_ne) (by rw [← hgW_map, h0, map_zero])
  have hgW_ord : W.ord g_W w.1 = -K_W w := by
    let w_pt : W_sm.toScheme := ⟨w.1, hw_sm⟩; let w_sm : CodimensionOnePoint W_sm.toScheme :=
      ⟨w_pt, (coheight_eq_of_isOpenImmersion W_sm.ι (x := w_pt)).symm.trans w.2⟩
    have h1 : W_sm.toScheme.ord g_Wsm w_pt = -K_W_sm w_sm := hgWsm_ord w_sm hwVW
    rw [← hgW_map, Scheme.ord_functionFieldMap W_sm.ι g_W w_pt] at h1
    change W.ord g_W w.1 = -WeilDivisor.coeff (restrictOpen W_sm K_W) w_sm at h1
    rwa [coeff_restrictOpen] at h1
  let Ω_Y : Y.Opens := p.maxIsoOpen; let Ω_W : W.Opens := p ⁻¹ᵁ Ω_Y
  have : Nonempty Ω_Y := ⟨⟨genericPoint Y, by
    obtain ⟨y, hy⟩ := (inferInstance : IsBirational p).dense_maxIsoOpen.nonempty
    exact ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_open Ω_Y.isOpen hy⟩⟩
  have : Nonempty Ω_W := inferInstance
  have : IsIso (p ∣_ Ω_Y) := p.isIso_morphismRestrict_maxIsoOpen
  have : IsIntegral Ω_W.toScheme := isIntegral_of_isOpenImmersion Ω_W.ι
  let _ : Ω_W.toScheme.Over (Spec (.of K)) := ⟨Ω_W.ι ≫ (W ↘ Spec (.of K))⟩
  have : Ω_W.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hΩW_le : Ω_W ≤ W_sm := by
    have : Smooth (Ω_W.ι ≫ (W ↘ Spec (.of K))) := by
      rw [show Ω_W.ι ≫ (W ↘ Spec (.of K)) = (p ∣_ Ω_Y) ≫ (Ω_Y.ι ≫ (Y ↘ Spec (.of K))) by
        rw [← comp_over p (Spec (.of K)), ← Category.assoc, ← morphismRestrict_ι, Category.assoc]]
      infer_instance
    change (Ω_W : Set W) ⊆ (W_sm : Set W)
    rw [(W ↘ Spec (.of K)).smoothLocus_eq_regularLocus_of_perfectField]
    exact (Scheme.isRegular_opens_iff_subset_regularLocus Ω_W).mp
      (IsRegular.of_smooth (Ω_W.ι ≫ (W ↘ Spec (.of K))))
  let j_Y : Ω_W.toScheme ⟶ Y := (p ∣_ Ω_Y) ≫ Ω_Y.ι
  have hjY_eq : j_Y = Ω_W.ι ≫ p := morphismRestrict_ι p Ω_Y
  have : IsOpenImmersion j_Y := inferInstance; have := isDominant_of_openImmersion j_Y
  have : j_Y.IsOver (Spec (.of K)) := ⟨by
    change j_Y ≫ (Y ↘ Spec (.of K)) = Ω_W.ι ≫ (W ↘ Spec (.of K))
    rw [hjY_eq, Category.assoc, comp_over p (Spec (.of K))]⟩
  let j_W : Ω_W.toScheme ⟶ W_sm.toScheme := W.homOfLE hΩW_le
  have : j_W.IsOver (Spec (.of K)) := ⟨by
    change j_W ≫ (W_sm.ι ≫ (W ↘ Spec (.of K))) = Ω_W.ι ≫ (W ↘ Spec (.of K))
    rw [← Category.assoc, W.homOfLE_ι]⟩
  let D_Ω := restrictOpen Ω_W K_W; have hDΩ_Y (v : CodimensionOnePoint Ω_W.toScheme) :
      ∃ y : CodimensionOnePoint Y, j_Y v.1 = y.1 ∧ D_Ω v = K_Y y := by
    obtain ⟨y, hpy, hcoeff⟩ := hcomp.2.2 (SchemeWeilDivisor.openCodimensionOneInclusion Ω_W v)
      (by rw [Scheme.Hom.mem_exceptionalLocus_iff, not_not]; exact v.1.2)
    exact ⟨y, by rw [hjY_eq]; exact hpy, (coeff_restrictOpen Ω_W K_W v).trans hcoeff⟩
  have hDΩ_lp : D_Ω.IsLocallyPrincipal := isLocallyPrincipal_iff.mpr fun x ↦ by
    obtain ⟨U', hxU', f', hf'⟩ := isLocallyPrincipal_iff.mp hKY_lp (j_Y x)
    refine ⟨j_Y ⁻¹ᵁ U', hxU',
      Additive.ofMul (Units.map j_Y.functionFieldMap.hom.toMonoidHom (Additive.toMul f')),
      fun v hv ↦ ?_⟩
    obtain ⟨y, hjyv, hcoeff⟩ := hDΩ_Y v; rw [orderAt_apply]
    change D_Ω v = Ω_W.toScheme.ord
      (j_Y.functionFieldMap ((Additive.toMul f' : Y.functionFieldˣ) : Y.functionField)) v.1
    rw [hcoeff, Scheme.ord_functionFieldMap j_Y _ v.1, hjyv, ← orderAt_apply, ← hf' y (hjyv ▸ hv)]
    rfl
  let eΩ_Y := openImmersionDivisorIso j_Y K_Y D_Ω hDΩ_Y
  let eΩ_W := openImmersionDivisorIso j_W K_W_sm D_Ω fun v ↦ by
    let u : CodimensionOnePoint W_sm.toScheme :=
      ⟨j_W v.1, (coheight_eq_of_isOpenImmersion j_W).trans v.2⟩
    refine ⟨u, rfl, ?_⟩
    change WeilDivisor.coeff (restrictOpen Ω_W K_W) v = WeilDivisor.coeff (restrictOpen W_sm K_W) u
    rw [coeff_restrictOpen, coeff_restrictOpen]
    exact congrArg (WeilDivisor.coeff K_W) <| Subtype.ext <| by
      change Ω_W.ι v.1 = W_sm.ι (j_W v.1); rw [← Scheme.Hom.comp_apply, W.homOfLE_ι]
  let Ψ₁ := eΩ_Y.1.symm ≪≫ (Scheme.Modules.restrictFunctor j_Y).mapIso Φ_Y ≪≫
    extDiffRestrictIso K j_Y n
  let Ψ₂ := eΩ_W.1.symm ≪≫ (Scheme.Modules.restrictFunctor j_W).mapIso Φ_W ≪≫
    extDiffRestrictIso K j_W n
  obtain ⟨c_Ω, hcΩ_mul, hcΩ_ord⟩ := aut_sheaf_rationalFunctionsMul hDΩ_lp (Ψ₁ ≪≫ Ψ₂.symm)
  have := isDominant_of_openImmersion j_W; have := isDominant_of_openImmersion Ω_W.ι
  let c_Y : Y.functionFieldˣ :=
    (Units.mapEquiv (IsBirational.functionFieldRingEquiv j_Y).toMulEquiv).symm c_Ω
  have hcY_map : j_Y.functionFieldMap (c_Y : Y.functionField) =
      (c_Ω : Ω_W.toScheme.functionField) :=
    IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply j_Y _
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have : Nonempty (p ⁻¹ᵁ (⊤ : Y.Opens)) := inferInstance
  obtain ⟨u_Y, hu_Y⟩ := Scheme.exists_unit_germToFunctionField_of_isNormalScheme (U := ⊤)
    (f := c_Y) fun y _ ↦ by
      have hy_max := mem_maxIsoOpen_of_coheight_eq_one p y
      let v_pt : Ω_W.toScheme := inv (p ∣_ Ω_Y) ⟨y.1, hy_max⟩; have hjYv : j_Y v_pt = y.1 := by
        change ((inv (p ∣_ Ω_Y) ≫ (p ∣_ Ω_Y)) ≫ Ω_Y.ι) ⟨y.1, hy_max⟩ = y.1; simp
      have h1 := hcΩ_ord ⟨v_pt,
        (coheight_eq_of_isOpenImmersion j_Y (x := v_pt)).symm.trans (hjYv.symm ▸ y.2)⟩
      rwa [← hcY_map, Scheme.ord_functionFieldMap j_Y _ v_pt, hjYv] at h1
  let c_W₀ : W.functionFieldˣ := Units.map p.functionFieldMap.hom.toMonoidHom c_Y
  have hcW₀_ord : W.ord (c_W₀ : W.functionField) w.1 = 0 :=
    (Scheme.mem_range_regularUnitToFunctionField_iff_forall_ord_eq_zero
      (U := p ⁻¹ᵁ (⊤ : Y.Opens)) c_W₀).mp ⟨Units.map (p.app ⊤).hom.toMonoidHom u_Y,
        (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap ⊤) _).symm.trans
          (congrArg p.functionFieldMap hu_Y)⟩ w trivial
  let _ : Algebra K Γ(W, V_W.1) := ((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(W, V_W.1) := c_W0.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(W, V_W.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcW0C a).symm
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(W, V_W.1) :=
    let _ := hcW0et; inferInstance
  let b_VW := formallyEtaleKaehlerBasis (K := K) (R := Γ(W, V_W.1)) (n := n)
  let A : Matrix (Fin n) (Fin n) Γ(W, V_W.1) := Matrix.of fun i k ↦
    b_VW.repr (KaehlerDifferential.D K Γ(W, V_W.1)
      ((p.appLE U.1 V_W.1 hVW_le).hom (c (MvPolynomial.X i)))) k
  have hA_eq (i : Fin n) : KaehlerDifferential.D K Γ(W, V_W.1)
        ((p.appLE U.1 V_W.1 hVW_le).hom (c (MvPolynomial.X i))) =
      ∑ k : Fin n, A i k • KaehlerDifferential.D K Γ(W, V_W.1) (c_W0 (MvPolynomial.X k)) :=
    (b_VW.sum_repr _).symm.trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [formallyEtaleKaehlerBasis_apply]; rfl)
  obtain ⟨Q₀, hQ₀_aff, hηQ₀, hQ₀_sub⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Ω_W.toScheme ∈ Ω_W.ι ⁻¹ᵁ V_W.1 from
      ((genericPoint_spec Ω_W.toScheme).specializes (Set.mem_univ (⟨genericPoint W,
        ((genericPoint_spec W).specializes (Set.mem_univ (Classical.arbitrary Ω_W).1)).mem_open
          Ω_W.isOpen (Classical.arbitrary Ω_W).2⟩ : Ω_W.toScheme))).mem_open
        (Ω_W.ι ⁻¹ᵁ V_W.1).isOpen
        (((genericPoint_spec W).specializes (Set.mem_univ w.1)).mem_open V_W.1.isOpen hwVW))
  let Q : Ω_W.toScheme.affineOpens := ⟨Q₀, hQ₀_aff⟩; have hQ_le_U : j_Y ''ᵁ Q.1 ≤ U.1 := by
    rintro _ ⟨q, hq, rfl⟩; rw [hjY_eq]; exact hVW_le (hQ₀_sub hq)
  have hQ_le_VWa : j_W ''ᵁ Q.1 ≤ V_Wa.1 := by
    rintro _ ⟨q, hq, rfl⟩; change W_sm.ι (j_W q) ∈ V_W.1
    rw [← Scheme.Hom.comp_apply, W.homOfLE_ι]; exact hQ₀_sub hq
  have : Nonempty Q.1 := ⟨⟨genericPoint Ω_W.toScheme, hηQ₀⟩⟩
  have : Nonempty (j_Y ''ᵁ Q.1) := ⟨⟨j_Y (genericPoint Ω_W.toScheme), ⟨_, hηQ₀, rfl⟩⟩⟩
  have : Nonempty (j_W ''ᵁ Q.1) := ⟨⟨j_W (genericPoint Ω_W.toScheme), ⟨_, hηQ₀, rfl⟩⟩⟩
  let resQ : Γ(W, V_W.1) →+* Γ(Ω_W.toScheme, Q.1) := (Ω_W.ι.appLE V_W.1 Q.1 hQ₀_sub).hom
  let q_Y : Fin n → Γ(Ω_W.toScheme, Q.1) := fun i ↦
    (j_Y.appIso Q.1).hom (Y.presheaf.map (homOfLE hQ_le_U).op (c (MvPolynomial.X i)))
  let q_W : Fin n → Γ(Ω_W.toScheme, Q.1) := fun i ↦
    (j_W.appIso Q.1).hom (W_sm.toScheme.presheaf.map (homOfLE hQ_le_VWa).op
      (c_W'0 (MvPolynomial.X i)))
  have hqY_eq (i) : q_Y i = resQ ((p.appLE U.1 V_W.1 hVW_le).hom (c (MvPolynomial.X i))) :=
    ConcreteCategory.congr_hom ((res_comp_appIso_hom j_Y hQ_le_U).trans
      ((show j_Y.appLE U.1 Q.1 _ = (Ω_W.ι ≫ p).appLE U.1 Q.1 _ by congr 1).trans
        (Scheme.Hom.appLE_comp_appLE Ω_W.ι p U.1 V_W.1 Q.1 hVW_le hQ₀_sub).symm))
      (c (MvPolynomial.X i))
  have hqW_eq (i) : q_W i = resQ (c_W0 (MvPolynomial.X i)) :=
    ConcreteCategory.congr_hom (show eVW.hom ≫ W_sm.toScheme.presheaf.map (homOfLE hQ_le_VWa).op ≫
        (j_W.appIso Q.1).hom = Ω_W.ι.appLE V_W.1 Q.1 hQ₀_sub by
      rw [res_comp_appIso_hom j_W hQ_le_VWa, heVW_hom]
      exact (Scheme.Hom.appLE_comp_appLE j_W W_sm.ι V_W.1 V_Wa.1 Q.1 (fun _ h ↦ h) _).trans
        (by congr 1; exact W.homOfLE_ι hΩW_le)) (c_W0 (MvPolynomial.X i))
  let η₁ : Γ(extDiffMod K Ω_W.toScheme n, Q.1) := sheafWedge (Ω_W.toScheme.relativeDifferentials K)
    n Q.1 (fun i ↦ (Ω_W.toScheme.universalDerivation K).d (X := op Q.1) (q_Y i))
  let η₂ : Γ(extDiffMod K Ω_W.toScheme n, Q.1) := sheafWedge (Ω_W.toScheme.relativeDifferentials K)
    n Q.1 (fun i ↦ (Ω_W.toScheme.universalDerivation K).d (X := op Q.1) (q_W i))
  have hη_rel : η₁ = resQ A.det • η₂ := by
    let _ : Algebra K Γ(Ω_W.toScheme, Q.1) :=
      ((Ω_W.toScheme.baseRingToStructurePresheaf K).app (op Q.1)).hom.toAlgebra
    let _ : Algebra Γ(W, V_W.1) Γ(Ω_W.toScheme, Q.1) := resQ.toAlgebra
    have : IsScalarTower K Γ(W, V_W.1) Γ(Ω_W.toScheme, Q.1) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (baseRing_appLE Ω_W.ι V_W.1 Q.1 hQ₀_sub a).symm
    have hwedge := exteriorPower_ιMulti_matrix
      (fun i ↦ KaehlerDifferential.D K Γ(Ω_W.toScheme, Q.1) (q_Y i))
      (fun k ↦ KaehlerDifferential.D K Γ(Ω_W.toScheme, Q.1) (q_W k)) (A.map resQ) fun i ↦ by
        simpa only [hqY_eq i, hqW_eq, Matrix.map_apply, RingHom.algebraMap_toAlgebra] using
          kaehler_D_map_sum (S := Γ(Ω_W.toScheme, Q.1)) (hA_eq i)
    rw [show (A.map resQ).det = resQ A.det from (RingHom.map_det resQ A).symm] at hwedge
    have h1 := congrArg (affineExtDiffEquiv K Ω_W.toScheme n Q) hwedge
    rwa [affineExtDiffEquiv_ιMulti_D, map_smul, affineExtDiffEquiv_ιMulti_D] at h1
  have hff_eq_Ω : (c_Ω : Ω_W.toScheme.functionField) * j_Y.functionFieldMap g_Y =
      Ω_W.toScheme.germToFunctionField Q.1 (resQ A.det) * j_W.functionFieldMap g_Wsm := by
    have h1 := congrArg
      (fun x ↦ rationalFunctionsEquiv Q.1 ((sheafι D_Ω).app Q.1 (Ψ₂.inv.app Q.1 x))) hη_rel
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, eval_restrict_extDiff_iso j_W eΩ_W.1 eΩ_W.2 Φ_W V_Wa.1 Q.1
        hQ_le_VWa (fun i ↦ c_W'0 (MvPolynomial.X i)),
      show Ψ₂.inv.app Q.1 η₁ = (Ψ₁ ≪≫ Ψ₂.symm).hom.app Q.1 (Ψ₁.inv.app Q.1 η₁) by
        change _ = Ψ₂.inv.app Q.1 ((Ψ₁.inv ≫ Ψ₁.hom).app Q.1 η₁); rw [Iso.inv_hom_id]; rfl,
      hcΩ_mul Q.1 (Ψ₁.inv.app Q.1 η₁), eval_restrict_extDiff_iso j_Y eΩ_Y.1 eΩ_Y.2 Φ_Y U.1 Q.1
        hQ_le_U (fun i ↦ c (MvPolynomial.X i))] at h1
    exact h1
  have hff_eq_W : (c_W₀ : W.functionField) * p.functionFieldMap g_Y =
      W.germToFunctionField V_W.1 A.det * g_W := by
    have hjY_ff (x : Y.functionField) :
        j_Y.functionFieldMap x = Ω_W.ι.functionFieldMap (p.functionFieldMap x) := by
      have h : ∀ {f₁ f₂ : Ω_W.toScheme ⟶ Y} [IsDominant f₁] [IsDominant f₂],
          f₁ = f₂ → f₁.functionFieldMap x = f₂.functionFieldMap x := by rintro _ _ _ _ rfl; rfl
      rw [h hjY_eq, Scheme.Hom.functionFieldMap_comp]; rfl
    have hjW_ff : j_W.functionFieldMap g_Wsm = Ω_W.ι.functionFieldMap g_W := by
      have h : ∀ {f₁ f₂ : Ω_W.toScheme ⟶ W} [IsDominant f₁] [IsDominant f₂],
          f₁ = f₂ → f₁.functionFieldMap g_W = f₂.functionFieldMap g_W := by rintro _ _ _ _ rfl; rfl
      rw [← hgW_map, ← h (W.homOfLE_ι hΩW_le), Scheme.Hom.functionFieldMap_comp]; rfl
    have hgerm_det : Ω_W.toScheme.germToFunctionField Q.1 (resQ A.det) =
        Ω_W.ι.functionFieldMap (W.germToFunctionField V_W.1 A.det) :=
      (Ω_W.toScheme.presheaf.germ_res_apply (homOfLE hQ₀_sub) (genericPoint Ω_W.toScheme) hηQ₀
        (Ω_W.ι.app V_W.1 A.det)).trans (by
          simpa only [CommRingCat.comp_apply] using (ConcreteCategory.congr_hom
            (Ω_W.ι.germToFunctionField_functionFieldMap V_W.1) A.det).symm)
    exact Ω_W.ι.functionFieldMap.hom.injective <| by
      rw [map_mul, map_mul, ← hgerm_det, ← hjW_ff, ← hjY_ff g_Y,
        show Ω_W.ι.functionFieldMap (c_W₀ : W.functionField) = (c_Ω : Ω_W.toScheme.functionField)
          from (hjY_ff (c_Y : Y.functionField)).symm.trans hcY_map]
      exact hff_eq_Ω
  have hpgY_ne : p.functionFieldMap g_Y ≠ 0 :=
    fun h0 ↦ hgY_ne (p.functionFieldMap.hom.injective (h0.trans (map_zero _).symm))
  have hdetA_ne : W.germToFunctionField V_W.1 A.det ≠ 0 :=
    left_ne_zero_of_mul (hff_eq_W ▸ mul_ne_zero (Units.ne_zero c_W₀) hpgY_ne)
  have hord_id : W.ord (W.germToFunctionField V_W.1 A.det) w.1 =
      K_W w + W.ord (p.functionFieldMap g_Y) w.1 := by
    have h := congrArg (fun q ↦ W.ord q w.1) hff_eq_W
    rw [W.ord_mul (Units.ne_zero c_W₀) hpgY_ne, W.ord_mul hdetA_ne hgW_ne, hcW₀_ord, zero_add,
      hgW_ord] at h; omega
  refine ⟨V_W, hVW_le, hwVW, c_W0, hcW0C, hcW0et, A, hA_eq, hdetA_ne, ?_⟩
  rw [SchemeWeilDivisor.logDiscrepancy_def]; simp only [Finsupp.sub_apply,
    WeilDivisor.toRealWeilDivisor_apply, hpull_KY, sub_neg_eq_add]
  have : (W.ord (W.germToFunctionField V_W.1 A.det) w.1 : ℝ) =
      (K_W w : ℝ) + (W.ord (p.functionFieldMap g_Y) w.1 : ℝ) := by exact_mod_cast hord_id
  linarith

/-! ### Part 5: Log Discrepancy Lower Bounds on Smooth Varieties -/

/-- **Log Discrepancy Lower Bound on an Étale Coordinate Chart**: over a perfect field $K$, for any
birational $K$-modification $p : W \to Y$ onto a smooth algebraic variety $Y / K$, compatible
canonical Weil divisors $(K_Y, K_W)$ with $K_Y$ $\mathbb{R}$-Cartier, codimension-one point
$w \in W^{(1)}$, and affine étale chart $c : K[X_1, \dots, X_n] \to \Gamma(Y, U)$ containing $p(w)$,
if regular functions $y_1, \dots, y_n \in \Gamma(Y, U)$ have Jacobian determinant
$\det(\delta_j(y_i)) \notin \mathfrak{p}_{p(w)}$, then for every finite set
$S \subseteq \mathrm{Fin}\,n$ with $y_i \neq 0$ in $K(Y)$ ($i \in S$),
$\sum_{i \in S} \mathrm{ord}_w(p^\# y_i) \le a(w; Y, 0)$. -/
theorem sum_ord_le_logDiscrepancy_of_etale_chart
    {K : Type u} [Field K] [PerfectField K]
    {Y W : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSmoothVarietyOver K]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of K))]
    (p : W ⟶ Y) [p.IsOver (Spec (.of K))] [IsModification p]
    {K_Y : SchemeWeilDivisor Y} {K_W : SchemeWeilDivisor W}
    (hcomp : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    (w : CodimensionOnePoint W) (U : Y.affineOpens) (hwU : p (w : W) ∈ U.1)
    {n : ℕ} (c : MvPolynomial (Fin n) K →+* Γ(Y, U.1))
    (hcC : ∀ a : K, c (MvPolynomial.C a) = ((Y.baseRingToStructurePresheaf K).app (op U.1)).hom a)
    (hcet : let _ := c.toAlgebra; Algebra.Etale (MvPolynomial (Fin n) K) Γ(Y, U.1))
    (y : Fin n → Γ(Y, U.1))
    (hjac :
      let _ : Algebra K Γ(Y, U.1) := ((Y.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      let _ : Algebra (MvPolynomial (Fin n) K) Γ(Y, U.1) := c.toAlgebra
      have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(Y, U.1) :=
        IsScalarTower.of_algebraMap_eq fun a ↦ (hcC a).symm
      have : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(Y, U.1) :=
        let _ := hcet; inferInstance
      let δ : Fin n → Derivation K Γ(Y, U.1) Γ(Y, U.1) := fun j ↦
        ((Algebra.linearMap (MvPolynomial (Fin n) K) Γ(Y, U.1)).compDer
          (MvPolynomial.pderiv j)).extendOfFormallyEtale Γ(Y, U.1)
      (Matrix.of fun i j : Fin n ↦ δ j (y i)).det ∉ (U.2.primeIdealOf ⟨p w.1, hwU⟩).asIdeal)
    (S : Finset (Fin n))
    (hyS : have : Nonempty U.1 := ⟨⟨p w.1, hwU⟩⟩; ∀ i ∈ S, Y.germToFunctionField U.1 (y i) ≠ 0) :
    have : Nonempty U.1 := ⟨⟨p w.1, hwU⟩⟩
    (∑ i ∈ S, (W.ord (p.functionFieldMap (Y.germToFunctionField U.1 (y i))) w.1 : ℝ)) ≤
      SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w := by
  have : Nonempty U.1 := ⟨⟨p w.1, hwU⟩⟩
  obtain ⟨V_W, hVW_le, hwVW, c_W, hcWC, hcWet, A, hA, hdetA_ne, hlog⟩ :=
    jacobian_order_identity p hcomp hRC_Y w U hwU c hcC hcet
  have : Nonempty V_W.1 := ⟨⟨w.1, hwVW⟩⟩; let V := W.presheaf.stalk w.1
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  let φ_p : Γ(Y, U.1) →+* Γ(W, V_W.1) := (p.appLE U.1 V_W.1 hVW_le).hom
  let φ_W : Γ(W, V_W.1) →+* V := (W.presheaf.germ V_W.1 w.1 hwVW).hom
  let _ : Algebra K Γ(Y, U.1) := ((Y.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(Y, U.1) := c.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(Y, U.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcC a).symm
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(Y, U.1) :=
    let _ := hcet; inferInstance
  let _ : Algebra K Γ(W, V_W.1) := ((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) Γ(W, V_W.1) := c_W.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) Γ(W, V_W.1) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcWC a).symm
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) Γ(W, V_W.1) :=
    let _ := hcWet; inferInstance
  let _ : Algebra K V := (φ_W.comp ((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom).toAlgebra
  let _ : Algebra Γ(W, V_W.1) V := φ_W.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) K) V := (φ_W.comp c_W).toAlgebra
  have : IsScalarTower K Γ(W, V_W.1) V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (MvPolynomial (Fin n) K) Γ(W, V_W.1) V :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (MvPolynomial (Fin n) K) V := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change φ_W (((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom a) =
      φ_W (c_W (MvPolynomial.C a)); rw [hcWC a]
  have := V_W.2.isLocalization_stalk ⟨w.1, hwVW⟩; have _ : Algebra.FormallyEtale Γ(W, V_W.1) V :=
    Algebra.FormallyEtale.of_isLocalization (V_W.2.primeIdealOf ⟨w.1, hwVW⟩).asIdeal.primeCompl
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) V :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) Γ(W, V_W.1) V
  let b_V := formallyEtaleKaehlerBasis (K := K) (R := V) (n := n)
  let δ : Fin n → Derivation K Γ(Y, U.1) Γ(Y, U.1) := fun j ↦
    ((Algebra.linearMap (MvPolynomial (Fin n) K) Γ(Y, U.1)).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale Γ(Y, U.1)
  let J_y : Matrix (Fin n) (Fin n) Γ(Y, U.1) := Matrix.of fun i j ↦ δ j (y i)
  let y_V : Fin n → V := fun i ↦ φ_W (φ_p (y i)); let M : Matrix (Fin n) (Fin n) V :=
    Matrix.of fun i j ↦ b_V.repr (KaehlerDifferential.D K V (y_V i)) j
  let _ : Algebra Γ(Y, U.1) V := (φ_W.comp φ_p).toAlgebra
  have : IsScalarTower K Γ(Y, U.1) V := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change φ_W (((W.baseRingToStructurePresheaf K).app (op V_W.1)).hom a) =
      φ_W (φ_p (((Y.baseRingToStructurePresheaf K).app (op U.1)).hom a))
    rw [baseRing_appLE p U.1 V_W.1 hVW_le a]
  have hM_mul : M = J_y.map (φ_W.comp φ_p) * A.map φ_W := by
    ext i k
    have hyi_U : KaehlerDifferential.D K Γ(Y, U.1) (y i) =
        ∑ j : Fin n, J_y i j • KaehlerDifferential.D K Γ(Y, U.1) (c (MvPolynomial.X j)) :=
      ((formallyEtaleKaehlerBasis (K := K) (R := Γ(Y, U.1)) (n := n)).sum_repr _).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by
          rw [formallyEtaleKaehlerBasis_repr_D, formallyEtaleKaehlerBasis_apply]; rfl)
    have h2 : ∀ j : Fin n, KaehlerDifferential.D K V (φ_W (φ_p (c (MvPolynomial.X j)))) =
        ∑ l : Fin n, φ_W (A j l) • b_V l := fun j ↦
      (kaehler_D_map_sum (S := V) (hA j)).trans (Finset.sum_congr rfl fun l _ ↦ by
        rw [formallyEtaleKaehlerBasis_apply]; rfl)
    have hD_yV : KaehlerDifferential.D K V (y_V i) =
        ∑ l : Fin n, (∑ j : Fin n, φ_W (φ_p (J_y i j)) * φ_W (A j l)) • b_V l := by
      change KaehlerDifferential.D K V (algebraMap Γ(Y, U.1) V (y i)) = _
      rw [kaehler_D_map_sum (S := V) hyi_U]
      change ∑ j : Fin n, φ_W (φ_p (J_y i j)) •
        KaehlerDifferential.D K V (φ_W (φ_p (c (MvPolynomial.X j)))) = _
      simp_rw [h2, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul ..).symm
    change b_V.repr (KaehlerDifferential.D K V (y_V i)) k =
      ∑ j : Fin n, φ_W (φ_p (J_y i j)) * φ_W (A j k)
    rw [hD_yV, map_sum]; simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have hunit_J : IsUnit (φ_W (φ_p J_y.det)) := by
    let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk (p w.1)) :=
      (Y.presheaf.germ U.1 (p w.1) hwU).hom.toAlgebra
    have := U.2.isLocalization_stalk ⟨p w.1, hwU⟩
    have hunit_Y := (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk (p w.1))
      (U.2.primeIdealOf ⟨p w.1, hwU⟩).asIdeal J_y.det).mpr hjac
    have hcomm : φ_W (φ_p J_y.det) = p.stalkMap w.1 (Y.presheaf.germ U.1 (p w.1) hwU J_y.det) := by
      simp only [φ_W, φ_p, Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact (W.presheaf.germ_res_apply (homOfLE hVW_le) w.1 hwVW (p.app U.1 J_y.det)).trans
        (ConcreteCategory.congr_hom (p.germ_stalkMap U.1 w.1 hwU) J_y.det).symm
    rw [hcomm]; exact hunit_Y.map (p.stalkMap w.1).hom
  have hdetM_eq : M.det = φ_W (φ_p J_y.det) * φ_W A.det := by
    rw [hM_mul, Matrix.det_mul]
    exact congrArg₂ (· * ·) (RingHom.map_det (φ_W.comp φ_p) J_y).symm (RingHom.map_det φ_W A).symm
  have hφW_detA_ne : φ_W A.det ≠ 0 := fun h0 ↦ hdetA_ne <| by
    rw [← W.algebraMap_germ_eq_germToFunctionField hwVW A.det]
    change algebraMap V W.functionField (φ_W A.det) = 0; rw [h0, map_zero]
  have hgerm_yV : ∀ i : Fin n, algebraMap V W.functionField (y_V i) =
      p.functionFieldMap (Y.germToFunctionField U.1 (y i)) := fun i ↦
    (W.algebraMap_germ_eq_germToFunctionField hwVW (φ_p (y i))).trans <|
      (W.presheaf.germ_res_apply (homOfLE hVW_le) (genericPoint W)
        (((genericPoint_spec W).specializes (Set.mem_univ w.1)).mem_open V_W.1.isOpen hwVW)
        (p.app U.1 (y i))).trans (by simpa only [CommRingCat.comp_apply] using
          (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap U.1) (y i)).symm)
  have hyV_ne : ∀ i ∈ S, y_V i ≠ 0 := fun i hi h0 ↦ hyS i hi <|
    p.functionFieldMap.hom.injective <| by rw [← hgerm_yV i, h0, map_zero, map_zero]
  have hval_det : (addVal V M.det).toNat = (addVal V (φ_W A.det)).toNat := by
    rw [hdetM_eq, AddValuation.map_mul]
    obtain ⟨u, hu⟩ := hunit_J; obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
    rw [show addVal V (φ_W (φ_p J_y.det)) = 0 by
      simpa using IsDiscreteValuationRing.addVal_def (φ_W (φ_p J_y.det)) u hπ 0 (by simp [hu]),
      zero_add]
  have hord_det : (W.ord (W.germToFunctionField V_W.1 A.det) w.1 : ℝ) =
      ((addVal V (φ_W A.det)).toNat : ℝ) := by
    rw [← W.algebraMap_germ_eq_germToFunctionField hwVW A.det]
    exact_mod_cast ord_algebraMap_stalk_eq_addVal w hφW_detA_ne
  have hsum_ord : ∑ i ∈ S, (W.ord (p.functionFieldMap (Y.germToFunctionField U.1 (y i))) w.1 : ℝ) =
      ((∑ i ∈ S, (addVal V (y_V i)).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← hgerm_yV i]; exact_mod_cast ord_algebraMap_stalk_eq_addVal w (hyV_ne i hi)
  dsimp only; rw [hlog, hord_det, hsum_ord, ← hval_det]
  exact_mod_cast dvr_addVal_det_ge_sum_sub_one b_V y_V S hyV_ne
    (hdetM_eq ▸ mul_ne_zero hunit_J.ne_zero hφW_detA_ne)

/-- **Nonnegativity of Discrepancies on Smooth Varieties**: over a perfect field $K$, for any
birational $K$-modification $p : W \to Y$ onto a smooth algebraic variety $Y / K$, compatible
canonical Weil divisors $(K_Y, K_W)$ with $K_Y$ $\mathbb{R}$-Cartier, and codimension-one point
$w \in W^{(1)}$, the log discrepancy satisfies $1 \le a(w; Y, 0)$. -/
theorem one_le_logDiscrepancy_of_smooth
    {K : Type u} [Field K] [PerfectField K]
    {Y W : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [hY_sm : Y.IsSmoothVarietyOver K]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of K))]
    (p : W ⟶ Y) [p.IsOver (Spec (.of K))] [IsModification p]
    {K_Y : SchemeWeilDivisor Y} {K_W : SchemeWeilDivisor W}
    (hcomp : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    (w : CodimensionOnePoint W) :
    (1 : ℝ) ≤ SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w := by
  have : Smooth (Y ↘ Spec (.of K)) := hY_sm.toSmooth
  obtain ⟨U, -, hwU, n, c, hcC, hcet⟩ := exists_affineOpen_etale_chart_le (⊤ : Y.Opens)
    (Opens.mem_top (p w.1)) (inferInstance : Smooth ((⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of K))))
  obtain ⟨V_W, -, hwVW, -, -, -, A, -, -, hlog⟩ :=
    jacobian_order_identity p hcomp hRC_Y w U hwU c hcC hcet
  have : Nonempty V_W.1 := ⟨⟨w.1, hwVW⟩⟩
  linarith [show (0 : ℝ) ≤ (W.ord (W.germToFunctionField V_W.1 A.det) w.1 : ℝ) by
    exact_mod_cast Scheme.ord_germToFunctionField_nonneg A.det hwVW]

-- Non-degenerate witness on `Spec (.of ℚ[X])` with the identity modification and `K = 0`.
example :
    let X := Spec (.of (Polynomial ℚ)); have : IsNormalScheme X := (inferInstance :
      PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X) ℚ).toIsNormalScheme
    have hRC0 : SchemeRealWeilDivisor.IsRCartier
        (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor X) + 0) := by
      simpa using SchemeRealWeilDivisor.isRCartier_zero (X := X)
    (1 : ℝ) ≤ SchemeWeilDivisor.logDiscrepancy (𝟙 X) 0 0 hRC0 0 specRatPolyOrigin := by
  intro X _ hRC0
  exact one_le_logDiscrepancy_of_smooth (𝟙 X)
    (SchemeWeilDivisor.IsCompatibleCanonicalDivisor.refl ℚ
      (isCanonicalDivisor_zero_spec_polynomial ℚ)) hRC0 specRatPolyOrigin

end

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
