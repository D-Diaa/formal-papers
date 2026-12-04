module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.FieldTheory.Separable.Regular
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Regular Galois Group Predicate and Bivariate Polynomial Specialization

This module defines the regular Galois group predicate over `ℚ`
(`PaperLib.IsRegularGaloisGroupRat`) together with bivariate integer polynomial specialization
(`PaperLib.specializeIntRingHom`, `PaperLib.specializeInt`, `PaperLib.specRatRingHom`,
`PaperLib.specRat`, `PaperLib.specSplittingField`, `PaperLib.HasGaloisSpecialization`,
`PaperLib.genericRatFunc`, `PaperLib.IsRegularGaloisModel`), proves the equivalence between
`IsRegularGaloisGroupRat G` and the existence of an integral monic regular Galois model
`f : (ℤ[X])[X]`, and establishes Galois, splitting-field, and polynomial discriminant growth bounds
for specialized splitting fields.

## Main definitions

* `PaperLib.IsRegularGaloisGroupRat`: regular Galois group predicate over `ℚ`.
* `PaperLib.specializeIntRingHom`, `PaperLib.specializeInt`, `PaperLib.specRatRingHom`,
  `PaperLib.specRat`, `PaperLib.specSplittingField`: specialization ring homomorphisms of bivariate
  integer polynomials `f : (ℤ[X])[X]` at integer parameters `t₀ : ℤ` and the resulting splitting
  field inside `AlgebraicClosure ℚ`.
* `PaperLib.HasGaloisSpecialization`: predicate that specializing `f` at `t₀ : ℤ` yields a
  separable polynomial with splitting-field Galois group isomorphic to `G`.
* `PaperLib.genericRatFunc`, `PaperLib.IsRegularGaloisModel`: generic `RatFunc ℚ` bivariate
  evaluation ring homomorphism and integral monic regular Galois model predicate.

## Main results

* `PaperLib.not_isRegularGaloisGroupRat_int`: negative witness for the infinite group
  `Multiplicative ℤ`.
* `PaperLib.isSplittingField_specSplittingField`,
  `PaperLib.finiteDimensional_specSplittingField`, `PaperLib.isGalois_specSplittingField`,
  `PaperLib.exists_root_specSplittingField`, `PaperLib.adjoin_root_le_specSplittingField`:
  splitting-field, finiteness, Galois, and root-subfield containment properties of
  `PaperLib.specSplittingField`.
* `PaperLib.exists_natAbs_discr_specSplittingField_le_pow`: polynomial discriminant growth bound
  `|d_{E_{t₀}}| ≤ C * (max 1 |t₀|) ^ E` for monic `f : (ℤ[X])[X]`.
* `PaperLib.IsRegularGaloisModel.isRegularGaloisGroupRat`,
  `PaperLib.isRegularGaloisGroupRat_iff_exists_isRegularGaloisModel`: equivalence
  `IsRegularGaloisGroupRat G ↔ ∃ f : (ℤ[X])[X], IsRegularGaloisModel f G`.

## References

* G. Malle and B. H. Matzat (1999), *Inverse Galois Theory*, Springer Monographs in Mathematics,
  Springer (DOI: `10.1007/978-3-662-12123-8`).
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Aspects of Mathematics
  **E15**, Vieweg (DOI: `10.1007/978-3-663-10632-6`).
* J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`).
* H. Völklein (1996), *Groups as Galois Groups: An Introduction*, Cambridge Studies in Advanced
  Mathematics **53**, Cambridge University Press (DOI: `10.1017/CBO9780511471117`).
-/

public section

open Complex Finset Module NumberField Polynomial Real
open scoped BigOperators IntermediateField Nat NumberField

namespace PaperLib

/-! ### 1. Regular Galois Group Predicate over `ℚ` -/

section RegularGaloisGroup

/-- Predicate that a group `G` is a regular Galois group over `ℚ`: there exists a finite Galois
extension `E / RatFunc ℚ` that is regular over `ℚ` (`Algebra.IsRegularExtension ℚ E`) with
`Gal(E / RatFunc ℚ) ≃* G`. -/
@[expose] def IsRegularGaloisGroupRat (G : Type*) [Group G] : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Algebra (RatFunc ℚ) E)
    (_ : IsScalarTower ℚ (RatFunc ℚ) E) (_ : FiniteDimensional (RatFunc ℚ) E)
    (_ : IsGalois (RatFunc ℚ) E),
    Algebra.IsRegularExtension ℚ E ∧ Nonempty ((E ≃ₐ[RatFunc ℚ] E) ≃* G)

/-- Definitional unfolding of `PaperLib.IsRegularGaloisGroupRat`. -/
theorem isRegularGaloisGroupRat_def (G : Type*) [Group G] :
    IsRegularGaloisGroupRat G ↔
      ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Algebra (RatFunc ℚ) E)
        (_ : IsScalarTower ℚ (RatFunc ℚ) E) (_ : FiniteDimensional (RatFunc ℚ) E)
        (_ : IsGalois (RatFunc ℚ) E),
        Algebra.IsRegularExtension ℚ E ∧ Nonempty ((E ≃ₐ[RatFunc ℚ] E) ≃* G) :=
  Iff.rfl

/-- Negative witness: the infinite group `Multiplicative ℤ` is not a regular Galois group over `ℚ`,
because any finite Galois extension of `RatFunc ℚ` has a finite Galois group. -/
theorem not_isRegularGaloisGroupRat_int : ¬ IsRegularGaloisGroupRat (Multiplicative ℤ) := by
  rintro ⟨E, _, _, _, _, _, _, _, ⟨e⟩⟩
  have hfin : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
  exact not_finite (Multiplicative ℤ)

end RegularGaloisGroup

/-! ### 2. Bivariate Integer Polynomial Specialization -/

section Specialization

/-- Ring homomorphism specializing a bivariate integer polynomial `f : (ℤ[X])[X]` at `t₀ : ℤ`
to obtain a univariate integer polynomial in `ℤ[X]`. -/
@[expose] noncomputable def specializeIntRingHom (t₀ : ℤ) : (ℤ[X])[X] →+* ℤ[X] :=
  Polynomial.mapRingHom (Polynomial.evalRingHom t₀)

/-- Specialize a bivariate integer polynomial `f : (ℤ[X])[X]` at an integer parameter `t₀ : ℤ`
to obtain a univariate integer polynomial in `ℤ[X]`. -/
noncomputable abbrev specializeInt (f : (ℤ[X])[X]) (t₀ : ℤ) : ℤ[X] :=
  specializeIntRingHom t₀ f

/-- Definitional unfolding of `PaperLib.specializeInt`. -/
theorem specializeInt_def (f : (ℤ[X])[X]) (t₀ : ℤ) :
    specializeInt f t₀ = f.map (Polynomial.evalRingHom t₀) :=
  rfl

@[simp]
theorem specializeIntRingHom_X (t₀ : ℤ) :
    specializeIntRingHom t₀ (X : (ℤ[X])[X]) = X := by
  simp [specializeIntRingHom]

@[simp]
theorem specializeIntRingHom_C (a : ℤ[X]) (t₀ : ℤ) :
    specializeIntRingHom t₀ (C a) = C (a.eval t₀) := by
  simp [specializeIntRingHom]

/-- Specialization preserves monicity of bivariate integer polynomials. -/
theorem monic_specializeInt {f : (ℤ[X])[X]} (hf : f.Monic) (t₀ : ℤ) :
    (specializeInt f t₀).Monic :=
  hf.map (Polynomial.evalRingHom t₀)

/-- Ring homomorphism specializing `f : (ℤ[X])[X]` at `t₀ : ℤ` and mapping to `ℚ[X]`. -/
@[expose] noncomputable def specRatRingHom (t₀ : ℤ) : (ℤ[X])[X] →+* ℚ[X] :=
  (Polynomial.mapRingHom (algebraMap ℤ ℚ)).comp (specializeIntRingHom t₀)

/-- Rational image `(specializeInt f t₀).map (algebraMap ℤ ℚ)` in `ℚ[X]`. -/
noncomputable abbrev specRat (f : (ℤ[X])[X]) (t₀ : ℤ) : ℚ[X] :=
  specRatRingHom t₀ f

/-- Definitional unfolding of `PaperLib.specRat`. -/
theorem specRat_def (f : (ℤ[X])[X]) (t₀ : ℤ) :
    specRat f t₀ = (specializeInt f t₀).map (algebraMap ℤ ℚ) :=
  rfl

@[simp]
theorem specRatRingHom_X (t₀ : ℤ) :
    specRatRingHom t₀ (X : (ℤ[X])[X]) = X := by
  simp [specRatRingHom]

@[simp]
theorem specRatRingHom_C (a : ℤ[X]) (t₀ : ℤ) :
    specRatRingHom t₀ (C a) = C ((a.eval t₀ : ℤ) : ℚ) := by
  simp [specRatRingHom]

/-- Rational specialization preserves monicity. -/
theorem monic_specRat {f : (ℤ[X])[X]} (hf : f.Monic) (t₀ : ℤ) :
    (specRat f t₀).Monic :=
  (monic_specializeInt hf t₀).map (algebraMap ℤ ℚ)

/-- Rational specialization of a monic bivariate polynomial preserves `natDegree`. -/
theorem natDegree_specRat_of_monic {f : (ℤ[X])[X]} (hf : f.Monic) (t₀ : ℤ) :
    (specRat f t₀).natDegree = f.natDegree := by
  rw [specRat_def, (monic_specializeInt hf t₀).natDegree_map (algebraMap ℤ ℚ), specializeInt_def,
    hf.natDegree_map (Polynomial.evalRingHom t₀)]

/-- The splitting field inside `AlgebraicClosure ℚ` of the specialized rational polynomial
`specRat f t₀`. -/
@[expose] noncomputable def specSplittingField (f : (ℤ[X])[X]) (t₀ : ℤ) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ ((specRat f t₀).rootSet (AlgebraicClosure ℚ))

/-- Definitional unfolding of `PaperLib.specSplittingField`. -/
theorem specSplittingField_def (f : (ℤ[X])[X]) (t₀ : ℤ) :
    specSplittingField f t₀ =
      IntermediateField.adjoin ℚ ((specRat f t₀).rootSet (AlgebraicClosure ℚ)) :=
  rfl

/-- `specSplittingField f t₀` is a splitting field of `specRat f t₀` over `ℚ`. -/
theorem isSplittingField_specSplittingField (f : (ℤ[X])[X]) (t₀ : ℤ) :
    (specRat f t₀).IsSplittingField ℚ (specSplittingField f t₀) :=
  IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))))

/-- Every specialized splitting field `specSplittingField f t₀` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_specSplittingField (f : (ℤ[X])[X]) (t₀ : ℤ) :
    FiniteDimensional ℚ (specSplittingField f t₀) := by
  let _ : (specRat f t₀).IsSplittingField ℚ (specSplittingField f t₀) :=
    isSplittingField_specSplittingField f t₀
  exact Polynomial.IsSplittingField.finiteDimensional (specSplittingField f t₀) (specRat f t₀)

/-- When `specRat f t₀` is separable, `specSplittingField f t₀` is Galois over `ℚ`. -/
theorem isGalois_specSplittingField {f : (ℤ[X])[X]} {t₀ : ℤ}
    (hsep : (specRat f t₀).Separable) : IsGalois ℚ (specSplittingField f t₀) := by
  let _ : (specRat f t₀).IsSplittingField ℚ (specSplittingField f t₀) :=
    isSplittingField_specSplittingField f t₀
  exact IsGalois.of_separable_splitting_field hsep

/-- If `1 ≤ (specRat f t₀).natDegree`, then `specializeInt f t₀` admits a root inside
`specSplittingField f t₀`. -/
theorem exists_root_specSplittingField {f : (ℤ[X])[X]} {t₀ : ℤ}
    (hdeg : 1 ≤ (specRat f t₀).natDegree) :
    ∃ α : specSplittingField f t₀, Polynomial.aeval α (specializeInt f t₀) = 0 := by
  have hdeg_pos : 0 < (specRat f t₀).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (specRat f t₀)
    hdeg_pos.ne'
  have hne : specRat f t₀ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hr_mem : r ∈ specSplittingField f t₀ :=
    IntermediateField.subset_adjoin ℚ _ ((Polynomial.mem_rootSet_of_ne hne).mpr hr)
  refine ⟨⟨r, hr_mem⟩, ?_⟩
  have haeval_r : Polynomial.aeval r (specializeInt f t₀) = 0 := by
    rwa [specRat_def, Polynomial.aeval_map_algebraMap] at hr
  apply (specSplittingField f t₀).val.injective
  have hval : ((specSplittingField f t₀).val.restrictScalars ℤ)
        (Polynomial.aeval (⟨r, hr_mem⟩ : specSplittingField f t₀) (specializeInt f t₀)) =
      Polynomial.aeval ((specSplittingField f t₀).val ⟨r, hr_mem⟩) (specializeInt f t₀) := by
    simpa using
      (Polynomial.aeval_algHom_apply
        ((specSplittingField f t₀).val.restrictScalars ℤ) ⟨r, hr_mem⟩ (specializeInt f t₀)).symm
  change ((specSplittingField f t₀).val.restrictScalars ℤ)
      (Polynomial.aeval (⟨r, hr_mem⟩ : specSplittingField f t₀) (specializeInt f t₀)) =
    (specSplittingField f t₀).val 0
  rw [map_zero, hval]
  exact haeval_r

/-- For any root `r : AlgebraicClosure ℚ` of a nonzero specialization `specRat f t₀`, the root
subfield `ℚ⟮r⟯` is contained in `specSplittingField f t₀`. -/
theorem adjoin_root_le_specSplittingField {f : (ℤ[X])[X]} {t₀ : ℤ}
    (hne : specRat f t₀ ≠ 0) {r : AlgebraicClosure ℚ}
    (hr : Polynomial.aeval r (specRat f t₀) = 0) :
    ℚ⟮r⟯ ≤ specSplittingField f t₀ :=
  IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin ℚ _ ((Polynomial.mem_rootSet_of_ne hne).mpr hr)))

end Specialization

/-! ### 3. Polynomial Discriminant Growth Bound -/

section DiscriminantBound

private lemma algebra_adjoin_eq_span_monomials {L : Type*} [Field L] [Algebra ℚ L]
    (s : Finset L) {p : ℚ[X]} (hp_monic : p.Monic) (hp_deg : 1 ≤ p.natDegree)
    (hp_root : ∀ r ∈ s, Polynomial.aeval r p = 0) :
    Subalgebra.toSubmodule (Algebra.adjoin ℚ (s : Set L)) =
      Submodule.span ℚ
        (Set.range fun e : s → Fin p.natDegree ↦ ∏ r : s, (r : L) ^ (e r : ℕ)) := by
  classical
  set d := p.natDegree
  set V : Submodule ℚ L :=
    Submodule.span ℚ (Set.range fun e : s → Fin d ↦ ∏ r : s, (r : L) ^ (e r : ℕ))
  have h1 : (1 : L) ∈ V := by
    refine Submodule.subset_span ⟨fun _ ↦ ⟨0, hp_deg⟩, ?_⟩
    simp
  have hpow_d : ∀ r ∈ s, r ^ d = -∑ j : Fin d, p.coeff j • r ^ (j : ℕ) := fun r hr ↦ by
    have hae := hp_root r hr
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hp_monic.coeff_natDegree, map_one, one_mul] at hae
    have hae' : r ^ d = -∑ x ∈ Finset.range d, algebraMap ℚ L (p.coeff x) * r ^ x :=
      eq_neg_of_add_eq_zero_right hae
    rw [hae', neg_inj, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def]
  have hmul_gen : ∀ (a : L) (_ : a ∈ s) (e : s → Fin d),
      a * (∏ r : s, (r : L) ^ (e r : ℕ)) ∈ V := by
    intro a ha e
    let a' : s := ⟨a, ha⟩
    have hsplit : (∏ r : s, (r : L) ^ (e r : ℕ)) =
        a ^ (e a' : ℕ) * ∏ r ∈ Finset.univ.erase a', (r : L) ^ (e r : ℕ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r : s ↦ (r : L) ^ (e r : ℕ))
        (Finset.mem_univ a')]
    rw [hsplit, ← mul_assoc, ← pow_succ']
    by_cases hlt : (e a' : ℕ) + 1 < d
    · let e' : s → Fin d := Function.update e a' ⟨(e a' : ℕ) + 1, hlt⟩
      refine Submodule.subset_span ⟨e', ?_⟩
      change (∏ r : s, (r : L) ^ (e' r : ℕ)) =
        a ^ ((e a' : ℕ) + 1) * ∏ r ∈ Finset.univ.erase a', (r : L) ^ (e r : ℕ)
      rw [← Finset.mul_prod_erase Finset.univ (fun r : s ↦ (r : L) ^ (e' r : ℕ))
        (Finset.mem_univ a')]
      congr 1
      · simp [e', a']
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne : r ≠ a' := (Finset.mem_erase.mp hr).1
        simp [e', hne]
    · have heq : (e a' : ℕ) + 1 = d := by omega
      rw [heq, hpow_d a ha, neg_mul, Finset.sum_mul]
      refine Submodule.neg_mem V (Submodule.sum_mem V fun j _ ↦ ?_)
      rw [Algebra.smul_mul_assoc]
      refine Submodule.smul_mem V (p.coeff j) ?_
      let e_j : s → Fin d := Function.update e a' j
      refine Submodule.subset_span ⟨e_j, ?_⟩
      change (∏ r : s, (r : L) ^ (e_j r : ℕ)) =
        a ^ (j : ℕ) * ∏ r ∈ Finset.univ.erase a', (r : L) ^ (e r : ℕ)
      rw [← Finset.mul_prod_erase Finset.univ (fun r : s ↦ (r : L) ^ (e_j r : ℕ))
        (Finset.mem_univ a')]
      congr 1
      · simp [e_j, a']
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne : r ≠ a' := (Finset.mem_erase.mp hr).1
        simp [e_j, hne]
  have hmul : ∀ (a : L), a ∈ s → ∀ x ∈ V, a * x ∈ V := by
    intro a ha x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, rfl⟩ := hy
      exact hmul_gen a ha e
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [mul_add]
      exact V.add_mem hx₁ hx₂
    | smul c x₁ _ hx₁ =>
      rw [Algebra.mul_smul_comm]
      exact V.smul_mem c hx₁
  have hsub : (Submonoid.closure (s : Set L) : Set L) ⊆ (V : Set L) := by
    have hmul_V : ∀ x, x ∈ Submonoid.closure (s : Set L) → ∀ z ∈ V, x * z ∈ V := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem a ha => exact fun z hz ↦ hmul a ha z hz
      | one => intro z hz; simpa using hz
      | mul x₁ x₂ _ _ hx₁ hx₂ =>
        intro z hz
        rw [mul_assoc]
        exact hx₁ _ (hx₂ z hz)
    intro x hx
    simpa using hmul_V x hx 1 h1
  apply le_antisymm
  · rw [Algebra.adjoin_eq_span, Submodule.span_le]
    exact hsub
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact Subalgebra.prod_mem _ fun r _ ↦
      Subalgebra.pow_mem _ (Algebra.subset_adjoin r.2) _

private lemma abs_discr_le_of_basis_isIntegral {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ E)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr E : ℝ)| ≤ |Algebra.discr ℚ (b : ι → E)| := by
  classical
  set c := NumberField.integralBasis E with hc
  obtain ⟨e, -⟩ : ∃ _ : Module.Free.ChooseBasisIndex ℤ (𝓞 E) ≃ ι, True := by
    refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
    rw [← Module.finrank_eq_card_basis c, ← Module.finrank_eq_card_basis b]
  set P : Matrix ι ι ℚ := (c.reindex e).toMatrix b with hPdef
  have hdiscc : Algebra.discr ℚ (c.reindex e) = (NumberField.discr E : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, hc, NumberField.coe_discr]
  have hP : Algebra.discr ℚ b = P.det ^ 2 * (NumberField.discr E : ℚ) := by
    rw [← hdiscc]
    convert Algebra.discr_of_matrix_vecMul (c.reindex e) P using 2
    convert (Module.Basis.toMatrix_map_vecMul (c.reindex e) b).symm using 1
  obtain ⟨d, hd⟩ : ∃ d : ℤ, P.det = (d : ℚ) := by
    have hP_int : ∀ i j, ∃ w : ℤ, P i j = (w : ℚ) := fun i j ↦ by
      obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, b j = algebraMap (𝓞 E) E y := ⟨⟨b j, hb j⟩, rfl⟩
      refine ⟨(NumberField.RingOfIntegers.basis E).repr y (e.symm i), ?_⟩
      rw [hPdef, Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, hc, hy]
      simp
    choose f hf using hP_int
    exact ⟨(Matrix.of f).det, by simp [hf, Matrix.det_apply']⟩
  have hP_mul : P * b.toMatrix (c.reindex e) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (c.reindex e) b
  have hdet_ne : P.det ≠ 0 := by
    have h1 := congrArg Matrix.det hP_mul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  have hd_ne : d ≠ 0 := fun hd0 ↦ hdet_ne (by rw [hd, hd0, Int.cast_zero])
  have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℤ) ≤ d ^ 2 := by
      rcases show d ≤ -1 ∨ 1 ≤ d by omega with hd_neg | hd_pos <;> nlinarith
    exact_mod_cast hd1
  have hq : Algebra.discr ℚ (b : ι → E) = ((d : ℚ) ^ 2) * (NumberField.discr E : ℚ) := by
    rw [hP, hd]
  have hR : (Algebra.discr ℚ (b : ι → E) : ℝ) =
      (d : ℝ) ^ 2 * (NumberField.discr E : ℝ) := by
    exact_mod_cast hq
  rw [Rat.cast_abs, hR, abs_mul, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hd_sq

private lemma abs_eval_int_le_sum_abs_coeff_mul_pow (P : ℤ[X]) (t₀ : ℤ) :
    |((P.eval t₀ : ℤ) : ℝ)| ≤
      (∑ k ∈ P.support, |(P.coeff k : ℝ)|) * (max (1 : ℝ) |(t₀ : ℝ)|) ^ P.natDegree := by
  have ht_ge1 : (1 : ℝ) ≤ max (1 : ℝ) |(t₀ : ℝ)| := le_max_left 1 _
  have ht_le : |(t₀ : ℝ)| ≤ max (1 : ℝ) |(t₀ : ℝ)| := le_max_right 1 _
  rw [Polynomial.eval_eq_sum]
  calc |((P.sum fun e a ↦ a * t₀ ^ e : ℤ) : ℝ)|
      = |(∑ k ∈ P.support, (P.coeff k : ℝ) * (t₀ : ℝ) ^ k)| := by
          simp [Polynomial.sum_def]
    _ ≤ ∑ k ∈ P.support, |(P.coeff k : ℝ) * (t₀ : ℝ) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ P.support, |(P.coeff k : ℝ)| * |(t₀ : ℝ)| ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_pow]
    _ ≤ ∑ k ∈ P.support, |(P.coeff k : ℝ)| * (max (1 : ℝ) |(t₀ : ℝ)|) ^ P.natDegree := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(t₀ : ℝ)| ^ k
            ≤ (max (1 : ℝ) |(t₀ : ℝ)|) ^ k :=
              pow_le_pow_left₀ (abs_nonneg _) ht_le k
          _ ≤ (max (1 : ℝ) |(t₀ : ℝ)|) ^ P.natDegree :=
              pow_le_pow_right₀ ht_ge1 (Polynomial.le_natDegree_of_mem_supp k hk)
    _ = (∑ k ∈ P.support, |(P.coeff k : ℝ)|) * (max (1 : ℝ) |(t₀ : ℝ)|) ^ P.natDegree :=
        (Finset.sum_mul _ _ _).symm

/-- **Polynomial discriminant growth bound.** For every monic bivariate integer polynomial
`f : (ℤ[X])[X]`, there exist `C > 0` and `E > 0` such that for every integer `t₀ : ℤ`, the
specialized splitting field `E_{t₀} = specSplittingField f t₀` satisfies
`|d_{E_{t₀}}| ≤ C * (max 1 |t₀|) ^ E`. -/
theorem exists_natAbs_discr_specSplittingField_le_pow (f : (ℤ[X])[X]) (hf : f.Monic) :
    ∃ (C : ℝ) (E : ℕ), 0 < C ∧ 0 < E ∧
      ∀ t₀ : ℤ,
        let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
          finiteDimensional_specSplittingField f t₀
        let _ : NumberField (specSplittingField f t₀) :=
          NumberField.of_module_finite ℚ (specSplittingField f t₀)
        ((NumberField.discr (specSplittingField f t₀)).natAbs : ℝ) ≤
          C * (max (1 : ℝ) |(t₀ : ℝ)|) ^ E := by
  classical
  set d := f.natDegree
  by_cases hd0 : d = 0
  · refine ⟨1, 1, one_pos, one_pos, fun t₀ ↦ ?_⟩
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hd0
    have hspec1 : specRat f t₀ = 1 := by
      simp [specRat_def, specializeInt_def, hf1]
    have hbot : specSplittingField f t₀ = ⊥ := by
      rw [specSplittingField, hspec1, Polynomial.rootSet_one, IntermediateField.adjoin_empty]
    let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
      finiteDimensional_specSplittingField f t₀
    let _ : NumberField (specSplittingField f t₀) :=
      NumberField.of_module_finite ℚ (specSplittingField f t₀)
    have heqv : (specSplittingField f t₀) ≃ₐ[ℚ] ℚ :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))
    have hdiscr : NumberField.discr (specSplittingField f t₀) = 1 := by
      rw [NumberField.discr_eq_discr_of_algEquiv (K := specSplittingField f t₀) heqv,
        NumberField.discr_rat]
    change ((NumberField.discr (specSplittingField f t₀)).natAbs : ℝ) ≤
      1 * (max (1 : ℝ) |(t₀ : ℝ)|) ^ 1
    rw [hdiscr]
    simp
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    set M : ℕ := f.support.sup (fun j ↦ (f.coeff j).natDegree)
    set A₀ : ℝ := 1 + ∑ j ∈ f.support, ∑ k ∈ (f.coeff j).support, |((f.coeff j).coeff k : ℝ)|
    have hA₀_ge1 : 1 ≤ A₀ := by
      have hnn : 0 ≤ ∑ j ∈ f.support, ∑ k ∈ (f.coeff j).support, |((f.coeff j).coeff k : ℝ)| :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      linarith
    set Kdim : ℕ := d ^ d
    set E : ℕ := max 1 (2 * M * (d * d) * Kdim)
    set C : ℝ := ((Kdim ! : ℝ) * A₀ ^ (d * d * Kdim)) ^ 2
    have hC_pos : 0 < C := by positivity
    have hE_pos : 0 < E := by positivity
    refine ⟨C, E, hC_pos, hE_pos, fun t₀ ↦ ?_⟩
    let B_t : ℝ := max (1 : ℝ) |(t₀ : ℝ)|
    let E_t := specSplittingField f t₀
    let _ : FiniteDimensional ℚ E_t := finiteDimensional_specSplittingField f t₀
    let _ : NumberField E_t := NumberField.of_module_finite ℚ E_t
    let S : Finset (AlgebraicClosure ℚ) :=
      ((specRat f t₀).aroots (AlgebraicClosure ℚ)).toFinset
    have hS_coe : (S : Set (AlgebraicClosure ℚ)) =
        (specRat f t₀).rootSet (AlgebraicClosure ℚ) := by
      ext x
      simp [S, Polynomial.rootSet_def]
    have hS_card : S.card ≤ d := by
      have := (specRat f t₀).ncard_rootSet_le (AlgebraicClosure ℚ)
      rw [← hS_coe, Set.ncard_coe_finset, natDegree_specRat_of_monic hf t₀] at this
      exact this
    have hp_monic : (specRat f t₀).Monic := monic_specRat hf t₀
    have hp_deg : (specRat f t₀).natDegree = d := natDegree_specRat_of_monic hf t₀
    have hS_root : ∀ r ∈ S, Polynomial.aeval r (specRat f t₀) = 0 := fun r hr ↦ by
      have hr' : r ∈ (specRat f t₀).rootSet (AlgebraicClosure ℚ) := hS_coe ▸ hr
      exact Polynomial.aeval_eq_zero_of_mem_rootSet hr'
    have hspan_alg : Subalgebra.toSubmodule (Algebra.adjoin ℚ (S : Set (AlgebraicClosure ℚ))) =
        Submodule.span ℚ
          (Set.range fun e : S → Fin (specRat f t₀).natDegree ↦
            ∏ r : S, (r : AlgebraicClosure ℚ) ^ (e r : ℕ)) :=
      algebra_adjoin_eq_span_monomials S hp_monic (by rw [hp_deg]; exact hd_pos) hS_root
    have hE_eq_alg : E_t.toSubalgebra = Algebra.adjoin ℚ (S : Set (AlgebraicClosure ℚ)) := by
      change (IntermediateField.adjoin ℚ
        ((specRat f t₀).rootSet (AlgebraicClosure ℚ))).toSubalgebra =
        Algebra.adjoin ℚ (S : Set (AlgebraicClosure ℚ))
      rw [← hS_coe]
      exact IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun _ hx ↦ _root_.isAlgebraic_of_mem_rootSet (hS_coe ▸ hx))
    let gen (e : S → Fin (specRat f t₀).natDegree) : E_t :=
      ∏ r : S, ⟨(r : AlgebraicClosure ℚ), IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩ ^
        (e r : ℕ)
    have hgen_coe (e : S → Fin (specRat f t₀).natDegree) :
        ((gen e : E_t) : AlgebraicClosure ℚ) =
          ∏ r : S, (r : AlgebraicClosure ℚ) ^ (e r : ℕ) := by
      simp [gen]
    have hgen_span : Submodule.span ℚ (Set.range gen) = (⊤ : Submodule ℚ E_t) := by
      rw [eq_top_iff]
      intro x _
      have hx_alg : (x : AlgebraicClosure ℚ) ∈
          Subalgebra.toSubmodule (Algebra.adjoin ℚ (S : Set (AlgebraicClosure ℚ))) := by
        rw [← hE_eq_alg]; exact x.2
      rw [hspan_alg, Finsupp.mem_span_range_iff_exists_finsupp] at hx_alg
      obtain ⟨c, hc⟩ := hx_alg
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨c, Subtype.ext ?_⟩
      simpa [Finsupp.sum_fintype, E_t.coe_sum, E_t.coe_smul, hgen_coe] using hc
    have hgen_int : ∀ e, IsIntegral ℤ (gen e) := fun e ↦ by
      refine IsIntegral.prod _ (fun r _ ↦ IsIntegral.pow ?_ _)
      have hroot_r : Polynomial.aeval (r : AlgebraicClosure ℚ) (specializeInt f t₀) = 0 := by
        have := hS_root r r.2
        rwa [specRat_def, Polynomial.aeval_map_algebraMap] at this
      have hint_coe : IsIntegral ℤ ((⟨(r : AlgebraicClosure ℚ),
          IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩ : E_t) : AlgebraicClosure ℚ) :=
        ⟨specializeInt f t₀, monic_specializeInt hf t₀, hroot_r⟩
      exact (isIntegral_algHom_iff (E_t.val.restrictScalars ℤ) E_t.val.injective).mp hint_coe
    obtain ⟨b_fun, hb_mem, hb_span, hb_li⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range gen)
    let m0 := Module.finrank ℚ (Submodule.span ℚ (Set.range gen))
    have hm0_eq : m0 = Module.finrank ℚ E_t := by
      change Module.finrank ℚ (Submodule.span ℚ (Set.range gen)) = Module.finrank ℚ E_t
      rw [hgen_span, finrank_top]
    let m := Module.finrank ℚ E_t
    let b0 : Basis (Fin m0) ℚ E_t := Module.Basis.mk hb_li (by rw [hb_span, hgen_span])
    let b : Basis (Fin m) ℚ E_t := b0.reindex (finCongr hm0_eq)
    have hb_mem' : ∀ i : Fin m, b i ∈ Set.range gen := fun i ↦ by
      rw [Module.Basis.reindex_apply]
      simpa [b0] using hb_mem ((finCongr hm0_eq).symm i)
    have hm_le : m ≤ Kdim := by
      have hm1 : m ≤ Fintype.card (S → Fin (specRat f t₀).natDegree) :=
        finrank_le_of_span_eq_top hgen_span
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hp_deg] at hm1
      exact hm1.trans (Nat.pow_le_pow_right hd_pos hS_card)
    have hb_int : ∀ i, IsIntegral ℤ (b i) := fun i ↦ by
      obtain ⟨e, he⟩ := hb_mem' i
      exact he ▸ hgen_int e
    have h_abs_discr : |(NumberField.discr E_t : ℝ)| ≤ |Algebra.discr ℚ (b : Fin m → E_t)| :=
      abs_discr_le_of_basis_isIntegral b hb_int
    have ht_ge1 : (1 : ℝ) ≤ B_t := le_max_left 1 _
    have hB_ge1 : 1 ≤ A₀ * B_t ^ M := by
      have hp1 : (1 : ℝ) ≤ B_t ^ M := one_le_pow₀ ht_ge1
      nlinarith
    have hroot_bound : ∀ (emb : E_t →+* ℂ) (r : S),
        ‖emb ⟨(r : AlgebraicClosure ℚ), IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩‖ ≤
          A₀ * B_t ^ M := fun emb r ↦ by
      let z := emb ⟨(r : AlgebraicClosure ℚ), IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩
      let qC : ℂ[X] := (specRat f t₀).map (algebraMap ℚ ℂ)
      have hqC_monic : qC.Monic := hp_monic.map (algebraMap ℚ ℂ)
      have hqC_root : qC.IsRoot z := by
        rw [Polynomial.IsRoot, Polynomial.eval_map]
        have hr_rat : Polynomial.aeval
            (⟨(r : AlgebraicClosure ℚ),
              IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩ : E_t)
            (specRat f t₀) = 0 := by
          apply E_t.val.injective
          have hval : Polynomial.aeval (E_t.val
              ⟨(r : AlgebraicClosure ℚ),
                IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩)
              (specRat f t₀) =
            E_t.val (Polynomial.aeval
              (⟨(r : AlgebraicClosure ℚ),
                IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩ : E_t)
              (specRat f t₀)) :=
            Polynomial.aeval_algHom_apply E_t.val _ _
          change E_t.val _ = E_t.val 0
          rw [map_zero, ← hval]
          exact hS_root r r.2
        have hcomp := congrArg emb hr_rat
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at hcomp
        simpa [Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum] using hcomp
      have hcb := hqC_root.norm_lt_cauchyBound hqC_monic.ne_zero
      have hcb_real : ‖z‖ ≤ (Polynomial.cauchyBound qC : ℝ) := by exact_mod_cast hcb.le
      refine hcb_real.trans ?_
      have hlead : ‖qC.leadingCoeff‖₊ = 1 := by
        rw [hqC_monic.leadingCoeff, nnNorm_one]
      let supNN : NNReal := (Finset.range qC.natDegree).sup (fun j ↦ ‖qC.coeff j‖₊)
      have hsup_nn : supNN ≤ Real.toNNReal ((A₀ - 1) * B_t ^ M) := by
        refine Finset.sup_le fun j _ ↦ ?_
        rw [Real.le_toNNReal_iff_coe_le (mul_nonneg (by linarith) (by positivity))]
        have hnorm_eq : (‖qC.coeff j‖₊ : ℝ) = |(((f.coeff j).eval t₀ : ℤ) : ℝ)| := by
          simp [qC, specRat_def, specializeInt_def, Int.norm_eq_abs]
        rw [hnorm_eq]
        by_cases hj_supp : j ∈ f.support
        · have hj_deg : (f.coeff j).natDegree ≤ M :=
            Finset.le_sup (f := fun j' ↦ (f.coeff j').natDegree) hj_supp
          calc |(((f.coeff j).eval t₀ : ℤ) : ℝ)|
              ≤ (∑ k ∈ (f.coeff j).support, |((f.coeff j).coeff k : ℝ)|) *
                  B_t ^ (f.coeff j).natDegree :=
                abs_eval_int_le_sum_abs_coeff_mul_pow (f.coeff j) t₀
            _ ≤ (∑ j' ∈ f.support, ∑ k ∈ (f.coeff j').support, |((f.coeff j').coeff k : ℝ)|) *
                  B_t ^ M := by
                refine mul_le_mul ?_ (pow_le_pow_right₀ ht_ge1 hj_deg) (by positivity) ?_
                · exact Finset.single_le_sum
                    (f := fun j' ↦ ∑ k ∈ (f.coeff j').support, |((f.coeff j').coeff k : ℝ)|)
                    (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hj_supp
                · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            _ = (A₀ - 1) * B_t ^ M := by ring
        · have hcj : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj_supp
          simp only [hcj, Polynomial.eval_zero, Int.cast_zero, abs_zero]
          have hA_sub : 0 ≤ A₀ - 1 := by linarith
          positivity
      have hsup : (supNN : ℝ) ≤ (A₀ - 1) * B_t ^ M := by
        have h1 : (supNN : ℝ) ≤ (Real.toNNReal ((A₀ - 1) * B_t ^ M) : ℝ) :=
          NNReal.coe_le_coe.mpr hsup_nn
        rwa [Real.coe_toNNReal _ (mul_nonneg (by linarith) (by positivity))] at h1
      have hcb_eq : (Polynomial.cauchyBound qC : ℝ) = (supNN : ℝ) + 1 := by
        rw [Polynomial.cauchyBound, hlead, div_one]
        push_cast
        rfl
      rw [hcb_eq]
      have htM : (1 : ℝ) ≤ B_t ^ M := one_le_pow₀ ht_ge1
      nlinarith
    have hbi_bound : ∀ (emb : E_t →+* ℂ) (i : Fin m),
        ‖emb (b i)‖ ≤ (A₀ * B_t ^ M) ^ (d * d) := fun emb i ↦ by
      obtain ⟨e, he⟩ := hb_mem' i
      rw [← he]
      simp only [gen, map_prod, map_pow, Complex.norm_prod, Complex.norm_pow]
      have hprod_le : (∏ r : S,
          ‖emb ⟨(r : AlgebraicClosure ℚ), IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩‖ ^
            (e r : ℕ)) ≤ ∏ _r : S, (A₀ * B_t ^ M) ^ d := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun r _ ↦ ?_
        calc ‖emb ⟨(r : AlgebraicClosure ℚ),
                  IntermediateField.subset_adjoin ℚ _ (hS_coe ▸ r.2)⟩‖ ^ (e r : ℕ)
              ≤ (A₀ * B_t ^ M) ^ (e r : ℕ) :=
                pow_le_pow_left₀ (norm_nonneg _) (hroot_bound emb r) _
            _ ≤ (A₀ * B_t ^ M) ^ d := by
                refine pow_le_pow_right₀ hB_ge1 ?_
                have := (e r).isLt
                omega
      refine hprod_le.trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm d S.card]
      exact pow_le_pow_right₀ hB_ge1 (Nat.mul_le_mul_right d hS_card)
    have hcard_emb : Fintype.card (Fin m) = Fintype.card (E_t →ₐ[ℚ] ℂ) := by
      rw [Fintype.card_fin, ← Fintype.card_congr (RingHom.equivRatAlgHom E_t ℂ),
        NumberField.Embeddings.card E_t ℂ]
    let e_emb : Fin m ≃ (E_t →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard_emb
    have hdiscr_C : algebraMap ℚ ℂ (Algebra.discr ℚ (b : Fin m → E_t)) =
        (Algebra.embeddingsMatrixReindex ℚ ℂ (b : Fin m → E_t) e_emb).det ^ 2 :=
      Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (b : Fin m → E_t) e_emb
    let abv : AbsoluteValue ℂ ℝ := {
      toFun := norm
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le
    }
    have hdet_le := Matrix.det_le (A := Algebra.embeddingsMatrixReindex ℚ ℂ (b : Fin m → E_t) e_emb)
      (abv := abv) (x := (A₀ * B_t ^ M) ^ (d * d)) (fun i j ↦ by
        simpa [abv, Algebra.embeddingsMatrixReindex] using hbi_bound (e_emb j).toRingHom i)
    have hdiscr_bound : |Algebra.discr ℚ (b : Fin m → E_t)| ≤
        ((m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m) ^ 2 := by
      have hnorm_sq : |Algebra.discr ℚ (b : Fin m → E_t)| =
          ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (b : Fin m → E_t) e_emb).det‖ ^ 2 := by
        have h1 : ‖algebraMap ℚ ℂ (Algebra.discr ℚ (b : Fin m → E_t))‖ =
            |Algebra.discr ℚ (b : Fin m → E_t)| := by
          simp
        rw [← h1, hdiscr_C, Complex.norm_pow]
      rw [hnorm_sq]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [abv, Fintype.card_fin] using hdet_le
    have hfinal : ((m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m) ^ 2 ≤ C * B_t ^ E := by
      have hm_fact : (m ! : ℝ) ≤ (Kdim ! : ℝ) := by exact_mod_cast Nat.factorial_le hm_le
      have hm_pow : ((A₀ * B_t ^ M) ^ (d * d)) ^ m ≤
          (A₀ * B_t ^ M) ^ (d * d * Kdim) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hB_ge1 (Nat.mul_le_mul_left (d * d) hm_le)
      have h1 : (m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m ≤
          (Kdim ! : ℝ) * (A₀ * B_t ^ M) ^ (d * d * Kdim) :=
        mul_le_mul hm_fact hm_pow (by positivity) (by positivity)
      have h2 : ((m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m) ^ 2 ≤
          ((Kdim ! : ℝ) * (A₀ * B_t ^ M) ^ (d * d * Kdim)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ((Kdim ! : ℝ) * (A₀ * B_t ^ M) ^ (d * d * Kdim)) ^ 2 =
          C * B_t ^ (2 * M * (d * d) * Kdim) := by
        simp only [C]
        rw [mul_pow, ← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring
      have h4 : B_t ^ (2 * M * (d * d) * Kdim) ≤ B_t ^ E :=
        pow_le_pow_right₀ ht_ge1 (le_max_right 1 _)
      calc ((m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m) ^ 2
          ≤ ((Kdim ! : ℝ) * (A₀ * B_t ^ M) ^ (d * d * Kdim)) ^ 2 := h2
        _ = C * B_t ^ (2 * M * (d * d) * Kdim) := h3
        _ ≤ C * B_t ^ E := mul_le_mul_of_nonneg_left h4 hC_pos.le
    have hnatAbs_discr : ((NumberField.discr E_t).natAbs : ℝ) = |(NumberField.discr E_t : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      rfl
    calc ((NumberField.discr E_t).natAbs : ℝ)
        = |(NumberField.discr E_t : ℝ)| := hnatAbs_discr
      _ ≤ |Algebra.discr ℚ (b : Fin m → E_t)| := h_abs_discr
      _ ≤ ((m ! : ℝ) * ((A₀ * B_t ^ M) ^ (d * d)) ^ m) ^ 2 := hdiscr_bound
      _ ≤ C * B_t ^ E := hfinal

end DiscriminantBound

/-! ### 4. Galois Specialization and Integral Regular Galois Models -/

section GaloisSpecialization

/-- Predicate that specializing `f : (ℤ[X])[X]` at `t₀ : ℤ` yields a separable polynomial with
splitting field Galois group isomorphic to `G`. -/
@[expose] def HasGaloisSpecialization (f : (ℤ[X])[X]) (G : Type*) [Group G] (t₀ : ℤ) : Prop :=
  (specRat f t₀).Separable ∧
    Nonempty ((specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G)

/-- Definitional unfolding of `PaperLib.HasGaloisSpecialization`. -/
theorem hasGaloisSpecialization_def (f : (ℤ[X])[X]) (G : Type*) [Group G] (t₀ : ℤ) :
    HasGaloisSpecialization f G t₀ ↔
      (specRat f t₀).Separable ∧
        Nonempty ((specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) :=
  Iff.rfl

end GaloisSpecialization

/-! ### 5. Integral Regular Galois Models and Equivalence -/

section RegularGaloisModel

/-- Canonical ring homomorphism mapping a bivariate integer polynomial `f : (ℤ[X])[X]` to a
univariate polynomial over `RatFunc ℚ` (sending the inner indeterminate to `RatFunc.X` and the
outer indeterminate to `Polynomial.X`). -/
@[expose] noncomputable def genericRatFunc : (ℤ[X])[X] →+* (RatFunc ℚ)[X] :=
  Polynomial.mapRingHom
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ)))

/-- Definitional unfolding of `PaperLib.genericRatFunc`. -/
theorem genericRatFunc_def (f : (ℤ[X])[X]) :
    genericRatFunc f =
      f.map ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))) :=
  rfl

@[simp]
theorem genericRatFunc_X : genericRatFunc (X : (ℤ[X])[X]) = X := by
  simp [genericRatFunc]

@[simp]
theorem genericRatFunc_C (a : ℤ[X]) :
    genericRatFunc (C a : (ℤ[X])[X]) =
      C (algebraMap ℚ[X] (RatFunc ℚ) (a.map (algebraMap ℤ ℚ))) := by
  simp [genericRatFunc]

/-- Evaluating `genericRatFunc` at the inner indeterminate `C Polynomial.X` yields `C RatFunc.X`. -/
theorem genericRatFunc_C_X :
    genericRatFunc (C Polynomial.X : (ℤ[X])[X]) = C (RatFunc.X : RatFunc ℚ) := by
  simp [genericRatFunc, RatFunc.algebraMap_X]

/-- Mapping to `(RatFunc ℚ)[X]` preserves monicity. -/
theorem monic_genericRatFunc {f : (ℤ[X])[X]} (hf : f.Monic) : (genericRatFunc f).Monic :=
  hf.map _

/-- Mapping a monic bivariate polynomial to `(RatFunc ℚ)[X]` preserves `natDegree`. -/
theorem natDegree_genericRatFunc_of_monic {f : (ℤ[X])[X]} (hf : f.Monic) :
    (genericRatFunc f).natDegree = f.natDegree :=
  hf.natDegree_map _

/-- Predicate that `f : (ℤ[X])[X]` is an integral monic regular Galois model for a group `G` over
`ℚ`: `f` is monic in `X`, irreducible in `(RatFunc ℚ)[X]`, and the generic splitting field
`(genericRatFunc f).SplittingField` is a regular extension of `ℚ` with Galois group over
`RatFunc ℚ` isomorphic to `G`. -/
@[expose] def IsRegularGaloisModel (f : (ℤ[X])[X]) (G : Type*) [Group G] : Prop :=
  f.Monic ∧
    Irreducible (genericRatFunc f) ∧
    Algebra.IsRegularExtension ℚ (genericRatFunc f).SplittingField ∧
    Nonempty (((genericRatFunc f).SplittingField ≃ₐ[RatFunc ℚ]
      (genericRatFunc f).SplittingField) ≃* G)

/-- Definitional unfolding of `PaperLib.IsRegularGaloisModel`. -/
theorem isRegularGaloisModel_def (f : (ℤ[X])[X]) (G : Type*) [Group G] :
    IsRegularGaloisModel f G ↔
      f.Monic ∧
        Irreducible (genericRatFunc f) ∧
        Algebra.IsRegularExtension ℚ (genericRatFunc f).SplittingField ∧
        Nonempty (((genericRatFunc f).SplittingField ≃ₐ[RatFunc ℚ]
          (genericRatFunc f).SplittingField) ≃* G) :=
  Iff.rfl

/-- Every integral regular Galois model for `G` witnesses
`PaperLib.IsRegularGaloisGroupRat G`. -/
theorem IsRegularGaloisModel.isRegularGaloisGroupRat {f : (ℤ[X])[X]} {G : Type*} [Group G]
    (hf : IsRegularGaloisModel f G) : IsRegularGaloisGroupRat G := by
  rcases hf with ⟨_, hirr, hreg, he⟩
  let E := (genericRatFunc f).SplittingField
  have hsep : (genericRatFunc f).Separable := hirr.separable
  have hfin : FiniteDimensional (RatFunc ℚ) E :=
    IsSplittingField.finiteDimensional E (genericRatFunc f)
  have hgal : IsGalois (RatFunc ℚ) E := IsGalois.of_separable_splitting_field hsep
  have hst : IsScalarTower ℚ (RatFunc ℚ) E := by
    refine ⟨fun q r x ↦ ?_⟩
    have hsm1 : q • r = algebraMap ℚ (RatFunc ℚ) q * r := by
      have h1 := @Algebra.smul_def ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) q r
      have h2 : (@algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) q =
          algebraMap ℚ (RatFunc ℚ) q :=
        congrFun (congrArg DFunLike.coe (Subsingleton.elim
          (@algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ))
          (algebraMap ℚ (RatFunc ℚ)))) q
      exact h1.trans (congrArg (· * r) h2)
    have hsm3 : ∀ (a : RatFunc ℚ) (y : E), a • y = algebraMap (RatFunc ℚ) E a * y :=
      Algebra.smul_def
    have hmap : algebraMap (RatFunc ℚ) E (algebraMap ℚ (RatFunc ℚ) q) = algebraMap ℚ E q :=
      congrFun (congrArg DFunLike.coe (Subsingleton.elim
        ((algebraMap (RatFunc ℚ) E).comp (algebraMap ℚ (RatFunc ℚ)))
        (algebraMap ℚ E))) q
    rw [hsm1, hsm3, map_mul, hmap, hsm3, Algebra.smul_def, mul_assoc]
  exact ⟨E, inferInstance, inferInstance, inferInstance, hst, hfin, hgal, hreg, he⟩

private lemma exists_nat_mul_ratPoly_eq_map_intPoly (p : ℚ[X]) :
    ∃ (m : ℕ) (q : ℤ[X]), 0 < m ∧ q.map (algebraMap ℤ ℚ) = Polynomial.C (m : ℚ) * p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, q₁, hm₁, hq₁⟩
    rcases ih₂ with ⟨m₂, q₂, hm₂, hq₂⟩
    refine ⟨m₁ * m₂, (m₂ : ℤ[X]) * q₁ + (m₁ : ℤ[X]) * q₂, Nat.mul_pos hm₁ hm₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_natCast, hq₁, hq₂, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    simp only [Nat.cast_mul, Polynomial.C_mul]
    ring
  | monomial k c =>
    refine ⟨c.den, Polynomial.monomial k c.num, c.den_pos, ?_⟩
    rw [Polynomial.map_monomial, eq_intCast, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    exact (Rat.mul_den_eq_num c).symm.trans (mul_comm c (c.den : ℚ))

private lemma exists_intPoly_div_eq_ratFunc_aux (r : RatFunc ℚ) :
    let φZ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))
    ∃ a b : ℤ[X], b ≠ 0 ∧ r = φZ a / φZ b := by
  intro φZ
  obtain ⟨m₁, q₁, hm₁, hq₁⟩ := exists_nat_mul_ratPoly_eq_map_intPoly r.num
  obtain ⟨m₂, q₂, hm₂, hq₂⟩ := exists_nat_mul_ratPoly_eq_map_intPoly r.denom
  let a : ℤ[X] := (m₂ : ℤ[X]) * q₁
  let b : ℤ[X] := (m₁ : ℤ[X]) * q₂
  have hb_map : b.map (algebraMap ℤ ℚ) = Polynomial.C ((m₁ * m₂ : ℕ) : ℚ) * r.denom := by
    rw [show b = (m₁ : ℤ[X]) * q₂ from rfl, Polynomial.map_mul, Polynomial.map_natCast, hq₂,
      ← Polynomial.C_eq_natCast, Nat.cast_mul, Polynomial.C_mul, mul_assoc]
  have ha_map : a.map (algebraMap ℤ ℚ) = Polynomial.C ((m₁ * m₂ : ℕ) : ℚ) * r.num := by
    rw [show a = (m₂ : ℤ[X]) * q₁ from rfl, Polynomial.map_mul, Polynomial.map_natCast, hq₁,
      ← Polynomial.C_eq_natCast, Nat.cast_mul, Polynomial.C_mul]
    ring
  have hm_ne : ((m₁ * m₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm₁ hm₂).ne'
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero] at hb_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hm_ne) (RatFunc.denom_ne_zero r) hb_map.symm
  refine ⟨a, b, hb_ne, ?_⟩
  have hφa : φZ a = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((m₁ * m₂ : ℕ) : ℚ)) *
      algebraMap ℚ[X] (RatFunc ℚ) r.num := by
    change algebraMap ℚ[X] (RatFunc ℚ) (a.map (algebraMap ℤ ℚ)) = _
    rw [ha_map, map_mul]
  have hφb : φZ b = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((m₁ * m₂ : ℕ) : ℚ)) *
      algebraMap ℚ[X] (RatFunc ℚ) r.denom := by
    change algebraMap ℚ[X] (RatFunc ℚ) (b.map (algebraMap ℤ ℚ)) = _
    rw [hb_map, map_mul]
  have hc_ne : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((m₁ * m₂ : ℕ) : ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hm_ne)
  rw [hφa, hφb, mul_div_mul_left _ _ hc_ne, RatFunc.num_div_denom]

/-- **Regular Galois model theorem**: a group `G` is a regular Galois group over `ℚ` if and only
if there exists a monic bivariate integer polynomial `f : (ℤ[X])[X]` satisfying
`IsRegularGaloisModel f G`. -/
theorem isRegularGaloisGroupRat_iff_exists_isRegularGaloisModel (G : Type*) [Group G] :
    IsRegularGaloisGroupRat G ↔ ∃ f : (ℤ[X])[X], IsRegularGaloisModel f G := by
  refine ⟨fun hG ↦ ?_, fun ⟨f, hf⟩ ↦ hf.isRegularGaloisGroupRat⟩
  rcases hG with ⟨E, _, _, _, _, _, _, hreg, ⟨eG⟩⟩
  let φZ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))
  have hφZ_inj : Function.Injective φZ :=
    (RatFunc.algebraMap_injective ℚ).comp
      (Polynomial.map_injective _ (show Function.Injective (algebraMap ℤ ℚ) from
        Int.cast_injective))
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element (RatFunc ℚ) E
  have hα_int : IsIntegral (RatFunc ℚ) α := Algebra.IsIntegral.isIntegral α
  let g₀ : (RatFunc ℚ)[X] := minpoly (RatFunc ℚ) α
  let n : ℕ := g₀.natDegree
  have hg₀_monic : g₀.Monic := minpoly.monic hα_int
  have hn_pos : 0 < n := minpoly.natDegree_pos hα_int
  have hn_finrank : Module.finrank (RatFunc ℚ) E = n := by
    have h1 : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮α⟯ = n :=
      IntermediateField.adjoin.finrank hα_int
    rw [hα_top] at h1
    exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm.trans h1
  choose a b hb_ne hcoeff_eq using fun k : ℕ ↦ exists_intPoly_div_eq_ratFunc_aux (g₀.coeff k)
  let D : ℤ[X] := ∏ j ∈ Finset.range n, b j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb_ne j
  let cInt (k : ℕ) : ℤ[X] :=
    D ^ (n - 1 - k) * a k * ∏ j ∈ (Finset.range n).erase k, b j
  let f : (ℤ[X])[X] := X ^ n + ∑ k ∈ Finset.range n, C (cInt k) * X ^ k
  have hsum_deg_lt :
      (∑ k ∈ Finset.range n, C (cInt k) * (X : (ℤ[X])[X]) ^ k).degree <
        (X ^ n : (ℤ[X])[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_)
    exact (Polynomial.degree_C_mul_X_pow_le k (cInt k)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hf_monic : f.Monic := (Polynomial.monic_X_pow n).add_of_left hsum_deg_lt
  have hf_deg : f.natDegree = n := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_deg_lt, Polynomial.degree_X_pow]
  let dF : RatFunc ℚ := φZ D
  have hdF_ne : dF ≠ 0 := fun h0 ↦ hD_ne (hφZ_inj (h0.trans φZ.map_zero.symm))
  have hcInt_map : ∀ k ∈ Finset.range n, φZ (cInt k) = dF ^ (n - k) * g₀.coeff k := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hD_split : D = b k * ∏ j ∈ (Finset.range n).erase k, b j :=
      (Finset.mul_prod_erase (Finset.range n) b hk).symm
    have hbk_ne : φZ (b k) ≠ 0 := fun h0 ↦ hb_ne k (hφZ_inj (h0.trans φZ.map_zero.symm))
    have hck : g₀.coeff k = φZ (a k) / φZ (b k) := hcoeff_eq k
    have hdF_mul : dF * g₀.coeff k = φZ (a k * ∏ j ∈ (Finset.range n).erase k, b j) := by
      change φZ D * g₀.coeff k = _
      rw [hD_split, map_mul, map_mul, hck]
      field_simp [hbk_ne]
    have hpow_eq : dF ^ (n - k) = dF ^ (n - 1 - k) * dF := by
      rw [← pow_succ, show n - 1 - k + 1 = n - k by omega]
    calc φZ (cInt k)
        = dF ^ (n - 1 - k) * φZ (a k * ∏ j ∈ (Finset.range n).erase k, b j) := by
            simp only [cInt, dF, map_mul, map_pow, mul_assoc]
      _ = dF ^ (n - 1 - k) * (dF * g₀.coeff k) := by rw [hdF_mul]
      _ = dF ^ (n - k) * g₀.coeff k := by rw [← mul_assoc, ← hpow_eq]
  let dE : E := algebraMap (RatFunc ℚ) E dF
  have hdE_ne : dE ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc ℚ) E)
      (FaithfulSMul.algebraMap_injective (RatFunc ℚ) E)).mpr hdF_ne
  let β : E := dE * α
  have hβ_top : (RatFunc ℚ)⟮β⟯ = ⊤ := by
    rw [eq_top_iff, ← hα_top]
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    have hα_eq : α = algebraMap (RatFunc ℚ) E dF⁻¹ * β := by
      simp only [β, dE, map_inv₀, inv_mul_cancel_left₀ hdE_ne]
    rw [hα_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hf_gen :
      genericRatFunc f =
        X ^ n + ∑ k ∈ Finset.range n, C (dF ^ (n - k) * g₀.coeff k) * X ^ k := by
    rw [show f = X ^ n + ∑ k ∈ Finset.range n, C (cInt k) * X ^ k from rfl,
      genericRatFunc_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    exact hcInt_map k hk
  have haeval_β : Polynomial.aeval β (genericRatFunc f) = 0 := by
    rw [hf_gen, map_add, map_pow, Polynomial.aeval_X, map_sum]
    have hsum_eq :
        ∑ k ∈ Finset.range n,
          Polynomial.aeval β (C (dF ^ (n - k) * g₀.coeff k) * X ^ k) =
        dE ^ n * ∑ k ∈ Finset.range n, algebraMap (RatFunc ℚ) E (g₀.coeff k) * α ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Finset.mem_range.mp hk).le
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      change (dE ^ (n - k) * algebraMap (RatFunc ℚ) E (g₀.coeff k)) * β ^ k = _
      rw [show β = dE * α from rfl, mul_pow,
        show (dE ^ (n - k) * algebraMap (RatFunc ℚ) E (g₀.coeff k)) * (dE ^ k * α ^ k) =
          (dE ^ (n - k) * dE ^ k) * (algebraMap (RatFunc ℚ) E (g₀.coeff k) * α ^ k) by ring,
        ← pow_add, Nat.sub_add_cancel hk_le]
    have hg₀_aeval :
        α ^ n + ∑ k ∈ Finset.range n, algebraMap (RatFunc ℚ) E (g₀.coeff k) * α ^ k =
          Polynomial.aeval α g₀ := by
      conv_rhs => rw [g₀.as_sum_range' (n + 1) (Nat.lt_succ_self n), Finset.sum_range_succ,
        hg₀_monic.coeff_natDegree]
      simp [add_comm]
    rw [hsum_eq, show β ^ n = dE ^ n * α ^ n by simp [β, mul_pow], ← mul_add, hg₀_aeval,
      minpoly.aeval, mul_zero]
  have hβ_int : IsIntegral (RatFunc ℚ) β := Algebra.IsIntegral.isIntegral β
  have hmin_deg : (minpoly (RatFunc ℚ) β).natDegree = n := by
    have h1 : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮β⟯ = (minpoly (RatFunc ℚ) β).natDegree :=
      IntermediateField.adjoin.finrank hβ_int
    rw [hβ_top] at h1
    exact h1.symm.trans
      ((LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).trans hn_finrank)
  have hf_eq_min : genericRatFunc f = minpoly (RatFunc ℚ) β :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ_int)
      (monic_genericRatFunc hf_monic)
      (minpoly.dvd (RatFunc ℚ) β haeval_β)
      (by rw [natDegree_genericRatFunc_of_monic hf_monic, hf_deg, hmin_deg])
  have hf_irr : Irreducible (genericRatFunc f) := hf_eq_min ▸ minpoly.irreducible hβ_int
  have hsplits : ((genericRatFunc f).map (algebraMap (RatFunc ℚ) E)).Splits := by
    rw [hf_eq_min]
    exact (inferInstance : Normal (RatFunc ℚ) E).splits β
  have hadj : Algebra.adjoin (RatFunc ℚ) ((genericRatFunc f).rootSet E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_top : x ∈ (RatFunc ℚ)⟮β⟯ := hβ_top ▸ IntermediateField.mem_top
    have hx_sub : x ∈ Algebra.adjoin (RatFunc ℚ) ({β} : Set E) := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ_int.isAlgebraic]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_) hx_sub
    exact Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne hf_irr.ne_zero).mpr haeval_β)
  have hSplitE : Polynomial.IsSplittingField (RatFunc ℚ) E (genericRatFunc f) := ⟨hsplits, hadj⟩
  let ψ : E ≃ₐ[RatFunc ℚ] (genericRatFunc f).SplittingField :=
    Polynomial.IsSplittingField.algEquiv E (genericRatFunc f)
  let ψQ : E ≃ₐ[ℚ] (genericRatFunc f).SplittingField :=
    AlgEquiv.ofRingEquiv (f := ψ.toRingEquiv) (fun q ↦ by
      rw [eq_ratCast, eq_ratCast]
      exact map_ratCast ψ.toRingEquiv q)
  have hreg_split : Algebra.IsRegularExtension ℚ (genericRatFunc f).SplittingField := by
    have : Algebra.IsRegularExtension ℚ E := hreg
    exact ψQ.isRegularExtension
  let conjEquiv :
      ((genericRatFunc f).SplittingField ≃ₐ[RatFunc ℚ] (genericRatFunc f).SplittingField) ≃*
        (E ≃ₐ[RatFunc ℚ] E) :=
    { toFun := fun σ ↦ ψ.trans (σ.trans ψ.symm)
      invFun := fun τ ↦ ψ.symm.trans (τ.trans ψ)
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp
      map_mul' := fun σ₁ σ₂ ↦ by ext x; simp [AlgEquiv.mul_apply] }
  exact ⟨f, hf_monic, hf_irr, hreg_split, ⟨conjEquiv.trans eG⟩⟩

end RegularGaloisModel

end PaperLib
