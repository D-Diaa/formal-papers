module

public import PaperLib.RingTheory.GradedAlgebra.AssociatedGraded
public import PaperLib.RingTheory.GradedResolution.LinearResolution
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

import Mathlib.Data.Rat.Defs

/-!
# Nonstandard Koszul Modules and the Associated Graded Ring of a Polynomial Ring

This module develops two closely related foundations for the study of Koszul modules with respect
to an ideal `I` in a commutative `k`-algebra `R`:

1. **Nonstandard Koszul modules and algebras** (`namespace PaperLib.KoszulModule`, following
   Herzog--Iyengar, 2005, Definition 1.3): an `R`-module `M` is *nonstandard Koszul* with respect
   to an ideal `I : Ideal R` (`PaperLib.KoszulModule.IsNonstandardKoszulModule k I M`) if its
   `I`-adic associated graded module `gr_I(M)` admits a linear graded projective resolution over
   `gr_I(R)`, and `(R, I)` is a *nonstandard Koszul algebra*
   (`PaperLib.KoszulModule.IsNonstandardKoszulAlgebra k I`) if the quotient module `R ⧸ I` is
   nonstandard Koszul. We establish the core closure properties: invariance under `R`-linear
   equivalences, base cases for `R` itself and subsingleton modules, shift invariance on graded
   `R`-modules, closure under arbitrary direct sums, closure under `I`-adic strict short exact
   sequences, and transfer along `k`-algebra isomorphisms carrying `I` onto `J`.
2. **Associated graded ring of a polynomial ring** (`namespace PaperLib.MvPolynomial`): for any
   commutative ring `k` and arbitrary variable type `σ` (with no finiteness or field assumptions),
   we construct the canonical graded `k`-algebra isomorphism
   `PaperLib.MvPolynomial.associatedGradedEquiv σ k : Ideal.AssociatedGraded (idealOfVars σ k)
   ≃ₐ[k] MvPolynomial σ k` intertwining the `ℤ`-grading
   `PaperLib.Ideal.associatedGradedPiece k (idealOfVars σ k)` with
   `TauCeti.Graded.extendByZero (MvPolynomial.homogeneousSubmodule σ k)`, prove explicit
   evaluation formulas on homogeneous classes and variables, and establish naturality with respect
   to `MvPolynomial.aeval g` for every degree-`1` homogeneous assignment `g` (in particular,
   variable renamings `MvPolynomial.rename f` and coordinate projections).

## Main declarations

* `PaperLib.KoszulModule.IsNonstandardKoszulModule`,
  `PaperLib.KoszulModule.IsNonstandardKoszulAlgebra`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_iff`,
  `PaperLib.KoszulModule.isNonstandardKoszulAlgebra_iff`: definitions and unfolding lemmas for
  nonstandard Koszul modules and algebras.
* `PaperLib.KoszulModule.IsNonstandardKoszulModule.of_linearEquiv`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_of_linearEquiv_iff`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_self`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_of_subsingleton`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_shiftObj_iff`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_directSum`,
  `PaperLib.KoszulModule.IsNonstandardKoszulModule.of_strict_shortExact`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_of_algEquiv`: structural and closure theorems.
* `PaperLib.MvPolynomial.X_mem_idealOfVars`,
  `PaperLib.MvPolynomial.associatedGradedToMvPolynomial`,
  `PaperLib.MvPolynomial.ofMvPolynomialToAssociatedGraded`,
  `PaperLib.MvPolynomial.associatedGradedEquiv`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_mk`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_symm_X`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_mem_piece_iff`: variable membership and graded
  `k`-algebra isomorphism `gr_m(k[σ]) ≃ₐ[k] k[σ]`.
* `PaperLib.MvPolynomial.idealOfVars_le_comap_aeval_of_homogeneous_one`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_comp_mapAlgHom_aeval`,
  `PaperLib.MvPolynomial.idealOfVars_le_comap_rename`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_comp_mapAlgHom_rename`: naturality under degree-`1`
  homogeneous substitutions and variable renamings.
* `PaperLib.MvPolynomial.associatedGradedEquiv_fin_two_rat_X_zero`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_fin_two_rat_X_one`,
  `PaperLib.MvPolynomial.associatedGradedEquiv_fin_two_rat_X_mul`,
  `PaperLib.KoszulModule.isNonstandardKoszulModule_mvPolynomial_fin_two_rat`: concrete witnesses
  on `ℚ[x₀, x₁]`.

## References

* J. Herzog and S. Iyengar, "Koszul modules", *Journal of Pure and Applied Algebra* **201**
  (2005), 154--188.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press (1986), Section 15.
-/

public section

noncomputable section

open scoped DirectSum PaperLib.Ideal.AssociatedGraded

universe uk uk₀ uR uS uM uN uP uσ uτ w

/-! ### 1. Nonstandard Koszul Modules and Algebras -/

namespace PaperLib.KoszulModule

section NonstandardKoszul

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]

/-- An `R`-module `M` is **nonstandard Koszul** with respect to an ideal `I : Ideal R`
(Herzog--Iyengar, 2005) if its `I`-adic associated graded module `gr_I(M)` admits a linear graded
projective resolution over `gr_I(R)`. -/
def IsNonstandardKoszulModule (I : _root_.Ideal R) (M : Type uM) [AddCommGroup M] [Module R M] :
    Prop :=
  HasLinearResolution (PaperLib.Ideal.associatedGradedModuleObj k I M)

/-- A commutative `k`-algebra `R` with ideal `I : Ideal R` is a **nonstandard Koszul algebra** if
the quotient module `R ⧸ I` is nonstandard Koszul with respect to `I`. -/
def IsNonstandardKoszulAlgebra (I : _root_.Ideal R) : Prop :=
  IsNonstandardKoszulModule k I (R ⧸ I)

/-- Unfolding of `IsNonstandardKoszulModule`. -/
theorem isNonstandardKoszulModule_iff (I : _root_.Ideal R) (M : Type uM) [AddCommGroup M]
    [Module R M] :
    IsNonstandardKoszulModule k I M ↔
      HasLinearResolution (PaperLib.Ideal.associatedGradedModuleObj k I M) :=
  Iff.rfl

/-- Unfolding of `IsNonstandardKoszulAlgebra`. -/
theorem isNonstandardKoszulAlgebra_iff (I : _root_.Ideal R) :
    IsNonstandardKoszulAlgebra k I ↔ IsNonstandardKoszulModule k I (R ⧸ I) :=
  Iff.rfl

/-- `IsNonstandardKoszulModule` is preserved under `R`-linear equivalences. -/
theorem IsNonstandardKoszulModule.of_linearEquiv {I : _root_.Ideal R}
    {M : Type uM} [AddCommGroup M] [Module R M]
    {N : Type uM} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsNonstandardKoszulModule k I M) :
    IsNonstandardKoszulModule k I N :=
  HasLinearResolution.of_iso (PaperLib.Ideal.AssociatedGradedModule.mapIso k I e) hM

/-- `IsNonstandardKoszulModule` is invariant under `R`-linear equivalences. -/
theorem isNonstandardKoszulModule_of_linearEquiv_iff (I : _root_.Ideal R)
    {M : Type uM} [AddCommGroup M] [Module R M]
    {N : Type uM} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsNonstandardKoszulModule k I M ↔ IsNonstandardKoszulModule k I N :=
  hasLinearResolution_of_iso_iff (PaperLib.Ideal.AssociatedGradedModule.mapIso k I e)

/-- The ring `R` viewed as a module over itself is nonstandard Koszul with respect to every
ideal `I : Ideal R`. -/
theorem isNonstandardKoszulModule_self (I : _root_.Ideal R) :
    IsNonstandardKoszulModule k I R :=
  HasLinearResolution.of_iso (PaperLib.Ideal.AssociatedGradedModule.regularIso k I).symm
    hasLinearResolution_regular

/-- Every subsingleton (zero) `R`-module is nonstandard Koszul with respect to every ideal `I`. -/
theorem isNonstandardKoszulModule_of_subsingleton (I : _root_.Ideal R)
    (M : Type uM) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsNonstandardKoszulModule k I M := by
  have hsub : Subsingleton (PaperLib.Ideal.associatedGradedModuleObj k I M) := by
    refine ⟨fun x y ↦ DFinsupp.ext fun n ↦ ?_⟩
    induction hx : x n using Submodule.Quotient.induction_on with | _ mx =>
    induction hy : y n using Submodule.Quotient.induction_on with | _ my =>
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim _ _))
  exact hasLinearResolution_of_subsingleton (PaperLib.Ideal.associatedGradedModuleObj k I M)

/-- Shifting an internally graded `R`-module does not change whether its underlying `R`-module is
nonstandard Koszul with respect to `I`. -/
@[simp]
theorem isNonstandardKoszulModule_shiftObj_iff {k₀ : Type uk₀} [CommRing k₀] [Algebra k₀ R]
    {ℛ : ℤ → Submodule k₀ R} (I : _root_.Ideal R) (M : TauCeti.GradedModuleCat.{uM} ℛ) (d : ℤ) :
    IsNonstandardKoszulModule k I (M.shiftObj d) ↔ IsNonstandardKoszulModule k I M :=
  hasLinearResolution_of_iso_iff (PaperLib.Ideal.AssociatedGradedModule.shiftObjIso k I M d)

/-- An arbitrary direct sum of nonstandard Koszul `R`-modules is nonstandard Koszul. -/
theorem isNonstandardKoszulModule_directSum (I : _root_.Ideal R) {α : Type w}
    (M : α → Type uM) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (hM : ∀ a, IsNonstandardKoszulModule k I (M a)) :
    IsNonstandardKoszulModule k I (⨁ a, M a) :=
  HasLinearResolution.of_iso (PaperLib.Ideal.AssociatedGradedModule.directSumIso I M k).symm
    (hasLinearResolution_directSum (fun a ↦ PaperLib.Ideal.associatedGradedModuleObj k I (M a)) hM)

/-- Extension closure for nonstandard Koszul modules along an `I`-adic strict short exact sequence
`0 → M₁ →[f] M₂ →[g] M₃ → 0`. -/
theorem IsNonstandardKoszulModule.of_strict_shortExact {I : _root_.Ideal R}
    {M₁ : Type uM} [AddCommGroup M₁] [Module R M₁]
    {M₂ : Type uM} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type uM} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hstrict : ∀ n : ℕ,
      (PaperLib.Ideal.adicSubmodule I M₂ n).comap f = PaperLib.Ideal.adicSubmodule I M₁ n)
    (h₁ : IsNonstandardKoszulModule k I M₁) (h₃ : IsNonstandardKoszulModule k I M₃) :
    IsNonstandardKoszulModule k I M₂ :=
  HasLinearResolution.of_shortComplex_shortExact
    (PaperLib.Ideal.AssociatedGradedModule.shortExact_of_strict k I hfg hg hstrict) h₁ h₃

/-- Transfer of `IsNonstandardKoszulModule` along a `k`-algebra isomorphism `e : R ≃ₐ[k] S`
carrying `I` onto `J`: an `S`-module `M` is nonstandard Koszul for `J` if and only if its scalar
restriction along `e` is nonstandard Koszul for `I`. -/
theorem isNonstandardKoszulModule_of_algEquiv
    {S : Type uS} [CommRing S] [Algebra k S] {I : _root_.Ideal R} {J : _root_.Ideal S}
    (e : R ≃ₐ[k] S) (hIJ : I.map e.toRingHom = J)
    (M : Type uM) [AddCommGroup M] [Module S M] :
    let _ : Module R M := Module.compHom M e.toRingHom
    IsNonstandardKoszulModule k I M ↔ IsNonstandardKoszulModule k J M := by
  let _ : Module R M := Module.compHom M e.toRingHom
  have hle : I ≤ J.comap e.toRingHom := hIJ ▸ _root_.Ideal.le_comap_map
  let grE : I.AssociatedGraded ≃ₐ[k] J.AssociatedGraded :=
    PaperLib.Ideal.AssociatedGraded.mapAlgEquiv k e hIJ
  have hgrE_mem : ∀ ⦃i : ℤ⦄ ⦃a : I.AssociatedGraded⦄,
      grE a ∈ PaperLib.Ideal.associatedGradedPiece k J i ↔
        a ∈ PaperLib.Ideal.associatedGradedPiece k I i :=
    fun i a ↦ PaperLib.Ideal.AssociatedGraded.mapAlgEquiv_mem_piece_iff k e hIJ i a
  have hres :=
    hasLinearResolution_restrictScalars_iff_of_algEquiv grE hgrE_mem
      (PaperLib.Ideal.associatedGradedModuleObj k J M)
  have hiso := PaperLib.Ideal.AssociatedGradedModule.restrictScalarsIso k e.toAlgHom hIJ M
  let M₁ :=
    (TauCeti.GradedModuleCat.restrictScalars
      (PaperLib.Ideal.AssociatedGraded.mapAlgHom k e.toAlgHom hle)
      (PaperLib.Ideal.AssociatedGraded.mapAlgHom_mem_piece k e.toAlgHom hle)).obj
      (PaperLib.Ideal.associatedGradedModuleObj k J M)
  let M₂ :=
    TauCeti.GradedModuleCat.restrictScalarsObj grE.toAlgHom
      (TauCeti.GradedModuleCat.map_mem_of_algEquiv hgrE_mem)
      (PaperLib.Ideal.associatedGradedModuleObj k J M)
  let _ := M₁.isAddCommGroup
  let _ := M₁.isModule
  let _ := M₂.isAddCommGroup
  let _ := M₂.isModule
  let heqIso : M₁ ≅ M₂ :=
    TauCeti.GradedModuleCat.isoMk (M := M₁) (N := M₂)
      { toFun := id
        invFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a x ↦ by
          let x' : PaperLib.Ideal.AssociatedGradedModule J M := x
          exact congrArg (fun r : J.AssociatedGraded ↦ r • x')
            (PaperLib.Ideal.AssociatedGraded.mapAlgEquiv_apply k e hIJ a).symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      fun _ _ ↦ Iff.rfl
  exact (hasLinearResolution_of_iso_iff (hiso ≪≫ heqIso)).trans hres

end NonstandardKoszul

end PaperLib.KoszulModule

/-! ### 2. Associated Graded Ring of a Polynomial Ring at `idealOfVars` -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section AssociatedGradedIso

variable (σ : Type uσ) (k : Type uk) [CommRing k]

/-- Every variable `X s` belongs to `idealOfVars σ k`. -/
theorem X_mem_idealOfVars (s : σ) :
    (X s : _root_.MvPolynomial σ k) ∈ idealOfVars σ k :=
  _root_.Ideal.subset_span ⟨s, rfl⟩

/-- Every variable `X s` belongs to `idealOfVars σ k ^ 1`. -/
theorem X_mem_idealOfVars_pow_one (s : σ) :
    (X s : _root_.MvPolynomial σ k) ∈ idealOfVars σ k ^ 1 := by
  rw [pow_one]
  exact X_mem_idealOfVars σ k s

/-- Any homogeneous polynomial of degree `n` belongs to `idealOfVars σ k ^ n`. -/
theorem mem_pow_idealOfVars_of_isHomogeneous {n : ℕ} {p : _root_.MvPolynomial σ k}
    (hp : p.IsHomogeneous n) : p ∈ idealOfVars σ k ^ n := by
  rw [mem_pow_idealOfVars_iff]
  intro d hd
  have hne : p.coeff d ≠ 0 := mem_support_iff.mp hd
  have heq : d.degree = n := by
    by_contra h
    exact hne (hp.coeff_eq_zero h)
  exact le_of_eq heq.symm

/-- The `n`-th homogeneous component of any polynomial in `idealOfVars σ k ^ (n + 1)` vanishes. -/
theorem homogeneousComponent_eq_zero_of_mem_pow_idealOfVars_succ {n : ℕ}
    {p : _root_.MvPolynomial σ k}
    (hp : p ∈ idealOfVars σ k ^ (n + 1)) : homogeneousComponent n p = 0 := by
  refine homogeneousComponent_eq_zero' n p fun d hd ↦ ?_
  have hge : n + 1 ≤ d.degree := (mem_pow_idealOfVars_iff (n + 1) p).mp hp d hd
  omega

/-- For `p ∈ idealOfVars σ k ^ n`, subtracting its `n`-th homogeneous component lands in
`idealOfVars σ k ^ (n + 1)`. -/
theorem sub_homogeneousComponent_mem_pow_idealOfVars_succ {n : ℕ} {p : _root_.MvPolynomial σ k}
    (hp : p ∈ idealOfVars σ k ^ n) :
    p - homogeneousComponent n p ∈ idealOfVars σ k ^ (n + 1) := by
  rw [mem_pow_idealOfVars_iff']
  intro d hd
  rw [coeff_sub, coeff_homogeneousComponent]
  by_cases hdn : d.degree = n
  · simp [hdn]
  · have hlt : d.degree < n := by omega
    have h0 : p.coeff d = 0 := (mem_pow_idealOfVars_iff' n p).mp hp d hlt
    simp [hdn, h0]

/-- Multiplicativity of leading homogeneous components for polynomials in powers of
`idealOfVars σ k`: if `p ∈ m ^ i` and `q ∈ m ^ j`, then the `(i + j)`-th homogeneous component of
`p * q` equals `(homogeneousComponent i p) * (homogeneousComponent j q)`. -/
theorem homogeneousComponent_mul_of_mem_pow_idealOfVars {i j : ℕ} {p q : _root_.MvPolynomial σ k}
    (hp : p ∈ idealOfVars σ k ^ i) (hq : q ∈ idealOfVars σ k ^ j) :
    homogeneousComponent (i + j) (p * q) =
      homogeneousComponent i p * homogeneousComponent j q := by
  have hp' : p - homogeneousComponent i p ∈ idealOfVars σ k ^ (i + 1) :=
    sub_homogeneousComponent_mem_pow_idealOfVars_succ σ k hp
  have hq' : q - homogeneousComponent j q ∈ idealOfVars σ k ^ (j + 1) :=
    sub_homogeneousComponent_mem_pow_idealOfVars_succ σ k hq
  have hpi : homogeneousComponent i p ∈ idealOfVars σ k ^ i :=
    mem_pow_idealOfVars_of_isHomogeneous σ k (homogeneousComponent_isHomogeneous i p)
  have hdecomp : p * q =
      homogeneousComponent i p * homogeneousComponent j q +
        ((p - homogeneousComponent i p) * q +
          homogeneousComponent i p * (q - homogeneousComponent j q)) := by
    ring
  have hrem1 : (p - homogeneousComponent i p) * q ∈ idealOfVars σ k ^ (i + j + 1) := by
    have hmul := _root_.Ideal.mul_mem_mul hp' hq
    rwa [← pow_add, show i + 1 + j = i + j + 1 by omega] at hmul
  have hrem2 : homogeneousComponent i p * (q - homogeneousComponent j q) ∈
      idealOfVars σ k ^ (i + j + 1) := by
    have hmul := _root_.Ideal.mul_mem_mul hpi hq'
    rwa [← pow_add, show i + (j + 1) = i + j + 1 by omega] at hmul
  have hrem : (p - homogeneousComponent i p) * q +
      homogeneousComponent i p * (q - homogeneousComponent j q) ∈
        idealOfVars σ k ^ (i + j + 1) :=
    _root_.Ideal.add_mem _ hrem1 hrem2
  rw [hdecomp, map_add,
    homogeneousComponent_eq_zero_of_mem_pow_idealOfVars_succ σ k hrem, add_zero]
  exact homogeneousComponent_eq_self
    ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q))

private def pieceToMvPolynomial (n : ℕ) :
    (idealOfVars σ k).GradedPiece n →+ _root_.MvPolynomial σ k :=
  QuotientAddGroup.lift _
    ((homogeneousComponent n).toAddMonoidHom.comp (idealOfVars σ k ^ n).toAddSubgroup.subtype)
    (fun p hp ↦ by
      change homogeneousComponent n p.1 = 0
      exact homogeneousComponent_eq_zero_of_mem_pow_idealOfVars_succ σ k hp)

private theorem pieceToMvPolynomial_mk (n : ℕ) (p : ↥(idealOfVars σ k ^ n)) :
    pieceToMvPolynomial σ k n (Submodule.Quotient.mk p) = homogeneousComponent n p.1 :=
  rfl

private def associatedGradedToMvPolynomialRing :
    (idealOfVars σ k).AssociatedGraded →+* _root_.MvPolynomial σ k :=
  DirectSum.toSemiring (pieceToMvPolynomial σ k)
    (by
      change pieceToMvPolynomial σ k 0 (_root_.Ideal.gradedOne (idealOfVars σ k)) = 1
      rw [← _root_.Ideal.gradedAlgebraMap₀_one, _root_.Ideal.gradedAlgebraMap₀_apply,
        pieceToMvPolynomial_mk]
      exact homogeneousComponent_eq_self (isHomogeneous_one σ k))
    (fun {i j} x y ↦ by
      induction x using Submodule.Quotient.induction_on with | _ p =>
      induction y using Submodule.Quotient.induction_on with | _ q =>
      change pieceToMvPolynomial σ k (i + j)
          (_root_.Ideal.gradedMul (idealOfVars σ k) i j _ _) =
        pieceToMvPolynomial σ k i _ * pieceToMvPolynomial σ k j _
      rw [_root_.Ideal.gradedMul_mk, pieceToMvPolynomial_mk, pieceToMvPolynomial_mk,
        pieceToMvPolynomial_mk]
      exact homogeneousComponent_mul_of_mem_pow_idealOfVars σ k p.2 q.2)

/-- The canonical `k`-algebra homomorphism `gr_m(k[σ]) →ₐ[k] k[σ]` sending each degree-`n` class
`[p]_n` (`p ∈ idealOfVars σ k ^ n`) to its `n`-th homogeneous component
`MvPolynomial.homogeneousComponent n p`. -/
def associatedGradedToMvPolynomial :
    (idealOfVars σ k).AssociatedGraded →ₐ[k] _root_.MvPolynomial σ k :=
  { associatedGradedToMvPolynomialRing σ k with
    commutes' := fun c ↦ by
      change associatedGradedToMvPolynomialRing σ k
          (algebraMap (_root_.MvPolynomial σ k) (idealOfVars σ k).AssociatedGraded (C c)) = C c
      rw [← _root_.Ideal.AssociatedGraded.mk_zero ⟨C c, (idealOfVars σ k).mem_pow_zero (C c)⟩,
        _root_.Ideal.AssociatedGraded.mk_apply, associatedGradedToMvPolynomialRing,
        DirectSum.toSemiring_of, pieceToMvPolynomial_mk]
      exact homogeneousComponent_eq_self (isHomogeneous_C σ c) }

/-- Evaluation of `associatedGradedToMvPolynomial` on a homogeneous class `mk`. -/
@[simp]
theorem associatedGradedToMvPolynomial_mk (n : ℕ) (p : ↥(idealOfVars σ k ^ n)) :
    associatedGradedToMvPolynomial σ k (_root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) n p) =
      homogeneousComponent n p.1 := by
  rw [_root_.Ideal.AssociatedGraded.mk_apply]
  change associatedGradedToMvPolynomialRing σ k
      (DirectSum.of (idealOfVars σ k).GradedPiece n (Submodule.Quotient.mk p)) = _
  rw [associatedGradedToMvPolynomialRing, DirectSum.toSemiring_of, pieceToMvPolynomial_mk]

/-- The inverse `k`-algebra homomorphism `k[σ] →ₐ[k] gr_m(k[σ])` sending each variable `X s` to
its degree-`1` class `[X s]_1`. -/
def ofMvPolynomialToAssociatedGraded :
    _root_.MvPolynomial σ k →ₐ[k] (idealOfVars σ k).AssociatedGraded :=
  aeval fun s ↦ _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) 1
    ⟨X s, X_mem_idealOfVars_pow_one σ k s⟩

/-- Evaluation of `ofMvPolynomialToAssociatedGraded` on a variable `X s`. -/
@[simp]
theorem ofMvPolynomialToAssociatedGraded_X (s : σ) :
    ofMvPolynomialToAssociatedGraded σ k (X s) =
      _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) 1
        ⟨X s, X_mem_idealOfVars_pow_one σ k s⟩ :=
  aeval_X _ s

private theorem ofMvPolynomialToAssociatedGraded_monomial (d : σ →₀ ℕ) (c : k) :
    ofMvPolynomialToAssociatedGraded σ k (monomial d c) =
      _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) d.degree
        ⟨monomial d c,
          mem_pow_idealOfVars_of_isHomogeneous σ k (isHomogeneous_monomial c rfl)⟩ := by
  classical
  have hprod : ∀ s : Finset σ,
      ∏ i ∈ s, _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) 1
          ⟨X i, X_mem_idealOfVars_pow_one σ k i⟩ ^ d i =
        _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) (∑ i ∈ s, d i)
          ⟨∏ i ∈ s, X i ^ d i,
            mem_pow_idealOfVars_of_isHomogeneous σ k
              (IsHomogeneous.prod s (fun i ↦ X i ^ d i) (fun i ↦ d i)
                fun i _ ↦ isHomogeneous_X_pow i (d i))⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact _root_.Ideal.AssociatedGraded.mk_zero_one.symm
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, ih, _root_.Ideal.AssociatedGraded.mk_pow,
        _root_.Ideal.AssociatedGraded.mk_mul_mk]
      have hdeg : d a * 1 + ∑ i ∈ t, d i = ∑ i ∈ insert a t, d i := by
        rw [mul_one, Finset.sum_insert hat]
      rw [_root_.Ideal.AssociatedGraded.mk_congr hdeg]
      refine congrArg
        (_root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) (∑ i ∈ insert a t, d i)) ?_
      apply Subtype.ext
      change (X a : _root_.MvPolynomial σ k) ^ d a * ∏ i ∈ t, X i ^ d i =
        ∏ i ∈ insert a t, X i ^ d i
      exact (Finset.prod_insert
        (f := fun i ↦ (X i : _root_.MvPolynomial σ k) ^ d i) hat).symm
  conv_lhs => rw [monomial_eq]
  rw [map_mul, ← algebraMap_eq, AlgHom.commutes, Finsupp.prod, map_prod]
  simp only [map_pow, ofMvPolynomialToAssociatedGraded_X]
  rw [hprod d.support]
  change algebraMap (_root_.MvPolynomial σ k) (idealOfVars σ k).AssociatedGraded (C c) * _ = _
  rw [← _root_.Ideal.AssociatedGraded.mk_zero ⟨C c, (idealOfVars σ k).mem_pow_zero (C c)⟩,
    _root_.Ideal.AssociatedGraded.mk_mul_mk,
    _root_.Ideal.AssociatedGraded.mk_congr (show 0 + ∑ i ∈ d.support, d i = d.degree by
      rw [zero_add, Finsupp.degree]; rfl)]
  refine congrArg (_root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) d.degree) ?_
  apply Subtype.ext
  change C c * ∏ i ∈ d.support, (X i : _root_.MvPolynomial σ k) ^ d i = monomial d c
  exact (monomial_eq (s := d) (a := c)).symm

private theorem ofMvPolynomialToAssociatedGraded_of_isHomogeneous {n : ℕ}
    {p : _root_.MvPolynomial σ k} (hp : p.IsHomogeneous n) :
    ofMvPolynomialToAssociatedGraded σ k p =
      _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) n
        ⟨p, mem_pow_idealOfVars_of_isHomogeneous σ k hp⟩ := by
  classical
  have hsum : p = ∑ d ∈ p.support, monomial d (p.coeff d) := p.as_sum
  have hdeg : ∀ d ∈ p.support, d.degree = n := fun d hd ↦ by
    by_contra hne
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero hne)
  conv_lhs => rw [hsum]
  rw [map_sum]
  let term : (d : σ →₀ ℕ) → d ∈ p.support → ↥(idealOfVars σ k ^ n) := fun d hd ↦
    ⟨monomial d (p.coeff d),
      mem_pow_idealOfVars_of_isHomogeneous σ k
        (isHomogeneous_monomial (p.coeff d) (hdeg d hd))⟩
  have hrhs : (⟨p, mem_pow_idealOfVars_of_isHomogeneous σ k hp⟩ : ↥(idealOfVars σ k ^ n)) =
      ∑ d ∈ p.support.attach, term d.1 d.2 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change p = ∑ d ∈ p.support.attach, monomial d.1 (p.coeff d.1)
    rw [Finset.sum_attach p.support (fun d ↦ monomial d (p.coeff d))]
    exact hsum
  conv_rhs => rw [hrhs]
  rw [map_sum, ← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ofMvPolynomialToAssociatedGraded_monomial,
    _root_.Ideal.AssociatedGraded.mk_congr (hdeg d.1 d.2)]

private theorem associatedGradedToMvPolynomial_comp_ofMvPolynomial :
    (associatedGradedToMvPolynomial σ k).comp (ofMvPolynomialToAssociatedGraded σ k) =
      AlgHom.id k (_root_.MvPolynomial σ k) := by
  apply _root_.MvPolynomial.algHom_ext
  intro s
  simp only [AlgHom.comp_apply, AlgHom.id_apply, ofMvPolynomialToAssociatedGraded_X,
    associatedGradedToMvPolynomial_mk]
  exact homogeneousComponent_eq_self (isHomogeneous_X k s)

private theorem ofMvPolynomial_comp_associatedGradedToMvPolynomial :
    (ofMvPolynomialToAssociatedGraded σ k).comp (associatedGradedToMvPolynomial σ k) =
      AlgHom.id k (idealOfVars σ k).AssociatedGraded := by
  apply AlgHom.toRingHom_injective
  apply _root_.Ideal.AssociatedGraded.ringHom_ext
  intro n p
  simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply,
    associatedGradedToMvPolynomial_mk]
  rw [ofMvPolynomialToAssociatedGraded_of_isHomogeneous σ k
    (homogeneousComponent_isHomogeneous n p.1)]
  rw [_root_.Ideal.AssociatedGraded.mk_eq_mk_iff]
  have hsub := sub_homogeneousComponent_mem_pow_idealOfVars_succ σ k p.2
  have hneg : homogeneousComponent n p.1 - p.1 = -(p.1 - homogeneousComponent n p.1) := by ring
  rw [hneg]
  exact Submodule.neg_mem _ hsub

/-- **Associated graded ring of a polynomial ring**: for any commutative ring `k` and arbitrary
variable type `σ`, the `idealOfVars σ k`-adic associated graded `k`-algebra of `MvPolynomial σ k`
is canonically isomorphic as a graded `k`-algebra to `MvPolynomial σ k`. -/
def associatedGradedEquiv :
    (idealOfVars σ k).AssociatedGraded ≃ₐ[k] _root_.MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (associatedGradedToMvPolynomial σ k)
    (ofMvPolynomialToAssociatedGraded σ k)
    (associatedGradedToMvPolynomial_comp_ofMvPolynomial σ k)
    (ofMvPolynomial_comp_associatedGradedToMvPolynomial σ k)

/-- The forward algebra homomorphism underlying `associatedGradedEquiv` is
`associatedGradedToMvPolynomial`. -/
theorem associatedGradedEquiv_toAlgHom :
    (associatedGradedEquiv σ k).toAlgHom = associatedGradedToMvPolynomial σ k := by
  rfl

/-- The inverse algebra homomorphism underlying `associatedGradedEquiv` is
`ofMvPolynomialToAssociatedGraded`. -/
theorem associatedGradedEquiv_symm_toAlgHom :
    (associatedGradedEquiv σ k).symm.toAlgHom = ofMvPolynomialToAssociatedGraded σ k := by
  rfl

/-- On a degree-`n` class `[p]_n`, `associatedGradedEquiv` extracts the `n`-th homogeneous
component of `p`. -/
@[simp]
theorem associatedGradedEquiv_mk (n : ℕ) (p : ↥(idealOfVars σ k ^ n)) :
    associatedGradedEquiv σ k (_root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) n p) =
      homogeneousComponent n p.1 :=
  associatedGradedToMvPolynomial_mk σ k n p

/-- The inverse of `associatedGradedEquiv` sends each variable `X s` to its degree-`1` class
`[X s]_1`. -/
@[simp]
theorem associatedGradedEquiv_symm_X (s : σ) :
    (associatedGradedEquiv σ k).symm (X s) =
      _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) 1
        ⟨X s, X_mem_idealOfVars_pow_one σ k s⟩ :=
  ofMvPolynomialToAssociatedGraded_X σ k s

/-- On a homogeneous polynomial `p` of degree `n`, the inverse of `associatedGradedEquiv` sends
`p` to its degree-`n` class `[p]_n`. -/
theorem associatedGradedEquiv_symm_of_isHomogeneous {n : ℕ} {p : _root_.MvPolynomial σ k}
    (hp : p.IsHomogeneous n) :
    (associatedGradedEquiv σ k).symm p =
      _root_.Ideal.AssociatedGraded.mk (idealOfVars σ k) n
        ⟨p, mem_pow_idealOfVars_of_isHomogeneous σ k hp⟩ :=
  ofMvPolynomialToAssociatedGraded_of_isHomogeneous σ k hp

/-- `associatedGradedEquiv` preserves and reflects the standard `ℤ`-grading in every degree `i`:
`associatedGradedEquiv σ k a ∈ extendByZero (homogeneousSubmodule σ k) i ↔
a ∈ PaperLib.Ideal.associatedGradedPiece k (idealOfVars σ k) i`. -/
theorem associatedGradedEquiv_mem_piece_iff (i : ℤ) (a : (idealOfVars σ k).AssociatedGraded) :
    associatedGradedEquiv σ k a ∈ TauCeti.Graded.extendByZero (homogeneousSubmodule σ k) i ↔
      a ∈ PaperLib.Ideal.associatedGradedPiece k (idealOfVars σ k) i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [TauCeti.Graded.extendByZero_natCast, PaperLib.Ideal.mem_associatedGradedPiece_ofNat_iff]
    constructor
    · intro hmem
      have hhom : (associatedGradedEquiv σ k a).IsHomogeneous n :=
        (mem_homogeneousSubmodule n _).mp hmem
      have ha : a = (associatedGradedEquiv σ k).symm (associatedGradedEquiv σ k a) :=
        ((associatedGradedEquiv σ k).symm_apply_apply a).symm
      rw [ha, associatedGradedEquiv_symm_of_isHomogeneous σ k hhom,
        _root_.Ideal.AssociatedGraded.mk_apply]
      exact ⟨Submodule.Quotient.mk _, rfl⟩
    · rintro ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | _ p =>
      rw [← _root_.Ideal.AssociatedGraded.mk_apply, associatedGradedEquiv_mk]
      exact (mem_homogeneousSubmodule n _).mpr (homogeneousComponent_isHomogeneous n p.1)
  · have hneg : i < 0 := not_le.mp hi
    have h1 : TauCeti.Graded.extendByZero (homogeneousSubmodule σ k) i = ⊥ :=
      TauCeti.Graded.extendByZero_of_neg (homogeneousSubmodule σ k) hneg
    have h2 : PaperLib.Ideal.associatedGradedPiece k (idealOfVars σ k) i = ⊥ :=
      PaperLib.Ideal.associatedGradedPiece_of_neg k (idealOfVars σ k) hneg
    rw [h1, h2, Submodule.mem_bot, Submodule.mem_bot]
    exact map_eq_zero_iff (associatedGradedEquiv σ k) (associatedGradedEquiv σ k).injective

end AssociatedGradedIso

/-! ### 3. Naturality Under Degree-`1` Substitutions and Renamings -/

section Naturality

variable {σ : Type uσ} {τ : Type uτ} (k : Type uk) [CommRing k]

/-- If `g : σ → MvPolynomial τ k` sends every variable into `homogeneousSubmodule τ k 1` (for
instance, variable renamings, coordinate projections sending some variables to `0`, or linear
changes of coordinates), then `aeval g` carries `idealOfVars σ k` into `idealOfVars τ k`. -/
theorem idealOfVars_le_comap_aeval_of_homogeneous_one (g : σ → _root_.MvPolynomial τ k)
    (hg : ∀ s : σ, g s ∈ homogeneousSubmodule τ k 1) :
    idealOfVars σ k ≤ (idealOfVars τ k).comap (aeval g).toRingHom := by
  rw [idealOfVars, _root_.Ideal.span_le]
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, _root_.Ideal.mem_comap]
  change aeval g (X s) ∈ idealOfVars τ k
  rw [aeval_X]
  have h1 : g s ∈ idealOfVars τ k ^ 1 :=
    mem_pow_idealOfVars_of_isHomogeneous τ k ((mem_homogeneousSubmodule 1 (g s)).mp (hg s))
  rwa [pow_one] at h1

/-- Naturality of `associatedGradedEquiv` with respect to any degree-`1` homogeneous substitution
`aeval g : MvPolynomial σ k →ₐ[k] MvPolynomial τ k`. -/
theorem associatedGradedEquiv_comp_mapAlgHom_aeval (g : σ → _root_.MvPolynomial τ k)
    (hg : ∀ s : σ, g s ∈ homogeneousSubmodule τ k 1)
    (hle : idealOfVars σ k ≤ (idealOfVars τ k).comap (aeval g).toRingHom) :
    (associatedGradedEquiv τ k).toAlgHom.comp
        (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (aeval g) hle) =
      (aeval g).comp (associatedGradedEquiv σ k).toAlgHom := by
  suffices h :
      ((associatedGradedEquiv τ k).toAlgHom.comp
          (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (aeval g) hle)).comp
        (associatedGradedEquiv σ k).symm.toAlgHom =
      ((aeval g).comp (associatedGradedEquiv σ k).toAlgHom).comp
        (associatedGradedEquiv σ k).symm.toAlgHom by
    refine AlgHom.ext fun a ↦ ?_
    have ha := AlgHom.congr_fun h (associatedGradedEquiv σ k a)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using ha
  apply _root_.MvPolynomial.algHom_ext
  intro s
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, associatedGradedEquiv_symm_X,
    PaperLib.Ideal.AssociatedGraded.mapAlgHom_mk, associatedGradedEquiv_mk, aeval_X]
  rw [homogeneousComponent_eq_self (isHomogeneous_X k s), aeval_X]
  exact homogeneousComponent_eq_self ((mem_homogeneousSubmodule 1 (g s)).mp (hg s))

/-- Pointwise naturality of `associatedGradedEquiv` under a degree-`1` homogeneous substitution. -/
theorem associatedGradedEquiv_mapAlgHom_aeval (g : σ → _root_.MvPolynomial τ k)
    (hg : ∀ s : σ, g s ∈ homogeneousSubmodule τ k 1)
    (hle : idealOfVars σ k ≤ (idealOfVars τ k).comap (aeval g).toRingHom)
    (a : (idealOfVars σ k).AssociatedGraded) :
    associatedGradedEquiv τ k (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (aeval g) hle a) =
      aeval g (associatedGradedEquiv σ k a) :=
  AlgHom.congr_fun (associatedGradedEquiv_comp_mapAlgHom_aeval k g hg hle) a

/-- For any map `f : τ → σ`, `MvPolynomial.rename f` carries `idealOfVars τ k` into
`idealOfVars σ k`. -/
theorem idealOfVars_le_comap_rename (f : τ → σ) :
    idealOfVars τ k ≤ (idealOfVars σ k).comap (rename (R := k) f).toRingHom := by
  rw [rename_eq_aeval]
  exact idealOfVars_le_comap_aeval_of_homogeneous_one k (fun t ↦ X (f t))
    fun t ↦ (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X k (f t))

/-- Naturality of `associatedGradedEquiv` with respect to `MvPolynomial.rename f`. -/
theorem associatedGradedEquiv_comp_mapAlgHom_rename (f : τ → σ)
    (hle : idealOfVars τ k ≤ (idealOfVars σ k).comap (rename (R := k) f).toRingHom) :
    (associatedGradedEquiv σ k).toAlgHom.comp
        (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (rename (R := k) f) hle) =
      (rename (R := k) f).comp (associatedGradedEquiv τ k).toAlgHom := by
  suffices h :
      ((associatedGradedEquiv σ k).toAlgHom.comp
          (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (rename (R := k) f) hle)).comp
        (associatedGradedEquiv τ k).symm.toAlgHom =
      ((rename (R := k) f).comp (associatedGradedEquiv τ k).toAlgHom).comp
        (associatedGradedEquiv τ k).symm.toAlgHom by
    refine AlgHom.ext fun a ↦ ?_
    have ha := AlgHom.congr_fun h (associatedGradedEquiv τ k a)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using ha
  apply _root_.MvPolynomial.algHom_ext
  intro t
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, associatedGradedEquiv_symm_X,
    PaperLib.Ideal.AssociatedGraded.mapAlgHom_mk, associatedGradedEquiv_mk, rename_X]
  rw [homogeneousComponent_eq_self (isHomogeneous_X k t), rename_X]
  exact homogeneousComponent_eq_self (isHomogeneous_X k (f t))

/-- Pointwise naturality of `associatedGradedEquiv` with respect to `MvPolynomial.rename f`. -/
theorem associatedGradedEquiv_mapAlgHom_rename (f : τ → σ)
    (hle : idealOfVars τ k ≤ (idealOfVars σ k).comap (rename (R := k) f).toRingHom)
    (a : (idealOfVars τ k).AssociatedGraded) :
    associatedGradedEquiv σ k
        (PaperLib.Ideal.AssociatedGraded.mapAlgHom k (rename (R := k) f) hle a) =
      rename (R := k) f (associatedGradedEquiv τ k a) :=
  AlgHom.congr_fun (associatedGradedEquiv_comp_mapAlgHom_rename k f hle) a

end Naturality

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `ℚ[x₀, x₁]` -/

section ConcreteWitnesses

/-- Concrete witness on `ℚ[x₀, x₁]`: `associatedGradedEquiv (Fin 2) ℚ` sends `[X 0]_1` to `X 0`. -/
theorem associatedGradedEquiv_fin_two_rat_X_zero :
    associatedGradedEquiv (Fin 2) ℚ
        (_root_.Ideal.AssociatedGraded.mk (idealOfVars (Fin 2) ℚ) 1
          ⟨X 0, X_mem_idealOfVars_pow_one (Fin 2) ℚ 0⟩) =
      X 0 := by
  rw [associatedGradedEquiv_mk]
  exact homogeneousComponent_eq_self (isHomogeneous_X ℚ (0 : Fin 2))

/-- Concrete witness on `ℚ[x₀, x₁]`: `associatedGradedEquiv (Fin 2) ℚ` sends `[X 1]_1` to `X 1`. -/
theorem associatedGradedEquiv_fin_two_rat_X_one :
    associatedGradedEquiv (Fin 2) ℚ
        (_root_.Ideal.AssociatedGraded.mk (idealOfVars (Fin 2) ℚ) 1
          ⟨X 1, X_mem_idealOfVars_pow_one (Fin 2) ℚ 1⟩) =
      X 1 := by
  rw [associatedGradedEquiv_mk]
  exact homogeneousComponent_eq_self (isHomogeneous_X ℚ (1 : Fin 2))

/-- Concrete witness on `ℚ[x₀, x₁]`: `associatedGradedEquiv (Fin 2) ℚ` sends `[X 0 * X 1]_2` to
`X 0 * X 1`. -/
theorem associatedGradedEquiv_fin_two_rat_X_mul :
    associatedGradedEquiv (Fin 2) ℚ
        (_root_.Ideal.AssociatedGraded.mk (idealOfVars (Fin 2) ℚ) 2
          ⟨X 0 * X 1, mem_pow_idealOfVars_of_isHomogeneous (Fin 2) ℚ
            ((isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2)))⟩) =
      X 0 * X 1 := by
  rw [associatedGradedEquiv_mk]
  exact homogeneousComponent_eq_self
    ((isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2)))

end ConcreteWitnesses

end PaperLib.MvPolynomial

namespace PaperLib.KoszulModule

/-- Concrete witness on `ℚ[x₀, x₁]`: the polynomial ring `MvPolynomial (Fin 2) ℚ` is a nonstandard
Koszul module over itself with respect to `MvPolynomial.idealOfVars (Fin 2) ℚ`. -/
theorem isNonstandardKoszulModule_mvPolynomial_fin_two_rat :
    IsNonstandardKoszulModule ℚ (_root_.MvPolynomial.idealOfVars (Fin 2) ℚ)
      (_root_.MvPolynomial (Fin 2) ℚ) :=
  isNonstandardKoszulModule_self ℚ (_root_.MvPolynomial.idealOfVars (Fin 2) ℚ)

end PaperLib.KoszulModule

end
