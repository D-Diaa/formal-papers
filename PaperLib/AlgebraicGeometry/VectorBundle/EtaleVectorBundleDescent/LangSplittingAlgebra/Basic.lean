/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom

/-!
# Affine Lang–Frobenius Matrix Splitting Algebras: Definitions and Universal Properties

Given a commutative ring $R$, rank $r \in \mathbb{N}$, exponent $q \in \mathbb{N}$, and
$A \in \mathrm{GL}_r(R)$, this module constructs the affine Lang–Frobenius matrix splitting algebra
$\mathcal{A}_{\mathrm{LF}}(R, A, q) = R[X_{i, j}] / (X_{i, j}^q - (A X)_{i, j})$ and its
localization $\mathcal{A}_{\mathrm{LF}}^\times(R, A, q) =
\mathcal{A}_{\mathrm{LF}}(R, A, q)[\det(\bar{X})^{-1}]$, together with their universal
properties, zero-matrix augmentation, change-of-basis isomorphism, and base-change compatibility.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.GeneralLinearGroup.langSplittingRelPoly`,
  `PaperLib.Matrix.GeneralLinearGroup.langSplittingIdeal`: the Lang–Frobenius relation
  polynomials $X_{i, j}^q - (A X)_{i, j}$ and the ideal $I_{A, q}$ they generate.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.genericMatrix`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.genericDet`: the affine splitting algebra
  $\mathcal{A}_{\mathrm{LF}}(R, A, q)$, its generic solution matrix $\bar{X}$, and its
  determinant $\det(\bar{X})$.
* `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.genericGL`: the localized splitting
  algebra $\mathcal{A}_{\mathrm{LF}}^\times(R, A, q)$ and its invertible generic matrix
  $\bar{X} \in \mathrm{GL}_r(\mathcal{A}_{\mathrm{LF}}^\times(R, A, q))$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.lift`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.algHomEquiv`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.lift`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.algHomEquiv`: universal $R$-algebra
  homomorphisms and classifying equivalences.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.zeroAugmentation`: zero-matrix
  augmentation $\varepsilon_0 : \mathcal{A}_{\mathrm{LF}}(R, A, q) \to R$ for $1 \le q$.
* `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.changeOfBasisAlgEquiv`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.changeOfBasisAlgEquivOfFrobeniusEnd`:
  change-of-basis $R$-algebra isomorphism induced by Frobenius conjugacy $C^{(p^n)} A_1 = A_2 C$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.baseChangeAlgEquiv`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.baseChangeAlgEquiv`: base-change
  isomorphisms $R' \otimes_R \mathcal{A}_{\mathrm{LF}}(R, A, q) \simeq_{R'}
  \mathcal{A}_{\mathrm{LF}}(R', A_{R'}, q)$ and
  $R' \otimes_R \mathcal{A}_{\mathrm{LF}}^\times(R, A, q) \simeq_{R'}
  \mathcal{A}_{\mathrm{LF}}^\times(R', A_{R'}, q)$.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.powRingHom_pow_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.two_le_prime_pow`: prime-power Frobenius iteration and lower
  bound $2 \le p^n$ for $n > 0$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.genericMatrix_pow_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.genericGL_pow_eq`: entrywise
  Lang–Frobenius relations for $\bar{X}$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.algHom_ext`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.algHom_ext`: extensionality of
  algebra homomorphisms on the generic solution matrix.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.zeroAugmentation_comp_algebraMap`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.zeroAugmentation_genericDet`: section
  splitting and determinant annihilation under zero-matrix augmentation.
* `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.changeOfBasisAlgEquiv_one`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.changeOfBasisAlgEquiv_trans`:
  identity and cocycle composition laws for change-of-basis isomorphisms.

## References

* [S. Lang, *Algebraic groups over finite fields*][lang_1956], American Journal of Mathematics
  **78** (1956), 555–563, doi:10.2307/2372673.
* [H. Lange and U. Stuhler, *Vektorbündel auf Kurven und Darstellungen der algebraischen
  Fundamentalgruppe*][lange_stuhler_1977], Mathematische Zeitschrift **156** (1977), 73–83,
  doi:10.1007/bf01215129.
* [A. Borel, *Linear Algebraic Groups*][borel_1991], 2nd ed., Graduate Texts in Mathematics
  **126**, Springer (1991), doi:10.1007/978-1-4612-0941-6.
* [J. S. Milne, *Étale Cohomology*][milne_1980], Princeton Mathematical Series **33**,
  Princeton University Press (1980), doi:10.1515/9781400883981.
-/

public section
noncomputable section

universe u
open _root_.Matrix TensorProduct

namespace PaperLib

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup
  (mk'' map ext_iff frobeniusEnd val_frobeniusEnd_apply coe_mul)

/-- The `n`-th power of the Frobenius endomorphism `TauCeti.powRingHom S p hpS` maps `x` to
`x ^ (p ^ n)`. -/
lemma powRingHom_pow_apply {S : Type*} [CommSemiring S] {p : ℕ} [Fact p.Prime]
    (hpS : (p : S) = 0) (n : ℕ) (x : S) :
    (TauCeti.powRingHom S p hpS ^ n) x = x ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [RingHom.coe_pow, Function.iterate_succ_apply', ← RingHom.coe_pow, ih,
      TauCeti.powRingHom_apply, ← pow_mul, pow_succ]

/-- Any positive power of a prime `p` is at least `2`. -/
lemma two_le_prime_pow {p n : ℕ} [Fact p.Prime] (hn : 0 < n) : 2 ≤ p ^ n :=
  (pow_one 2).symm.trans_le <|
    (Nat.pow_le_pow_right (by decide) hn).trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)

section Defs
variable {R : Type u} [CommRing R] {r : ℕ}

/-- The $(i, j)$-th Lang–Frobenius relation polynomial
$X_{i, j}^q - \sum_{\ell} A_{i, \ell} X_{\ell, j} \in R[X_{i, j}]$. -/
@[expose]
def langSplittingRelPoly (A : GL (Fin r) R) (q : ℕ) (ij : Fin r × Fin r) :
    MvPolynomial (Fin r × Fin r) R :=
  MvPolynomial.X ij ^ q -
    ∑ l : Fin r, MvPolynomial.C ((A : Matrix (Fin r) (Fin r) R) ij.1 l) * MvPolynomial.X (l, ij.2)

/-- Defining formula for `langSplittingRelPoly`. -/
lemma langSplittingRelPoly_def (A : GL (Fin r) R) (q : ℕ) (ij : Fin r × Fin r) :
    langSplittingRelPoly A q ij = MvPolynomial.X ij ^ q -
      ∑ l : Fin r,
        MvPolynomial.C ((A : Matrix (Fin r) (Fin r) R) ij.1 l) * MvPolynomial.X (l, ij.2) := rfl

/-- Evaluation of `langSplittingRelPoly A q ij` at a matrix `M` over an `R`-algebra `S`. -/
lemma aeval_langSplittingRelPoly {S : Type*} [CommRing S] [Algebra R S] (A : GL (Fin r) R)
    (q : ℕ) (M : Matrix (Fin r) (Fin r) S) (ij : Fin r × Fin r) :
    MvPolynomial.aeval (fun kl : Fin r × Fin r ↦ M kl.1 kl.2) (langSplittingRelPoly A q ij) =
      M ij.1 ij.2 ^ q - (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * M) ij.1 ij.2 := by
  simp [langSplittingRelPoly, _root_.Matrix.mul_apply]

/-- The ideal $I_{A, q} \trianglelefteq R[X_{i, j}]$ generated by `langSplittingRelPoly A q ij`. -/
@[expose]
def langSplittingIdeal (A : GL (Fin r) R) (q : ℕ) : Ideal (MvPolynomial (Fin r × Fin r) R) :=
  Ideal.span (Set.range (langSplittingRelPoly A q))

/-- Defining formula for `langSplittingIdeal`. -/
lemma langSplittingIdeal_def (A : GL (Fin r) R) (q : ℕ) :
    langSplittingIdeal A q = Ideal.span (Set.range (langSplittingRelPoly A q)) := rfl

/-- The affine Lang–Frobenius matrix splitting algebra
$\mathcal{A}_{\mathrm{LF}}(R, A, q) = R[X_{i, j}] / I_{A, q}$. -/
@[expose]
def LangSplittingAlgebra (A : GL (Fin r) R) (q : ℕ) : Type u :=
  MvPolynomial (Fin r × Fin r) R ⧸ langSplittingIdeal A q

namespace LangSplittingAlgebra
section Basic
variable (A : GL (Fin r) R) (q : ℕ)

/-- Commutative ring structure on `LangSplittingAlgebra A q`. -/
instance instCommRing : CommRing (LangSplittingAlgebra A q) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin r × Fin r) R ⧸ langSplittingIdeal A q))

/-- Default `Inhabited` instance on `LangSplittingAlgebra A q`. -/
instance instInhabited : Inhabited (LangSplittingAlgebra A q) := ⟨0⟩

/-- Canonical $R$-algebra structure on `LangSplittingAlgebra A q`. -/
instance instAlgebra : Algebra R (LangSplittingAlgebra A q) :=
  inferInstanceAs (Algebra R (MvPolynomial (Fin r × Fin r) R ⧸ langSplittingIdeal A q))

/-- The canonical quotient $R$-algebra map $R[X_{i, j}] \to \mathcal{A}_{\mathrm{LF}}(R, A, q)$. -/
@[expose]
def mkAlgHom : MvPolynomial (Fin r × Fin r) R →ₐ[R] LangSplittingAlgebra A q :=
  Ideal.Quotient.mkₐ R (langSplittingIdeal A q)

/-- Defining formula for `LangSplittingAlgebra.mkAlgHom`. -/
lemma mkAlgHom_def : mkAlgHom A q = Ideal.Quotient.mkₐ R (langSplittingIdeal A q) := rfl

/-- The quotient presentation map `mkAlgHom A q` is surjective. -/
lemma mkAlgHom_surjective : Function.Surjective (mkAlgHom A q) := Ideal.Quotient.mk_surjective

/-- The canonical generic solution matrix
$\bar{X} = (\bar{X}_{i, j}) \in \mathrm{M}_r(\mathcal{A}_{\mathrm{LF}}(R, A, q))$. -/
@[expose]
def genericMatrix : Matrix (Fin r) (Fin r) (LangSplittingAlgebra A q) :=
  _root_.Matrix.of fun i j ↦ mkAlgHom A q (MvPolynomial.X (i, j))

/-- Defining formula for `LangSplittingAlgebra.genericMatrix`. -/
lemma genericMatrix_def :
    genericMatrix A q = _root_.Matrix.of fun i j ↦ mkAlgHom A q (MvPolynomial.X (i, j)) := rfl

/-- `mkAlgHom A q` sends the polynomial indeterminate `X ij` to `genericMatrix A q ij.1 ij.2`. -/
@[simp, grind =] lemma mkAlgHom_X (ij : Fin r × Fin r) :
    mkAlgHom A q (MvPolynomial.X ij) = genericMatrix A q ij.1 ij.2 := rfl

/-- Entrywise Lang–Frobenius relation $(\bar{X}_{i, j})^q = (A \bar{X})_{i, j}$ in
`LangSplittingAlgebra A q`. -/
lemma genericMatrix_pow_eq (i j : Fin r) :
    (genericMatrix A q i j) ^ q =
      (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R (LangSplittingAlgebra A q))) *
        genericMatrix A q) i j := by
  have hker : RingHom.ker (mkAlgHom A q).toRingHom = langSplittingIdeal A q := Ideal.mk_ker
  have hmem : langSplittingRelPoly A q (i, j) ∈ RingHom.ker (mkAlgHom A q).toRingHom := by
    rw [hker]; exact Ideal.subset_span ⟨(i, j), rfl⟩
  have haeval : MvPolynomial.aeval (fun kl : Fin r × Fin r ↦ genericMatrix A q kl.1 kl.2) =
      mkAlgHom A q := by ext kl; simp
  rwa [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← haeval,
    aeval_langSplittingRelPoly, sub_eq_zero] at hmem

/-- Entrywise Lang–Frobenius relation on `genericMatrix A q` expanded as a finite sum. -/
lemma genericMatrix_pow_eq_sum (i j : Fin r) :
    (genericMatrix A q i j) ^ q = ∑ l : Fin r,
      algebraMap R (LangSplittingAlgebra A q) ((A : Matrix (Fin r) (Fin r) R) i l) *
        genericMatrix A q l j := by
  simpa [_root_.Matrix.mul_apply] using genericMatrix_pow_eq A q i j

/-- The determinant $\det(\bar{X}) \in \mathcal{A}_{\mathrm{LF}}(R, A, q)$ of `genericMatrix`. -/
@[expose]
def genericDet : LangSplittingAlgebra A q := (genericMatrix A q).det

/-- Defining formula for `LangSplittingAlgebra.genericDet`. -/
lemma genericDet_def : genericDet A q = (genericMatrix A q).det := rfl
end Basic

/-- Two `R`-algebra homomorphisms from `LangSplittingAlgebra A q` agree iff they agree on
`genericMatrix`. -/
@[ext] lemma algHom_ext {S : Type*} [CommRing S] [Algebra R S] {A : GL (Fin r) R} {q : ℕ}
    {f g : LangSplittingAlgebra A q →ₐ[R] S}
    (h : ∀ i j : Fin r, f (genericMatrix A q i j) = g (genericMatrix A q i j)) : f = g := by
  apply AlgHom.ext; intro x; rcases mkAlgHom_surjective A q x with ⟨p, rfl⟩
  suffices f.comp (mkAlgHom A q) = g.comp (mkAlgHom A q) from DFunLike.congr_fun this p
  ext ⟨i, j⟩; simpa using h i j
end LangSplittingAlgebra

/-- The invertible Lang–Frobenius splitting algebra
$\mathcal{A}_{\mathrm{LF}}^\times(R, A, q) =
\mathcal{A}_{\mathrm{LF}}(R, A, q)[\det(\bar{X})^{-1}]$. -/
@[expose]
def InvLangSplittingAlgebra (A : GL (Fin r) R) (q : ℕ) : Type u :=
  Localization.Away (LangSplittingAlgebra.genericDet A q)

namespace InvLangSplittingAlgebra
section Basic
variable (A : GL (Fin r) R) (q : ℕ)

/-- Commutative ring structure on `InvLangSplittingAlgebra A q`. -/
instance instCommRing : CommRing (InvLangSplittingAlgebra A q) :=
  inferInstanceAs (CommRing (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- Default `Inhabited` instance on `InvLangSplittingAlgebra A q`. -/
instance instInhabited : Inhabited (InvLangSplittingAlgebra A q) := ⟨0⟩

/-- Canonical $R$-algebra structure on `InvLangSplittingAlgebra A q`. -/
instance instAlgebra : Algebra R (InvLangSplittingAlgebra A q) :=
  inferInstanceAs (Algebra R (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- Canonical `LangSplittingAlgebra A q`-algebra structure on `InvLangSplittingAlgebra A q`. -/
instance instAlgebraLangSplittingAlgebra :
    Algebra (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q) :=
  inferInstanceAs
    (Algebra (LangSplittingAlgebra A q) (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- Scalar tower `R → LangSplittingAlgebra A q → InvLangSplittingAlgebra A q`. -/
@[expose]
instance instIsScalarTower :
    IsScalarTower R (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q) :=
  inferInstanceAs (IsScalarTower R (LangSplittingAlgebra A q)
    (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- `InvLangSplittingAlgebra A q` is the localization away from `genericDet A q`. -/
@[expose]
instance instIsLocalizationAway :
    IsLocalization.Away (LangSplittingAlgebra.genericDet A q) (InvLangSplittingAlgebra A q) :=
  inferInstanceAs (IsLocalization.Away (LangSplittingAlgebra.genericDet A q)
    (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- The image of `genericDet A q` in `InvLangSplittingAlgebra A q` is a unit. -/
lemma isUnit_algebraMap_genericDet :
    IsUnit (algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)
      (LangSplittingAlgebra.genericDet A q)) :=
  IsLocalization.Away.algebraMap_isUnit (LangSplittingAlgebra.genericDet A q)

/-- The canonical invertible generic solution matrix
$\bar{X} \in \mathrm{GL}_r(\mathcal{A}_{\mathrm{LF}}^\times(R, A, q))$. -/
@[expose]
def genericGL : GL (Fin r) (InvLangSplittingAlgebra A q) :=
  mk''
    ((LangSplittingAlgebra.genericMatrix A q).map
      (algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)))
    (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← LangSplittingAlgebra.genericDet_def]
      exact isUnit_algebraMap_genericDet A q)

/-- Underlying matrix of `genericGL A q` is the image of `genericMatrix A q` in the localization. -/
lemma val_genericGL_eq_map :
    (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) =
      (LangSplittingAlgebra.genericMatrix A q).map
        (algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)) := rfl

/-- Mapping an entry of `genericMatrix A q` to `InvLangSplittingAlgebra A q` yields
`(genericGL A q) i j`. -/
@[simp, grind =] lemma algebraMap_genericMatrix_apply (i j : Fin r) :
    algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)
      (LangSplittingAlgebra.genericMatrix A q i j) =
        (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j := rfl

/-- The determinant of `genericGL A q` is the localization image of `genericDet A q`. -/
@[simp, grind =] lemma det_val_genericGL :
    (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)).det =
      algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)
        (LangSplittingAlgebra.genericDet A q) := by
  rw [val_genericGL_eq_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LangSplittingAlgebra.genericDet_def]

/-- Entrywise Lang–Frobenius relation $(\bar{X}_{i, j})^q = (A \bar{X})_{i, j}$ for `genericGL`. -/
lemma genericGL_pow_eq (i j : Fin r) :
    (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j ^ q =
      ((map (algebraMap R (InvLangSplittingAlgebra A q)) A *
          genericGL A q : GL (Fin r) (InvLangSplittingAlgebra A q)) :
        Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j := by
  simpa [map_pow, map_sum, map_mul, ← IsScalarTower.algebraMap_apply, coe_mul,
      _root_.Matrix.mul_apply] using
    congr_arg (algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q))
      (LangSplittingAlgebra.genericMatrix_pow_eq_sum A q i j)
end Basic

/-- Entrywise extensionality for `R`-algebra homomorphisms from `InvLangSplittingAlgebra A q`. -/
lemma algHom_ext_entry {S : Type*} [CommRing S] [Algebra R S] {A : GL (Fin r) R} {q : ℕ}
    {f g : InvLangSplittingAlgebra A q →ₐ[R] S}
    (h : ∀ i j : Fin r,
      f ((genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j) =
        g ((genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j)) :
    f = g := by
  refine IsLocalization.algHom_ext (Submonoid.powers (LangSplittingAlgebra.genericDet A q)) ?_
  ext i j; simpa [Algebra.algHom] using h i j

/-- Two `R`-algebra homomorphisms from `InvLangSplittingAlgebra A q` agree iff they agree on
`genericGL`. -/
@[ext] lemma algHom_ext {S : Type*} [CommRing S] [Algebra R S] {A : GL (Fin r) R} {q : ℕ}
    {f g : InvLangSplittingAlgebra A q →ₐ[R] S}
    (h : map f.toRingHom (genericGL A q) =
      map g.toRingHom (genericGL A q)) : f = g :=
  algHom_ext_entry fun i j ↦ by simpa using (ext_iff _ _).mp h i j
end InvLangSplittingAlgebra
end Defs

/-! ### Universal properties, change-of-basis isomorphism, augmentation, and base change -/

section UniversalAndFunctoriality
variable {R : Type u} [CommRing R] {r : ℕ}

namespace LangSplittingAlgebra
section Lift
variable {S : Type*} [CommRing S] [Algebra R S] (A : GL (Fin r) R) (q : ℕ)

/-- Universal $R$-algebra homomorphism $\mathcal{A}_{\mathrm{LF}}(R, A, q) \to S$ induced by a
matrix $M \in \mathrm{M}_r(S)$ satisfying $M_{i, j}^q = (A_S M)_{i, j}$. -/
@[expose]
def lift (M : Matrix (Fin r) (Fin r) S)
    (hM : ∀ i j : Fin r,
      M i j ^ q = (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * M) i j) :
    LangSplittingAlgebra A q →ₐ[R] S :=
  Ideal.Quotient.liftₐ (langSplittingIdeal A q)
    (MvPolynomial.aeval fun ij : Fin r × Fin r ↦ M ij.1 ij.2) fun _ hf ↦ by
      have hle : langSplittingIdeal A q ≤
          RingHom.ker (MvPolynomial.aeval fun ij : Fin r × Fin r ↦ M ij.1 ij.2).toRingHom := by
        rw [langSplittingIdeal_def, Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
        simp [RingHom.mem_ker, aeval_langSplittingRelPoly, hM i j]
      exact hle hf

section LiftEval
variable (M : Matrix (Fin r) (Fin r) S)
  (hM : ∀ i j : Fin r,
    M i j ^ q = (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * M) i j)

/-- Composition of `LangSplittingAlgebra.lift` with `mkAlgHom` is polynomial evaluation `aeval`. -/
@[simp, grind =] lemma lift_mkAlgHom (f : MvPolynomial (Fin r × Fin r) R) :
    lift A q M hM (mkAlgHom A q f) =
      MvPolynomial.aeval (fun ij : Fin r × Fin r ↦ M ij.1 ij.2) f := rfl

/-- `LangSplittingAlgebra.lift` sends `genericMatrix A q i j` to `M i j`. -/
@[simp, grind =] lemma lift_genericMatrix_apply (i j : Fin r) :
    lift A q M hM (genericMatrix A q i j) = M i j := by
  rw [← mkAlgHom_X A q (i, j), lift_mkAlgHom, MvPolynomial.aeval_X]

/-- Mapping `genericMatrix A q` entrywise by `LangSplittingAlgebra.lift` recovers `M`. -/
@[simp, grind =] lemma map_lift_genericMatrix :
    (genericMatrix A q).map (lift A q M hM) = M := by ext i j; simp
end LiftEval

/-- Universal property of `LangSplittingAlgebra A q`: $R$-algebra homomorphisms into $S$
correspond bijectively to matrices $M \in \mathrm{M}_r(S)$ with $M_{i, j}^q = (A_S M)_{i, j}$. -/
@[expose]
def algHomEquiv :
    (LangSplittingAlgebra A q →ₐ[R] S) ≃
      {M : Matrix (Fin r) (Fin r) S //
        ∀ i j : Fin r,
          M i j ^ q = (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * M) i j} where
  toFun f := ⟨(genericMatrix A q).map f, fun i j ↦ by
    simpa [map_pow, map_sum, map_mul, _root_.Matrix.mul_apply] using
      congr_arg f (genericMatrix_pow_eq_sum A q i j)⟩
  invFun M := lift A q M.1 M.2
  left_inv f := by ext i j; simp
  right_inv M := Subtype.ext (by ext i j; simp)

/-- Underlying matrix of `LangSplittingAlgebra.algHomEquiv A q f`. -/
@[simp, grind =] lemma algHomEquiv_apply_val (f : LangSplittingAlgebra A q →ₐ[R] S) :
    (algHomEquiv A q f : Matrix (Fin r) (Fin r) S) = (genericMatrix A q).map f := rfl

/-- Entry evaluation of `LangSplittingAlgebra.algHomEquiv A q f`. -/
@[grind =] lemma algHomEquiv_apply_entry (f : LangSplittingAlgebra A q →ₐ[R] S)
    (i j : Fin r) :
    (algHomEquiv A q f : Matrix (Fin r) (Fin r) S) i j = f (genericMatrix A q i j) := rfl

/-- Inverse of `LangSplittingAlgebra.algHomEquiv` is given by `LangSplittingAlgebra.lift`. -/
@[simp, grind =] lemma algHomEquiv_symm_apply
    (M : {M : Matrix (Fin r) (Fin r) S //
      ∀ i j : Fin r,
        M i j ^ q = (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * M) i j}) :
    (algHomEquiv A q).symm M = lift A q M.1 M.2 := rfl
end Lift

/-- Zero-matrix augmentation $\varepsilon_0 : \mathcal{A}_{\mathrm{LF}}(R, A, q) \to R$ ($1 \le q$)
sending every entry of `genericMatrix A q` to $0$. -/
@[expose]
def zeroAugmentation (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) :
    LangSplittingAlgebra A q →ₐ[R] R :=
  lift A q 0 fun i j ↦ by simp [zero_pow (Nat.one_le_iff_ne_zero.mp hq)]

/-- Defining formula for `LangSplittingAlgebra.zeroAugmentation`. -/
lemma zeroAugmentation_def (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) :
    zeroAugmentation A hq =
      lift A q 0 (fun i j ↦ by simp [zero_pow (Nat.one_le_iff_ne_zero.mp hq)]) := rfl

/-- `zeroAugmentation` annihilates every entry of `genericMatrix A q`. -/
@[simp, grind =] lemma zeroAugmentation_genericMatrix_apply (A : GL (Fin r) R) {q : ℕ}
    (hq : 1 ≤ q) (i j : Fin r) : zeroAugmentation A hq (genericMatrix A q i j) = 0 := by
  simp [zeroAugmentation]

/-- `zeroAugmentation` splits the structure ring homomorphism `R →+* LangSplittingAlgebra A q`. -/
lemma zeroAugmentation_comp_algebraMap (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) :
    (zeroAugmentation A hq).toRingHom.comp (algebraMap R (LangSplittingAlgebra A q)) =
      RingHom.id R := (zeroAugmentation A hq).comp_algebraMap

/-- For `0 < r`, `zeroAugmentation` maps `genericDet A q` to `0`. -/
lemma zeroAugmentation_genericDet (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) (hr : 0 < r) :
    zeroAugmentation A hq (genericDet A q) = 0 := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  change (zeroAugmentation A hq).toRingHom (genericMatrix A q).det = 0
  rw [RingHom.map_det]
  have hzero : (zeroAugmentation A hq).toRingHom.mapMatrix (genericMatrix A q) = 0 := by
    ext i j; simp
  rw [hzero, _root_.Matrix.det_zero]

section BaseChangeEquiv
variable (R' : Type*) [CommRing R'] [Algebra R R'] (A : GL (Fin r) R) (q : ℕ)

/-- Base-change compatibility of `LangSplittingAlgebra`:
$R' \otimes_R \mathcal{A}_{\mathrm{LF}}(R, A, q) \simeq_{R'}
\mathcal{A}_{\mathrm{LF}}(R', A_{R'}, q)$. -/
@[expose]
def baseChangeAlgEquiv :
    (R' ⊗[R] LangSplittingAlgebra A q) ≃ₐ[R']
      LangSplittingAlgebra (map (algebraMap R R') A) q := by
  let A' := map (algebraMap R R') A
  let : Algebra R (LangSplittingAlgebra A' q) :=
    ((algebraMap R' (LangSplittingAlgebra A' q)).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' (LangSplittingAlgebra A' q) := IsScalarTower.of_algebraMap_eq' rfl
  let g : LangSplittingAlgebra A q →ₐ[R] LangSplittingAlgebra A' q :=
    lift A q (genericMatrix A' q) fun i j ↦ by
      simpa [A', _root_.Matrix.mul_apply, ← IsScalarTower.algebraMap_apply] using
        genericMatrix_pow_eq_sum A' q i j
  let φ := Algebra.TensorProduct.lift (Algebra.ofId R' _) g fun _ _ ↦ Commute.all _ _
  have hrel : ∀ i j : Fin r,
      (_root_.Matrix.of (fun a b : Fin r ↦ (1 : R') ⊗ₜ[R] genericMatrix A q a b)) i j ^ q =
        (((A' : Matrix (Fin r) (Fin r) R').map (algebraMap R' (R' ⊗[R] LangSplittingAlgebra A q)) *
          _root_.Matrix.of (fun a b : Fin r ↦ (1 : R') ⊗ₜ[R] genericMatrix A q a b)) i j) :=
        fun i j ↦ by
    rw [_root_.Matrix.of_apply, Algebra.TensorProduct.tmul_pow, one_pow,
      genericMatrix_pow_eq_sum A q i j, TensorProduct.tmul_sum, _root_.Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    simp [A', Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  let ψ := lift A' q (_root_.Matrix.of fun a b ↦ (1 : R') ⊗ₜ[R] genericMatrix A q a b) hrel
  refine AlgEquiv.ofAlgHom φ ψ (by ext i j; simp [φ, ψ, g, A']) ?_
  apply Algebra.TensorProduct.ext; · ext
  ext i j; simp [φ, ψ, g, A']

/-- Action of `LangSplittingAlgebra.baseChangeAlgEquiv` on pure tensors with `genericMatrix`. -/
@[simp, grind =] lemma baseChangeAlgEquiv_tmul_genericMatrix (r' : R') (i j : Fin r) :
    baseChangeAlgEquiv R' A q (r' ⊗ₜ[R] genericMatrix A q i j) =
      r' • genericMatrix (map (algebraMap R R') A) q i j := by
  simp [baseChangeAlgEquiv, Algebra.smul_def]

/-- Action of `(LangSplittingAlgebra.baseChangeAlgEquiv).symm` on `genericMatrix`. -/
@[simp, grind =] lemma baseChangeAlgEquiv_symm_genericMatrix (i j : Fin r) :
    (baseChangeAlgEquiv R' A q).symm
      (genericMatrix (map (algebraMap R R') A) q i j) =
        (1 : R') ⊗ₜ[R] genericMatrix A q i j := by simp [baseChangeAlgEquiv]
end BaseChangeEquiv
end LangSplittingAlgebra

namespace InvLangSplittingAlgebra
section Lift
variable {S : Type*} [CommRing S] [Algebra R S] (A : GL (Fin r) R) (q : ℕ)

/-- Universal $R$-algebra homomorphism $\mathcal{A}_{\mathrm{LF}}^\times(R, A, q) \to S$ induced by
$M \in \mathrm{GL}_r(S)$ satisfying $M^{(q)} = A_S M$. -/
@[expose]
def lift (M : GL (Fin r) S)
    (hM : ∀ i j : Fin r,
      (M : Matrix (Fin r) (Fin r) S) i j ^ q =
        ((map (algebraMap R S) A * M : GL (Fin r) S) :
          Matrix (Fin r) (Fin r) S) i j) :
    InvLangSplittingAlgebra A q →ₐ[R] S := by
  have hM' : ∀ i j : Fin r, (M : Matrix (Fin r) (Fin r) S) i j ^ q =
      (((A : Matrix (Fin r) (Fin r) R).map (algebraMap R S)) * (M : Matrix (Fin r) (Fin r) S))
        i j := fun i j ↦ by simpa [coe_mul, _root_.Matrix.mul_apply] using hM i j
  refine IsLocalization.Away.liftAlgHom (LangSplittingAlgebra.genericDet A q)
    (f := LangSplittingAlgebra.lift A q (M : Matrix (Fin r) (Fin r) S) hM') ?_
  change IsUnit ((LangSplittingAlgebra.lift A q (M : Matrix (Fin r) (Fin r) S) hM').toRingHom
    (LangSplittingAlgebra.genericMatrix A q).det)
  rw [RingHom.map_det]
  have hmap : (LangSplittingAlgebra.lift A q (M : Matrix (Fin r) (Fin r) S) hM').toRingHom.mapMatrix
      (LangSplittingAlgebra.genericMatrix A q) = (M : Matrix (Fin r) (Fin r) S) := by ext i j; simp
  rw [hmap]; exact M.det.isUnit

section LiftEval
variable (M : GL (Fin r) S)
  (hM : ∀ i j : Fin r,
    (M : Matrix (Fin r) (Fin r) S) i j ^ q =
      ((map (algebraMap R S) A * M : GL (Fin r) S) :
        Matrix (Fin r) (Fin r) S) i j)

/-- Restriction of `InvLangSplittingAlgebra.lift` to `LangSplittingAlgebra A q`. -/
@[simp, grind =] lemma lift_algebraMap (x : LangSplittingAlgebra A q) :
    lift A q M hM (algebraMap (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q) x) =
      LangSplittingAlgebra.lift A q (M : Matrix (Fin r) (Fin r) S)
        (fun i j ↦ by simpa [coe_mul, _root_.Matrix.mul_apply] using hM i j) x := by
  simp [lift, IsLocalization.Away.liftAlgHom]

/-- `InvLangSplittingAlgebra.lift` maps each entry of `genericGL A q` to the corresponding entry of
`M`. -/
@[simp, grind =] lemma lift_val_genericGL_apply (i j : Fin r) :
    lift A q M hM ((genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j) =
      (M : Matrix (Fin r) (Fin r) S) i j := by
  rw [← algebraMap_genericMatrix_apply, lift_algebraMap,
    LangSplittingAlgebra.lift_genericMatrix_apply]

/-- Applying `InvLangSplittingAlgebra.lift` entrywise to `genericGL A q` recovers `M`. -/
lemma map_lift_genericGL :
    map (lift A q M hM).toRingHom (genericGL A q) = M := by
  ext i j; exact lift_val_genericGL_apply A q M hM i j
end LiftEval

/-- Universal property of `InvLangSplittingAlgebra A q`: $R$-algebra homomorphisms into $S$
correspond bijectively to invertible matrices $M \in \mathrm{GL}_r(S)$ with $M^{(q)} = A_S M$. -/
@[expose]
def algHomEquiv :
    (InvLangSplittingAlgebra A q →ₐ[R] S) ≃
      {M : GL (Fin r) S //
        ∀ i j : Fin r,
          (M : Matrix (Fin r) (Fin r) S) i j ^ q =
            ((map (algebraMap R S) A * M : GL (Fin r) S) :
              Matrix (Fin r) (Fin r) S) i j} where
  toFun f := ⟨map f.toRingHom (genericGL A q), fun i j ↦ by
    simpa [map_pow, coe_mul, _root_.Matrix.mul_apply, map_sum, map_mul] using
      congr_arg f (genericGL_pow_eq A q i j)⟩
  invFun M := lift A q M.1 M.2
  left_inv f := by ext i j; simp
  right_inv M := Subtype.ext (by ext i j; simp)

/-- Underlying invertible matrix of `InvLangSplittingAlgebra.algHomEquiv A q f`. -/
@[simp, grind =] lemma algHomEquiv_apply_val (f : InvLangSplittingAlgebra A q →ₐ[R] S) :
    (algHomEquiv A q f : GL (Fin r) S) =
      map f.toRingHom (genericGL A q) := rfl

/-- Inverse of `InvLangSplittingAlgebra.algHomEquiv` is given by `InvLangSplittingAlgebra.lift`. -/
@[simp, grind =] lemma algHomEquiv_symm_apply
    (M : {M : GL (Fin r) S //
      ∀ i j : Fin r,
        (M : Matrix (Fin r) (Fin r) S) i j ^ q =
          ((map (algebraMap R S) A * M : GL (Fin r) S) :
            Matrix (Fin r) (Fin r) S) i j}) :
    (algHomEquiv A q).symm M = lift A q M.1 M.2 := rfl
end Lift

section ChangeOfBasis

private lemma map_comp_toRingHom {S₁ S₂ S₃ : Type*} [CommRing S₁] [CommRing S₂] [CommRing S₃]
    [Algebra R S₁] [Algebra R S₂] [Algebra R S₃] (f : S₂ →ₐ[R] S₃) (g : S₁ →ₐ[R] S₂)
    (M : GL (Fin r) S₁) :
    map (f.comp g).toRingHom M =
      map f.toRingHom (map g.toRingHom M) := by
  ext i j; rfl

private lemma map_algHom_id_toRingHom {S : Type*} [CommRing S] [Algebra R S] (M : GL (Fin r) S) :
    map (AlgHom.id R S).toRingHom M = M := by ext i j; rfl

private lemma map_toRingHom_map_algebraMap {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (f : S₁ →ₐ[R] S₂) (C : GL (Fin r) R) :
    map f.toRingHom (map (algebraMap R S₁) C) =
      map (algebraMap R S₂) C := by ext i j; exact f.commutes _

/-- Lang–Frobenius relation satisfied by the gauge-transformed matrix `C * genericGL A₁ (p ^ n)`. -/
lemma mul_genericGL_pow_eq {p n : ℕ} [Fact p.Prime] (hpR : (p : R) = 0)
    {A₁ A₂ C : GL (Fin r) R}
    (hC : map (TauCeti.powRingHom R p hpR ^ n) C * A₁ = A₂ * C)
    (i j : Fin r) :
    ((map (algebraMap R (InvLangSplittingAlgebra A₁ (p ^ n))) C *
        genericGL A₁ (p ^ n) : GL (Fin r) (InvLangSplittingAlgebra A₁ (p ^ n))) :
      Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A₁ (p ^ n))) i j ^ (p ^ n) =
      ((map (algebraMap R (InvLangSplittingAlgebra A₁ (p ^ n))) A₂ *
          (map (algebraMap R (InvLangSplittingAlgebra A₁ (p ^ n))) C *
            genericGL A₁ (p ^ n)) : GL (Fin r) (InvLangSplittingAlgebra A₁ (p ^ n))) :
        Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A₁ (p ^ n))) i j := by
  let S₁ := InvLangSplittingAlgebra A₁ (p ^ n)
  have hpS₁ : (p : S₁) = 0 := by rw [← map_natCast (algebraMap R S₁), hpR, map_zero]
  rw [← mul_assoc, ← map_mul, ← hC, map_mul, mul_assoc, ← powRingHom_pow_apply hpS₁ n]
  simp only [coe_mul, _root_.Matrix.mul_apply, map_sum, map_mul, powRingHom_pow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := genericGL_pow_eq A₁ (p ^ n) k j
  simp only [coe_mul, _root_.Matrix.mul_apply] at hk
  rw [hk]; simp only [_root_.Matrix.GeneralLinearGroup.map_apply, powRingHom_pow_apply, map_pow]

/-- Inverted Frobenius-conjugacy relation obtained by conjugating `hC` with `C⁻¹`. -/
lemma map_powRingHom_inv_mul_eq {p n : ℕ} [Fact p.Prime] (hpR : (p : R) = 0)
    {A₁ A₂ C : GL (Fin r) R}
    (hC : map (TauCeti.powRingHom R p hpR ^ n) C * A₁ = A₂ * C) :
    map (TauCeti.powRingHom R p hpR ^ n) C⁻¹ * A₂ = A₁ * C⁻¹ := by
  let φ := map (n := Fin r) (TauCeti.powRingHom R p hpR ^ n)
  calc
    φ C⁻¹ * A₂ = (φ C)⁻¹ * (A₂ * C) * C⁻¹ := by simp [φ, map_inv, mul_assoc]
    _ = (φ C)⁻¹ * (φ C * A₁) * C⁻¹ := by rw [← hC]
    _ = A₁ * C⁻¹ := by simp

/-- Change-of-basis $R$-algebra isomorphism
$\mathcal{A}_{\mathrm{LF}}^\times(R, A_1, p^n) \simeq_R
\mathcal{A}_{\mathrm{LF}}^\times(R, A_2, p^n)$ induced by $M \mapsto C M$ whenever
$p \cdot 1_R = 0$ and $C^{(p^n)} A_1 = A_2 C$ in $\mathrm{GL}_r(R)$. -/
@[expose]
def changeOfBasisAlgEquiv {p n : ℕ} [Fact p.Prime] (hpR : (p : R) = 0) {A₁ A₂ C : GL (Fin r) R}
    (hC : map (TauCeti.powRingHom R p hpR ^ n) C * A₁ = A₂ * C) :
    InvLangSplittingAlgebra A₁ (p ^ n) ≃ₐ[R] InvLangSplittingAlgebra A₂ (p ^ n) :=
  AlgEquiv.ofAlgHom
    (lift A₁ (p ^ n)
      (map (algebraMap R (InvLangSplittingAlgebra A₂ (p ^ n))) C⁻¹ *
        genericGL A₂ (p ^ n))
      (mul_genericGL_pow_eq hpR (map_powRingHom_inv_mul_eq hpR hC)))
    (lift A₂ (p ^ n)
      (map (algebraMap R (InvLangSplittingAlgebra A₁ (p ^ n))) C *
        genericGL A₁ (p ^ n))
      (mul_genericGL_pow_eq hpR hC))
    (by
      apply algHom_ext
      rw [map_comp_toRingHom, map_algHom_id_toRingHom, map_lift_genericGL, map_mul,
        map_toRingHom_map_algebraMap, map_lift_genericGL, ← mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, one_mul])
    (by
      apply algHom_ext
      rw [map_comp_toRingHom, map_algHom_id_toRingHom, map_lift_genericGL, map_mul,
        map_toRingHom_map_algebraMap, map_lift_genericGL, ← mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, one_mul])

/-- Action of `changeOfBasisAlgEquiv` on the generic invertible matrix `genericGL A₁ (p ^ n)`. -/
lemma map_changeOfBasisAlgEquiv_genericGL {p n : ℕ} [Fact p.Prime]
    (hpR : (p : R) = 0) {A₁ A₂ C : GL (Fin r) R}
    (hC : map (TauCeti.powRingHom R p hpR ^ n) C * A₁ = A₂ * C) :
    map (changeOfBasisAlgEquiv hpR hC).toAlgHom.toRingHom
      (genericGL A₁ (p ^ n)) =
        map (algebraMap R (InvLangSplittingAlgebra A₂ (p ^ n))) C⁻¹ *
          genericGL A₂ (p ^ n) :=
  map_lift_genericGL A₁ (p ^ n) _ (mul_genericGL_pow_eq hpR (map_powRingHom_inv_mul_eq hpR hC))

/-- Action of `(changeOfBasisAlgEquiv).symm` on the generic invertible matrix
`genericGL A₂ (p ^ n)`. -/
lemma map_changeOfBasisAlgEquiv_symm_genericGL {p n : ℕ} [Fact p.Prime]
    (hpR : (p : R) = 0) {A₁ A₂ C : GL (Fin r) R}
    (hC : map (TauCeti.powRingHom R p hpR ^ n) C * A₁ = A₂ * C) :
    map (changeOfBasisAlgEquiv hpR hC).symm.toAlgHom.toRingHom
      (genericGL A₂ (p ^ n)) =
        map (algebraMap R (InvLangSplittingAlgebra A₁ (p ^ n))) C *
          genericGL A₁ (p ^ n) :=
  map_lift_genericGL A₂ (p ^ n) _ (mul_genericGL_pow_eq hpR hC)

/-- At $C = 1$, `changeOfBasisAlgEquiv` is `AlgEquiv.refl`. -/
@[simp] lemma changeOfBasisAlgEquiv_one {p : ℕ} (n : ℕ) [Fact p.Prime] (hpR : (p : R) = 0)
    (A : GL (Fin r) R) :
    changeOfBasisAlgEquiv (n := n) hpR (A₁ := A) (A₂ := A) (C := 1) (by simp) =
      AlgEquiv.refl := by
  ext x
  suffices (changeOfBasisAlgEquiv (n := n) hpR (A₁ := A) (A₂ := A) (C := 1) (by simp)).toAlgHom =
      AlgHom.id R (InvLangSplittingAlgebra A (p ^ n)) from DFunLike.congr_fun this x
  apply algHom_ext
  rw [map_algHom_id_toRingHom, map_changeOfBasisAlgEquiv_genericGL, inv_one, map_one, one_mul]

/-- Functoriality of `changeOfBasisAlgEquiv` under matrix multiplication $C_2 C_1$. -/
lemma changeOfBasisAlgEquiv_trans {p n : ℕ} [Fact p.Prime] (hpR : (p : R) = 0)
    {A₁ A₂ A₃ C₁ C₂ : GL (Fin r) R}
    (hC₁ : map (TauCeti.powRingHom R p hpR ^ n) C₁ * A₁ = A₂ * C₁)
    (hC₂ : map (TauCeti.powRingHom R p hpR ^ n) C₂ * A₂ = A₃ * C₂) :
    (changeOfBasisAlgEquiv hpR hC₁).trans (changeOfBasisAlgEquiv hpR hC₂) =
      changeOfBasisAlgEquiv hpR (C := C₂ * C₁)
        (by rw [map_mul, mul_assoc, hC₁, ← mul_assoc, hC₂, mul_assoc]) := by
  ext x
  suffices ((changeOfBasisAlgEquiv hpR hC₂).toAlgHom).comp
      (changeOfBasisAlgEquiv hpR hC₁).toAlgHom =
        (changeOfBasisAlgEquiv hpR (C := C₂ * C₁)
          (by rw [map_mul, mul_assoc, hC₁, ← mul_assoc, hC₂, mul_assoc])).toAlgHom from
    DFunLike.congr_fun this x
  apply algHom_ext
  rw [map_comp_toRingHom, map_changeOfBasisAlgEquiv_genericGL, map_mul,
    map_toRingHom_map_algebraMap, map_changeOfBasisAlgEquiv_genericGL,
    map_changeOfBasisAlgEquiv_genericGL, ← mul_assoc, ← map_mul, _root_.mul_inv_rev]

/-- Specialization of `changeOfBasisAlgEquiv` to `Matrix.GeneralLinearGroup.frobeniusEnd`. -/
@[expose]
def changeOfBasisAlgEquivOfFrobeniusEnd {p n : ℕ} [Fact p.Prime] [ExpChar R p]
    (hpR : (p : R) = 0) {A₁ A₂ C : GL (Fin r) R}
    (hC : frobeniusEnd (Fin r) R p n C * A₁ = A₂ * C) :
    InvLangSplittingAlgebra A₁ (p ^ n) ≃ₐ[R] InvLangSplittingAlgebra A₂ (p ^ n) :=
  changeOfBasisAlgEquiv hpR (C := C) <| by
    have heq : map (TauCeti.powRingHom R p hpR ^ n) C =
        frobeniusEnd (Fin r) R p n C := by
      ext i j
      rw [_root_.Matrix.GeneralLinearGroup.map_apply, powRingHom_pow_apply, val_frobeniusEnd_apply]
    rwa [heq]
end ChangeOfBasis

section BaseChangeEquiv
variable (R' : Type*) [CommRing R'] [Algebra R R'] (A : GL (Fin r) R) (q : ℕ)

/-- Base-change compatibility of `InvLangSplittingAlgebra`:
$R' \otimes_R \mathcal{A}_{\mathrm{LF}}^\times(R, A, q) \simeq_{R'}
\mathcal{A}_{\mathrm{LF}}^\times(R', A_{R'}, q)$. -/
@[expose]
def baseChangeAlgEquiv :
    (R' ⊗[R] InvLangSplittingAlgebra A q) ≃ₐ[R']
      InvLangSplittingAlgebra (map (algebraMap R R') A) q := by
  let A' := map (algebraMap R R') A
  let : Algebra R (InvLangSplittingAlgebra A' q) :=
    ((algebraMap R' (InvLangSplittingAlgebra A' q)).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' (InvLangSplittingAlgebra A' q) := IsScalarTower.of_algebraMap_eq' rfl
  let g : InvLangSplittingAlgebra A q →ₐ[R] InvLangSplittingAlgebra A' q :=
    lift A q (genericGL A' q) fun i j ↦ by
      simpa [A', coe_mul, _root_.Matrix.mul_apply, ← IsScalarTower.algebraMap_apply] using
        genericGL_pow_eq A' q i j
  let φ := Algebra.TensorProduct.lift (Algebra.ofId R' _) g fun _ _ ↦ Commute.all _ _
  let M : GL (Fin r) (R' ⊗[R] InvLangSplittingAlgebra A q) :=
    map
      (Algebra.TensorProduct.includeRight (R := R) (A := R')
        (B := InvLangSplittingAlgebra A q)).toRingHom (genericGL A q)
  have hrel : ∀ i j : Fin r,
      (M : Matrix (Fin r) (Fin r) (R' ⊗[R] InvLangSplittingAlgebra A q)) i j ^ q =
        ((map (algebraMap R' (R' ⊗[R] InvLangSplittingAlgebra A q)) A' *
            M : GL (Fin r) (R' ⊗[R] InvLangSplittingAlgebra A q)) :
          Matrix (Fin r) (Fin r) (R' ⊗[R] InvLangSplittingAlgebra A q)) i j := fun i j ↦ by
    have h := genericGL_pow_eq A q i j
    change ((1 : R') ⊗ₜ[R]
      (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j) ^ q = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, h]
    simp only [M, coe_mul, _root_.Matrix.mul_apply, _root_.Matrix.GeneralLinearGroup.map_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    simp [A', Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  let ψ := lift A' q M hrel
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply algHom_ext_entry; intro i j
    change φ (ψ ((genericGL A' q : Matrix (Fin r) (Fin r) _) i j)) = _
    rw [lift_val_genericGL_apply]
    change φ ((1 : R') ⊗ₜ[R]
      (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j) = _
    simp [φ, g, A']
  · apply Algebra.TensorProduct.ext; · ext
    apply algHom_ext_entry; intro i j
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq, φ,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change ψ (g ((genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j)) = _
    simp [ψ, g, M]

/-- Action of `InvLangSplittingAlgebra.baseChangeAlgEquiv` on pure tensors with `genericGL`. -/
@[simp, grind =] lemma baseChangeAlgEquiv_tmul_val_genericGL (r' : R') (i j : Fin r) :
    baseChangeAlgEquiv R' A q
      (r' ⊗ₜ[R] (genericGL A q : Matrix (Fin r) (Fin r) (InvLangSplittingAlgebra A q)) i j) =
        r' • (genericGL (map (algebraMap R R') A) q :
          Matrix (Fin r) (Fin r) _) i j := by
  simp [baseChangeAlgEquiv, Algebra.smul_def]

/-- Action of `(InvLangSplittingAlgebra.baseChangeAlgEquiv).symm` on `genericGL`. -/
lemma map_baseChangeAlgEquiv_symm_genericGL :
    map (baseChangeAlgEquiv R' A q).symm.toAlgHom.toRingHom
      (genericGL (map (algebraMap R R') A) q) =
        map
          (Algebra.TensorProduct.includeRight (R := R) (A := R')
            (B := InvLangSplittingAlgebra A q)).toRingHom (genericGL A q) := by
  ext i j; simp [baseChangeAlgEquiv]
end BaseChangeEquiv
end InvLangSplittingAlgebra
end UniversalAndFunctoriality
end Matrix.GeneralLinearGroup

end PaperLib

end
