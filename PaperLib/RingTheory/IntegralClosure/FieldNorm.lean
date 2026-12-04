/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Field Norms, Integral Restrictions, and Galois Conjugate Products

This module develops characteristic-zero embedding product formulas for the field norm
`Algebra.norm`, integral-closure range containment for field norms and rings of algebraic integers,
Galois properties of degree-two separable extensions, Galois-restriction invariance and conjugate
product formulas for the integral norm `Algebra.intNorm`, and fraction-field finiteness, degree
preservation, and scalar evaluation on integral closures:

1. **Characteristic-zero embedding products**: when $F / K$ is a finite field extension and
   $\Omega / K$ is a characteristic-zero algebraically closed field extension, the image of
   $N_K^F(\alpha)$ in $\Omega$ equals $\prod_{\sigma : F \to_K \Omega} \sigma(\alpha)$. In
   particular, this holds for $\Omega = \mathbb{C}$ under any field embedding $K \to \mathbb{C}$
   without requiring an auxiliary $\mathbb{Q}$-algebra structure on $K$ or $F$.
2. **Integral-closure range containment**: for an integrally closed commutative ring $D$ with
   fraction field $K$, a field extension $F / K$, and an integral closure $R$ of $D$ in $F$,
   $N_K^F(\iota_F(x))$ lies in $\iota_K(D)$ for every $x \in R$; specializing to algebraic integers
   gives $N_K^F(x) \in \iota_K(\mathcal{O}_K)$ and
   $N_{\mathbb{Q}}^F(x) \in \iota_{\mathbb{Q}}(\mathbb{Z})$ for all $x \in \mathcal{O}_F$.
3. **Galois conjugate products and fraction-ring degree**: every separable field extension of degree
   $2$ is Galois; in an AKLB setup, `Algebra.intNorm` is invariant under `galRestrict`, every
   $x \in R$ divides $\prod_{\sigma \in \mathrm{Gal}(F/K)} \sigma|_R(x)$, and when $F / K$ is
   Galois the image of $N_D^R(x)$ in $R$ equals that conjugate product. Moreover, when $F / K$ is
   finite-dimensional, $\mathrm{Frac}(R) / \mathrm{Frac}(D)$ is finite-dimensional of the same
   degree $[F : K]$, and on integrally closed domains $R$ integral and torsion-free over an
   integrally closed domain $D$ with $[\mathrm{Frac}(R) : \mathrm{Frac}(D)] < \infty$,
   $N_D^R(\iota_R(d)) = d^{[\mathrm{Frac}(R) : \mathrm{Frac}(D)]}$ for all $d \in D$ (and in
   particular $N_{\mathbb{Z}}^R(m) = m^{[\mathrm{Frac}(R) : \mathrm{Frac}(\mathbb{Z})]}$ for
   $m \in \mathbb{N}$).

Note that the fraction-ring results in the last section use the `local instance`
`FractionRing.liftAlgebra` (and `FractionRing.isScalarTower_liftAlgebra`) for the canonical
`Algebra (FractionRing D) (FractionRing R)` structure in their public statements.

## Main results

* `PaperLib.Algebra.norm_eq_prod_embeddings_of_charZero_codomain`,
  `PaperLib.Algebra.norm_eq_prod_complex_embeddings`: product formula for `Algebra.norm K α` over
  $K$-embeddings into any characteristic-zero algebraically closed field $\Omega$ and into
  $\mathbb{C}$.
* `PaperLib.Algebra.norm_mem_range_algebraMap_of_isIntegralClosure`,
  `PaperLib.Algebra.norm_image_subset_range_of_isIntegralClosure`,
  `PaperLib.NumberField.RingOfIntegers.norm_mem_range`,
  `PaperLib.NumberField.RingOfIntegers.norm_rat_mem_range`: containment of field norms of
  integral-closure elements in $\mathrm{range}(\iota_K)$, with specializations to
  $\mathcal{O}_F / \mathcal{O}_K$ and $\mathcal{O}_F / \mathbb{Z}$.
* `PaperLib.IsGalois.of_finrank_eq_two`, `PaperLib.Algebra.intNorm_galRestrict`,
  `PaperLib.Algebra.algebraMap_intNorm_eq_prod_galRestrict`,
  `PaperLib.Algebra.dvd_prod_galRestrict_self`: Galois property of separable quadratic extensions,
  Galois invariance of `Algebra.intNorm`, Galois conjugate-product formula for `Algebra.intNorm`,
  and divisibility of the conjugate product by $x$.
* `PaperLib.Algebra.finiteDimensional_fractionRing_of_isIntegralClosure`,
  `PaperLib.Algebra.finrank_fractionRing_of_isIntegralClosure`,
  `PaperLib.Algebra.intNorm_algebraMap`, `PaperLib.Algebra.intNorm_natCast_eq_pow_finrank`:
  finite-dimensionality and `Module.finrank` equality for $\mathrm{Frac}(R) / \mathrm{Frac}(D)$
  in an AKLB setup, and the scalar formula for `Algebra.intNorm D R` (with specialization to
  `Algebra.intNorm ℤ R` on natural numbers).

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Chapter I (§§2–4), ISBN 3-540-65399-6,
  doi:10.1007/978-3-662-03983-0.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics 211,
  Springer-Verlag, New York, Chapter VI (§5) & Chapter VII (§1), ISBN 978-0-387-95385-4,
  doi:10.1007/978-1-4613-0041-0.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass., Chapter 5 (Proposition 5.17), MR242802.

## Tags

field norm, integral norm, integral closure, Galois conjugates, fraction ring, ring of integers
-/

public section

namespace PaperLib

section FieldNormEmbeddings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Let $K \subseteq F$ be a finite field extension and let $\Omega$ be a characteristic-zero
algebraically closed field extension of $K$. For every $\alpha \in F$, the image of the field norm
$N_K^F(\alpha)$ in $\Omega$ equals the product of $\sigma(\alpha)$ over all $K$-algebra embeddings
$\sigma : F \to_K \Omega$. -/
theorem Algebra.norm_eq_prod_embeddings_of_charZero_codomain (Ω : Type*) [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [CharZero Ω] [FiniteDimensional K F] (α : F) :
    algebraMap K Ω (Algebra.norm K α) = ∏ σ : F →ₐ[K] Ω, σ α := by
  have : CharZero K := (algebraMap K Ω).charZero
  exact Algebra.norm_eq_prod_embeddings K Ω α

/-- Let $K \subseteq F$ be a finite field extension and let $K$ be equipped with a field embedding
into $\mathbb{C}$ (without assuming an explicit $\mathbb{Q}$-algebra structure on $K$ or $F$). For
every $\alpha \in F$, the image of the field norm $N_K^F(\alpha)$ in $\mathbb{C}$ equals the product
of $\sigma(\alpha)$ over all $K$-algebra embeddings $\sigma : F \to_K \mathbb{C}$. -/
theorem Algebra.norm_eq_prod_complex_embeddings [FiniteDimensional K F] [Algebra K ℂ] (α : F) :
    algebraMap K ℂ (Algebra.norm K α) = ∏ σ : F →ₐ[K] ℂ, σ α :=
  Algebra.norm_eq_prod_embeddings_of_charZero_codomain K F ℂ α

end FieldNormEmbeddings

section IntegralClosureNorm

variable (D K F R : Type*) [CommRing D] [CommRing R] [Field K] [Field F]
variable [Algebra D K] [IsFractionRing D K] [Algebra D R]
variable [Algebra K F] [Algebra D F] [IsScalarTower D K F]
variable [Algebra R F] [IsScalarTower D R F] [IsIntegralClosure R D F]

/-- Let $D$ be an integrally closed commutative ring with total fraction field $K$, $F / K$ a field
extension, and $R$ an integral closure of $D$ in $F$. For every $x \in R$, the field norm
$N_K^F(\iota_F(x))$ lies in the image of $D$ in $K$. -/
theorem Algebra.norm_mem_range_algebraMap_of_isIntegralClosure [IsIntegrallyClosed D] (x : R) :
    Algebra.norm K (algebraMap R F x) ∈ Set.range (algebraMap D K) :=
  IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm K (IsIntegralClosure.isIntegral D F x).algebraMap)

/-- Under the hypotheses of `PaperLib.Algebra.norm_mem_range_algebraMap_of_isIntegralClosure`, the
image of $R$ under $x \mapsto N_K^F(\iota_F(x))$ is contained in the image of $D$ in $K$. -/
theorem Algebra.norm_image_subset_range_of_isIntegralClosure [IsIntegrallyClosed D] :
    (Algebra.norm K ∘ algebraMap R F) '' (Set.univ : Set R) ⊆ Set.range (algebraMap D K) := by
  rintro _ ⟨x, -, rfl⟩
  exact Algebra.norm_mem_range_algebraMap_of_isIntegralClosure D K F R x

end IntegralClosureNorm

section RingOfIntegersNorm

/-- Let $K \subseteq F$ be a field extension. For every algebraic integer $x \in \mathcal{O}_F$, its
field norm $N_K^F(x)$ lies in the image of $\mathcal{O}_K$ in $K$. -/
theorem NumberField.RingOfIntegers.norm_mem_range (K F : Type*) [Field K] [Field F] [Algebra K F]
    (x : NumberField.RingOfIntegers F) :
    Algebra.norm K (algebraMap (NumberField.RingOfIntegers F) F x) ∈
      Set.range (algebraMap (NumberField.RingOfIntegers K) K) :=
  (IsIntegralClosure.isIntegral_iff (A := NumberField.RingOfIntegers K) (R := ℤ) (B := K)).mp
    (Algebra.isIntegral_norm K (NumberField.RingOfIntegers.isIntegral_coe x))

/-- Let $F$ be a field extension of $\mathbb{Q}$. For every algebraic integer $x \in \mathcal{O}_F$,
its field norm $N_{\mathbb{Q}}^F(x)$ lies in the image of $\mathbb{Z}$ in $\mathbb{Q}$. -/
theorem NumberField.RingOfIntegers.norm_rat_mem_range (F : Type*) [Field F] [Algebra ℚ F]
    (x : NumberField.RingOfIntegers F) :
    Algebra.norm ℚ (algebraMap (NumberField.RingOfIntegers F) F x) ∈
      Set.range (algebraMap ℤ ℚ) :=
  Algebra.norm_mem_range_algebraMap_of_isIntegralClosure ℤ ℚ F (NumberField.RingOfIntegers F) x

end RingOfIntegersNorm

section GaloisNorm

/-- Every separable field extension $F / K$ of degree $[F : K] = 2$ is Galois. -/
theorem IsGalois.of_finrank_eq_two {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra.IsSeparable K F] (h : Module.finrank K F = 2) :
    IsGalois K F := by
  have : Algebra.IsQuadraticExtension K F := ⟨h⟩
  infer_instance

variable (D K F R : Type*) [CommRing D] [CommRing R] [Field K] [Field F]
variable [Algebra K F] [Algebra D K] [IsFractionRing D K] [Algebra D R]
variable [Algebra D F] [IsScalarTower D K F]
variable [Algebra R F] [IsScalarTower D R F] [IsIntegralClosure R D F]

/-- In an AKLB setup where $D$ and $R$ are integrally closed domains with $R$ integral and
torsion-free over $D$ and $F / K$ finite-dimensional, `Algebra.intNorm D R` is invariant under the
restricted Galois action `galRestrict D K F R σ` for every $\sigma \in \mathrm{Gal}(F/K)$. -/
theorem Algebra.intNorm_galRestrict [IsDomain D] [IsIntegrallyClosed D]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral D R] [Module.IsTorsionFree D R]
    [FiniteDimensional K F] (σ : Gal(F/K)) (x : R) :
    Algebra.intNorm D R (galRestrict D K F R σ x) = Algebra.intNorm D R x :=
  Algebra.intNorm_map_algEquiv R x (galRestrict D K F R σ)

/-- In an AKLB setup where $D$ and $R$ are integrally closed domains with $R$ integral and
torsion-free over $D$ and $F / K$ a finite Galois extension, for every $x \in R$ the image of
`Algebra.intNorm D R x` in $R$ equals $\prod_{\sigma \in \mathrm{Gal}(F/K)} \sigma|_R(x)$. -/
theorem Algebra.algebraMap_intNorm_eq_prod_galRestrict [IsDomain D] [IsIntegrallyClosed D]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral D R] [Module.IsTorsionFree D R]
    [FiniteDimensional K F] [IsGalois K F] (x : R) :
    algebraMap D R (Algebra.intNorm D R x) = ∏ σ : Gal(F/K), galRestrict D K F R σ x := by
  apply IsIntegralClosure.algebraMap_injective R D F
  rw [← IsScalarTower.algebraMap_apply D R F, IsScalarTower.algebraMap_apply D K F,
    Algebra.algebraMap_intNorm (L := F), Algebra.norm_eq_prod_automorphisms, map_prod]
  exact Finset.prod_congr rfl fun σ _ ↦ (algebraMap_galRestrict_apply D σ x).symm

/-- In an AKLB setup with $F / K$ finite-dimensional, every element $x \in R$ divides the product
$\prod_{\sigma \in \mathrm{Gal}(F/K)} \sigma|_R(x)$ of its restricted Galois conjugates in $R$. -/
theorem Algebra.dvd_prod_galRestrict_self [FiniteDimensional K F] (x : R) :
    x ∣ ∏ σ : Gal(F/K), galRestrict D K F R σ x := by
  classical
  simpa using Finset.dvd_prod_of_mem (fun σ : Gal(F/K) ↦ galRestrict D K F R σ x)
    (Finset.mem_univ (1 : Gal(F/K)))

end GaloisNorm

section FractionRingAndIntNorm

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- In an AKLB setup where $D$ and $R$ are integral domains with $R$ torsion-free over $D$ and
$F / K$ finite-dimensional, the canonical fraction-field extension
$\mathrm{Frac}(R) / \mathrm{Frac}(D)$ (equipped with `FractionRing.liftAlgebra`) is
finite-dimensional. -/
theorem Algebra.finiteDimensional_fractionRing_of_isIntegralClosure
    (D K F R : Type*) [CommRing D] [CommRing R] [Field K] [Field F]
    [Algebra D K] [IsFractionRing D K] [Algebra D R]
    [Algebra K F] [Algebra D F] [IsScalarTower D K F]
    [Algebra R F] [IsScalarTower D R F] [IsIntegralClosure R D F]
    [IsDomain D] [IsDomain R] [Module.IsTorsionFree D R] [FiniteDimensional K F] :
    FiniteDimensional (FractionRing D) (FractionRing R) := by
  have : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension D K F R
  let eK : K ≃+* FractionRing D := (FractionRing.algEquiv D K).symm.toRingEquiv
  let eF : F ≃+* FractionRing R := (FractionRing.algEquiv R F).symm.toRingEquiv
  have : RingHomSurjective eK.toRingHom := ⟨eK.surjective⟩
  let f : F →ₛₗ[eK.toRingHom] FractionRing R :=
    { toFun := eF
      map_add' := eF.map_add
      map_smul' c x := by
        simp only [Algebra.smul_def, map_mul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        congr 1
        have h := IsFractionRing.algEquiv_commutes (FractionRing.algEquiv D K)
          (FractionRing.algEquiv R F) (eK c)
        simpa [eK, eF] using (congr_arg (FractionRing.algEquiv R F).symm h.symm).symm }
  exact Module.Finite.of_surjective f eF.surjective

/-- In an AKLB setup where $D$ and $R$ are integral domains with $R$ torsion-free over $D$ and
$F / K$ finite-dimensional, the canonical fraction-field extension degree
$[\mathrm{Frac}(R) : \mathrm{Frac}(D)]$ equals $[F : K]$. -/
theorem Algebra.finrank_fractionRing_of_isIntegralClosure
    (D K F R : Type*) [CommRing D] [CommRing R] [Field K] [Field F]
    [Algebra D K] [IsFractionRing D K] [Algebra D R]
    [Algebra K F] [Algebra D F] [IsScalarTower D K F]
    [Algebra R F] [IsScalarTower D R F] [IsIntegralClosure R D F]
    [IsDomain D] [IsDomain R] [Module.IsTorsionFree D R] [FiniteDimensional K F] :
    Module.finrank (FractionRing D) (FractionRing R) = Module.finrank K F := by
  have : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension D K F R
  refine Algebra.finrank_eq_of_equiv_equiv
    (FractionRing.algEquiv D K).toRingEquiv (FractionRing.algEquiv R F).toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv D K) (FractionRing.algEquiv R F) x

/-- For any natural number $m \in \mathbb{N}$ in an integrally closed domain $R$ that is integral
and torsion-free over $\mathbb{Z}$ with $[\mathrm{Frac}(R) : \mathrm{Frac}(\mathbb{Z})] < \infty$,
the integral norm $N_{\mathbb{Z}}^R(m)$ equals
$m^{[\mathrm{Frac}(R) : \mathrm{Frac}(\mathbb{Z})]}$. -/
theorem Algebra.intNorm_natCast_eq_pow_finrank
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.IsIntegral ℤ R] [Module.IsTorsionFree ℤ R]
    [FiniteDimensional (FractionRing ℤ) (FractionRing R)] (m : ℕ) :
    Algebra.intNorm ℤ R (m : R) =
      (m : ℤ) ^ Module.finrank (FractionRing ℤ) (FractionRing R) := by
  have : IsIntegralClosure R ℤ (FractionRing R) :=
    IsIntegralClosure.of_isIntegrallyClosed R ℤ (FractionRing R)
  apply IsFractionRing.injective ℤ (FractionRing ℤ)
  rw [Algebra.algebraMap_intNorm_fractionRing, ← map_natCast (algebraMap ℤ R),
    ← IsScalarTower.algebraMap_apply ℤ R (FractionRing R),
    IsScalarTower.algebraMap_apply ℤ (FractionRing ℤ) (FractionRing R),
    Algebra.norm_algebraMap, map_pow]

end FractionRingAndIntNorm

end PaperLib

end
