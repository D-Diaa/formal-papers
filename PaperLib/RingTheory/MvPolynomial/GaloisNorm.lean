/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Galois Norm of Multivariate Polynomials

For a finite Galois extension $L / K$ of fields and any variable index type $\sigma$, this module
constructs and studies, unconditionally under standard Lean axioms, the Galois norm
$$\mathrm{N}_{L/K} : L[x_i : i \in \sigma] \longrightarrow K[x_i : i \in \sigma]$$
obtained by descending the Galois conjugate product
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g) \in L[x_i : i \in \sigma]$ coefficientwise along
`algebraMap K L`.

## Main definitions

- `MvPolynomial.galoisNorm`: the Galois norm `MvPolynomial σ L → MvPolynomial σ K`.
- `MvPolynomial.galoisNormMonoidWithZeroHom`: `MvPolynomial.galoisNorm K` bundled as a
  `MonoidWithZeroHom`.

## Main results

- `MvPolynomial.map_algEquiv_prod_map`, `MvPolynomial.algEquiv_coeff_prod_map`,
  `MvPolynomial.coeff_prod_map_mem_range_algebraMap`,
  `MvPolynomial.prod_map_mem_range_map_algebraMap`: Galois invariance of the conjugate product
  `∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g` and Galois descent of its coefficients into
  `Set.range (algebraMap K L)`.
- `MvPolynomial.galoisNorm_def`, `MvPolynomial.map_algebraMap_galoisNorm`,
  `MvPolynomial.eq_galoisNorm_iff_map_algebraMap_eq`,
  `MvPolynomial.galoisNorm_eq_iff_map_algebraMap_eq`, `MvPolynomial.algebraMap_coeff_galoisNorm`,
  `MvPolynomial.coeff_galoisNorm`, `MvPolynomial.support_galoisNorm`: unique base-change
  characterization, coefficients, and support.
- `MvPolynomial.galoisNorm_eq_zero_iff`, `MvPolynomial.galoisNorm_ne_zero_iff`,
  `MvPolynomial.galoisNorm_zero`, `MvPolynomial.galoisNorm_one`, `MvPolynomial.galoisNorm_mul`,
  `MvPolynomial.galoisNorm_pow`, `MvPolynomial.galoisNorm_prod`, `MvPolynomial.galoisNorm_C`,
  `MvPolynomial.galoisNorm_C_algebraMap`, `MvPolynomial.galoisNorm_X`,
  `MvPolynomial.galoisNorm_monomial`, `MvPolynomial.galoisNorm_map_algEquiv`,
  `MvPolynomial.galoisNorm_rename`: multiplicativity, action on constants, variables, and
  monomials, Galois invariance, and compatibility with variable renaming.
- `MvPolynomial.totalDegree_galoisNorm`, `MvPolynomial.degreeOf_galoisNorm`: exact degree scaling
  by `Module.finrank K L`.
- `MvPolynomial.aeval_galoisNorm_eq_prod`, `MvPolynomial.aeval_galoisNorm`,
  `MvPolynomial.aeval_galoisNorm_ne_zero_iff`, `MvPolynomial.aeval_galoisNorm_eq_zero_iff`,
  `MvPolynomial.aeval_galoisNorm_eq_zero_of_eval_eq_zero`,
  `MvPolynomial.map_algEquiv_dvd_map_algebraMap_galoisNorm`,
  `MvPolynomial.dvd_map_algebraMap_galoisNorm`: Galois-orbit evaluation and divisibility formulas.
- `MvPolynomial.exists_galoisNorm_quadratic_witness`: concrete non-vacuity witness over the
  degree-2 Galois extension `GaloisField 2 2` over `ZMod 2`.

## References

- [S. Lang, *Algebra*][lang_2002] (2002), Graduate Texts in Mathematics 211, Springer,
  doi:10.1007/978-1-4613-0041-0.
- [N. Bourbaki, *Algebra I. Chapters 1–3*][bourbaki1989] (1998), Springer, ISBN 3-540-64243-9.
- [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][cox_little_oshea_iva]
  (2007), Undergraduate Texts in Mathematics, Springer, doi:10.1007/978-0-387-35651-8.
-/

public section

namespace MvPolynomial

/-! ### 1. Galois Invariance and Base-Change Characterization -/

section Invariance

variable {K σ L : Type*} [Field K] [Field L] [Algebra K L]

private lemma ringHom_comp_algEquiv (ρ τ : L ≃ₐ[K] L) :
    ρ.toRingHom.comp τ.toRingHom = (ρ * τ).toRingHom := by
  ext x
  rfl

variable [FiniteDimensional K L]

/-- Applying any $K$-automorphism $\rho \in \mathrm{Gal}(L/K)$ coefficientwise fixes the product
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$. -/
theorem map_algEquiv_prod_map (ρ : L ≃ₐ[K] L) (g : MvPolynomial σ L) :
    MvPolynomial.map ρ.toRingHom (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g) =
      ∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g := by
  rw [map_prod]
  have hcomp : ∀ τ : L ≃ₐ[K] L,
      MvPolynomial.map ρ.toRingHom (MvPolynomial.map τ.toRingHom g) =
        MvPolynomial.map (ρ * τ).toRingHom g := fun τ ↦ by
    rw [MvPolynomial.map_map, ringHom_comp_algEquiv]
  simp_rw [hcomp]
  exact Equiv.prod_comp (Equiv.mulLeft ρ) (fun τ : L ≃ₐ[K] L ↦ MvPolynomial.map τ.toRingHom g)

/-- Every coefficient of $\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$ is fixed by every
$K$-automorphism $\rho \in \mathrm{Gal}(L/K)$. -/
theorem algEquiv_coeff_prod_map (ρ : L ≃ₐ[K] L) (g : MvPolynomial σ L) (m : σ →₀ ℕ) :
    ρ ((∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m) =
      (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m := by
  change ρ.toRingHom ((∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m) = _
  rw [← MvPolynomial.coeff_map, map_algEquiv_prod_map]

end Invariance

section Descent

/-- Over a finite Galois extension $L / K$, every coefficient of the Galois conjugate product
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$ lies in the image of `algebraMap K L`. -/
theorem coeff_prod_map_mem_range_algebraMap (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (g : MvPolynomial σ L) (m : σ →₀ ℕ) :
    (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m ∈
      Set.range (algebraMap K L) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro ρ
  exact algEquiv_coeff_prod_map ρ g m

/-- Over a finite Galois extension $L / K$, the Galois conjugate product
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$ belongs to
`Set.range (MvPolynomial.map (algebraMap K L))`, obtained by descending coefficients via
`Finsupp.mapRange (Function.invFun (algebraMap K L))`. -/
theorem prod_map_mem_range_map_algebraMap (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (g : MvPolynomial σ L) :
    (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g) ∈
      Set.range (MvPolynomial.map (algebraMap K L)) := by
  refine ⟨AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange (Function.invFun (algebraMap K L))
      (by simpa using Function.leftInverse_invFun (algebraMap K L).injective 0)
      (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff, ?_⟩
  rw [MvPolynomial.map_mapRange_eq_iff]
  intro m
  exact Function.invFun_eq (coeff_prod_map_mem_range_algebraMap K g m)

/-- The Galois norm $\mathrm{N}_{L/K}(g) \in K[x_i : i \in \sigma]$ of a multivariate polynomial
$g \in L[x_i : i \in \sigma]$ over a finite Galois field extension $L / K$, obtained by descending
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$ along `algebraMap K L`. -/
@[expose] noncomputable def galoisNorm (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (g : MvPolynomial σ L) : MvPolynomial σ K :=
  (prod_map_mem_range_map_algebraMap K g).choose

/-- Definitional unfolding of `MvPolynomial.galoisNorm`. -/
lemma galoisNorm_def (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (g : MvPolynomial σ L) :
    galoisNorm K g = (prod_map_mem_range_map_algebraMap K g).choose := rfl

/-- Base-changing `galoisNorm K g` from $K$ to $L$ recovers the Galois conjugate product
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$. -/
@[simp, grind =]
theorem map_algebraMap_galoisNorm (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (g : MvPolynomial σ L) :
    MvPolynomial.map (algebraMap K L) (galoisNorm K g) =
      ∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g :=
  (prod_map_mem_range_map_algebraMap K g).choose_spec

variable {K σ L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Uniqueness characterization of `galoisNorm K g` via base change along `algebraMap K L`. -/
theorem eq_galoisNorm_iff_map_algebraMap_eq {f : MvPolynomial σ K} {g : MvPolynomial σ L} :
    f = galoisNorm K g ↔
      MvPolynomial.map (algebraMap K L) f =
        ∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g := by
  rw [← (MvPolynomial.map_injective _ (algebraMap K L).injective).eq_iff,
    map_algebraMap_galoisNorm]

/-- Symmetric form of `eq_galoisNorm_iff_map_algebraMap_eq`. -/
theorem galoisNorm_eq_iff_map_algebraMap_eq {g : MvPolynomial σ L} {f : MvPolynomial σ K} :
    galoisNorm K g = f ↔
      MvPolynomial.map (algebraMap K L) f =
        ∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g := by
  rw [eq_comm, eq_galoisNorm_iff_map_algebraMap_eq]

/-- Applying `algebraMap K L` to the $m$-th coefficient of `galoisNorm K g` recovers the $m$-th
coefficient of $\prod_{\tau \in \mathrm{Gal}(L/K)} \tau(g)$. -/
@[simp, grind =]
theorem algebraMap_coeff_galoisNorm (g : MvPolynomial σ L) (m : σ →₀ ℕ) :
    algebraMap K L ((galoisNorm K g).coeff m) =
      (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m := by
  rw [← MvPolynomial.coeff_map, map_algebraMap_galoisNorm]

/-- Explicit formula for the $m$-th coefficient of `galoisNorm K g` via `Function.invFun`. -/
theorem coeff_galoisNorm (g : MvPolynomial σ L) (m : σ →₀ ℕ) :
    (galoisNorm K g).coeff m =
      Function.invFun (algebraMap K L)
        ((∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).coeff m) := by
  rw [← algebraMap_coeff_galoisNorm g m]
  exact (Function.leftInverse_invFun (algebraMap K L).injective _).symm

/-- The monomial support of `galoisNorm K g` coincides with that of the Galois conjugate product. -/
theorem support_galoisNorm (g : MvPolynomial σ L) :
    (galoisNorm K g).support =
      (∏ τ : (L ≃ₐ[K] L), MvPolynomial.map τ.toRingHom g).support := by
  rw [← MvPolynomial.support_map_of_injective (galoisNorm K g) (algebraMap K L).injective,
    map_algebraMap_galoisNorm]

end Descent

/-! ### 2. Multiplicativity, Generators, Equivariance, and Total Degree -/

section Properties

variable {K σ L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma card_gal_eq_finrank : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-- `galoisNorm K g` vanishes if and only if `g = 0`. -/
@[simp, grind =]
theorem galoisNorm_eq_zero_iff {g : MvPolynomial σ L} :
    galoisNorm K g = 0 ↔ g = 0 := by
  rw [← (MvPolynomial.map_injective _ (algebraMap K L).injective).eq_iff,
    map_zero, map_algebraMap_galoisNorm, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨τ, _, hτ⟩ ↦ ?_, fun hg ↦ ⟨1, Finset.mem_univ _, by simp [hg]⟩⟩
  exact MvPolynomial.map_injective _ τ.injective (by simpa using hτ)

/-- `galoisNorm K g` is nonzero if and only if `g` is nonzero. -/
theorem galoisNorm_ne_zero_iff {g : MvPolynomial σ L} :
    galoisNorm K g ≠ 0 ↔ g ≠ 0 :=
  galoisNorm_eq_zero_iff.not

/-- The Galois norm of the zero polynomial is zero. -/
@[simp, grind =]
theorem galoisNorm_zero : galoisNorm K (0 : MvPolynomial σ L) = 0 :=
  galoisNorm_eq_zero_iff.mpr rfl

/-- The Galois norm of `1` is `1`. -/
@[simp, grind =]
theorem galoisNorm_one : galoisNorm K (1 : MvPolynomial σ L) = 1 := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, map_one]
  simp

/-- `galoisNorm K` is multiplicative on `MvPolynomial σ L`. -/
@[simp, grind =]
theorem galoisNorm_mul (g₁ g₂ : MvPolynomial σ L) :
    galoisNorm K (g₁ * g₂) = galoisNorm K g₁ * galoisNorm K g₂ := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, map_mul, map_algebraMap_galoisNorm,
    map_algebraMap_galoisNorm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_mul]

end Properties

/-- `MvPolynomial.galoisNorm K` bundled as a `MonoidWithZeroHom`. -/
@[expose] noncomputable def galoisNormMonoidWithZeroHom (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    MvPolynomial σ L →*₀ MvPolynomial σ K where
  toFun := galoisNorm K
  map_zero' := galoisNorm_zero
  map_one' := galoisNorm_one
  map_mul' := galoisNorm_mul

/-- Definitional unfolding of `MvPolynomial.galoisNormMonoidWithZeroHom`. -/
lemma galoisNormMonoidWithZeroHom_def (K : Type*) {σ L : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    galoisNormMonoidWithZeroHom K (σ := σ) (L := L) =
      { toFun := galoisNorm K
        map_zero' := galoisNorm_zero
        map_one' := galoisNorm_one
        map_mul' := galoisNorm_mul } := rfl

section PropertiesCont

variable {K σ L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Evaluation of `galoisNormMonoidWithZeroHom K` at `g`. -/
@[simp, grind =]
theorem galoisNormMonoidWithZeroHom_apply (g : MvPolynomial σ L) :
    galoisNormMonoidWithZeroHom K g = galoisNorm K g := rfl

/-- `galoisNorm K` commutes with natural powers. -/
@[simp, grind =]
theorem galoisNorm_pow (g : MvPolynomial σ L) (n : ℕ) :
    galoisNorm K (g ^ n) = galoisNorm K g ^ n :=
  map_pow (galoisNormMonoidWithZeroHom K) g n

/-- `galoisNorm K` commutes with finite products. -/
theorem galoisNorm_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ L) :
    galoisNorm K (∏ i ∈ s, f i) = ∏ i ∈ s, galoisNorm K (f i) :=
  map_prod (galoisNormMonoidWithZeroHom K) f s

/-- On constant polynomials, `galoisNorm K` agrees with the field norm `Algebra.norm K`. -/
theorem galoisNorm_C (a : L) :
    galoisNorm K (C a : MvPolynomial σ L) = C (Algebra.norm K a) := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, MvPolynomial.map_C,
    Algebra.norm_eq_prod_automorphisms, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [MvPolynomial.map_C]
  rfl

/-- On base-field constants `C (algebraMap K L c)`, `galoisNorm K` raises `c` to the degree
`Module.finrank K L`. -/
@[simp]
theorem galoisNorm_C_algebraMap (c : K) :
    galoisNorm K (C (algebraMap K L c) : MvPolynomial σ L) = C (c ^ Module.finrank K L) := by
  rw [galoisNorm_C, Algebra.norm_algebraMap]

/-- On an indeterminate `X i`, `galoisNorm K` raises `X i` to the power `Module.finrank K L`. -/
@[simp]
theorem galoisNorm_X (i : σ) :
    galoisNorm K (X i : MvPolynomial σ L) = (X i : MvPolynomial σ K) ^ Module.finrank K L := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq]
  simp [card_gal_eq_finrank]

/-- On a single monomial `monomial s a`, `galoisNorm K` scales the multidegree `s` by
`Module.finrank K L` and takes the field norm `Algebra.norm K a` of the coefficient. -/
theorem galoisNorm_monomial (s : σ →₀ ℕ) (a : L) :
    galoisNorm K (monomial s a) = monomial (Module.finrank K L • s) (Algebra.norm K a) := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, MvPolynomial.map_monomial,
    Algebra.norm_eq_prod_automorphisms]
  have hsum : Module.finrank K L • s = ∑ _τ : (L ≃ₐ[K] L), s := by
    rw [Finset.sum_const, Finset.card_univ, card_gal_eq_finrank]
  rw [hsum, MvPolynomial.monomial_sum_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [MvPolynomial.map_monomial]
  rfl

/-- `galoisNorm K` is invariant under precomposition by any $K$-automorphism of $L$. -/
theorem galoisNorm_map_algEquiv (σ₀ : L ≃ₐ[K] L) (g : MvPolynomial σ L) :
    galoisNorm K (MvPolynomial.map σ₀.toRingHom g) = galoisNorm K g := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, map_algebraMap_galoisNorm]
  have hcomp : ∀ τ : L ≃ₐ[K] L,
      MvPolynomial.map τ.toRingHom (MvPolynomial.map σ₀.toRingHom g) =
        MvPolynomial.map (τ * σ₀).toRingHom g := fun τ ↦ by
    rw [MvPolynomial.map_map, ringHom_comp_algEquiv]
  simp_rw [hcomp]
  exact (Equiv.prod_comp (Equiv.mulRight σ₀)
    (fun τ : L ≃ₐ[K] L ↦ MvPolynomial.map τ.toRingHom g)).symm

private lemma map_rename_comm {R S σ ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : σ → ι) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (rename f p) = rename f (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

/-- `galoisNorm K` commutes with variable renaming `MvPolynomial.rename f`. -/
theorem galoisNorm_rename {ι : Type*} (f : σ → ι) (g : MvPolynomial σ L) :
    galoisNorm K (rename f g) = rename f (galoisNorm K g) := by
  rw [galoisNorm_eq_iff_map_algebraMap_eq, map_rename_comm, map_algebraMap_galoisNorm, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_rename_comm]

private lemma totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective p hφ]

private lemma totalDegree_prod_of_ne_zero {ι R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      MvPolynomial.totalDegree_mul_of_isDomain ha0 hprod, ih hs]

/-- Exact total-degree scaling formula:
$\deg(\mathrm{N}_{L/K}(g)) = [L : K] \cdot \deg(g)$ for every $g \in L[x_i : i \in \sigma]$. -/
@[simp]
theorem totalDegree_galoisNorm (g : MvPolynomial σ L) :
    (galoisNorm K g).totalDegree = Module.finrank K L * g.totalDegree := by
  by_cases hg : g = 0
  · subst hg
    simp
  · rw [← totalDegree_map_of_injective (algebraMap K L).injective, map_algebraMap_galoisNorm,
      totalDegree_prod_of_ne_zero]
    · have hdeg : ∀ τ : L ≃ₐ[K] L,
          (MvPolynomial.map τ.toRingHom g).totalDegree = g.totalDegree :=
        fun τ ↦ totalDegree_map_of_injective τ.injective g
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, card_gal_eq_finrank, smul_eq_mul]
    · intro τ _ h0
      exact hg (MvPolynomial.map_injective _ τ.injective (by simpa using h0))

private lemma degreeOf_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (i : σ) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).degreeOf i = p.degreeOf i := by
  simp only [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_map_of_injective p hφ]

/-- Exact partial-degree scaling formula in each variable $i \in \sigma$. -/
@[simp]
theorem degreeOf_galoisNorm (i : σ) (g : MvPolynomial σ L) :
    (galoisNorm K g).degreeOf i = Module.finrank K L * g.degreeOf i := by
  by_cases hg : g = 0
  · subst hg
    simp
  · rw [← degreeOf_map_of_injective (algebraMap K L).injective, map_algebraMap_galoisNorm,
      MvPolynomial.degreeOf_prod_eq]
    · have hdeg : ∀ τ : L ≃ₐ[K] L,
          (MvPolynomial.map τ.toRingHom g).degreeOf i = g.degreeOf i :=
        fun τ ↦ degreeOf_map_of_injective τ.injective i g
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, card_gal_eq_finrank, smul_eq_mul]
    · intro τ _ h0
      exact hg (MvPolynomial.map_injective _ τ.injective (by simpa using h0))

end PropertiesCont

/-! ### 3. Galois-Orbit Evaluations and Divisibility -/

section Evaluation

variable {K σ L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Evaluating `galoisNorm K g` at $P : \sigma \to L$ gives the product of evaluations of the
coefficientwise Galois conjugates $\tau(g)$ at $P$. -/
theorem aeval_galoisNorm_eq_prod (P : σ → L) (g : MvPolynomial σ L) :
    MvPolynomial.aeval P (galoisNorm K g) =
      ∏ τ : (L ≃ₐ[K] L), MvPolynomial.eval P (MvPolynomial.map τ.toRingHom g) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, map_algebraMap_galoisNorm,
    MvPolynomial.eval_prod]

/-- Evaluating `galoisNorm K g` at $P : \sigma \to L$ equals
$\prod_{\tau \in \mathrm{Gal}(L/K)} \tau^{-1}(g(\tau \circ P))$. -/
theorem aeval_galoisNorm (P : σ → L) (g : MvPolynomial σ L) :
    MvPolynomial.aeval P (galoisNorm K g) =
      ∏ τ : (L ≃ₐ[K] L), τ.symm (MvPolynomial.eval (τ ∘ P) g) := by
  rw [aeval_galoisNorm_eq_prod]
  rw [← Equiv.prod_comp (Equiv.inv (L ≃ₐ[K] L))
    (fun τ : L ≃ₐ[K] L ↦ MvPolynomial.eval P (MvPolynomial.map τ.toRingHom g))]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hinv : (τ⁻¹ : L ≃ₐ[K] L) = τ.symm := rfl
  rw [Equiv.inv_apply, hinv]
  apply τ.injective
  rw [AlgEquiv.apply_symm_apply]
  change τ.toRingHom (MvPolynomial.eval P (MvPolynomial.map τ.symm.toRingHom g)) = _
  rw [MvPolynomial.map_eval, MvPolynomial.map_map]
  have hid : τ.toRingHom.comp τ.symm.toRingHom = RingHom.id L := by
    ext x
    exact τ.apply_symm_apply x
  rw [hid, MvPolynomial.map_id]
  rfl

/-- `galoisNorm K g` is nonvanishing at $P : \sigma \to L$ if and only if $g$ is nonvanishing
along the entire Galois orbit $\{\tau \circ P : \tau \in \mathrm{Gal}(L/K)\}$. -/
theorem aeval_galoisNorm_ne_zero_iff {P : σ → L} {g : MvPolynomial σ L} :
    MvPolynomial.aeval P (galoisNorm K g) ≠ 0 ↔
      ∀ τ : (L ≃ₐ[K] L), MvPolynomial.eval (τ ∘ P) g ≠ 0 := by
  rw [aeval_galoisNorm, Finset.prod_ne_zero_iff]
  simp

/-- `galoisNorm K g` vanishes at $P : \sigma \to L$ if and only if $g$ vanishes at $\tau \circ P$
for some $\tau \in \mathrm{Gal}(L/K)$. -/
theorem aeval_galoisNorm_eq_zero_iff {P : σ → L} {g : MvPolynomial σ L} :
    MvPolynomial.aeval P (galoisNorm K g) = 0 ↔
      ∃ τ : (L ≃ₐ[K] L), MvPolynomial.eval (τ ∘ P) g = 0 := by
  rw [aeval_galoisNorm, Finset.prod_eq_zero_iff]
  simp

/-- If $g(P) = 0$ at $P : \sigma \to L$, then `galoisNorm K g` also vanishes at $P$. -/
theorem aeval_galoisNorm_eq_zero_of_eval_eq_zero {P : σ → L} {g : MvPolynomial σ L}
    (h : MvPolynomial.eval P g = 0) :
    MvPolynomial.aeval P (galoisNorm K g) = 0 := by
  have h1 : ((1 : L ≃ₐ[K] L) ∘ P) = P := rfl
  exact aeval_galoisNorm_eq_zero_iff.mpr ⟨1, by rwa [h1]⟩

/-- Every Galois conjugate $\tau(g)$ divides the base-changed Galois norm
`MvPolynomial.map (algebraMap K L) (galoisNorm K g)` in `MvPolynomial σ L`. -/
theorem map_algEquiv_dvd_map_algebraMap_galoisNorm (τ : L ≃ₐ[K] L) (g : MvPolynomial σ L) :
    MvPolynomial.map τ.toRingHom g ∣ MvPolynomial.map (algebraMap K L) (galoisNorm K g) := by
  rw [map_algebraMap_galoisNorm]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ τ)

/-- Every polynomial $g \in L[x_i : i \in \sigma]$ divides its base-changed Galois norm
`MvPolynomial.map (algebraMap K L) (galoisNorm K g)` in `MvPolynomial σ L`. -/
theorem dvd_map_algebraMap_galoisNorm (g : MvPolynomial σ L) :
    g ∣ MvPolynomial.map (algebraMap K L) (galoisNorm K g) := by
  have h := map_algEquiv_dvd_map_algebraMap_galoisNorm (1 : L ≃ₐ[K] L) g
  have h1 : (1 : L ≃ₐ[K] L).toRingHom = RingHom.id L := rfl
  rwa [h1, MvPolynomial.map_id] at h

end Evaluation

/-! ### 4. Concrete Quadratic Galois Extension Witness -/

section Witness

/-- Concrete non-vacuity witness over the degree-2 Galois extension $\mathbb{F}_4 / \mathbb{F}_2$
(`GaloisField 2 2` over `ZMod 2`): there exist an affine linear polynomial
$g \in \mathbb{F}_4[x_0, x_1]$ with coefficients not all in $\mathbb{F}_2$ and points
$P, Q : \mathrm{Fin}\,2 \to \mathbb{F}_4$ such that $\deg(g) = 1$,
$\deg(\mathrm{N}_{\mathbb{F}_4/\mathbb{F}_2}(g)) = 2$, $\mathrm{N}_{\mathbb{F}_4/\mathbb{F}_2}(g)$
vanishes at $P$, and $\mathrm{N}_{\mathbb{F}_4/\mathbb{F}_2}(g)$ is nonzero at $Q$. -/
theorem exists_galoisNorm_quadratic_witness :
    Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      ∃ (g : MvPolynomial (Fin 2) (GaloisField 2 2)) (P Q : Fin 2 → GaloisField 2 2),
        g ∉ Set.range (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2))) ∧
          g.totalDegree = 1 ∧
          (galoisNorm (ZMod 2) g).totalDegree = 2 ∧
          MvPolynomial.aeval P (galoisNorm (ZMod 2) g) = 0 ∧
          MvPolynomial.aeval Q (galoisNorm (ZMod 2) g) ≠ 0 := by
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hexists_not_mem : ∃ ω : GaloisField 2 2,
      ω ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) := by
    by_contra! hall
    have hcard_le : Nat.card (GaloisField 2 2) ≤ Nat.card (ZMod 2) :=
      Nat.card_le_card_of_surjective _ hall
    have hcard_gf : Nat.card (GaloisField 2 2) = 4 := by
      simpa using GaloisField.card 2 (n := 2) (by decide)
    have hcard_zmod : Nat.card (ZMod 2) = 2 := by simp
    omega
  obtain ⟨ω, hω⟩ := hexists_not_mem
  have hω_ne : ω ≠ 0 := fun h0 ↦ hω ⟨0, by simp [h0]⟩
  let g : MvPolynomial (Fin 2) (GaloisField 2 2) := X 0 + X 1 + C ω
  let P : Fin 2 → GaloisField 2 2 := ![ω, 0]
  let Q : Fin 2 → GaloisField 2 2 := 0
  have hdeg1 : g.totalDegree = 1 := by
    have hle : g.totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (by simp)) (by simp))
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ g.support := by
      rw [MvPolynomial.mem_support_iff]
      have h2 : (X 1 : MvPolynomial (Fin 2) (GaloisField 2 2)).coeff
          (Finsupp.single (0 : Fin 2) 1) = 0 := by
        rw [MvPolynomial.coeff_X]; simp [Finsupp.single_eq_single_iff]
      have h3 : (C ω : MvPolynomial (Fin 2) (GaloisField 2 2)).coeff
          (Finsupp.single (0 : Fin 2) 1) = 0 :=
        MvPolynomial.coeff_C_of_ne_zero (by simp) ω
      simp [g, h2, h3]
    have hge : 1 ≤ g.totalDegree := by simpa using MvPolynomial.le_totalDegree hmem
    omega
  refine ⟨hfinrank, g, P, Q, ?_, hdeg1, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact hω ⟨f.coeff 0, by
      simpa [g, MvPolynomial.coeff_map] using
        congrArg (fun p : MvPolynomial (Fin 2) (GaloisField 2 2) ↦ p.coeff 0) hf⟩
  · rw [totalDegree_galoisNorm, hfinrank, hdeg1]
  · refine aeval_galoisNorm_eq_zero_of_eval_eq_zero ?_
    have hchar : ω + ω = 0 := CharTwo.add_self_eq_zero ω
    simp [g, P, hchar]
  · rw [aeval_galoisNorm_ne_zero_iff]
    intro τ
    have hcomp : τ ∘ Q = 0 := by ext i; simp [Q]
    simpa [g, hcomp] using hω_ne

end Witness

end MvPolynomial
