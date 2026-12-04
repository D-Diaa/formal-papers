module

public import PaperLib.NumberTheory.Height.LocalDegreeNorthcott
public import PaperLib.NumberTheory.Iwasawa.Involution.Basic
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting

/-!
# Imaginary Quadratic Fields, Heegner Hypotheses, Anticyclotomic Extensions, and Pontryagin Duals

Foundational structures and lemmas for anticyclotomic Iwasawa theory over imaginary quadratic
fields:

1. **Imaginary quadratic fields (`Iwasawa.IsImaginaryQuadratic`)**: number fields $K / \mathbb{Q}$
   of degree $[K : \mathbb{Q}] = 2$ that are totally complex, closed under $\mathbb{Q}$-algebra
   isomorphisms, witnessed positively by $\mathbb{Q}(\zeta_4)$ and negatively by $\mathbb{Q}$.
2. **Heegner fields (`Iwasawa.IsHeegnerField`)**: imaginary quadratic fields $K$ in which every
   rational prime $\ell \mid N$ splits completely (`NumberField.IsTotallySplitPrime`), with level
   anti-monotonicity, level-$1$ and level-product laws, and splitting/inertness witnesses on
   $\mathbb{Q}(\zeta_4)$.
3. **Anticyclotomic $\mathbb{Z}_p$-extensions (`Iwasawa.IsAnticyclotomicZpExtension`)**:
   $\mathbb{Z}_p$-extensions $L / K$ (Galois over $\mathbb{Q}$) over an imaginary quadratic field
   $K$ on which every $\mathbb{Q}$-automorphism of $L$ acting non-trivially on $K$ conjugates
   $\mathrm{Gal}(L / K)$ to its inverse, inducing `Iwasawa.completedInvolution` on completed
   group algebras, together with finite-dimensional and rational non-existence witnesses.
4. **Discrete divisible quotients and Pontryagin $\mathcal{O}$-duals
   (`Iwasawa.DivisibleQuotient`, `Iwasawa.PontryaginODual`)**: the discrete divisible quotient
   $F / \mathcal{O}$ and contravariant dual $\mathrm{Hom}_{\mathcal{O}}(M, F / \mathcal{O})$ with
   left exactness, contragredient $\mathcal{O}\llbracket X \rrbracket$-module action, and
   $\mathbb{Z}_p$-module witnesses over $\mathbb{Q}_p / \mathbb{Z}_p$.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped NumberField PowerSeries

namespace Iwasawa

/-! ### 1. Imaginary Quadratic Fields -/

section ImaginaryQuadratic

/-- A number field `K` is **imaginary quadratic** if `[K : ℚ] = 2` and `K` is totally complex. -/
@[expose]
def IsImaginaryQuadratic (K : Type*) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K

/-- Definitional expansion of `Iwasawa.IsImaginaryQuadratic`. -/
theorem isImaginaryQuadratic_def (K : Type*) [Field K] [NumberField K] :
    IsImaginaryQuadratic K = (Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K) :=
  rfl

/-- Logical equivalence characterizing `Iwasawa.IsImaginaryQuadratic`. -/
@[simp, grind =]
theorem isImaginaryQuadratic_iff (K : Type*) [Field K] [NumberField K] :
    IsImaginaryQuadratic K ↔ Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K :=
  Iff.rfl

/-- An imaginary quadratic field has degree `2` over `ℚ`. -/
theorem IsImaginaryQuadratic.finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (h : IsImaginaryQuadratic K) : Module.finrank ℚ K = 2 :=
  h.1

/-- An imaginary quadratic field is totally complex. -/
theorem IsImaginaryQuadratic.isTotallyComplex {K : Type*} [Field K] [NumberField K]
    (h : IsImaginaryQuadratic K) : NumberField.IsTotallyComplex K :=
  h.2

/-- Being imaginary quadratic is invariant under `ℚ`-algebra isomorphisms. -/
theorem IsImaginaryQuadratic.of_algEquiv {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃ₐ[ℚ] K') (h : IsImaginaryQuadratic K) :
    IsImaginaryQuadratic K' := by
  refine ⟨?_, ⟨fun v ↦ ?_⟩⟩
  · rw [← e.toLinearEquiv.finrank_eq, h.finrank_eq_two]
  · exact NumberField.InfinitePlace.IsComplex.of_comap e.toRingHom
      (h.isTotallyComplex.isComplex (v.comap e.toRingHom))

/-- Positive witness: `ℚ(ζ₄)` is an imaginary quadratic field. -/
theorem isImaginaryQuadratic_cyclotomicField_four :
    IsImaginaryQuadratic (CyclotomicField 4 ℚ) := by
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  refine ⟨?_, IsCyclotomicExtension.Rat.isTotallyComplex (K := CyclotomicField 4 ℚ)
    (n := 4) (by decide)⟩
  rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
  decide

/-- Negative witness: `ℚ` is not an imaginary quadratic field. -/
theorem not_isImaginaryQuadratic_rat : ¬ IsImaginaryQuadratic ℚ := by
  rw [isImaginaryQuadratic_iff, Module.finrank_self]
  omega

end ImaginaryQuadratic

/-! ### 2. Heegner Fields -/

section HeegnerField

/-- A number field `K` satisfies the **Heegner hypothesis** of level `N : ℕ` if `K` is imaginary
quadratic and every rational prime dividing `N` splits completely in `K`. -/
@[expose]
def IsHeegnerField (N : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  IsImaginaryQuadratic K ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → NumberField.IsTotallySplitPrime K ℓ

/-- Definitional expansion of `Iwasawa.IsHeegnerField`. -/
theorem isHeegnerField_def (N : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsHeegnerField N K =
      (IsImaginaryQuadratic K ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → NumberField.IsTotallySplitPrime K ℓ) :=
  rfl

/-- Logical equivalence characterizing `Iwasawa.IsHeegnerField`. -/
@[simp, grind =]
theorem isHeegnerField_iff (N : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsHeegnerField N K ↔
      IsImaginaryQuadratic K ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → NumberField.IsTotallySplitPrime K ℓ :=
  Iff.rfl

/-- Every Heegner field is imaginary quadratic. -/
theorem IsHeegnerField.isImaginaryQuadratic {N : ℕ} {K : Type*} [Field K] [NumberField K]
    (h : IsHeegnerField N K) : IsImaginaryQuadratic K :=
  h.1

/-- Every prime dividing `N` splits completely in a Heegner field of level `N`. -/
theorem IsHeegnerField.isTotallySplitPrime_of_dvd {N : ℕ} {K : Type*} [Field K] [NumberField K]
    (h : IsHeegnerField N K) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N) :
    NumberField.IsTotallySplitPrime K ℓ :=
  h.2 ℓ hℓ hdvd

/-- Anti-monotonicity of `IsHeegnerField` in the level `N`: `M ∣ N` implies
`IsHeegnerField N K → IsHeegnerField M K`. -/
theorem IsHeegnerField.of_dvd {M N : ℕ} {K : Type*} [Field K] [NumberField K]
    (hMN : M ∣ N) (h : IsHeegnerField N K) : IsHeegnerField M K :=
  ⟨h.1, fun ℓ hℓ hℓM ↦ h.2 ℓ hℓ (dvd_trans hℓM hMN)⟩

/-- Being a Heegner field of level `N` is invariant under `ℚ`-algebra isomorphisms. -/
theorem IsHeegnerField.of_algEquiv {N : ℕ} {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃ₐ[ℚ] K') (h : IsHeegnerField N K) :
    IsHeegnerField N K' :=
  ⟨h.1.of_algEquiv e, fun ℓ hℓ hdvd ↦ (h.2 ℓ hℓ hdvd).of_algEquiv e⟩

/-- Level-`1` Heegner hypothesis is equivalent to being imaginary quadratic. -/
@[grind =]
theorem isHeegnerField_one_iff (K : Type*) [Field K] [NumberField K] :
    IsHeegnerField 1 K ↔ IsImaginaryQuadratic K := by
  simp only [isHeegnerField_iff, Nat.dvd_one, and_iff_left_iff_imp]
  rintro _ ℓ hℓ rfl
  exact absurd hℓ Nat.not_prime_one

/-- Multiplicativity of the Heegner hypothesis for nonzero levels `M, N : ℕ`. -/
theorem isHeegnerField_mul_iff {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (K : Type*) [Field K] [NumberField K] :
    IsHeegnerField (M * N) K ↔ IsHeegnerField M K ∧ IsHeegnerField N K := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · exact absurd rfl hM
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact absurd rfl hN
  refine ⟨fun h ↦ ⟨h.of_dvd (dvd_mul_right M N), h.of_dvd (dvd_mul_left N M)⟩, ?_⟩
  rintro ⟨hMK, hNK⟩
  refine ⟨hMK.1, fun ℓ hℓ hmul ↦ ?_⟩
  rcases hℓ.dvd_mul.mp hmul with hℓM | hℓN
  · exact hMK.2 ℓ hℓ hℓM
  · exact hNK.2 ℓ hℓ hℓN

private lemma isTotallySplitPrime_cyclotomicField_four_iff {p : ℕ} [hp : Fact p.Prime] :
    NumberField.IsTotallySplitPrime (CyclotomicField 4 ℚ) p ↔ (p : ZMod 4) = 1 := by
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = (4 : ℕ).totient := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
  rw [NumberField.isTotallySplitPrime_def, hfin]
  have hsplit := TauCeti.NumberField.ncard_primesOver_eq_totient_iff
    (K := CyclotomicField 4 ℚ) (n := 4) (p := p) (by decide)
  exact ⟨fun ⟨_, hc⟩ ↦ hsplit.mp hc, fun hz ↦ ⟨hp.out, hsplit.mpr hz⟩⟩

/-- Positive witness: `ℚ(ζ₄)` is a Heegner field of level `1`. -/
theorem isHeegnerField_one_cyclotomicField_four :
    IsHeegnerField 1 (CyclotomicField 4 ℚ) :=
  (isHeegnerField_one_iff (CyclotomicField 4 ℚ)).mpr isImaginaryQuadratic_cyclotomicField_four

/-- Positive witness: `ℚ(ζ₄)` is a Heegner field of level `5`. -/
theorem isHeegnerField_five_cyclotomicField_four :
    IsHeegnerField 5 (CyclotomicField 4 ℚ) := by
  refine ⟨isImaginaryQuadratic_cyclotomicField_four, fun ℓ hℓ h5 ↦ ?_⟩
  rcases (Nat.dvd_prime Nat.prime_five).mp h5 with rfl | rfl
  · exact absurd hℓ Nat.not_prime_one
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact isTotallySplitPrime_cyclotomicField_four_iff.mpr rfl

/-- Negative witness: `ℚ` is not a Heegner field of level `1`. -/
theorem not_isHeegnerField_one_rat : ¬ IsHeegnerField 1 ℚ := by
  rw [isHeegnerField_one_iff]
  exact not_isImaginaryQuadratic_rat

/-- Negative witness: `ℚ` is not a Heegner field of level `2`. -/
theorem not_isHeegnerField_two_rat : ¬ IsHeegnerField 2 ℚ :=
  fun h ↦ not_isImaginaryQuadratic_rat h.isImaginaryQuadratic

/-- Negative witness: `ℚ(ζ₄)` is not a Heegner field of level `3`. -/
theorem not_isHeegnerField_three_cyclotomicField_four :
    ¬ IsHeegnerField 3 (CyclotomicField 4 ℚ) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := isTotallySplitPrime_cyclotomicField_four_iff.mp
    (h.isTotallySplitPrime_of_dvd Nat.prime_three dvd_rfl)
  exact absurd h3 (by decide)

end HeegnerField

/-! ### 3. Anticyclotomic $\mathbb{Z}_p$-Extensions -/

section AnticyclotomicZpExtension

/-- An extension `L / K` with `Algebra ℚ L` is an **anticyclotomic $\mathbb{Z}_p$-extension**
if `K` is imaginary quadratic, `L / ℚ` is Galois, `L / K` is a $\mathbb{Z}_p$-extension, and
every `ℚ`-automorphism `c` of `L` acting non-trivially on `K` conjugates every `γ ∈ Gal(L / K)`
to `γ⁻¹`. -/
@[expose]
def IsAnticyclotomicZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*)
    [Field K] [Field L] [Algebra K L] [NumberField K] [Algebra ℚ L] : Prop :=
  IsImaginaryQuadratic K ∧ IsGalois ℚ L ∧ IsZpExtension p K L ∧
    ∀ c : L ≃ₐ[ℚ] L, (∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x) →
      ∀ γ : L ≃ₐ[K] L, c * γ.restrictScalars ℚ * c⁻¹ = (γ⁻¹).restrictScalars ℚ

/-- Definitional expansion of `Iwasawa.IsAnticyclotomicZpExtension`. -/
theorem isAnticyclotomicZpExtension_def (p : ℕ) [Fact p.Prime] (K L : Type*)
    [Field K] [Field L] [Algebra K L] [NumberField K] [Algebra ℚ L] :
    IsAnticyclotomicZpExtension p K L =
      (IsImaginaryQuadratic K ∧ IsGalois ℚ L ∧ IsZpExtension p K L ∧
        ∀ c : L ≃ₐ[ℚ] L, (∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x) →
          ∀ γ : L ≃ₐ[K] L, c * γ.restrictScalars ℚ * c⁻¹ = (γ⁻¹).restrictScalars ℚ) :=
  rfl

/-- Logical equivalence characterizing `Iwasawa.IsAnticyclotomicZpExtension`. -/
@[simp, grind =]
theorem isAnticyclotomicZpExtension_iff (p : ℕ) [Fact p.Prime] (K L : Type*)
    [Field K] [Field L] [Algebra K L] [NumberField K] [Algebra ℚ L] :
    IsAnticyclotomicZpExtension p K L ↔
      IsImaginaryQuadratic K ∧ IsGalois ℚ L ∧ IsZpExtension p K L ∧
        ∀ c : L ≃ₐ[ℚ] L, (∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x) →
          ∀ γ : L ≃ₐ[K] L, c * γ.restrictScalars ℚ * c⁻¹ = (γ⁻¹).restrictScalars ℚ :=
  Iff.rfl

section AnticyclotomicAPI

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [Algebra ℚ L]

/-- The base field `K` of an anticyclotomic $\mathbb{Z}_p$-extension is imaginary quadratic. -/
theorem IsAnticyclotomicZpExtension.isImaginaryQuadratic
    (h : IsAnticyclotomicZpExtension p K L) : IsImaginaryQuadratic K :=
  h.1

/-- An anticyclotomic $\mathbb{Z}_p$-extension `L / K` is Galois over `ℚ`. -/
theorem IsAnticyclotomicZpExtension.isGalois_rat
    (h : IsAnticyclotomicZpExtension p K L) : IsGalois ℚ L :=
  h.2.1

/-- An anticyclotomic $\mathbb{Z}_p$-extension `L / K` is a $\mathbb{Z}_p$-extension. -/
theorem IsAnticyclotomicZpExtension.isZpExtension
    (h : IsAnticyclotomicZpExtension p K L) : IsZpExtension p K L :=
  h.2.2.1

/-- Conjugation by any `c ∈ Gal(L / ℚ)` acting non-trivially on `K` sends every `γ ∈ Gal(L / K)`
to `γ⁻¹`. -/
theorem IsAnticyclotomicZpExtension.conj_eq_inv (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (γ : L ≃ₐ[K] L) :
    c * γ.restrictScalars ℚ * c⁻¹ = (γ⁻¹).restrictScalars ℚ :=
  h.2.2.2 c hc γ

/-- Natural-number power version of anticyclotomic conjugation: conjugation sends `γ ^ n` to
`γ⁻¹ ^ n`. -/
theorem IsAnticyclotomicZpExtension.conj_pow_eq_inv_pow (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (γ : L ≃ₐ[K] L) (n : ℕ) :
    c * (γ ^ n).restrictScalars ℚ * c⁻¹ = (γ⁻¹ ^ n).restrictScalars ℚ := by
  rw [h.conj_eq_inv c hc (γ ^ n), inv_pow]

/-- Pointwise action of anticyclotomic conjugation on `L`: `c (γ (c⁻¹ y)) = γ⁻¹ y`. -/
theorem IsAnticyclotomicZpExtension.conj_apply (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (γ : L ≃ₐ[K] L) (y : L) :
    c (γ (c⁻¹ y)) = γ⁻¹ y :=
  AlgEquiv.congr_fun (h.conj_eq_inv c hc γ) y

private def conjBy (c : L ≃ₐ[ℚ] L) (γ : L ≃ₐ[K] L)
    (hcomm : ∀ x : K, c (γ (c⁻¹ (algebraMap K L x))) = algebraMap K L x) :
    L ≃ₐ[K] L where
  toFun y := c (γ (c⁻¹ y))
  invFun y := c (γ⁻¹ (c⁻¹ y))
  left_inv y := by simp
  right_inv y := by simp
  map_mul' x y := by simp
  map_add' x y := by simp
  commutes' := hcomm

/-- The topological group automorphism of `Gal(L / K)` given by conjugation by a lift `c` of
complex conjugation in an anticyclotomic $\mathbb{Z}_p$-extension. -/
noncomputable def IsAnticyclotomicZpExtension.conjGaloisEquiv
    (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x) :
    Gal(L/K) ≃ₜ* Gal(L/K) :=
  have hc_inv : ∃ x : K, c⁻¹ (algebraMap K L x) ≠ algebraMap K L x :=
    let ⟨x, hx⟩ := hc
    ⟨x, fun heq ↦ hx (by have h1 := congrArg c heq; simpa using h1.symm)⟩
  { toFun := fun γ ↦ conjBy c γ fun x ↦ by
      rw [h.conj_apply c hc γ (algebraMap K L x), γ⁻¹.commutes]
    invFun := fun γ ↦ conjBy c⁻¹ γ fun x ↦ by
      rw [h.conj_apply c⁻¹ hc_inv γ (algebraMap K L x), γ⁻¹.commutes]
    left_inv := fun γ ↦ by ext y; simp [conjBy]
    right_inv := fun γ ↦ by ext y; simp [conjBy]
    map_mul' := fun γ₁ γ₂ ↦ by ext y; simp [conjBy]
    continuous_toFun := by
      have heq : (fun γ : Gal(L/K) ↦ conjBy c γ fun x ↦ by
          rw [h.conj_apply c hc γ (algebraMap K L x), γ⁻¹.commutes]) = fun γ ↦ γ⁻¹ := by
        funext γ; ext y; exact h.conj_apply c hc γ y
      rw [heq]
      exact continuous_inv
    continuous_invFun := by
      have heq : (fun γ : Gal(L/K) ↦ conjBy c⁻¹ γ fun x ↦ by
          rw [h.conj_apply c⁻¹ hc_inv γ (algebraMap K L x), γ⁻¹.commutes]) = fun γ ↦ γ⁻¹ := by
        funext γ; ext y; exact h.conj_apply c⁻¹ hc_inv γ y
      rw [heq]
      exact continuous_inv }

/-- Conjugation by `c` on `Gal(L / K)` agrees with group inversion `γ ↦ γ⁻¹`. -/
@[simp]
theorem IsAnticyclotomicZpExtension.conjGaloisEquiv_eq_inv
    (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (γ : Gal(L/K)) :
    h.conjGaloisEquiv c hc γ = γ⁻¹ := by
  ext y
  exact h.conj_apply c hc γ y

/-- Pointwise evaluation of `IsAnticyclotomicZpExtension.conjGaloisEquiv`. -/
theorem IsAnticyclotomicZpExtension.conjGaloisEquiv_apply
    (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (γ : Gal(L/K)) (y : L) :
    h.conjGaloisEquiv c hc γ y = c (γ (c⁻¹ y)) := by
  rw [h.conjGaloisEquiv_eq_inv c hc, h.conj_apply c hc]

/-- Transporting anticyclotomic conjugation along `κ : Gal(L / K) ≃ₜ* Γ` onto a commutative
topological group `Γ` induces `Iwasawa.completedInvolution` on `R[[Γ]]`. -/
theorem IsAnticyclotomicZpExtension.completedGroupAlgebra_conj_eq_completedInvolution
    (h : IsAnticyclotomicZpExtension p K L)
    (c : L ≃ₐ[ℚ] L) (hc : ∃ x : K, c (algebraMap K L x) ≠ algebraMap K L x)
    (R : Type*) [CommRing R] (Γ : Type*) [CommGroup Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
    (κ : Gal(L/K) ≃ₜ* Γ) :
    TauCeti.completedGroupAlgebra.domCongr R
        (κ.symm.trans ((h.conjGaloisEquiv c hc).trans κ)) =
      completedInvolution R Γ := by
  rw [completedInvolution_def]
  congr 1
  ext g
  simp only [ContinuousMulEquiv.trans_apply]
  rw [h.conjGaloisEquiv_eq_inv c hc, map_inv, κ.apply_symm_apply]
  rfl

end AnticyclotomicAPI

/-- No finite-dimensional extension `L / K` is an anticyclotomic $\mathbb{Z}_p$-extension. -/
theorem not_isAnticyclotomicZpExtension_of_finiteDimensional (p : ℕ) [Fact p.Prime]
    (K L : Type*) [Field K] [Field L] [Algebra K L] [NumberField K]
    [Algebra ℚ L] [FiniteDimensional K L] :
    ¬ IsAnticyclotomicZpExtension p K L :=
  fun h ↦ not_isZpExtension_of_finiteDimensional p h.isZpExtension

/-- Negative witness: `ℚ / ℚ` is not an anticyclotomic $\mathbb{Z}_p$-extension. -/
theorem not_isAnticyclotomicZpExtension_rat (p : ℕ) [Fact p.Prime] :
    ¬ IsAnticyclotomicZpExtension p ℚ ℚ :=
  fun h ↦ not_isImaginaryQuadratic_rat h.isImaginaryQuadratic

/-- Negative witness: `ℚ_{∞, p} / ℚ` is a `ℤ_p`-extension that is not anticyclotomic. -/
theorem not_isAnticyclotomicZpExtension_ratCyclotomic (p : ℕ) [Fact p.Prime] :
    ¬ IsAnticyclotomicZpExtension p ℚ (ratCyclotomicZpExtension p) :=
  fun h ↦ not_isImaginaryQuadratic_rat h.isImaginaryQuadratic

end AnticyclotomicZpExtension

/-! ### 4. Discrete Divisible Quotients and Pontryagin $\mathcal{O}$-Duals -/

section PontryaginODual

/-- The discrete divisible quotient `F / O` attached to a commutative ring `O` and a field `F`
with `[Algebra O F]`, generalizing `Iwasawa.PadicPruefer`. -/
abbrev DivisibleQuotient (O F : Type*) [CommRing O] [Field F] [Algebra O F] : Type _ :=
  F ⧸ LinearMap.range (Algebra.linearMap O F)

/-- Definitional expansion of `Iwasawa.DivisibleQuotient`. -/
theorem divisibleQuotient_def (O F : Type*) [CommRing O] [Field F] [Algebra O F] :
    DivisibleQuotient O F = (F ⧸ LinearMap.range (Algebra.linearMap O F)) :=
  rfl

/-- The Pontryagin `O`-dual `Hom_O(M, F / O)` of a discrete `O`-module `M` with values in
`DivisibleQuotient O F`. -/
@[expose]
def PontryaginODual (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] : Type _ :=
  M →ₗ[O] DivisibleQuotient O F

/-- Definitional expansion of `Iwasawa.PontryaginODual`. -/
theorem pontryaginODual_def (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] :
    PontryaginODual O F M = (M →ₗ[O] DivisibleQuotient O F) :=
  rfl

namespace PontryaginODual

section Instances

variable (O F M : Type*) [CommRing O] [Field F] [Algebra O F] [AddCommGroup M] [Module O M]

instance instAddCommGroup : AddCommGroup (PontryaginODual O F M) :=
  inferInstanceAs (AddCommGroup (M →ₗ[O] DivisibleQuotient O F))

instance instModule : Module O (PontryaginODual O F M) :=
  inferInstanceAs (Module O (M →ₗ[O] DivisibleQuotient O F))

instance instFunLike : FunLike (PontryaginODual O F M) M (DivisibleQuotient O F) :=
  inferInstanceAs (FunLike (M →ₗ[O] DivisibleQuotient O F) M (DivisibleQuotient O F))

@[expose]
instance instLinearMapClass :
    LinearMapClass (PontryaginODual O F M) O M (DivisibleQuotient O F) :=
  inferInstanceAs (LinearMapClass (M →ₗ[O] DivisibleQuotient O F) O M (DivisibleQuotient O F))

end Instances

/-- Extensionality for `Iwasawa.PontryaginODual`. -/
@[ext]
theorem ext {O F M : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] {φ ψ : PontryaginODual O F M}
    (h : ∀ m : M, φ m = ψ m) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Evaluation of the zero character in `PontryaginODual O F M`. -/
@[simp]
theorem zero_apply {O F M : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] (m : M) :
    (0 : PontryaginODual O F M) m = 0 :=
  rfl

/-- Pointwise addition in `PontryaginODual O F M`. -/
@[simp]
theorem add_apply {O F M : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] (φ ψ : PontryaginODual O F M) (m : M) :
    (φ + ψ) m = φ m + ψ m :=
  rfl

/-- Contravariant functoriality of `PontryaginODual`: an `O`-linear map `f : M →ₗ[O] N` induces an
`O`-linear map `PontryaginODual O F N →ₗ[O] PontryaginODual O F M` by precomposition. -/
@[expose]
def map {O F M N : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    (f : M →ₗ[O] N) :
    PontryaginODual O F N →ₗ[O] PontryaginODual O F M where
  toFun φ := (φ : N →ₗ[O] DivisibleQuotient O F).comp f
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl

/-- Pointwise evaluation of `PontryaginODual.map`. -/
@[simp]
theorem map_apply {O F M N : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    (f : M →ₗ[O] N) (φ : PontryaginODual O F N) (m : M) :
    map (O := O) (F := F) f φ m = φ (f m) :=
  rfl

/-- Functoriality on identity maps: `PontryaginODual.map id = id`. -/
@[simp]
theorem map_id (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] :
    map (O := O) (F := F) (LinearMap.id : M →ₗ[O] M) = LinearMap.id := by
  ext φ m
  rfl

/-- Contravariant functoriality on compositions:
`PontryaginODual.map (g ∘ₗ f) = (PontryaginODual.map f) ∘ₗ (PontryaginODual.map g)`. -/
@[simp]
theorem map_comp {O F M N P : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    [AddCommGroup P] [Module O P] (f : M →ₗ[O] N) (g : N →ₗ[O] P) :
    map (O := O) (F := F) (g.comp f) =
      (map (O := O) (F := F) f).comp (map (O := O) (F := F) g) := by
  ext φ m
  rfl

/-- Surjective `O`-linear maps dualize to injective `O`-linear maps under
`PontryaginODual.map`. -/
theorem map_injective_of_surjective {O F M N : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    {f : M →ₗ[O] N} (hf : Function.Surjective f) :
    Function.Injective (map (O := O) (F := F) f) := by
  intro φ ψ hEq
  ext n
  obtain ⟨m, rfl⟩ := hf n
  exact DFunLike.congr_fun hEq m

/-- Left exactness of `PontryaginODual`: if `0 → M₁ →[f] M₂ →[g] M₃ → 0` is a short exact
sequence of `O`-modules (`Injective f`, `Surjective g`, `Exact f g`), then
`0 → PontryaginODual O F M₃ →[map g] PontryaginODual O F M₂ →[map f] PontryaginODual O F M₁`
is exact (`Exact (map g) (map f)` and `Injective (map g)`). -/
theorem exact_map_of_injective_surjective {O F M₁ M₂ M₃ : Type*}
    [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂]
    [AddCommGroup M₃] [Module O M₃]
    {f : M₁ →ₗ[O] M₂} {g : M₂ →ₗ[O] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (map (O := O) (F := F) g) (map (O := O) (F := F) f) ∧
      Function.Injective (map (O := O) (F := F) g) := by
  refine ⟨fun ψ ↦ ⟨fun hψ ↦ ?_, ?_⟩, map_injective_of_surjective (O := O) (F := F) hg⟩
  · let ψ' : M₂ →ₗ[O] DivisibleQuotient O F := ψ
    let e₁ : M₁ ≃ₗ[O] LinearMap.range f := LinearEquiv.ofInjective f hf
    have hle : LinearMap.ker g ≤ LinearMap.ker ψ' := by
      rw [hfg.linearMap_ker_eq]
      intro y hy
      have hfy : f (e₁.symm ⟨y, hy⟩) = y := Subtype.ext_iff.mp (e₁.apply_symm_apply ⟨y, hy⟩)
      rw [LinearMap.mem_ker, ← hfy]
      exact DFunLike.congr_fun hψ (e₁.symm ⟨y, hy⟩)
    let e : (M₂ ⧸ LinearMap.ker g) ≃ₗ[O] M₃ := LinearMap.quotKerEquivOfSurjective g hg
    let φ : PontryaginODual O F M₃ :=
      (Submodule.liftQ (LinearMap.ker g) ψ' hle).comp e.symm.toLinearMap
    refine ⟨φ, ?_⟩
    ext m
    change (Submodule.liftQ (LinearMap.ker g) ψ' hle) (e.symm (g m)) = ψ' m
    have he : e.symm (g m) = Submodule.Quotient.mk m :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    rw [he, Submodule.liftQ_apply]
  · rintro ⟨φ, rfl⟩
    ext x
    change φ (g (f x)) = 0
    rw [(hfg (f x)).mpr ⟨x, rfl⟩, map_zero]

/-- Contragredient `O⟦X⟧`-module structure on `PontryaginODual O F M` induced by an
`O⟦X⟧`-module structure on `M` compatible with `O`: `(g • φ) m = φ (g • m)`. -/
noncomputable instance instModulePowerSeries (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] :
    Module O⟦X⟧ (PontryaginODual O F M) where
  smul g φ :=
    ({ toFun := fun m ↦ φ (g • m)
       map_add' := fun x y ↦ by rw [smul_add, map_add]
       map_smul' := fun r x ↦ by
         simp only [RingHom.id_apply]
         rw [← smul_comm r g x, map_smul] } : M →ₗ[O] DivisibleQuotient O F)
  one_smul φ := by ext m; exact congrArg φ (one_smul O⟦X⟧ m)
  mul_smul g₁ g₂ φ := by
    ext m
    change φ ((g₁ * g₂) • m) = φ (g₂ • (g₁ • m))
    rw [mul_comm g₁ g₂, mul_smul]
  smul_zero g := by ext m; rfl
  smul_add g φ ψ := by ext m; rfl
  add_smul g₁ g₂ φ := by ext m; exact (congrArg φ (add_smul g₁ g₂ m)).trans (map_add φ _ _)
  zero_smul φ := by ext m; change φ ((0 : O⟦X⟧) • m) = 0; rw [zero_smul, map_zero]

/-- Scalar tower compatibility between `O` and `O⟦X⟧` on `PontryaginODual O F M`. -/
instance instIsScalarTowerPowerSeries (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (PontryaginODual O F M) where
  smul_assoc r g φ := by
    ext m
    change φ ((r • g) • m) = r • φ (g • m)
    rw [smul_assoc, map_smul]

/-- Pointwise evaluation of the `O⟦X⟧`-action on `PontryaginODual O F M`:
`(g • φ) m = φ (g • m)`. -/
@[simp]
theorem smul_apply {O F M : Type*} [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    (g : O⟦X⟧) (φ : PontryaginODual O F M) (m : M) :
    (g • φ) m = φ (g • m) :=
  rfl

/-- Every subsingleton `O`-module has a subsingleton Pontryagin `O`-dual. -/
theorem subsingleton_of_subsingleton (O F M : Type*) [CommRing O] [Field F] [Algebra O F]
    [AddCommGroup M] [Module O M] [Subsingleton M] :
    Subsingleton (PontryaginODual O F M) :=
  ⟨fun φ ψ ↦ ext fun m ↦ by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩

end PontryaginODual

private lemma padic_inv_p_mk_ne_zero (p : ℕ) [hp : Fact p.Prime] :
    (Submodule.Quotient.mk ((p : ℚ_[p])⁻¹) : DivisibleQuotient ℤ_[p] ℚ_[p]) ≠ 0 := by
  intro h0
  rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨z, hz⟩
  have hnorm : ‖(Algebra.linearMap ℤ_[p] ℚ_[p] z : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one z
  rw [hz, norm_inv, Padic.norm_p, inv_inv] at hnorm
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  linarith

/-- Positive witness: for every prime `p`, `DivisibleQuotient ℤ_[p] ℚ_[p]` (`ℚ_p / ℤ_p`) is
nontrivial. -/
theorem nontrivial_divisibleQuotient_padic (p : ℕ) [Fact p.Prime] :
    Nontrivial (DivisibleQuotient ℤ_[p] ℚ_[p]) :=
  ⟨⟨Submodule.Quotient.mk ((p : ℚ_[p])⁻¹), 0, padic_inv_p_mk_ne_zero p⟩⟩

/-- Positive witness: for every prime `p`, `PontryaginODual ℤ_[p] ℚ_[p] (ℤ_[p] ⧸ (p))` is
nontrivial. -/
theorem nontrivial_pontryaginODual_padic_quotient (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (PontryaginODual ℤ_[p] ℚ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  let x₀ : DivisibleQuotient ℤ_[p] ℚ_[p] := Submodule.Quotient.mk ((p : ℚ_[p])⁻¹)
  let ψ : ℤ_[p] →ₗ[ℤ_[p]] DivisibleQuotient ℤ_[p] ℚ_[p] :=
    LinearMap.toSpanSingleton ℤ_[p] (DivisibleQuotient ℤ_[p] ℚ_[p]) x₀
  have hle : Ideal.span {(p : ℤ_[p])} ≤ LinearMap.ker ψ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (p : ℤ_[p]) • x₀ = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨1, ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [Algebra.linearMap_apply, map_one, Algebra.smul_def]
    simp [mul_inv_cancel₀ hp0]
  let φ : PontryaginODual ℤ_[p] ℚ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p])}) ψ hle
  refine ⟨⟨φ, 0, fun h0 ↦ padic_inv_p_mk_ne_zero p ?_⟩⟩
  have h0' := DFunLike.congr_fun h0 (Submodule.Quotient.mk (1 : ℤ_[p]))
  have hphi : φ (Submodule.Quotient.mk (1 : ℤ_[p])) = x₀ := by
    change Submodule.liftQ (Ideal.span {(p : ℤ_[p])}) ψ hle (Submodule.Quotient.mk 1) = x₀
    rw [Submodule.liftQ_apply]
    exact one_smul ℤ_[p] x₀
  simpa only [PontryaginODual.zero_apply] using hphi.symm.trans h0'

/-- Negative witness: for every prime `p`, `PontryaginODual ℤ_[p] ℚ_[p] PUnit` is a
subsingleton. -/
theorem subsingleton_pontryaginODual_padic_punit (p : ℕ) [Fact p.Prime] :
    Subsingleton (PontryaginODual ℤ_[p] ℚ_[p] PUnit) :=
  PontryaginODual.subsingleton_of_subsingleton ℤ_[p] ℚ_[p] PUnit

end PontryaginODual

end Iwasawa

end
