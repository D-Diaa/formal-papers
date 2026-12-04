module

public import PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.Grauert
public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.MayerVietoris
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Cohomology Finiteness for Families of Curves (under standard Lean axioms)

This module establishes (under standard Lean axioms) finite generation of `H⁰` and `H¹` for coherent
sheaves on
`ℙ¹_R` over any Noetherian commutative ring `R`, and transfers this finiteness (together with a
two-affine flat cover) to any invertible sheaf on `C ×_K Spec R` for a regular proper curve `C`
over a field `K` and a Noetherian `K`-algebra `R`.

Unlike Grothendieck's general proper coherence theorem, the `ℙ¹_R` finiteness proof is completely
elementary: on the two-chart cover `D₊(X₀), D₊(X₁)` of `ℙ¹_R`, `H¹` is bounded directly by
splitting Laurent monomials at a clearing threshold `N`, and `H⁰` injects via a two-term
`t^{-N}`-twisted free resolution into the `H¹` of a coherent kernel.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.moduleFinite_cohomology_projectiveLine`: for any
  Noetherian commutative ring `R`, any coherent `𝒪_{ℙ¹_R}`-module `M`, and any `q : ℕ`,
  `Cohomology M q` is a finitely generated `R`-module.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isFinite_to_projectiveLine`: every regular
  proper curve `C` over a field `K` admits a finite `Spec K`-morphism `C ⟶ ℙ¹_K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_two_affine_grauert_data_curve_prod_spec`: for
  any regular proper curve `C` over `K`, Noetherian `K`-algebra `R`, and invertible sheaf `M` on
  `C ×_K Spec R`, produces a two-affine cover `(U, V)` with affine overlap, flat chart/overlap
  sections over `R`, and finite `H⁰` and `H¹` over `R`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open Polynomial LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped PaperLib.AlgebraicGeometry.Curves

universe u

noncomputable section

/-! ### 1. Pure-algebra Laurent gluing finiteness -/

section LaurentGlue

/-- The `R`-algebra map `R[X] →ₐ[R] R[T;T⁻¹]` sending `X ↦ T (-1)`. -/
private def invLaurentAlgHom (R : Type u) [CommRing R] : R[X] →ₐ[R] R[T;T⁻¹] :=
  Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ))

variable {R : Type u} [CommRing R]

@[simp]
private lemma invLaurentAlgHom_X : invLaurentAlgHom R Polynomial.X = LaurentPolynomial.T (-1 : ℤ) :=
  Polynomial.aeval_X _

@[simp]
private lemma invLaurentAlgHom_C (r : R) :
    invLaurentAlgHom R (Polynomial.C r) = LaurentPolynomial.C r := by
  simp [invLaurentAlgHom]

private lemma invLaurentAlgHom_X_pow (n : ℕ) :
    invLaurentAlgHom R (Polynomial.X ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
  rw [map_pow, invLaurentAlgHom_X, LaurentPolynomial.T_pow]
  congr 1
  omega

private lemma coeff_invLaurentAlgHom (q : R[X]) (m : ℤ) :
    (invLaurentAlgHom R q).coeff m = if m ≤ 0 then q.coeff (-m).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, invLaurentAlgHom_C, invLaurentAlgHom_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega

private lemma invLaurentAlgHom_injective : Function.Injective (invLaurentAlgHom R) := by
  intro q₁ q₂ h
  ext n
  have hc := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (-(n : ℤ))) h
  rw [coeff_invLaurentAlgHom, coeff_invLaurentAlgHom] at hc
  have hle : (-(n : ℤ)) ≤ 0 := by omega
  simpa [hle] using hc

private lemma coeff_toLaurent_nat (p : R[X]) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, Polynomial.coeff_add]
  | monomial k r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]

private lemma coeff_mul_T_int (f : R[T;T⁻¹]) (k m : ℤ) :
    (f * LaurentPolynomial.T k).coeff m = f.coeff (m - k) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T n r =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : n + k = m ↔ n = m - k := by omega
    simp [hiff]

/-- If `toLaurent p = T (-N) * invLaurentAlgHom q` with `N ≥ 1`, then `p = 0` and `q = 0`. -/
private lemma eq_zero_of_toLaurent_eq_T_neg_mul_invLaurent {N : ℕ} (hN : 1 ≤ N)
    {p q : R[X]}
    (h : Polynomial.toLaurent p = LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R q) :
    p = 0 ∧ q = 0 := by
  have hp : p = 0 := by
    ext n
    have hc := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (n : ℤ)) h
    rw [coeff_toLaurent_nat, show LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R q =
        invLaurentAlgHom R q * LaurentPolynomial.T (-(N : ℤ)) from mul_comm _ _,
      coeff_mul_T_int, coeff_invLaurentAlgHom, sub_neg_eq_add] at hc
    have hnot : ¬ ((n : ℤ) + (N : ℤ) ≤ 0) := by omega
    simpa [hnot] using hc
  have hq : q = 0 := by
    rw [hp, map_zero] at h
    have hmul : LaurentPolynomial.T (N : ℤ) * (LaurentPolynomial.T (-(N : ℤ)) *
        invLaurentAlgHom R q) = 0 := by
      rw [← h, mul_zero]
    rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      one_mul] at hmul
    exact invLaurentAlgHom_injective (hmul.trans (map_zero _).symm)
  exact ⟨hp, hq⟩

private lemma exists_T_pow_mul_eq_toLaurent (f : R[T;T⁻¹]) :
    ∃ (k : ℕ) (p : R[X]), LaurentPolynomial.T (k : ℤ) * f = Polynomial.toLaurent p := by
  obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, h⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : R[X])) f
  refine ⟨k, p, ?_⟩
  rw [mul_comm, ← Polynomial.toLaurent_X_pow]
  exact h

private lemma exists_T_neg_pow_mul_eq_invLaurent (f : R[T;T⁻¹]) :
    ∃ (k : ℕ) (q : R[X]), LaurentPolynomial.T (-(k : ℤ)) * f = invLaurentAlgHom R q := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨k₁, q₁, hq₁⟩ := h₁
    obtain ⟨k₂, q₂, hq₂⟩ := h₂
    let k := max k₁ k₂
    refine ⟨k, Polynomial.X ^ (k - k₁) * q₁ + Polynomial.X ^ (k - k₂) * q₂, ?_⟩
    rw [mul_add, map_add, map_mul, map_mul, invLaurentAlgHom_X_pow, invLaurentAlgHom_X_pow,
      ← hq₁, ← hq₂, ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]
    have h1 : -((k - k₁ : ℕ) : ℤ) + -(k₁ : ℤ) = -(k : ℤ) := by omega
    have h2 : -((k - k₂ : ℕ) : ℤ) + -(k₂ : ℤ) = -(k : ℤ) := by omega
    rw [h1, h2]
  | C_mul_T n r =>
    let k : ℕ := n.toNat
    let j : ℕ := ((k : ℤ) - n).toNat
    refine ⟨k, Polynomial.C r * Polynomial.X ^ j, ?_⟩
    rw [map_mul, invLaurentAlgHom_C, invLaurentAlgHom_X_pow, mul_left_comm,
      ← LaurentPolynomial.T_add]
    congr 2
    omega

/-- **Elementary cokernel finiteness for a Laurent gluing datum** (requires no Noetherian
assumption on `R`): if `M₀` is finitely generated over `R[X]`, `r₀ : M₀ → M₀₁` is
`toLaurent`-semilinear with `T^k`-clearing surjectivity, and `r₁ : M₁ → M₀₁` is
`invLaurent`-semilinear with `T^{-k}`-clearing surjectivity, then `M₀₁ ⧸ range (r₀ - r₁)` is a
finitely generated `R`-module. -/
private theorem moduleFinite_coker_of_laurentGlue
    {M₀ M₁ M₀₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₀₁]
    [Module R M₀] [Module R M₁] [Module R M₀₁]
    [Module R[X] M₀] [Module.Finite R[X] M₀]
    [Module R[X] M₁]
    [Module R[T;T⁻¹] M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]
    (r₀ : M₀ →ₗ[R] M₀₁) (r₁ : M₁ →ₗ[R] M₀₁)
    (hr₀_smul : ∀ (p : R[X]) (m : M₀), r₀ (p • m) = Polynomial.toLaurent p • r₀ m)
    (hr₁_smul : ∀ (q : R[X]) (m : M₁), r₁ (q • m) = invLaurentAlgHom R q • r₁ m)
    (hr₀_surj : ∀ y : M₀₁, ∃ (k : ℕ) (m : M₀), (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) • y = r₀ m)
    (hr₁_surj : ∀ y : M₀₁,
      ∃ (k : ℕ) (m : M₁), (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • y = r₁ m) :
    Module.Finite R (M₀₁ ⧸ LinearMap.range
      (r₀.comp (LinearMap.fst R M₀ M₁) - r₁.comp (LinearMap.snd R M₀ M₁))) := by
  classical
  let d : M₀ × M₁ →ₗ[R] M₀₁ :=
    r₀.comp (LinearMap.fst R M₀ M₁) - r₁.comp (LinearMap.snd R M₀ M₁)
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := R[X]) (M := M₀))
  have hclear : ∀ a : M₀, ∃ (k : ℕ) (c : M₁),
      (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • r₀ a = r₁ c :=
    fun a ↦ hr₁_surj (r₀ a)
  choose k_of c_of hk_of using hclear
  let N : ℕ := S.sup k_of + 1
  have hclearN : ∀ a ∈ S, ∃ c : M₁,
      (LaurentPolynomial.T (-(N : ℤ)) : R[T;T⁻¹]) • r₀ a = r₁ c := fun a ha ↦ by
    have hle : k_of a ≤ N := Nat.le_trans (Finset.le_sup ha) (Nat.le_succ _)
    refine ⟨((Polynomial.X : R[X]) ^ (N - k_of a)) • c_of a, ?_⟩
    rw [hr₁_smul, invLaurentAlgHom_X_pow, ← hk_of a, smul_smul, ← LaurentPolynomial.T_add]
    congr 2
    omega
  choose cN hcN using hclearN
  let G : Finset (M₀₁ ⧸ LinearMap.range d) :=
    (S ×ˢ Finset.range N).image fun p ↦
      Submodule.Quotient.mk ((LaurentPolynomial.T (-(p.2 : ℤ)) : R[T;T⁻¹]) • r₀ p.1)
  have hmem_monom : ∀ (a : M₀) (ha : a ∈ S) (n : ℤ) (r : R),
      Submodule.Quotient.mk (p := LinearMap.range d)
        ((LaurentPolynomial.C r * LaurentPolynomial.T n) • r₀ a) ∈
          Submodule.span R (G : Set (M₀₁ ⧸ LinearMap.range d)) := by
    intro a ha n r
    by_cases hn0 : 0 ≤ n
    · have hzero : Submodule.Quotient.mk (p := LinearMap.range d)
          ((LaurentPolynomial.C r * LaurentPolynomial.T n) • r₀ a) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨((Polynomial.C r * Polynomial.X ^ n.toNat) • a, 0), ?_⟩
        change r₀ ((Polynomial.C r * Polynomial.X ^ n.toNat) • a) - r₁ 0 = _
        rw [map_zero, sub_zero, hr₀_smul, Polynomial.toLaurent_C_mul_X_pow,
          Int.toNat_of_nonneg hn0]
      rw [hzero]
      exact zero_mem _
    · by_cases hnN : -(N : ℤ) < n
      · let m : ℕ := (-n).toNat
        have hmN : m < N := by omega
        have hmn : -(m : ℤ) = n := by omega
        have hsmul : (LaurentPolynomial.C r * LaurentPolynomial.T n) • r₀ a =
            r • ((LaurentPolynomial.T (-(m : ℤ)) : R[T;T⁻¹]) • r₀ a) := by
          rw [hmn, mul_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
        rw [hsmul, Submodule.Quotient.mk_smul]
        refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(a, m), Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr hmN⟩, rfl⟩)
      · let j : ℕ := (-(N : ℤ) - n).toNat
        have hjn : -(j : ℤ) + -(N : ℤ) = n := by omega
        have hzero : Submodule.Quotient.mk (p := LinearMap.range d)
            ((LaurentPolynomial.C r * LaurentPolynomial.T n) • r₀ a) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨(0, -((Polynomial.C r * Polynomial.X ^ j) • cN a ha)), ?_⟩
          change r₀ 0 - r₁ (-((Polynomial.C r * Polynomial.X ^ j) • cN a ha)) = _
          rw [map_zero, map_neg, zero_sub, neg_neg, hr₁_smul, map_mul, invLaurentAlgHom_C,
            invLaurentAlgHom_X_pow, ← hcN a ha, smul_smul, mul_assoc, ← LaurentPolynomial.T_add,
            hjn]
        rw [hzero]
        exact zero_mem _
  have hmem_laurent : ∀ (a : M₀) (ha : a ∈ S) (f : R[T;T⁻¹]),
      Submodule.Quotient.mk (p := LinearMap.range d) (f • r₀ a) ∈
        Submodule.span R (G : Set (M₀₁ ⧸ LinearMap.range d)) := by
    intro a ha f
    induction f using LaurentPolynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      rw [add_smul, Submodule.Quotient.mk_add]
      exact add_mem h₁ h₂
    | C_mul_T n r => exact hmem_monom a ha n r
  have hmem_all : ∀ (x : M₀) (f : R[T;T⁻¹]),
      Submodule.Quotient.mk (p := LinearMap.range d) (f • r₀ x) ∈
        Submodule.span R (G : Set (M₀₁ ⧸ LinearMap.range d)) := by
    intro x
    have hx : x ∈ Submodule.span R[X] (S : Set M₀) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ ↦
        ∀ f : R[T;T⁻¹], Submodule.Quotient.mk (p := LinearMap.range d) (f • r₀ x) ∈
          Submodule.span R (G : Set (M₀₁ ⧸ LinearMap.range d)))
      (fun a ha f ↦ hmem_laurent a ha f)
      (fun f ↦ by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ f ↦ by
        rw [map_add, smul_add, Submodule.Quotient.mk_add]
        exact add_mem (hx₁ f) (hx₂ f))
      (fun p x _ hx f ↦ by
        rw [hr₀_smul, smul_smul]
        exact hx (f * Polynomial.toLaurent p))
      hx
  refine Module.Finite.of_fg_top ⟨G, eq_top_iff.mpr fun q _ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨k, m, hkm⟩ := hr₀_surj y
  have hy : y = (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • r₀ m := by
    rw [← hkm, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul]
  rw [hy]
  exact hmem_all m (LaurentPolynomial.T (-(k : ℤ)))

/-- **Elementary kernel finiteness for a Laurent gluing datum** over any Noetherian ring `R`:
building a `t^{-N}`-twisted finite free cover whose gluing map is injective embeds `ker (r₀ - r₁)`
into the cokernel of the induced Laurent gluing datum on the Noetherian kernels, which is finite
by `moduleFinite_coker_of_laurentGlue`. -/
private theorem moduleFinite_ker_of_laurentGlue [IsNoetherianRing R]
    {M₀ M₁ M₀₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₀₁]
    [Module R M₀] [Module R M₁] [Module R M₀₁]
    [Module R[X] M₀] [IsScalarTower R R[X] M₀] [Module.Finite R[X] M₀]
    [Module R[X] M₁] [IsScalarTower R R[X] M₁] [Module.Finite R[X] M₁]
    [Module R[T;T⁻¹] M₀₁]
    (r₀ : M₀ →ₗ[R] M₀₁) (r₁ : M₁ →ₗ[R] M₀₁)
    (hr₀_smul : ∀ (p : R[X]) (m : M₀), r₀ (p • m) = Polynomial.toLaurent p • r₀ m)
    (hr₁_smul : ∀ (q : R[X]) (m : M₁), r₁ (q • m) = invLaurentAlgHom R q • r₁ m)
    (hr₀_surj : ∀ y : M₀₁, ∃ (k : ℕ) (m : M₀), (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) • y = r₀ m)
    (hr₁_surj : ∀ y : M₀₁,
      ∃ (k : ℕ) (m : M₁), (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • y = r₁ m)
    (hr₀_ker : ∀ m : M₀, r₀ m = 0 → ∃ k : ℕ, (Polynomial.X : R[X]) ^ k • m = 0)
    (hr₁_ker : ∀ m : M₁, r₁ m = 0 → ∃ k : ℕ, (Polynomial.X : R[X]) ^ k • m = 0) :
    Module.Finite R (LinearMap.ker
      (r₀.comp (LinearMap.fst R M₀ M₁) - r₁.comp (LinearMap.snd R M₀ M₁))) := by
  classical
  let d : M₀ × M₁ →ₗ[R] M₀₁ :=
    r₀.comp (LinearMap.fst R M₀ M₁) - r₁.comp (LinearMap.snd R M₀ M₁)
  obtain ⟨S₀, hS₀⟩ := Module.Finite.fg_top (R := R[X]) (M := M₀)
  obtain ⟨S₁, hS₁⟩ := Module.Finite.fg_top (R := R[X]) (M := M₁)
  choose k₀ c₀ hk₀ using fun a : S₀ ↦ hr₁_surj (r₀ a.1)
  choose k₁ d₁ hk₁ using fun b : S₁ ↦ hr₀_surj (r₁ b.1)
  let N : ℕ := max (Finset.univ.sup k₀) (Finset.univ.sup k₁) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  let cN : S₀ → M₁ := fun a ↦ ((Polynomial.X : R[X]) ^ (N - k₀ a)) • c₀ a
  let dN : S₁ → M₀ := fun b ↦ ((Polynomial.X : R[X]) ^ (N - k₁ b)) • d₁ b
  have hcN : ∀ a : S₀, (LaurentPolynomial.T (-(N : ℤ)) : R[T;T⁻¹]) • r₀ a.1 = r₁ (cN a) :=
    fun a ↦ by
      have hle : k₀ a ≤ N :=
        le_trans (le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_left _ _)) (Nat.le_succ _)
      dsimp only [cN]
      rw [hr₁_smul, invLaurentAlgHom_X_pow, ← hk₀ a, smul_smul, ← LaurentPolynomial.T_add]
      congr 2
      omega
  have hdN : ∀ b : S₁, (LaurentPolynomial.T (-(N : ℤ)) : R[T;T⁻¹]) • r₀ (dN b) = r₁ b.1 :=
    fun b ↦ by
      have hle : k₁ b ≤ N :=
        le_trans (le_trans (Finset.le_sup (Finset.mem_univ b)) (le_max_right _ _)) (Nat.le_succ _)
      dsimp only [dN]
      rw [hr₀_smul, Polynomial.toLaurent_X_pow, ← hk₁ b, smul_smul, smul_smul,
        ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      have hzero : -(N : ℤ) + ((N - k₁ b : ℕ) : ℤ) + (k₁ b : ℤ) = 0 := by omega
      rw [hzero, LaurentPolynomial.T_zero, one_smul]
  let κ : Type u := S₀ ⊕ S₁
  let g₀ : κ → M₀ := Sum.elim (fun a ↦ a.1) dN
  let g₁ : κ → M₁ := Sum.elim cN (fun b ↦ b.1)
  have hcompat : ∀ i : κ,
      (LaurentPolynomial.T (-(N : ℤ)) : R[T;T⁻¹]) • r₀ (g₀ i) = r₁ (g₁ i) := by
    rintro (a | b)
    · exact hcN a
    · exact hdN b
  let π₀ : (κ → R[X]) →ₗ[R[X]] M₀ :=
    { toFun := fun p ↦ ∑ i : κ, p i • g₀ i
      map_add' := fun p₁ p₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f p ↦ by simp [Finset.smul_sum, smul_smul] }
  let π₁ : (κ → R[X]) →ₗ[R[X]] M₁ :=
    { toFun := fun q ↦ ∑ i : κ, q i • g₁ i
      map_add' := fun q₁ q₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f q ↦ by simp [Finset.smul_sum, smul_smul] }
  let π₀₁ : (κ → R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] M₀₁ :=
    { toFun := fun w ↦ ∑ i : κ, w i • r₀ (g₀ i)
      map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f w ↦ by simp [Finset.smul_sum, smul_smul] }
  have hπ₀_surj : Function.Surjective π₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS₀, Submodule.span_le]
    intro a ha
    refine ⟨Pi.single (Sum.inl ⟨a, ha⟩) 1, ?_⟩
    simp [π₀, g₀]
  have hπ₁_surj : Function.Surjective π₁ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS₁, Submodule.span_le]
    intro b hb
    refine ⟨Pi.single (Sum.inr ⟨b, hb⟩) 1, ?_⟩
    simp [π₁, g₁]
  let ρ₀ : (κ → R[X]) →ₗ[R] (κ → R[T;T⁻¹]) :=
    { toFun := fun p i ↦ Polynomial.toLaurent (p i)
      map_add' := fun p₁ p₂ ↦ funext fun i ↦ map_add Polynomial.toLaurent (p₁ i) (p₂ i)
      map_smul' := fun r p ↦ funext fun i ↦ by
        change Polynomial.toLaurent (r • p i) = r • Polynomial.toLaurent (p i)
        rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.toLaurent_C,
          LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def] }
  let ρ₁ : (κ → R[X]) →ₗ[R] (κ → R[T;T⁻¹]) :=
    { toFun := fun q i ↦ LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q i)
      map_add' := fun q₁ q₂ ↦ funext fun i ↦ by
        change LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q₁ i + q₂ i) =
          LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q₁ i) +
            LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q₂ i)
        rw [map_add, mul_add]
      map_smul' := fun r q ↦ funext fun i ↦ by
        change LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (r • q i) =
          r • (LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q i))
        rw [_root_.map_smul, mul_smul_comm] }
  have hρ₀_comm : ∀ p : κ → R[X], π₀₁ (ρ₀ p) = r₀ (π₀ p) := fun p ↦ by
    simp only [π₀₁, π₀, ρ₀, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (hr₀_smul (p i) (g₀ i)).symm
  have hρ₁_comm : ∀ q : κ → R[X], π₀₁ (ρ₁ q) = r₁ (π₁ q) := fun q ↦ by
    simp only [π₀₁, π₁, ρ₁, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, mul_smul, hcompat i, ← hr₁_smul]
  let K₀ : Submodule R[X] (κ → R[X]) := LinearMap.ker π₀
  let K₁ : Submodule R[X] (κ → R[X]) := LinearMap.ker π₁
  let K₀₁ : Submodule R[T;T⁻¹] (κ → R[T;T⁻¹]) := LinearMap.ker π₀₁
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  have : IsNoetherian R[X] (κ → R[X]) := isNoetherian_of_isNoetherianRing_of_finite R[X] _
  have : Module.Finite R[X] K₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K₀)
  let rK₀ : K₀ →ₗ[R] K₀₁ :=
    { toFun := fun p ↦ ⟨ρ₀ p.1, by
        change π₀₁ (ρ₀ p.1) = 0
        rw [hρ₀_comm, LinearMap.mem_ker.mp p.2, map_zero]⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext (map_add ρ₀ p₁.1 p₂.1)
      map_smul' := fun r p ↦ Subtype.ext (_root_.map_smul ρ₀ r p.1) }
  let rK₁ : K₁ →ₗ[R] K₀₁ :=
    { toFun := fun q ↦ ⟨ρ₁ q.1, by
        change π₀₁ (ρ₁ q.1) = 0
        rw [hρ₁_comm, LinearMap.mem_ker.mp q.2, map_zero]⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (map_add ρ₁ q₁.1 q₂.1)
      map_smul' := fun r q ↦ Subtype.ext (_root_.map_smul ρ₁ r q.1) }
  have hrK₀_smul : ∀ (f : R[X]) (p : K₀), rK₀ (f • p) = Polynomial.toLaurent f • rK₀ p := by
    intro f p
    apply Subtype.ext
    funext i
    exact map_mul Polynomial.toLaurent f (p.1 i)
  have hrK₁_smul : ∀ (f : R[X]) (q : K₁), rK₁ (f • q) = invLaurentAlgHom R f • rK₁ q := by
    intro f q
    apply Subtype.ext
    funext i
    change LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (f * q.1 i) =
      invLaurentAlgHom R f * (LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q.1 i))
    rw [map_mul]
    ring
  have hrK₀_surj : ∀ w : K₀₁,
      ∃ (k : ℕ) (p : K₀), (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) • w = rK₀ p := by
    intro w
    choose ki pi hpi using fun i : κ ↦ exists_T_pow_mul_eq_toLaurent (w.1 i)
    let k₁ : ℕ := Finset.univ.sup ki
    let p : κ → R[X] := fun i ↦ Polynomial.X ^ (k₁ - ki i) * pi i
    have hp : ρ₀ p = (LaurentPolynomial.T (k₁ : ℤ) : R[T;T⁻¹]) • w.1 := by
      funext i
      have hle : ki i ≤ k₁ := Finset.le_sup (Finset.mem_univ i)
      change Polynomial.toLaurent (Polynomial.X ^ (k₁ - ki i) * pi i) =
        LaurentPolynomial.T (k₁ : ℤ) * w.1 i
      rw [map_mul, Polynomial.toLaurent_X_pow, ← hpi i, ← mul_assoc, ← LaurentPolynomial.T_add]
      congr 2
      omega
    have hr0 : r₀ (π₀ p) = 0 := by
      rw [← hρ₀_comm, hp, _root_.map_smul, LinearMap.mem_ker.mp w.2, smul_zero]
    obtain ⟨k₂, hk₂⟩ := hr₀_ker (π₀ p) hr0
    refine ⟨k₂ + k₁, ⟨(Polynomial.X : R[X]) ^ k₂ • p, by
      change π₀ ((Polynomial.X : R[X]) ^ k₂ • p) = 0
      rw [_root_.map_smul, hk₂]⟩, ?_⟩
    apply Subtype.ext
    funext i
    change LaurentPolynomial.T ((k₂ + k₁ : ℕ) : ℤ) * w.1 i =
      Polynomial.toLaurent (Polynomial.X ^ k₂ * p i)
    rw [map_mul, Polynomial.toLaurent_X_pow]
    have hpi' : Polynomial.toLaurent (p i) = LaurentPolynomial.T (k₁ : ℤ) * w.1 i :=
      congrFun hp i
    rw [hpi', ← mul_assoc, ← LaurentPolynomial.T_add, Nat.cast_add (R := ℤ) k₂ k₁]
  have hrK₁_surj : ∀ w : K₀₁,
      ∃ (k : ℕ) (q : K₁), (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • w = rK₁ q := by
    intro w
    choose ki qi hqi using fun i : κ ↦
      exists_T_neg_pow_mul_eq_invLaurent (LaurentPolynomial.T (N : ℤ) * w.1 i)
    let k₁ : ℕ := Finset.univ.sup ki
    let q : κ → R[X] := fun i ↦ Polynomial.X ^ (k₁ - ki i) * qi i
    have hq : ρ₁ q = (LaurentPolynomial.T (-(k₁ : ℤ)) : R[T;T⁻¹]) • w.1 := by
      funext i
      have hle : ki i ≤ k₁ := Finset.le_sup (Finset.mem_univ i)
      change LaurentPolynomial.T (-(N : ℤ)) *
          invLaurentAlgHom R (Polynomial.X ^ (k₁ - ki i) * qi i) =
        LaurentPolynomial.T (-(k₁ : ℤ)) * w.1 i
      rw [map_mul, invLaurentAlgHom_X_pow, ← hqi i, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 2
      omega
    have hr1 : r₁ (π₁ q) = 0 := by
      rw [← hρ₁_comm, hq, _root_.map_smul, LinearMap.mem_ker.mp w.2, smul_zero]
    obtain ⟨k₂, hk₂⟩ := hr₁_ker (π₁ q) hr1
    refine ⟨k₂ + k₁, ⟨(Polynomial.X : R[X]) ^ k₂ • q, by
      change π₁ ((Polynomial.X : R[X]) ^ k₂ • q) = 0
      rw [_root_.map_smul, hk₂]⟩, ?_⟩
    apply Subtype.ext
    funext i
    change LaurentPolynomial.T (-((k₂ + k₁ : ℕ) : ℤ)) * w.1 i =
      LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (Polynomial.X ^ k₂ * q i)
    rw [map_mul, invLaurentAlgHom_X_pow, mul_left_comm]
    have hqi' : LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (q i) =
        LaurentPolynomial.T (-(k₁ : ℤ)) * w.1 i := congrFun hq i
    rw [hqi', ← mul_assoc, ← LaurentPolynomial.T_add]
    congr 2
    omega
  let dK : K₀ × K₁ →ₗ[R] K₀₁ :=
    rK₀.comp (LinearMap.fst R K₀ K₁) - rK₁.comp (LinearMap.snd R K₀ K₁)
  have hfin_coker : Module.Finite R (K₀₁ ⧸ LinearMap.range dK) :=
    moduleFinite_coker_of_laurentGlue rK₀ rK₁ hrK₀_smul hrK₁_smul hrK₀_surj hrK₁_surj
  have hδ_welldef : ∀ {u : LinearMap.ker d} {p₁ p₂ q₁ q₂ : κ → R[X]}
      (hp₁ : π₀ p₁ = u.1.1) (hq₁ : π₁ q₁ = u.1.2)
      (hp₂ : π₀ p₂ = u.1.1) (hq₂ : π₁ q₂ = u.1.2),
      Submodule.Quotient.mk (p := LinearMap.range dK)
          ⟨ρ₀ p₁ - ρ₁ q₁, by
            change π₀₁ (ρ₀ p₁ - ρ₁ q₁) = 0
            rw [map_sub, hρ₀_comm, hρ₁_comm, hp₁, hq₁]
            exact LinearMap.mem_ker.mp u.2⟩ =
        Submodule.Quotient.mk (p := LinearMap.range dK)
          ⟨ρ₀ p₂ - ρ₁ q₂, by
            change π₀₁ (ρ₀ p₂ - ρ₁ q₂) = 0
            rw [map_sub, hρ₀_comm, hρ₁_comm, hp₂, hq₂]
            exact LinearMap.mem_ker.mp u.2⟩ := by
    intro u p₁ p₂ q₁ q₂ hp₁ hq₁ hp₂ hq₂
    rw [Submodule.Quotient.eq]
    refine ⟨(⟨p₁ - p₂, by change π₀ (p₁ - p₂) = 0; rw [map_sub, hp₁, hp₂, sub_self]⟩,
      ⟨q₁ - q₂, by change π₁ (q₁ - q₂) = 0; rw [map_sub, hq₁, hq₂, sub_self]⟩), ?_⟩
    apply Subtype.ext
    change ρ₀ (p₁ - p₂) - ρ₁ (q₁ - q₂) = (ρ₀ p₁ - ρ₁ q₁) - (ρ₀ p₂ - ρ₁ q₂)
    rw [map_sub, map_sub]
    abel
  choose lift₀ hlift₀ using hπ₀_surj
  choose lift₁ hlift₁ using hπ₁_surj
  let δ : LinearMap.ker d →ₗ[R] (K₀₁ ⧸ LinearMap.range dK) :=
    { toFun := fun u ↦ Submodule.Quotient.mk ⟨ρ₀ (lift₀ u.1.1) - ρ₁ (lift₁ u.1.2), by
        change π₀₁ (ρ₀ (lift₀ u.1.1) - ρ₁ (lift₁ u.1.2)) = 0
        rw [map_sub, hρ₀_comm, hρ₁_comm, hlift₀, hlift₁]
        exact LinearMap.mem_ker.mp u.2⟩
      map_add' := fun u v ↦ by
        have hadd := hδ_welldef (u := u + v)
          (hlift₀ (u.1.1 + v.1.1)) (hlift₁ (u.1.2 + v.1.2))
          (by
            change π₀ (lift₀ u.1.1 + lift₀ v.1.1) = u.1.1 + v.1.1
            rw [map_add, hlift₀, hlift₀])
          (by
            change π₁ (lift₁ u.1.2 + lift₁ v.1.2) = u.1.2 + v.1.2
            rw [map_add, hlift₁, hlift₁])
        refine hadd.trans ?_
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        change ρ₀ (lift₀ u.1.1 + lift₀ v.1.1) - ρ₁ (lift₁ u.1.2 + lift₁ v.1.2) =
          (ρ₀ (lift₀ u.1.1) - ρ₁ (lift₁ u.1.2)) + (ρ₀ (lift₀ v.1.1) - ρ₁ (lift₁ v.1.2))
        rw [map_add, map_add]
        abel
      map_smul' := fun r u ↦ by
        have hsmul := hδ_welldef (u := r • u)
          (hlift₀ (r • u.1.1)) (hlift₁ (r • u.1.2))
          (by
            change π₀ (r • lift₀ u.1.1) = r • u.1.1
            rw [← algebraMap_smul R[X] r (lift₀ u.1.1), _root_.map_smul, algebraMap_smul, hlift₀])
          (by
            change π₁ (r • lift₁ u.1.2) = r • u.1.2
            rw [← algebraMap_smul R[X] r (lift₁ u.1.2), _root_.map_smul, algebraMap_smul, hlift₁])
        refine hsmul.trans ?_
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        change ρ₀ (r • lift₀ u.1.1) - ρ₁ (r • lift₁ u.1.2) =
          r • (ρ₀ (lift₀ u.1.1) - ρ₁ (lift₁ u.1.2))
        rw [_root_.map_smul, _root_.map_smul, smul_sub] }
  have hδ_inj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    change Submodule.Quotient.mk (p := LinearMap.range dK) _ = 0 at hu
    rw [Submodule.Quotient.mk_eq_zero] at hu
    obtain ⟨⟨k₀', k₁'⟩, hk⟩ := hu
    have heq : ∀ i : κ,
        Polynomial.toLaurent (lift₀ u.1.1 i - k₀'.1 i) =
          LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (lift₁ u.1.2 i - k₁'.1 i) := by
      intro i
      have hi := congrFun (congrArg Subtype.val hk) i
      change Polynomial.toLaurent (k₀'.1 i) -
          LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (k₁'.1 i) =
        Polynomial.toLaurent (lift₀ u.1.1 i) -
          LaurentPolynomial.T (-(N : ℤ)) * invLaurentAlgHom R (lift₁ u.1.2 i) at hi
      rw [map_sub, map_sub, mul_sub]
      linear_combination -hi
    have hp0 : lift₀ u.1.1 = k₀'.1 := by
      funext i
      exact sub_eq_zero.mp (eq_zero_of_toLaurent_eq_T_neg_mul_invLaurent hN (heq i)).1
    have hq0 : lift₁ u.1.2 = k₁'.1 := by
      funext i
      exact sub_eq_zero.mp (eq_zero_of_toLaurent_eq_T_neg_mul_invLaurent hN (heq i)).2
    apply Subtype.ext
    apply Prod.ext
    · rw [← hlift₀ u.1.1, hp0]
      exact LinearMap.mem_ker.mp k₀'.2
    · rw [← hlift₁ u.1.2, hq0]
      exact LinearMap.mem_ker.mp k₁'.2
  have : IsNoetherian R (K₀₁ ⧸ LinearMap.range dK) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  have : Module.Finite R (LinearMap.range δ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range δ))
  exact Module.Finite.equiv (LinearEquiv.ofInjective δ hδ_inj).symm

end LaurentGlue

/-! ### 2. Under standard Lean axioms, cohomology finiteness on `ℙ¹_R` -/

section ProjectiveLineFiniteness

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The `i`-th standard affine chart `D₊(Xᵢ)` of `ℙ¹_R`, presented as `awayι R i ''ᵁ ⊤`. -/
private abbrev projLineChart (i : Fin 2) : (projectiveLine R).Opens :=
  projectiveLine.awayι R i ''ᵁ ⊤

/-- The polynomial coordinate `X` on the `i`-th chart `D₊(Xᵢ)` of `ℙ¹_R`. -/
private def projLineChartCoord (i : Fin 2) : Γ(projectiveLine R, projLineChart R i) :=
  (projectiveLine.chartSectionsEquiv R i).symm Polynomial.X

private lemma projLineChart_sup_eq_top :
    projLineChart R 0 ⊔ projLineChart R 1 = ⊤ := by
  rw [projLineChart, projLineChart, projectiveLine.image_awayι_top,
    projectiveLine.image_awayι_top]
  exact projectiveLine.basicOpen_coord_sup_eq_top R

private lemma projLineChartCoord_eq_awayToSection (i : Fin 2) :
    projLineChartCoord R i =
      (projectiveLine R).presheaf.map (eqToHom (projectiveLine.image_awayι_top R i)).op
        (Proj.awayToSection 𝒜 (projectiveLine.coord R i)
          (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R i) 1
            (projectiveLine.coord R i.rev) (by simpa using projectiveLine.coord_mem R i.rev))) := by
  apply (projectiveLine.chartSectionsEquiv R i).injective
  rw [projLineChartCoord, RingEquiv.apply_symm_apply,
    projectiveLine.chartSectionsEquiv_awayToSection, projectiveLine.awayEquivPolynomial_mk,
    projectiveLine.dehomogenize_coord_rev]

private lemma basicOpen_projLineChartCoord (i : Fin 2) :
    (projectiveLine R).basicOpen (projLineChartCoord R i) =
      projLineChart R i ⊓ projLineChart R i.rev := by
  have hrange : (projectiveLine.polynomialChartι R i).opensRange = projLineChart R i := by
    rw [projectiveLine.opensRange_polynomialChartι, projLineChart, projectiveLine.image_awayι_top]
  let ePoly : CommRingCat.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord R i)) ≅
      CommRingCat.of R[X] :=
    (projectiveLine.awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso
  have hpre_away : projectiveLine.awayι R i ⁻¹ᵁ
      (projectiveLine R).basicOpen (projLineChartCoord R i) =
      PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso _).hom
        (((projectiveLine.awayι R i).appIso ⊤).hom (projLineChartCoord R i))) := by
    rw [Scheme.Hom.preimage_basicOpen, ← AlgebraicGeometry.basicOpen_eq_of_affine']
    have hle : (⊤ : (Spec (.of (HomogeneousLocalization.Away 𝒜
        (projectiveLine.coord R i)))).Opens) ≤
        projectiveLine.awayι R i ⁻¹ᵁ projLineChart R i :=
      (Scheme.Hom.preimage_image_eq (projectiveLine.awayι R i) ⊤).ge
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res,
      top_inf_eq]
  have hpre : projectiveLine.polynomialChartι R i ⁻¹ᵁ
      (projectiveLine R).basicOpen (projLineChartCoord R i) =
      PrimeSpectrum.basicOpen (Polynomial.X : R[X]) := by
    rw [projectiveLine.polynomialChartι_def, Scheme.Hom.comp_preimage, hpre_away,
      SpecMap_preimage_basicOpen]
    congr 1
    change projectiveLine.awayEquivPolynomial R i ((Scheme.ΓSpecIso _).hom
      (((projectiveLine.awayι R i).appIso ⊤).hom (projLineChartCoord R i))) = Polynomial.X
    rw [← projectiveLine.chartSectionsEquiv_apply, projLineChartCoord, RingEquiv.apply_symm_apply]
  refine Opens.ext ?_
  ext p
  by_cases hp : p ∈ projLineChart R i
  · have hp' : p ∈ (projectiveLine.polynomialChartι R i).opensRange := hrange.symm ▸ hp
    obtain ⟨q, rfl⟩ := hp'
    change projectiveLine.polynomialChartι R i q ∈
        (projectiveLine R).basicOpen (projLineChartCoord R i) ↔
      projectiveLine.polynomialChartι R i q ∈ projLineChart R i ⊓ projLineChart R i.rev
    rw [Opens.mem_inf, and_iff_right hp, ← Scheme.Hom.mem_preimage, hpre,
      ← projectiveLine.polynomialChartι_preimage_basicOpen_rev R i, Scheme.Hom.mem_preimage,
      projLineChart, projectiveLine.image_awayι_top]
  · refine ⟨fun h ↦ absurd ((projectiveLine R).basicOpen_le _ h) hp,
      fun h ↦ absurd h.1 hp⟩

private lemma basicOpen_projLineChartCoord_zero :
    (projectiveLine R).basicOpen (projLineChartCoord R 0) =
      projLineChart R 0 ⊓ projLineChart R 1 := by
  have h := basicOpen_projLineChartCoord R 0
  rw [show (0 : Fin 2).rev = 1 from rfl] at h
  exact h

private lemma basicOpen_projLineChartCoord_one :
    (projectiveLine R).basicOpen (projLineChartCoord R 1) =
      projLineChart R 0 ⊓ projLineChart R 1 := by
  have h := basicOpen_projLineChartCoord R 1
  rw [show (1 : Fin 2).rev = 0 from rfl, inf_comm] at h
  exact h

private lemma isAffineOpen_projLineChart_inf :
    IsAffineOpen (projLineChart R 0 ⊓ projLineChart R 1) := by
  rw [← basicOpen_projLineChartCoord_zero R]
  exact (projectiveLine.isAffineOpen_image_awayι_top R 0).basicOpen (projLineChartCoord R 0)

private lemma res_projLineChartCoord_mul_eq_one :
    (projectiveLine R).presheaf.map (homOfLE (inf_le_left :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op (projLineChartCoord R 0) *
      (projectiveLine R).presheaf.map (homOfLE (inf_le_right :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op (projLineChartCoord R 1) =
      1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have h0 : x.1 ∈ Proj.basicOpen 𝒜 (projectiveLine.coord R 0) :=
    (projectiveLine.image_awayι_top R 0) ▸ x.2.1
  have h1 : x.1 ∈ Proj.basicOpen 𝒜 (projectiveLine.coord R 1) :=
    (projectiveLine.image_awayι_top R 1) ▸ x.2.2
  have hv (i : Fin 2) (hi : x.1 ∈ Proj.basicOpen 𝒜 (projectiveLine.coord R i)) :
      (((projectiveLine R).presheaf.map (homOfLE (by
          fin_cases i
          · exact inf_le_left
          · exact inf_le_right :
            projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R i)).op
          (projLineChartCoord R i)).1 x).val =
        Localization.mk (projectiveLine.coord R i.rev)
          ⟨projectiveLine.coord R i, hi⟩ := by
    rw [projLineChartCoord_eq_awayToSection R i]
    change (((Proj.awayToSection 𝒜 (projectiveLine.coord R i)
        (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R i) 1
          (projectiveLine.coord R i.rev)
          (by simpa using projectiveLine.coord_mem R i.rev))).1 ⟨x.1, hi⟩).val) = _
    erw [ProjectiveSpectrum.Proj.awayToSection_apply]
    simp only [Fin.isValue, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
    rfl
  have hmul_val :
      ((((projectiveLine R).presheaf.map (homOfLE inf_le_left).op (projLineChartCoord R 0) *
          (projectiveLine R).presheaf.map (homOfLE inf_le_right).op (projLineChartCoord R 1)).1
          x).val) =
        (((projectiveLine R).presheaf.map (homOfLE inf_le_left).op
            (projLineChartCoord R 0)).1 x).val *
          (((projectiveLine R).presheaf.map (homOfLE inf_le_right).op
            (projLineChartCoord R 1)).1 x).val :=
    HomogeneousLocalization.val_mul _ _
  rw [hmul_val, hv 0 h0, hv 1 h1, Localization.mk_mul, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  have hcomm : projectiveLine.coord R 1 * projectiveLine.coord R 0 =
      projectiveLine.coord R 0 * projectiveLine.coord R 1 := mul_comm _ _
  rw [hcomm, show ((1 : Γ(projectiveLine R, projLineChart R 0 ⊓ projLineChart R 1)).1 x).val = 1
    from HomogeneousLocalization.val_one]
  have : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  exact Localization.mk_self
    ((⟨projectiveLine.coord R 0, h0⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
      ⟨projectiveLine.coord R 1, h1⟩)

/-- Ring isomorphism `Γ(ℙ¹_R, U₀ ⊓ U₁) ≃+* R[T;T⁻¹]` identifying `res₀` with `toLaurent ∘ e₀`
and `res₁` with `invLaurentAlgHom R ∘ e₁`. -/
private def projLineOverlapEquiv :
    Γ(projectiveLine R, projLineChart R 0 ⊓ projLineChart R 1) ≃+* R[T;T⁻¹] := by
  have heq := basicOpen_projLineChartCoord_zero R
  let eIso : Γ(projectiveLine R, projLineChart R 0 ⊓ projLineChart R 1) ≃+*
      Γ(projectiveLine R, (projectiveLine R).basicOpen (projLineChartCoord R 0)) :=
    ((projectiveLine R).presheaf.mapIso (eqToIso heq).op).commRingCatIsoToRingEquiv
  have hloc := (projectiveLine.isAffineOpen_image_awayι_top R 0).isLocalization_basicOpen
    (projLineChartCoord R 0)
  have hM : Submonoid.map (projectiveLine.chartSectionsEquiv R 0).toRingHom.toMonoidHom
      (Submonoid.powers (projLineChartCoord R 0)) = Submonoid.powers (Polynomial.X : R[X]) := by
    rw [Submonoid.map_powers]
    change Submonoid.powers (projectiveLine.chartSectionsEquiv R 0 (projLineChartCoord R 0)) = _
    rw [projLineChartCoord, RingEquiv.apply_symm_apply]
  exact eIso.trans (IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (projLineChartCoord R 0))
    (T := Submonoid.powers (Polynomial.X : R[X]))
    (S := Γ(projectiveLine R, (projectiveLine R).basicOpen (projLineChartCoord R 0)))
    (Q := R[T;T⁻¹])
    (projectiveLine.chartSectionsEquiv R 0) hM)

private lemma projLineOverlapEquiv_res0 (a : Γ(projectiveLine R, projLineChart R 0)) :
    projLineOverlapEquiv R ((projectiveLine R).presheaf.map (homOfLE inf_le_left).op a) =
      Polynomial.toLaurent (projectiveLine.chartSectionsEquiv R 0 a) := by
  have hloc := (projectiveLine.isAffineOpen_image_awayι_top R 0).isLocalization_basicOpen
    (projLineChartCoord R 0)
  have hM : Submonoid.map (projectiveLine.chartSectionsEquiv R 0).toRingHom.toMonoidHom
      (Submonoid.powers (projLineChartCoord R 0)) = Submonoid.powers (Polynomial.X : R[X]) := by
    rw [Submonoid.map_powers]
    change Submonoid.powers (projectiveLine.chartSectionsEquiv R 0 (projLineChartCoord R 0)) = _
    rw [projLineChartCoord, RingEquiv.apply_symm_apply]
  have hcomp : ((projectiveLine R).presheaf.map (eqToHom (basicOpen_projLineChartCoord_zero R)).op)
      ((projectiveLine R).presheaf.map (homOfLE inf_le_left).op a) =
      (projectiveLine R).presheaf.map (homOfLE ((projectiveLine R).basicOpen_le _)).op a := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  dsimp only [projLineOverlapEquiv]
  rw [RingEquiv.trans_apply]
  change (IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (projLineChartCoord R 0))
      (T := Submonoid.powers (Polynomial.X : R[X]))
      (S := Γ(projectiveLine R, (projectiveLine R).basicOpen (projLineChartCoord R 0)))
      (Q := R[T;T⁻¹])
      (projectiveLine.chartSectionsEquiv R 0) hM)
    (((projectiveLine R).presheaf.map (eqToHom (basicOpen_projLineChartCoord_zero R)).op)
      ((projectiveLine R).presheaf.map (homOfLE inf_le_left).op a)) = _
  rw [hcomp]
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := Γ(projectiveLine R,
    (projectiveLine R).basicOpen (projLineChartCoord R 0))) (Q := R[T;T⁻¹]) hM a

private lemma projLineChart_baseRing_eq (i : Fin 2) (r : R) :
    projectiveLine.chartSectionsEquiv R i
        (((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R i)) r) =
      Polynomial.C r := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply,
    projectiveLine.chartSectionsEquiv_appLE, Iso.inv_hom_id_apply]

private lemma projLineOverlapEquiv_baseRing (r : R) :
    projLineOverlapEquiv R
        (((projectiveLine R).baseRingToStructurePresheaf R).app
          (op (projLineChart R 0 ⊓ projLineChart R 1)) r) =
      LaurentPolynomial.C r := by
  have hnat : ((projectiveLine R).baseRingToStructurePresheaf R).app
        (op (projLineChart R 0 ⊓ projLineChart R 1)) r =
      (projectiveLine R).presheaf.map (homOfLE inf_le_left).op
        (((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R 0)) r) :=
    ConcreteCategory.congr_hom
      (((projectiveLine R).baseRingToStructurePresheaf R).naturality
        (homOfLE (x := projLineChart R 0 ⊓ projLineChart R 1)
          (y := projLineChart R 0) inf_le_left).op) r
  rw [hnat, projLineOverlapEquiv_res0, projLineChart_baseRing_eq, Polynomial.toLaurent_C]

private lemma projLineOverlapEquiv_res1 (b : Γ(projectiveLine R, projLineChart R 1)) :
    projLineOverlapEquiv R ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op b) =
      invLaurentAlgHom R (projectiveLine.chartSectionsEquiv R 1 b) := by
  let φ : R[X] →ₐ[R] R[T;T⁻¹] :=
    { toRingHom := ((projLineOverlapEquiv R).toRingHom.comp
          ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op).hom).comp
          (projectiveLine.chartSectionsEquiv R 1).symm.toRingHom
      commutes' := fun r ↦ by
        change projLineOverlapEquiv R ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op
            ((projectiveLine.chartSectionsEquiv R 1).symm (algebraMap R R[X] r))) =
          algebraMap R R[T;T⁻¹] r
        have hr : (projectiveLine.chartSectionsEquiv R 1).symm (algebraMap R R[X] r) =
            ((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R 1)) r := by
          apply (projectiveLine.chartSectionsEquiv R 1).injective
          rw [RingEquiv.apply_symm_apply, projLineChart_baseRing_eq, Polynomial.algebraMap_eq]
        rw [hr]
        have hnat : (projectiveLine R).presheaf.map (homOfLE inf_le_right).op
              (((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R 1)) r) =
            ((projectiveLine R).baseRingToStructurePresheaf R).app
              (op (projLineChart R 0 ⊓ projLineChart R 1)) r :=
          (ConcreteCategory.congr_hom
            (((projectiveLine R).baseRingToStructurePresheaf R).naturality
              (homOfLE (x := projLineChart R 0 ⊓ projLineChart R 1)
                (y := projLineChart R 1) inf_le_right).op) r).symm
        rw [hnat, projLineOverlapEquiv_baseRing, LaurentPolynomial.C_eq_algebraMap] }
  have hφ : φ = invLaurentAlgHom R := by
    apply Polynomial.algHom_ext
    have hmul := congrArg (projLineOverlapEquiv R) (res_projLineChartCoord_mul_eq_one R)
    rw [map_mul, map_one, projLineOverlapEquiv_res0, projLineChartCoord,
      RingEquiv.apply_symm_apply, Polynomial.toLaurent_X] at hmul
    have hval : φ Polynomial.X = projLineOverlapEquiv R
        ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op (projLineChartCoord R 1)) := rfl
    rw [invLaurentAlgHom_X, hval]
    calc projLineOverlapEquiv R
            ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op (projLineChartCoord R 1))
        = LaurentPolynomial.T (-1 : ℤ) * (LaurentPolynomial.T (1 : ℤ) *
            projLineOverlapEquiv R ((projectiveLine R).presheaf.map (homOfLE inf_le_right).op
              (projLineChartCoord R 1))) := by
          rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
            one_mul]
      _ = LaurentPolynomial.T (-1 : ℤ) := by rw [hmul, mul_one]
  have h := AlgHom.congr_fun hφ (projectiveLine.chartSectionsEquiv R 1 b)
  simpa [φ] using h

private instance isLocallyNoetherian_projectiveLine [IsNoetherianRing R] :
    IsLocallyNoetherian (projectiveLine R) := by
  let 𝒰 : (projectiveLine R).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (projectiveLine.awayι R) (projectiveLine.exists_eq_awayι R)
  rw [isLocallyNoetherian_iff_openCover 𝒰]
  intro i
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  have : IsNoetherianRing (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord R i)) :=
    isNoetherianRing_of_ringEquiv R[X] (projectiveLine.awayEquivPolynomial R i).symm.toRingEquiv
  exact inferInstanceAs (IsLocallyNoetherian (Spec (.of _)))

private lemma moduleFinite_of_ringEquiv {A B M : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [Module B M] (e : A ≃+* B)
    (hsmul : ∀ (a : A) (m : M), e a • m = a • m) [Module.Finite A M] :
    Module.Finite B M := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine Module.Finite.of_fg_top ⟨S, eq_top_iff.mpr fun m _ ↦ ?_⟩
  have hm : m ∈ Submodule.span A (S : Set M) := hS.symm ▸ Submodule.mem_top
  refine Submodule.span_induction
    (fun _ hx ↦ Submodule.subset_span hx)
    (zero_mem _)
    (fun _ _ _ _ hx hy ↦ add_mem hx hy)
    (fun a x _ hx ↦ ?_)
    hm
  rw [← hsmul a x]
  exact Submodule.smul_mem _ (e a) hx

private lemma isScalarTower_compHom {A B M : Type u} [CommRing A] [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] [Module A M]
    (e : A ≃+* B) (f : R →+* A) (hf : ∀ (r : R) (m : M), r • m = f r • m)
    (he : ∀ r : R, e (f r) = algebraMap R B r) :
    @IsScalarTower R B M _ (Module.compHom M e.symm.toRingHom).toSMul _ := by
  let _ : Module B M := Module.compHom M e.symm.toRingHom
  refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
  change e.symm (algebraMap R B r) • m = r • m
  rw [← he r, RingEquiv.symm_apply_apply, ← hf r m]

private lemma projLine_res_surj_zero (M : (projectiveLine R).Modules) [M.IsQuasicoherent]
    (y : Γ(M, projLineChart R 0 ⊓ projLineChart R 1)) :
    ∃ (k : ℕ) (m : Γ(M, projLineChart R 0)),
      (projLineOverlapEquiv R).symm (LaurentPolynomial.T (k : ℤ)) • y =
        M.presheaf.map (homOfLE (inf_le_left :
          projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op m := by
  have hU₀ : IsAffineOpen (projLineChart R 0) := projectiveLine.isAffineOpen_image_awayι_top R 0
  have hloc0 := M.isLocalizedModule_basicOpenRestrict hU₀ (projLineChartCoord R 0)
  have heq0 : (projectiveLine R).basicOpen (projLineChartCoord R 0) =
      projLineChart R 0 ⊓ projLineChart R 1 := basicOpen_projLineChartCoord_zero R
  let y' : Γ(M, (projectiveLine R).basicOpen (projLineChartCoord R 0)) :=
    M.presheaf.map (eqToHom heq0).op y
  obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hkm⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (projLineChartCoord R 0))
      (M.basicOpenRestrict (projLineChartCoord R 0)) y'
  refine ⟨k, m, ?_⟩
  have hmap := congrArg (M.presheaf.map (eqToHom heq0.symm).op) hkm
  have hres : M.presheaf.map (eqToHom heq0.symm).op
      (M.basicOpenRestrict (projLineChartCoord R 0) m) =
      M.presheaf.map (homOfLE (inf_le_left :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op m := by
    rw [Scheme.Modules.basicOpenRestrict_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [hres] at hmap
  rw [← hmap]
  have hsmul_y' : (⟨projLineChartCoord R 0 ^ k, ⟨k, rfl⟩⟩ :
      Submonoid.powers (projLineChartCoord R 0)) • y' =
      ((projectiveLine R).presheaf.map
        (homOfLE ((projectiveLine R).basicOpen_le (projLineChartCoord R 0))).op
          (projLineChartCoord R 0 ^ k)) • y' := by
    rw [Submonoid.smul_def, Scheme.Modules.basicOpen_smul_def]
  rw [hsmul_y', M.map_smul]
  have hy' : M.presheaf.map (eqToHom heq0.symm).op y' = y := by
    dsimp only [y']
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans,
      eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [hy']
  congr 1
  apply (projLineOverlapEquiv R).injective
  rw [RingEquiv.apply_symm_apply]
  have hresX : (projectiveLine R).presheaf.map (eqToHom heq0.symm).op
        ((projectiveLine R).presheaf.map
          (homOfLE ((projectiveLine R).basicOpen_le (projLineChartCoord R 0))).op
            (projLineChartCoord R 0 ^ k)) =
      (projectiveLine R).presheaf.map (homOfLE inf_le_left).op (projLineChartCoord R 0 ^ k) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hresX, projLineOverlapEquiv_res0, map_pow, projLineChartCoord,
    RingEquiv.apply_symm_apply, Polynomial.toLaurent_X_pow]

private lemma projLine_res_surj_one (M : (projectiveLine R).Modules) [M.IsQuasicoherent]
    (y : Γ(M, projLineChart R 0 ⊓ projLineChart R 1)) :
    ∃ (k : ℕ) (m : Γ(M, projLineChart R 1)),
      (projLineOverlapEquiv R).symm (LaurentPolynomial.T (-(k : ℤ))) • y =
        M.presheaf.map (homOfLE (inf_le_right :
          projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op m := by
  have hU₁ : IsAffineOpen (projLineChart R 1) := projectiveLine.isAffineOpen_image_awayι_top R 1
  have hloc1 := M.isLocalizedModule_basicOpenRestrict hU₁ (projLineChartCoord R 1)
  have heq1 : (projectiveLine R).basicOpen (projLineChartCoord R 1) =
      projLineChart R 0 ⊓ projLineChart R 1 := basicOpen_projLineChartCoord_one R
  let y' : Γ(M, (projectiveLine R).basicOpen (projLineChartCoord R 1)) :=
    M.presheaf.map (eqToHom heq1).op y
  obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hkm⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (projLineChartCoord R 1))
      (M.basicOpenRestrict (projLineChartCoord R 1)) y'
  refine ⟨k, m, ?_⟩
  have hmap := congrArg (M.presheaf.map (eqToHom heq1.symm).op) hkm
  have hres : M.presheaf.map (eqToHom heq1.symm).op
      (M.basicOpenRestrict (projLineChartCoord R 1) m) =
      M.presheaf.map (homOfLE (inf_le_right :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op m := by
    rw [Scheme.Modules.basicOpenRestrict_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [hres] at hmap
  rw [← hmap]
  have hsmul_y' : (⟨projLineChartCoord R 1 ^ k, ⟨k, rfl⟩⟩ :
      Submonoid.powers (projLineChartCoord R 1)) • y' =
      ((projectiveLine R).presheaf.map
        (homOfLE ((projectiveLine R).basicOpen_le (projLineChartCoord R 1))).op
          (projLineChartCoord R 1 ^ k)) • y' := by
    rw [Submonoid.smul_def, Scheme.Modules.basicOpen_smul_def]
  rw [hsmul_y', M.map_smul]
  have hy' : M.presheaf.map (eqToHom heq1.symm).op y' = y := by
    dsimp only [y']
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans,
      eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [hy']
  congr 1
  apply (projLineOverlapEquiv R).injective
  rw [RingEquiv.apply_symm_apply]
  have hresX : (projectiveLine R).presheaf.map (eqToHom heq1.symm).op
        ((projectiveLine R).presheaf.map
          (homOfLE ((projectiveLine R).basicOpen_le _)).op (projLineChartCoord R 1 ^ k)) =
      (projectiveLine R).presheaf.map (homOfLE inf_le_right).op (projLineChartCoord R 1 ^ k) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hresX, projLineOverlapEquiv_res1, map_pow, projLineChartCoord,
    RingEquiv.apply_symm_apply, invLaurentAlgHom_X_pow]

private lemma projLine_res_ker_zero (M : (projectiveLine R).Modules) [M.IsQuasicoherent]
    (m : Γ(M, projLineChart R 0))
    (hm : M.presheaf.map (homOfLE (inf_le_left :
      projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op m = 0) :
    ∃ k : ℕ, (projectiveLine.chartSectionsEquiv R 0).symm (Polynomial.X ^ k) • m = 0 := by
  have hU₀ : IsAffineOpen (projLineChart R 0) := projectiveLine.isAffineOpen_image_awayι_top R 0
  have hloc0 := M.isLocalizedModule_basicOpenRestrict hU₀ (projLineChartCoord R 0)
  have heq0 : (projectiveLine R).basicOpen (projLineChartCoord R 0) =
      projLineChart R 0 ⊓ projLineChart R 1 := basicOpen_projLineChartCoord_zero R
  have h0 : M.basicOpenRestrict (projLineChartCoord R 0) m =
      M.basicOpenRestrict (projLineChartCoord R 0) 0 := by
    rw [map_zero]
    have hres : M.basicOpenRestrict (projLineChartCoord R 0) m =
        M.presheaf.map (eqToHom heq0).op
          (M.presheaf.map (homOfLE (inf_le_left :
            projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op m) := by
      rw [Scheme.Modules.basicOpenRestrict_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hres, hm, map_zero]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers (projLineChartCoord R 0))
      (M.basicOpenRestrict (projLineChartCoord R 0))).mp h0
  refine ⟨k, ?_⟩
  rw [smul_zero] at hk
  rw [map_pow]
  exact hk

private lemma projLine_res_ker_one (M : (projectiveLine R).Modules) [M.IsQuasicoherent]
    (m : Γ(M, projLineChart R 1))
    (hm : M.presheaf.map (homOfLE (inf_le_right :
      projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op m = 0) :
    ∃ k : ℕ, (projectiveLine.chartSectionsEquiv R 1).symm (Polynomial.X ^ k) • m = 0 := by
  have hU₁ : IsAffineOpen (projLineChart R 1) := projectiveLine.isAffineOpen_image_awayι_top R 1
  have hloc1 := M.isLocalizedModule_basicOpenRestrict hU₁ (projLineChartCoord R 1)
  have heq1 : (projectiveLine R).basicOpen (projLineChartCoord R 1) =
      projLineChart R 0 ⊓ projLineChart R 1 := basicOpen_projLineChartCoord_one R
  have h0 : M.basicOpenRestrict (projLineChartCoord R 1) m =
      M.basicOpenRestrict (projLineChartCoord R 1) 0 := by
    rw [map_zero]
    have hres : M.basicOpenRestrict (projLineChartCoord R 1) m =
        M.presheaf.map (eqToHom heq1).op
          (M.presheaf.map (homOfLE (inf_le_right :
            projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op m) := by
      rw [Scheme.Modules.basicOpenRestrict_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hres, hm, map_zero]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers (projLineChartCoord R 1))
      (M.basicOpenRestrict (projLineChartCoord R 1))).mp h0
  refine ⟨k, ?_⟩
  rw [smul_zero] at hk
  rw [map_pow]
  exact hk

private lemma projLine_res_smul_zero (M : (projectiveLine R).Modules)
    (p : R[X]) (m : Γ(M, projLineChart R 0)) :
    M.presheaf.map (homOfLE (inf_le_left :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op
        ((projectiveLine.chartSectionsEquiv R 0).symm p • m) =
      (projLineOverlapEquiv R).symm (Polynomial.toLaurent p) •
        M.presheaf.map (homOfLE (inf_le_left :
          projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 0)).op m := by
  rw [M.map_smul]
  congr 1
  apply (projLineOverlapEquiv R).injective
  rw [RingEquiv.apply_symm_apply, projLineOverlapEquiv_res0, RingEquiv.apply_symm_apply]

private lemma projLine_res_smul_one (M : (projectiveLine R).Modules)
    (p : R[X]) (m : Γ(M, projLineChart R 1)) :
    M.presheaf.map (homOfLE (inf_le_right :
        projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op
        ((projectiveLine.chartSectionsEquiv R 1).symm p • m) =
      (projLineOverlapEquiv R).symm (invLaurentAlgHom R p) •
        M.presheaf.map (homOfLE (inf_le_right :
          projLineChart R 0 ⊓ projLineChart R 1 ≤ projLineChart R 1)).op m := by
  rw [M.map_smul]
  congr 1
  apply (projLineOverlapEquiv R).injective
  rw [RingEquiv.apply_symm_apply, projLineOverlapEquiv_res1, RingEquiv.apply_symm_apply]

private theorem moduleFinite_cohomology_projectiveLine_zero_and_one [IsNoetherianRing R]
    (M : (projectiveLine R).Modules) [M.IsCoherent] :
    Module.Finite R (Cohomology M 0) ∧ Module.Finite R (Cohomology M 1) := by
  have hU₀ : IsAffineOpen (projLineChart R 0) :=
    projectiveLine.isAffineOpen_image_awayι_top R 0
  have hU₁ : IsAffineOpen (projLineChart R 1) :=
    projectiveLine.isAffineOpen_image_awayι_top R 1
  have hUV : projLineChart R 0 ⊔ projLineChart R 1 = ⊤ := projLineChart_sup_eq_top R
  let _ : Module R[X] Γ(M, projLineChart R 0) :=
    Module.compHom Γ(M, projLineChart R 0) (projectiveLine.chartSectionsEquiv R 0).symm.toRingHom
  let _ : Module R[X] Γ(M, projLineChart R 1) :=
    Module.compHom Γ(M, projLineChart R 1) (projectiveLine.chartSectionsEquiv R 1).symm.toRingHom
  let _ : Module R[T;T⁻¹] Γ(M, projLineChart R 0 ⊓ projLineChart R 1) :=
    Module.compHom Γ(M, projLineChart R 0 ⊓ projLineChart R 1)
      (projLineOverlapEquiv R).symm.toRingHom
  have : IsScalarTower R R[X] Γ(M, projLineChart R 0) :=
    isScalarTower_compHom R (projectiveLine.chartSectionsEquiv R 0)
      (((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R 0))).hom
      (fun _ _ ↦ rfl)
      (fun r ↦ by rw [projLineChart_baseRing_eq, Polynomial.algebraMap_eq])
  have : IsScalarTower R R[X] Γ(M, projLineChart R 1) :=
    isScalarTower_compHom R (projectiveLine.chartSectionsEquiv R 1)
      (((projectiveLine R).baseRingToStructurePresheaf R).app (op (projLineChart R 1))).hom
      (fun _ _ ↦ rfl)
      (fun r ↦ by rw [projLineChart_baseRing_eq, Polynomial.algebraMap_eq])
  have : IsScalarTower R R[T;T⁻¹] Γ(M, projLineChart R 0 ⊓ projLineChart R 1) :=
    isScalarTower_compHom R (projLineOverlapEquiv R)
      (((projectiveLine R).baseRingToStructurePresheaf R).app
        (op (projLineChart R 0 ⊓ projLineChart R 1))).hom
      (fun _ _ ↦ rfl)
      (fun r ↦ by rw [projLineOverlapEquiv_baseRing, LaurentPolynomial.C_eq_algebraMap])
  have hfinM₀ : Module.Finite R[X] Γ(M, projLineChart R 0) := by
    have : Module.IsCoherent Γ(projectiveLine R, projLineChart R 0) Γ(M, projLineChart R 0) :=
      isCoherent_sections_of_isAffineOpen M (projLineChart R 0) hU₀
    exact moduleFinite_of_ringEquiv (projectiveLine.chartSectionsEquiv R 0) fun a m ↦ by
      change (projectiveLine.chartSectionsEquiv R 0).symm
        (projectiveLine.chartSectionsEquiv R 0 a) • m = a • m
      rw [RingEquiv.symm_apply_apply]
  have hfinM₁ : Module.Finite R[X] Γ(M, projLineChart R 1) := by
    have : Module.IsCoherent Γ(projectiveLine R, projLineChart R 1) Γ(M, projLineChart R 1) :=
      isCoherent_sections_of_isAffineOpen M (projLineChart R 1) hU₁
    exact moduleFinite_of_ringEquiv (projectiveLine.chartSectionsEquiv R 1) fun a m ↦ by
      change (projectiveLine.chartSectionsEquiv R 1).symm
        (projectiveLine.chartSectionsEquiv R 1 a) • m = a • m
      rw [RingEquiv.symm_apply_apply]
  let r₀ : Γ(M, projLineChart R 0) →ₗ[R] Γ(M, projLineChart R 0 ⊓ projLineChart R 1) :=
    (((sectionsBasePresheafFunctor R).obj M).map (homOfLE inf_le_left).op).hom
  let r₁ : Γ(M, projLineChart R 1) →ₗ[R] Γ(M, projLineChart R 0 ⊓ projLineChart R 1) :=
    (((sectionsBasePresheafFunctor R).obj M).map (homOfLE inf_le_right).op).hom
  have hr₀_smul : ∀ (p : R[X]) (m : Γ(M, projLineChart R 0)),
      r₀ (p • m) = Polynomial.toLaurent p • r₀ m :=
    fun p m ↦ projLine_res_smul_zero R M p m
  have hr₁_smul : ∀ (p : R[X]) (m : Γ(M, projLineChart R 1)),
      r₁ (p • m) = invLaurentAlgHom R p • r₁ m :=
    fun p m ↦ projLine_res_smul_one R M p m
  have hr₀_surj : ∀ y : Γ(M, projLineChart R 0 ⊓ projLineChart R 1),
      ∃ (k : ℕ) (m : Γ(M, projLineChart R 0)),
        (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) • y = r₀ m :=
    fun y ↦ projLine_res_surj_zero R M y
  have hr₁_surj : ∀ y : Γ(M, projLineChart R 0 ⊓ projLineChart R 1),
      ∃ (k : ℕ) (m : Γ(M, projLineChart R 1)),
        (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • y = r₁ m :=
    fun y ↦ projLine_res_surj_one R M y
  have hr₀_ker : ∀ m : Γ(M, projLineChart R 0),
      r₀ m = 0 → ∃ k : ℕ, (Polynomial.X : R[X]) ^ k • m = 0 :=
    fun m hm ↦ projLine_res_ker_zero R M m hm
  have hr₁_ker : ∀ m : Γ(M, projLineChart R 1),
      r₁ m = 0 → ∃ k : ℕ, (Polynomial.X : R[X]) ^ k • m = 0 :=
    fun m hm ↦ projLine_res_ker_one R M m hm
  have hdiff : mayerVietorisDifferenceBaseLinear R M (projLineChart R 0) (projLineChart R 1) =
      r₀.comp (LinearMap.fst R Γ(M, projLineChart R 0) Γ(M, projLineChart R 1)) -
        r₁.comp (LinearMap.snd R Γ(M, projLineChart R 0) Γ(M, projLineChart R 1)) := by
    apply LinearMap.ext
    rintro ⟨s, t⟩
    exact (mayerVietorisDifferenceBaseLinear_apply R M (projLineChart R 0)
      (projLineChart R 1) s t).trans
      (mayerVietorisSectionsDifference_apply M (projLineChart R 0) (projLineChart R 1) s t)
  refine ⟨?_, ?_⟩
  · have hfin_ker := moduleFinite_ker_of_laurentGlue r₀ r₁ hr₀_smul hr₁_smul hr₀_surj hr₁_surj
      hr₀_ker hr₁_ker
    rw [← hdiff] at hfin_ker
    have : Module.Finite R (LinearMap.ker (mayerVietorisDifferenceBaseLinear R M
        (projLineChart R 0) (projLineChart R 1))) := hfin_ker
    exact Module.Finite.equiv (mayerVietorisKerBaseLinearEquivCohomologyZero R M
      (projLineChart R 0) (projLineChart R 1) hUV)
  · have hfin_coker := moduleFinite_coker_of_laurentGlue r₀ r₁ hr₀_smul hr₁_smul hr₀_surj hr₁_surj
    rw [← hdiff] at hfin_coker
    have : Module.Finite R (Γ(M, projLineChart R 0 ⊓ projLineChart R 1) ⧸
        LinearMap.range (mayerVietorisDifferenceBaseLinear R M
          (projLineChart R 0) (projLineChart R 1))) := hfin_coker
    exact Module.Finite.equiv (sectionsQuotientBaseLinearEquivCohomologyOne R M
      (projLineChart R 0) (projLineChart R 1) hUV
      (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU₀ 0)
      (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU₁ 0))

/-- **Under standard Lean axioms, cohomology finiteness on `ℙ¹_R`**: for any Noetherian
commutative ring `R`, any
coherent `𝒪_{ℙ¹_R}`-module `M`, and any `q : ℕ`, `Cohomology M q` is a finitely generated
`R`-module. -/
theorem moduleFinite_cohomology_projectiveLine [IsNoetherianRing R]
    (M : (projectiveLine R).Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  match q with
  | 0 => exact (moduleFinite_cohomology_projectiveLine_zero_and_one R M).1
  | 1 => exact (moduleFinite_cohomology_projectiveLine_zero_and_one R M).2
  | n + 2 =>
    have : Subsingleton (Cohomology M (n + 2)) :=
      Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen M
        (projectiveLine.isAffineOpen_image_awayι_top R 0)
        (projectiveLine.isAffineOpen_image_awayι_top R 1)
        (isAffineOpen_projLineChart_inf R)
        (projLineChart_sup_eq_top R)
        (n + 2) (by omega)
    exact Module.Finite.of_fg_top ⟨∅, Subsingleton.elim _ _⟩

end ProjectiveLineFiniteness

/-! ### 3. Transfer to `C ×_K Spec R` via a finite projection to `ℙ¹_K` -/

section CurveFamilyFiniteness

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

/-- Every regular proper curve `C` over a field `K` admits a finite `Spec K`-morphism
`π : C ⟶ ℙ¹_K`. -/
theorem exists_isFinite_to_projectiveLine {K : Type u} [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)] :
    ∃ π : C ⟶ projectiveLine K, π.IsOver (Spec (.of K)) ∧ IsFinite π := by
  have hF : IsFunctionField K C.functionField := Scheme.IsCurveOver.isFunctionField
  obtain ⟨x, hxt⟩ := hF.exists_transcendental
  let X : RegularProperCurveCat K := ⟨C⟩
  let Y : RegularProperCurveCat K := ⟨projectiveLine K⟩
  let φ : Y.toScheme.functionField →ₐ[K] X.toScheme.functionField :=
    ((IntermediateField.adjoin K {x}).val.comp
      (RatFunc.algEquivOfTranscendental x hxt).toAlgHom).comp
        (projectiveLine.functionFieldEquiv K).toAlgHom
  let f : X ⟶ Y := RegularProperCurveCat.homOfAlgHom φ
  exact ⟨f.hom, inferInstance, PaperLib.AlgebraicGeometry.Curves.Hom.isFinite_hom f⟩

/-- On any flat `Spec R`-scheme `X`, the sections of an invertible sheaf over any affine open `W`
are flat over `R`. -/
theorem flat_sections_of_isInvertible_of_flat {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {W : X.Opens} (hW : IsAffineOpen W) :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op W)) := by
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := inferInstance
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  have : M.IsQuasicoherent := inferInstanceAs F.IsQuasicoherent
  refine Scheme.Modules.flat_sections_of_flat_stalk R M hW fun x ↦ ?_
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  have happ : (((X ↘ Spec (.of R)).appLE ⊤ W le_top)).hom.Flat :=
    Scheme.Hom.flat_appLE (X ↘ Spec (.of R)) (isAffineOpen_top _) hW le_top
  have hinv_bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv
  have hFlatAlg : RingHom.Flat (((X.baseRingToStructurePresheaf R).app (op W)).hom) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective hinv_bij) happ
  have : Module.Flat R Γ(X, W) := RingHom.flat_algebraMap_iff.mp hFlatAlg
  have := X.isScalarTower_base_section_stalk R x
  have := hW.isLocalization_stalk x
  have : Module.Flat Γ(X, W) (X.presheaf.stalk x) :=
    IsLocalization.flat (X.presheaf.stalk x) (hW.primeIdealOf x).asIdeal.primeCompl
  have : Module.Flat R (X.presheaf.stalk x) :=
    Module.Flat.trans R Γ(X, W) (X.presheaf.stalk x)
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible M x.1
  exact Module.Flat.of_linearEquiv (e.restrictScalars R).symm

/-- **Under standard Lean axioms, cohomology finiteness along a finite map to `ℙ¹_R`**: if `πR : X
⟶ ℙ¹_R` is a finite
`Spec R`-morphism over a Noetherian ring `R` and `M` is a quasicoherent `𝒪_X`-module of finite
type, then `Cohomology M q` is a finitely generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isFinite_to_projectiveLine {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  let U₀ := projLineChart R 0
  let U₁ := projLineChart R 1
  have hU₀ : IsAffineOpen U₀ := projectiveLine.isAffineOpen_image_awayι_top R 0
  have hU₁ : IsAffineOpen U₁ := projectiveLine.isAffineOpen_image_awayι_top R 1
  have hUV₀ : U₀ ⊔ U₁ = ⊤ := projLineChart_sup_eq_top R
  have : IsAffineHom πR := inferInstance
  have hcoh_push : ((Scheme.Modules.pushforward πR).obj M).IsCoherent :=
    Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite πR M
  let cov : ULift.{u} (Fin 2) → (projectiveLine R).Opens := fun i ↦ ![U₀, U₁] i.down
  have hcov_aff : ∀ i : ULift.{u} (Fin 2), IsAffineOpen (cov i) := by
    rintro ⟨i⟩
    fin_cases i
    · exact hU₀
    · exact hU₁
  have hcov_top : ⨆ i : ULift.{u} (Fin 2), cov i = ⊤ :=
    le_antisymm le_top (by
      rw [← hUV₀]
      exact sup_le (le_iSup cov ⟨0⟩) (le_iSup cov ⟨1⟩))
  have hfinP := moduleFinite_cohomology_projectiveLine R
    ((Scheme.Modules.pushforward πR).obj M) q
  exact Module.Finite.equiv
    (Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom πR cov hcov_aff hcov_top R M q)

/-- **standard Lean axioms Grauert input for any flat `Spec R`-scheme with a finite morphism to
`ℙ¹_R`**:
produces a two-affine cover `(U, V)` with affine overlap, flat chart/overlap sections over `R`,
and finitely generated `H⁰` and `H¹` over `R`. -/
theorem exists_two_affine_grauert_data_of_isFinite_to_projectiveLine {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    ∃ (U V : X.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U)) ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V)) ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V))) ∧
      Module.Finite R (Cohomology M 0) ∧
      Module.Finite R (Cohomology M 1) := by
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := inferInstance
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  have : M.IsQuasicoherent := inferInstanceAs F.IsQuasicoherent
  have : M.IsFiniteType := inferInstanceAs F.IsFiniteType
  have : IsAffineHom πR := inferInstance
  let U₀ := projLineChart R 0
  let U₁ := projLineChart R 1
  have hU₀ : IsAffineOpen U₀ := projectiveLine.isAffineOpen_image_awayι_top R 0
  have hU₁ : IsAffineOpen U₁ := projectiveLine.isAffineOpen_image_awayι_top R 1
  have hInter₀ : IsAffineOpen (U₀ ⊓ U₁) := isAffineOpen_projLineChart_inf R
  have hUV₀ : U₀ ⊔ U₁ = ⊤ := projLineChart_sup_eq_top R
  let U : X.Opens := πR ⁻¹ᵁ U₀
  let V : X.Opens := πR ⁻¹ᵁ U₁
  have hU : IsAffineOpen U := hU₀.preimage πR
  have hV : IsAffineOpen V := hU₁.preimage πR
  have hInter : IsAffineOpen (U ⊓ V) := by
    change IsAffineOpen (πR ⁻¹ᵁ U₀ ⊓ πR ⁻¹ᵁ U₁)
    rw [← Scheme.Hom.preimage_inf]
    exact hInter₀.preimage πR
  have hUV : U ⊔ V = ⊤ := by
    change πR ⁻¹ᵁ U₀ ⊔ πR ⁻¹ᵁ U₁ = ⊤
    rw [← Scheme.Hom.preimage_sup, hUV₀, Scheme.Hom.preimage_top]
  refine ⟨U, V, hU, hV, hInter, hUV,
    flat_sections_of_isInvertible_of_flat M hU,
    flat_sections_of_isInvertible_of_flat M hV,
    flat_sections_of_isInvertible_of_flat M hInter,
    moduleFinite_cohomology_of_isFinite_to_projectiveLine πR M 0,
    moduleFinite_cohomology_of_isFinite_to_projectiveLine πR M 1⟩

/-- **standard Lean axioms Grauert input for families of curves `C ×_K Spec R`**: for any
regular proper curve
`C` over a field `K`, any Noetherian `K`-algebra `R`, and any invertible sheaf `M` on
`X = C ×_K Spec R`, there exist two affine opens `U, V` covering `X` with affine intersection such
that the section modules on `U, V, U ⊓ V` are flat over `R` and `H⁰(X, M)`, `H¹(X, M)` are
finitely generated `R`-modules. -/
theorem exists_two_affine_grauert_data_curve_prod_spec {K R : Type u} [Field K] [CommRing R]
    [Algebra K R] [IsNoetherianRing R] (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {pC : X ⟶ C}
    (H : IsPullback pC (X ↘ Spec (.of R)) (C ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K R))))
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    ∃ (U V : X.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U)) ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V)) ∧
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V))) ∧
      Module.Finite R (Cohomology M 0) ∧
      Module.Finite R (Cohomology M 1) := by
  obtain ⟨π, hπ_over, hπ_fin⟩ := exists_isFinite_to_projectiveLine (K := K) C
  have hP := projectiveLine.isPullback_baseChangeProjection K R
  have hw : (pC ≫ π) ≫ (projectiveLine K ↘ Spec (.of K)) =
      (X ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [Category.assoc, (Scheme.Hom.isOver_iff _).mp hπ_over, H.w]
  let πR : X ⟶ projectiveLine R := hP.lift (pC ≫ π) (X ↘ Spec (.of R)) hw
  have hπR_fst : πR ≫ projectiveLine.baseChangeProjection K R = pC ≫ π :=
    hP.lift_fst _ _ hw
  have hπR_snd : πR ≫ (projectiveLine R ↘ Spec (.of R)) = X ↘ Spec (.of R) :=
    hP.lift_snd _ _ hw
  have : πR.IsOver (Spec (.of R)) := (Scheme.Hom.isOver_iff _).mpr hπR_snd
  have houter : IsPullback pC (πR ≫ (projectiveLine R ↘ Spec (.of R)))
      (π ≫ (projectiveLine K ↘ Spec (.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [hπR_snd, (Scheme.Hom.isOver_iff _).mp hπ_over]
    exact H
  have hpb_πR : IsPullback pC πR π (projectiveLine.baseChangeProjection K R) :=
    houter.of_bot hπR_fst.symm hP
  have : IsFinite πR := MorphismProperty.of_isPullback hpb_πR hπ_fin
  have : Flat (C ↘ Spec (.of K)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback H inferInstance
  exact exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR M

end CurveFamilyFiniteness

end

end TauCeti.AlgebraicGeometry.AbelianVariety
