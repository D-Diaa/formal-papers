module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Generic Ideal Finite Generation and Generic Freeness over Integral Domains

This module develops two foundational spreading-out principles for commutative finite-type algebras
over arbitrary (not necessarily Noetherian) integral domains, together with a reduced-Noetherian
minimal-prime bridge and concrete sharpness witnesses:

1. **Generic finite generation of ideals over arbitrary integral domains**:
   * Over an arbitrary integral domain `B` (with no Noetherian hypothesis on `B`), every ideal
     `M : Ideal (MvPolynomial σ B)` in finitely many variables (`[Finite σ]`) acquires a finite
     monic Gröbner basis after inverting a single nonzero element `e ∈ B`, spanned by the images of
     a finite subset `G ⊆ M` (`PaperLib.MonomialOrder.exists_ne_zero_monic_isGroebnerBasis_away`).
   * Clearing `e`-power denominators gives `∀ f ∈ M, ∃ m : ℕ, C (e ^ m) * f ∈ Ideal.span G`, and in
     every away localization `B_e` of `B` at `e`, `M` extends to the finitely generated ideal
     spanned by the image of `G` (`PaperLib.MvPolynomial.exists_ne_zero_pow_smul_mem_span`,
     `PaperLib.MvPolynomial.exists_ne_zero_span_away_eq`).
   * Passing along a finite-type polynomial presentation transfers both the saturation form and the
     localization form to every ideal `L : Ideal A` of any commutative finite-type `B`-algebra `A`
     (`PaperLib.Algebra.FiniteType.exists_ne_zero_pow_smul_mem_span`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_ideal_span_away_eq`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_fg_map_away`).
2. **Grothendieck's generic freeness and generic flatness**:
   * Over a reduced Noetherian ring `R`, near any minimal prime `p ∈ minimalPrimes R`, every finite
     module `M` over a finite-type `R`-algebra is free at all primes of a basic open neighborhood
     `D(r)` (`r ∉ p`) and flat as a `Localization.Away r`-module after inverting `r`
     (`PaperLib.Module.exists_notMem_basicOpen_subset_freeLocus_of_mem_minimalPrimes`).
   * Over an **arbitrary** (possibly non-Noetherian) integral domain `B`, combining Gröbner
     spreading-out with Macaulay's standard-monomial basis and finite generator induction shows that
     for every commutative finite-type `B`-algebra `A` and every finite `A`-module `M`, there exists
     `b ≠ 0` in `B` such that `LocalizedModule (Submonoid.powers b) M` is **free** (and hence
     **flat**) over `Localization.Away b`
     (`PaperLib.Algebra.FiniteType.exists_ne_zero_free_localizedModule_away`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_localizedModule_away`).
   * Specializing to `M = A` and base-changing along any commutative `B`-algebra `S` yields generic
     freeness and generic flatness of `B_b → A_b` and of `S[b_S⁻¹] → (S ⊗[B] A)[b⁻¹]` (and any
     `S`-algebra `E ≃ₐ[S] S ⊗[B] A`)
     (`PaperLib.Algebra.FiniteType.exists_ne_zero_free_away`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_away`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_free_baseChange_away`,
     `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_baseChange_away`).
3. **Hypothesis-sharpness and non-Noetherian witnesses**:
   * Over `ℚ[X]`, both the torsion quotient `ℚ[X] ⧸ (X)` and the intersecting-axes algebra
     `(ℚ[X])[Y] ⧸ (C X * Y)` fail to be flat over `ℚ[X]`, yet become free and flat after inverting
     `X ≠ 0` — with `(ℚ[X])[Y] ⧸ (C X * Y)` localizing to a **nontrivial** rank-one free algebra
     (`PaperLib.Polynomial.not_flat_quotient_span_X_and_flat_away`,
     `PaperLib.Polynomial.not_flat_quotient_span_C_X_mul_X_and_nontrivial_free_away`).
   * Over the non-Noetherian integral domain `B = MvPolynomial ℕ ℚ`, the ideal
     `L = Ideal.span {C (X n) * Polynomial.X | n : ℕ}` in `B[Y]` is **not** finitely generated, yet
     for `e = X 0 ≠ 0` and the singleton `G = {C (X 0) * Polynomial.X} ⊆ L`, every `f ∈ L` satisfies
     `X 0 • f ∈ Ideal.span G`
     (`PaperLib.MvPolynomial.not_fg_span_C_X_mul_X_and_smul_mem_span_singleton`).

## Main results

* `PaperLib.MonomialOrder.exists_ne_zero_monic_isGroebnerBasis_away`: spreads a monic Gröbner basis
  from `FractionRing B` to `Localization.Away e` (`e ≠ 0`) over any integral domain `B`.
* `PaperLib.MvPolynomial.exists_ne_zero_pow_smul_mem_span`,
  `PaperLib.MvPolynomial.exists_ne_zero_span_away_eq`: saturation and localization forms of generic
  ideal finite generation in `MvPolynomial σ B`.
* `PaperLib.Algebra.FiniteType.exists_ne_zero_pow_smul_mem_span`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_ideal_span_away_eq`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_fg_map_away`: generic finite generation of ideals in
  finite-type algebras over arbitrary integral domains.
* `PaperLib.Module.exists_notMem_basicOpen_subset_freeLocus_of_mem_minimalPrimes`: basic-open
  generic freeness on stalks and generic flatness near minimal primes over reduced Noetherian rings.
* `PaperLib.Algebra.FiniteType.exists_ne_zero_free_localizedModule_away`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_localizedModule_away`: non-Noetherian
  Grothendieck generic freeness and flatness for finite modules over finite-type algebras over
  integral domains.
* `PaperLib.Algebra.FiniteType.exists_ne_zero_free_away`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_away`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_free_baseChange_away`,
  `PaperLib.Algebra.FiniteType.exists_ne_zero_flat_baseChange_away`: algebra and arbitrary
  base-change forms of generic freeness and flatness over integral domains.
* `PaperLib.Polynomial.not_flat_quotient_span_X_and_flat_away`,
  `PaperLib.Polynomial.not_flat_quotient_span_C_X_mul_X_and_nontrivial_free_away`: rank-zero and
  nontrivial rank-one sharpness witnesses over `ℚ[X]`.
* `PaperLib.MvPolynomial.not_fg_span_C_X_mul_X_and_smul_mem_span_singleton`: explicit non-Noetherian
  ideal witness over `MvPolynomial ℕ ℚ`.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995 (DOI: `10.1007/978-1-4612-5350-1`).
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press, 1987 (DOI: `10.1017/cbo9781139171762`).
* A. Grothendieck and J. A. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*, Grundlehren der Mathematischen Wissenschaften 166, Springer, 1971
  (ISBN: `978-3-540-05113-8`).
-/

public section

open TensorProduct

universe u v u₁ u₂ u₃ u₄

namespace PaperLib

/-! ### Denominator Clearing for Multivariate Polynomials and Extended Ideals -/

section ClearDenominators

/-- Every multivariate polynomial over a localization `S⁻¹B` can be cleared into `MvPolynomial σ B`
after multiplying by the image of a single element of `S`. -/
private theorem exists_C_mul_eq_map_of_isLocalization {σ B R : Type*} [CommSemiring B]
    (S : Submonoid B) [CommSemiring R] [Algebra B R] [IsLocalization S R] (q : MvPolynomial σ R) :
    ∃ (d : S) (q₀ : MvPolynomial σ B),
      MvPolynomial.map (algebraMap B R) q₀ = MvPolynomial.C (algebraMap B R d) * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj S a
    exact ⟨d, MvPolynomial.C b, by rw [MvPolynomial.map_C, ← hbd, MvPolynomial.C_mul, mul_comm]⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨d₁, q₁, h₁⟩ := ih₁
    obtain ⟨d₂, q₂, h₂⟩ := ih₂
    refine ⟨d₁ * d₂, MvPolynomial.C (d₂ : B) * q₁ + MvPolynomial.C (d₁ : B) * q₂, ?_⟩
    simp only [map_add, map_mul, MvPolynomial.map_C, h₁, h₂, Submonoid.coe_mul]
    ring
  | mul_X p i ih =>
    obtain ⟨d, q₀, h⟩ := ih
    exact ⟨d, q₀ * MvPolynomial.X i, by rw [map_mul, MvPolynomial.map_X, h, mul_assoc]⟩

/-- Every element of the extension `M.map (MvPolynomial.map (algebraMap B R))` of an ideal
`M : Ideal (MvPolynomial σ B)` to a localization `S⁻¹B` clears to an element of `M` after
multiplying by the constant polynomial of some `d ∈ S`. -/
private theorem exists_mem_and_map_eq_C_mul_of_mem_map {σ B R : Type*} [CommSemiring B]
    (S : Submonoid B) [CommSemiring R] [Algebra B R] [IsLocalization S R]
    {M : Ideal (MvPolynomial σ B)} {g : MvPolynomial σ R}
    (hg : g ∈ M.map (MvPolynomial.map (algebraMap B R))) :
    ∃ (d : S) (h : MvPolynomial σ B),
      h ∈ M ∧ MvPolynomial.map (algebraMap B R) h = MvPolynomial.C (algebraMap B R d) * g := by
  rw [Ideal.map] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨1, f, hf, by simp⟩
  | zero =>
    exact ⟨1, 0, M.zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d₁, h₁, hh₁, heq₁⟩ := ihx
    obtain ⟨d₂, h₂, hh₂, heq₂⟩ := ihy
    refine ⟨d₁ * d₂, MvPolynomial.C (d₂ : B) * h₁ + MvPolynomial.C (d₁ : B) * h₂,
      M.add_mem (M.mul_mem_left _ hh₁) (M.mul_mem_left _ hh₂), ?_⟩
    simp only [map_add, map_mul, MvPolynomial.map_C, heq₁, heq₂, Submonoid.coe_mul]
    ring
  | smul q x _ ihx =>
    obtain ⟨d₀, q₀, hq₀⟩ := exists_C_mul_eq_map_of_isLocalization S q
    obtain ⟨d₁, h₁, hh₁, heq₁⟩ := ihx
    refine ⟨d₀ * d₁, q₀ * h₁, M.mul_mem_left _ hh₁, ?_⟩
    simp only [smul_eq_mul, map_mul, hq₀, heq₁, Submonoid.coe_mul]
    ring

/-- If `G ⊆ J` and powers of `r` clear every element of `J` into `Ideal.span G`, then along any
ring homomorphism `φ` sending `r` to a unit, `J.map φ = Ideal.span (φ '' G)`. -/
private theorem map_eq_span_image_of_pow_mul_mem {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {J : Ideal R} {G : Set R} {r : R} (hGJ : G ⊆ J) (hr : IsUnit (φ r))
    (hsat : ∀ x ∈ J, ∃ m : ℕ, r ^ m * x ∈ Ideal.span G) :
    J.map φ = Ideal.span (φ '' G) := by
  apply le_antisymm
  · rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := hsat x hx
    have hu : IsUnit (φ r ^ m) := hr.pow m
    let uinv : S := ((hu.unit⁻¹ : Sˣ) : S)
    have hmem : φ r ^ m * φ x ∈ Ideal.span (φ '' G) := by
      rw [← Ideal.map_span]
      simpa only [map_mul, map_pow] using Ideal.mem_map_of_mem φ hm
    have hinv : φ x = uinv * (φ r ^ m * φ x) := by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [hinv]
    exact Ideal.mul_mem_left _ _ hmem
  · exact Ideal.span_le.mpr (Set.image_subset_iff.mpr fun g hg ↦ Ideal.mem_map_of_mem _ (hGJ hg))

/-- Construct a monomial order on any finite variable type `σ` by transporting `MonomialOrder.lex`
along an equivalence `σ ≃ Fin n`. -/
private noncomputable def monomialOrderOfFinite (σ : Type*) [Finite σ] : MonomialOrder σ :=
  let n := (Finite.exists_equiv_fin σ).choose
  let e : σ ≃ Fin n := (Finite.exists_equiv_fin σ).choose_spec.some
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  let _ : WellFoundedGT σ := Finite.to_wellFoundedGT
  MonomialOrder.lex

end ClearDenominators

/-! ### Generic Finite Generation of Ideals over Arbitrary Integral Domains -/

namespace MonomialOrder

/-- **Gröbner basis spreading-out over an arbitrary integral domain**: for any integral domain `B`
(not assumed Noetherian), finite variable index type `σ`, monomial order `m : MonomialOrder σ`, and
ideal `M : Ideal (MvPolynomial σ B)`, there exist a nonzero element `e ∈ B`, a finite subset
`G : Finset (MvPolynomial σ B)` with `(G : Set _) ⊆ M`, and a finite monic Gröbner basis
`G_e : Finset (MvPolynomial σ (Localization.Away e))` of the extended ideal
`M.map (MvPolynomial.map (algebraMap B (Localization.Away e)))` whose span coincides with the ideal
spanned by the image of `G`. -/
theorem exists_ne_zero_monic_isGroebnerBasis_away {σ B : Type*} [Finite σ] [CommRing B]
    [IsDomain B] (m : MonomialOrder σ) (M : Ideal (MvPolynomial σ B)) :
    ∃ (e : B) (G : Finset (MvPolynomial σ B))
      (G_e : Finset (MvPolynomial σ (Localization.Away e))),
      e ≠ 0 ∧
      (G : Set (MvPolynomial σ B)) ⊆ M ∧
      (∀ g ∈ G_e, m.Monic g) ∧
      m.IsGroebnerBasis (G_e : Set (MvPolynomial σ (Localization.Away e)))
        (M.map (MvPolynomial.map (algebraMap B (Localization.Away e)))) ∧
      Ideal.span (G_e : Set (MvPolynomial σ (Localization.Away e))) =
        Ideal.span (MvPolynomial.map (algebraMap B (Localization.Away e)) ''
          (G : Set (MvPolynomial σ B))) := by
  classical
  let Q := FractionRing B
  let M_Q : Ideal (MvPolynomial σ Q) := M.map (MvPolynomial.map (algebraMap B Q))
  obtain ⟨G_Q, hmonic_Q, hGB_Q⟩ := m.exists_finset_monic_isGroebnerBasis M_Q
  have hclear : ∀ g : G_Q, ∃ (d : nonZeroDivisors B) (h : MvPolynomial σ B),
      h ∈ M ∧ MvPolynomial.map (algebraMap B Q) h = MvPolynomial.C (algebraMap B Q d) * g.1 :=
    fun g ↦ exists_mem_and_map_eq_C_mul_of_mem_map (nonZeroDivisors B) (hGB_Q.subset g.2)
  choose d hpoly hh_mem hh_eq using hclear
  let e : B := ∏ g : G_Q, (d g : B)
  have he : e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ nonZeroDivisors.coe_ne_zero (d g)
  let G : Finset (MvPolynomial σ B) := Finset.univ.image hpoly
  have hGM : (G : Set (MvPolynomial σ B)) ⊆ M := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨g, -, rfl⟩ := hp
    exact hh_mem g
  let B_e := Localization.Away e
  let _ : Algebra B_e Q := Localization.Away.algebraOfIsFractionRing Q he
  have _ : IsScalarTower B B_e Q := Localization.Away.isScalarTower_of_isFractionRing Q he
  have _ : IsFractionRing B_e Q := Localization.Away.isFractionRing Q he
  have _ : IsDomain B_e := IsLocalization.Away.isDomain B_e he
  have hψ_inj : Function.Injective (algebraMap B_e Q) := IsFractionRing.injective B_e Q
  have hψ_comp : (algebraMap B_e Q).comp (algebraMap B B_e) = algebraMap B Q :=
    RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply B B_e Q x).symm
  have hd_unit : ∀ g : G_Q, IsUnit (algebraMap B B_e (d g : B)) := fun g ↦ by
    have hdvd : (d g : B) ∣ e :=
      Finset.dvd_prod_of_mem (fun x : G_Q ↦ (d x : B)) (Finset.mem_univ g)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap B B_e) hdvd)
      (IsLocalization.Away.algebraMap_isUnit e)
  let uinv : G_Q → B_e := fun g ↦ (((hd_unit g).unit⁻¹ : B_eˣ) : B_e)
  have huinv_mul : ∀ g : G_Q, uinv g * algebraMap B B_e (d g : B) = 1 :=
    fun g ↦ IsUnit.val_inv_mul (hd_unit g)
  have hmul_uinv : ∀ g : G_Q, algebraMap B B_e (d g : B) * uinv g = 1 :=
    fun g ↦ IsUnit.mul_val_inv (hd_unit g)
  let g_e : G_Q → MvPolynomial σ B_e := fun g ↦
    MvPolynomial.C (uinv g) * MvPolynomial.map (algebraMap B B_e) (hpoly g)
  let G_e : Finset (MvPolynomial σ B_e) := Finset.univ.image g_e
  have hmap_ge : ∀ g : G_Q, MvPolynomial.map (algebraMap B_e Q) (g_e g) = g.1 := fun g ↦ by
    have hdu : algebraMap B_e Q (uinv g) * algebraMap B Q (d g : B) = 1 := by
      have h1 : algebraMap B_e Q (uinv g * algebraMap B B_e (d g : B)) = 1 := by
        rw [huinv_mul g, map_one]
      rwa [map_mul, ← IsScalarTower.algebraMap_apply B B_e Q (d g : B)] at h1
    calc MvPolynomial.map (algebraMap B_e Q) (g_e g)
        = MvPolynomial.C (algebraMap B_e Q (uinv g)) *
            MvPolynomial.map ((algebraMap B_e Q).comp (algebraMap B B_e)) (hpoly g) := by
          simp [g_e, MvPolynomial.map_map]
      _ = MvPolynomial.C (algebraMap B_e Q (uinv g)) *
            (MvPolynomial.C (algebraMap B Q (d g : B)) * g.1) := by
          rw [hψ_comp, hh_eq g]
      _ = MvPolynomial.C (algebraMap B_e Q (uinv g) * algebraMap B Q (d g : B)) *
            g.1 := by
          rw [← mul_assoc, ← MvPolynomial.C_mul]
      _ = g.1 := by rw [hdu, MvPolynomial.C_1, one_mul]
  have hG_e_monic : ∀ f ∈ G_e, m.Monic f := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hf
    rw [MonomialOrder.Monic]
    apply hψ_inj
    rw [← m.leadingCoeff_map_of_injective hψ_inj, hmap_ge g,
      (hmonic_Q g.1 g.2).leadingCoeff_eq_one, map_one]
  have hspan_eq :
      Ideal.span (G_e : Set (MvPolynomial σ B_e)) =
        Ideal.span (MvPolynomial.map (algebraMap B B_e) '' (G : Set (MvPolynomial σ B))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro f hf
      rw [Finset.mem_coe, Finset.mem_image] at hf
      obtain ⟨g, -, rfl⟩ := hf
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨hpoly g,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ g)), rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨g, -, rfl⟩ := hp
      have hrecover : MvPolynomial.map (algebraMap B B_e) (hpoly g) =
          MvPolynomial.C (algebraMap B B_e (d g : B)) * g_e g := by
        simp only [g_e, ← mul_assoc, ← MvPolynomial.C_mul]
        rw [hmul_uinv g, MvPolynomial.C_1, one_mul]
      rw [hrecover]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ g))))
  have hG_e_sub :
      (G_e : Set (MvPolynomial σ B_e)) ⊆ M.map (MvPolynomial.map (algebraMap B B_e)) := by
    intro f hf
    have hmem : f ∈ Ideal.span (G_e : Set (MvPolynomial σ B_e)) := Ideal.subset_span hf
    rw [hspan_eq] at hmem
    exact Ideal.span_le.mpr (Set.image_subset_iff.mpr fun p hp ↦
      Ideal.mem_map_of_mem _ (hGM hp)) hmem
  have hGB_e :
      m.IsGroebnerBasis (G_e : Set (MvPolynomial σ B_e))
        (M.map (MvPolynomial.map (algebraMap B B_e))) := by
    rw [← m.isGroebnerBasis_map_iff hψ_inj
      (fun f hf _ ↦ (hG_e_monic f hf).leadingCoeff_eq_one ▸ isUnit_one) hG_e_sub]
    have himg : MvPolynomial.map (algebraMap B_e Q) '' (G_e : Set (MvPolynomial σ B_e)) =
        (G_Q : Set (MvPolynomial σ Q)) := by
      ext p
      simp only [G_e, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
        Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        rw [hmap_ge g]
        exact g.2
      · intro hp
        exact ⟨g_e ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, hmap_ge ⟨p, hp⟩⟩
    have hMe_map :
        (M.map (MvPolynomial.map (algebraMap B B_e))).map (MvPolynomial.map (algebraMap B_e Q)) =
          M_Q := by
      have hmap_comp :
          (MvPolynomial.map (algebraMap B_e Q)).comp (MvPolynomial.map (algebraMap B B_e)) =
            MvPolynomial.map (σ := σ) (algebraMap B Q) :=
        RingHom.ext fun p ↦ (MvPolynomial.map_map (algebraMap B B_e) (algebraMap B_e Q) p).trans
          (by rw [hψ_comp])
      rw [Ideal.map_map, hmap_comp]
    rwa [himg, hMe_map]
  exact ⟨e, G, G_e, he, hGM, hG_e_monic, hGB_e, hspan_eq⟩

end MonomialOrder

namespace MvPolynomial

/-- **Polynomial generic finite generation (saturation form)**: over any integral domain `B` (not
assumed Noetherian) and finite variable type `σ`, every ideal `M : Ideal (MvPolynomial σ B)`
admits a nonzero element `e ∈ B` and a finite subset `G : Finset (MvPolynomial σ B)` with
`(G : Set _) ⊆ M` such that every `f ∈ M` satisfies `C (e ^ m) * f ∈ Ideal.span G` for some
`m : ℕ`. -/
theorem exists_ne_zero_pow_smul_mem_span {σ B : Type*} [Finite σ] [CommRing B] [IsDomain B]
    (M : Ideal (MvPolynomial σ B)) :
    ∃ (e : B) (G : Finset (MvPolynomial σ B)),
      e ≠ 0 ∧
      (G : Set (MvPolynomial σ B)) ⊆ M ∧
      ∀ f ∈ M, ∃ m : ℕ,
        MvPolynomial.C (e ^ m) * f ∈ Ideal.span (G : Set (MvPolynomial σ B)) := by
  let ord : MonomialOrder σ := monomialOrderOfFinite σ
  obtain ⟨e, G, G_e, he, hGM, -, hGB_e, hspan_eq⟩ :=
    MonomialOrder.exists_ne_zero_monic_isGroebnerBasis_away ord M
  refine ⟨e, G, he, hGM, fun f hf ↦ ?_⟩
  let B_e := Localization.Away e
  have hf_mem : MvPolynomial.map (algebraMap B B_e) f ∈
      (Ideal.span (G : Set (MvPolynomial σ B))).map (MvPolynomial.map (algebraMap B B_e)) := by
    rw [Ideal.map_span, ← hspan_eq, ← hGB_e.ideal_eq_span]
    exact Ideal.mem_map_of_mem _ hf
  obtain ⟨⟨_, m, rfl⟩, h, hh_mem, hh_eq⟩ :=
    exists_mem_and_map_eq_C_mul_of_mem_map (Submonoid.powers e) hf_mem
  have hinj : Function.Injective (algebraMap B B_e) :=
    IsLocalization.injective B_e (powers_le_nonZeroDivisors_of_noZeroDivisors he)
  have heq : h = MvPolynomial.C (e ^ m) * f := by
    apply MvPolynomial.map_injective (algebraMap B B_e) hinj
    simpa only [map_mul, MvPolynomial.map_C] using hh_eq
  exact ⟨m, heq ▸ hh_mem⟩

/-- **Polynomial generic finite generation (localization and saturation forms)**: over any integral
domain `B` (not assumed Noetherian) and finite variable type `σ`, every ideal
`M : Ideal (MvPolynomial σ B)` admits a nonzero element `e ∈ B` and a finite subset
`G : Finset (MvPolynomial σ B)` with `(G : Set _) ⊆ M` satisfying both denominator-clearing into
`Ideal.span G` and `M.map (map (algebraMap B B_e)) = Ideal.span (map (algebraMap B B_e) '' G)` for
every localization `B_e` of `B` away from `e`. -/
theorem exists_ne_zero_span_away_eq {σ : Type*} {B : Type u} [Finite σ] [CommRing B] [IsDomain B]
    (M : Ideal (MvPolynomial σ B)) :
    ∃ (e : B) (G : Finset (MvPolynomial σ B)),
      e ≠ 0 ∧
      (G : Set (MvPolynomial σ B)) ⊆ M ∧
      (∀ f ∈ M, ∃ m : ℕ,
        MvPolynomial.C (e ^ m) * f ∈ Ideal.span (G : Set (MvPolynomial σ B))) ∧
      ∀ (B_e : Type u₁) [CommRing B_e] [Algebra B B_e] [IsLocalization.Away e B_e],
        M.map (MvPolynomial.map (algebraMap B B_e)) =
          Ideal.span (MvPolynomial.map (algebraMap B B_e) '' (G : Set (MvPolynomial σ B))) := by
  obtain ⟨e, G, he, hGM, hsat⟩ := exists_ne_zero_pow_smul_mem_span M
  refine ⟨e, G, he, hGM, hsat, fun B_e _ _ _ ↦
    map_eq_span_image_of_pow_mul_mem (MvPolynomial.map (algebraMap B B_e))
      (r := MvPolynomial.C e) hGM ?_ ?_⟩
  · rw [MvPolynomial.map_C]
    exact (IsLocalization.Away.algebraMap_isUnit e).map MvPolynomial.C
  · intro f hf
    obtain ⟨m, hm⟩ := hsat f hf
    exact ⟨m, by rwa [← map_pow]⟩

end MvPolynomial

namespace Algebra.FiniteType

/-- **Generic ideal finite generation (saturation form)**: let `B` be an arbitrary integral domain
(not assumed Noetherian), `A` a commutative finite-type `B`-algebra, and `L : Ideal A` any ideal of
`A`. There exist a nonzero element `e ∈ B` and a finite subset `G : Finset A` with `(G : Set A) ⊆ L`
such that for every `x ∈ L`, `e ^ m • x ∈ Ideal.span (G : Set A)` for some `m : ℕ`. -/
theorem exists_ne_zero_pow_smul_mem_span {B A : Type*} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] (L : Ideal A) :
    ∃ (e : B) (G : Finset A),
      e ≠ 0 ∧
      (G : Set A) ⊆ L ∧
      ∀ x ∈ L, ∃ m : ℕ, e ^ m • x ∈ Ideal.span (G : Set A) := by
  classical
  obtain ⟨n, ρ, hρ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType B A›
  obtain ⟨e, G₀, he, hG₀, hsat⟩ :=
    MvPolynomial.exists_ne_zero_pow_smul_mem_span (L.comap ρ.toRingHom)
  refine ⟨e, G₀.image ρ, he, ?_, fun x hx ↦ ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_image] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact hG₀ hp
  · obtain ⟨p, rfl⟩ := hρ x
    obtain ⟨m, hm⟩ := hsat p hx
    refine ⟨m, ?_⟩
    have hmap : ρ (MvPolynomial.C (e ^ m) * p) ∈
        (Ideal.span (G₀ : Set (MvPolynomial (Fin n) B))).map ρ.toRingHom :=
      Ideal.mem_map_of_mem ρ.toRingHom hm
    rw [Ideal.map_span] at hmap
    have hcoe : (ρ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) B))) =
        ((G₀.image ρ : Finset A) : Set A) := by
      rw [Finset.coe_image]
      rfl
    rw [hcoe, ← MvPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower] at hmap
    exact hmap

/-- **Generic ideal finite generation (localization and saturation forms)**: let `B` be an arbitrary
integral domain (not assumed Noetherian), `A` a commutative finite-type `B`-algebra, and
`L : Ideal A` any ideal of `A`. There exist a nonzero element `e ∈ B` and a finite subset
`G : Finset A` with `(G : Set A) ⊆ L` such that every `x ∈ L` satisfies
`e ^ m • x ∈ Ideal.span (G : Set A)` for some `m : ℕ`, and for every away localization `A_e` of `A`
at `algebraMap B A e`, `L.map (algebraMap A A_e) = Ideal.span (algebraMap A A_e '' (G : Set A))`. -/
theorem exists_ne_zero_ideal_span_away_eq {B : Type u} {A : Type v} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] (L : Ideal A) :
    ∃ (e : B) (G : Finset A),
      e ≠ 0 ∧
      (G : Set A) ⊆ L ∧
      (∀ x ∈ L, ∃ m : ℕ, e ^ m • x ∈ Ideal.span (G : Set A)) ∧
      ∀ (A_e : Type u₁) [CommRing A_e] [Algebra A A_e]
        [IsLocalization.Away (algebraMap B A e) A_e],
        L.map (algebraMap A A_e) = Ideal.span (algebraMap A A_e '' (G : Set A)) := by
  obtain ⟨e, G, he, hGL, hsat⟩ := exists_ne_zero_pow_smul_mem_span (B := B) L
  refine ⟨e, G, he, hGL, hsat, fun A_e _ _ _ ↦
    map_eq_span_image_of_pow_mul_mem (algebraMap A A_e) (r := algebraMap B A e) hGL
      (IsLocalization.Away.algebraMap_isUnit (algebraMap B A e)) fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsat x hx
  exact ⟨m, by rwa [Algebra.smul_def, map_pow] at hm⟩

/-- Every ideal `L` of a commutative finite-type algebra `A` over an arbitrary integral domain `B`
becomes finitely generated (`Ideal.FG`) after inverting a single nonzero element `e ∈ B`. -/
theorem exists_ne_zero_fg_map_away {B : Type u} {A : Type v} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] (L : Ideal A) :
    ∃ e : B, e ≠ 0 ∧
      ∀ (A_e : Type u₁) [CommRing A_e] [Algebra A A_e]
        [IsLocalization.Away (algebraMap B A e) A_e],
        (L.map (algebraMap A A_e)).FG := by
  classical
  obtain ⟨e, G, he, -, -, hloc⟩ := exists_ne_zero_ideal_span_away_eq.{u, v, u₁} (B := B) L
  refine ⟨e, he, fun A_e _ _ _ ↦ ⟨G.image (algebraMap A A_e), ?_⟩⟩
  rw [Finset.coe_image, ← hloc A_e]

end Algebra.FiniteType

/-! ### Generic Freeness and Generic Flatness over Reduced Noetherian Rings and Integral Domains -/

namespace Module

/-- Over a reduced Noetherian commutative ring `R`, for any finite module `M` over a commutative
finite-type `R`-algebra `A` and any minimal prime `p ∈ minimalPrimes R`, there exists `r ∉ p` such
that the basic open set `PrimeSpectrum.basicOpen r` is contained in `Module.freeLocus R M` and
`LocalizedModule (Submonoid.powers r) M` is a flat `Localization.Away r`-module. -/
theorem exists_notMem_basicOpen_subset_freeLocus_of_mem_minimalPrimes
    {R A : Type*} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    ∃ r ∉ p,
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ Module.freeLocus R M ∧
      Module.Flat (Localization.Away r) (LocalizedModule (Submonoid.powers r) M) := by
  have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (B := A) M hp
  obtain ⟨_, ⟨r, rfl⟩, hrp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hnhds
  refine ⟨r, hrp, hsub, ?_⟩
  apply Module.flat_of_localized_maximal
  intro P hP
  have hPrime : P.IsPrime := hP.isPrime
  let x : PrimeSpectrum (Localization.Away r) := ⟨P, hPrime⟩
  have hx_mem : x ∈ Module.freeLocus (Localization.Away r)
      (LocalizedModule (Submonoid.powers r) M) := by
    rw [Module.freeLocus_localization]
    apply hsub
    dsimp only
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact ⟨x, rfl⟩
  have _ : Module.Free (Localization.AtPrime P)
      (LocalizedModule P.primeCompl (LocalizedModule (Submonoid.powers r) M)) := hx_mem
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).mp inferInstance

end Module

section NonNoetherianGenericFreeness

/-- Any subsingleton module over a ring is free (indexed by `Empty`). -/
private theorem free_of_subsingleton (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Free R M :=
  Module.Free.of_equiv
    ({ toFun := fun _ ↦ 0
       invFun := fun _ ↦ 0
       map_add' := fun _ _ ↦ (zero_add 0).symm
       map_smul' := fun _ _ ↦ by simp
       left_inv := fun _ ↦ Subsingleton.elim _ _
       right_inv := fun _ ↦ Subsingleton.elim _ _ } : (Empty →₀ R) ≃ₗ[R] M)

/-- Extension stability of `Module.Free`: if a submodule `L ≤ M` and the quotient `M ⧸ L` are both
free over `R`, then `M` is free over `R`. -/
private theorem free_of_submodule_quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) [Module.Free R L] [Module.Free R (M ⧸ L)] :
    Module.Free R M := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective L.mkQ L.range_mkQ
  have hσ_apply (q : M ⧸ L) : L.mkQ (σ q) = q := LinearMap.congr_fun hσ q
  let e : (L × (M ⧸ L)) ≃ₗ[R] M :=
    { toFun := fun p ↦ (p.1 : M) + σ p.2
      invFun := fun x ↦
        (⟨x - σ (L.mkQ x), by
            have hmem : x - σ (L.mkQ x) ∈ LinearMap.ker L.mkQ := by
              rw [LinearMap.mem_ker, map_sub, hσ_apply, sub_self]
            rwa [L.ker_mkQ] at hmem⟩,
          L.mkQ x)
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, map_smul, RingHom.id_apply,
          smul_add]
      left_inv := fun ⟨a, b⟩ ↦ by
        have hmk : L.mkQ ((a : M) + σ b) = b := by
          rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr a.2, zero_add,
            hσ_apply]
        ext
        · simp [hmk]
        · exact hmk
      right_inv := fun x ↦ sub_add_cancel x (σ (L.mkQ x)) }
  exact Module.Free.of_equiv e

/-- Base change of freeness of `LocalizedModule` from `b₁` to a multiple `b₁ * b₂`. -/
private theorem free_localizedModule_away_mul_left {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] {b₁ : B} (b₂ : B)
    [Module.Free (Localization.Away b₁) (LocalizedModule (Submonoid.powers b₁) M)] :
    Module.Free (Localization.Away (b₁ * b₂)) (LocalizedModule (Submonoid.powers (b₁ * b₂)) M) := by
  let B₁ := Localization.Away b₁
  let B₁₂ := Localization.Away (b₁ * b₂)
  let _ : Algebra B₁ B₁₂ := (IsLocalization.Away.awayToAwayRight b₁ b₂).toAlgebra
  have _ : IsScalarTower B B₁ B₁₂ :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (IsLocalization.Away.awayToAwayRight_eq b₁ b₂ x).symm)
  have _ : Module.Free B₁ (B₁ ⊗[B] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers b₁) M)
  have _ : Module.Free B₁₂ (B₁₂ ⊗[B] M) :=
    Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange B B₁ B₁₂ B₁₂ M)
  exact Module.Free.of_equiv
    (LocalizedModule.equivTensorProduct (Submonoid.powers (b₁ * b₂)) M).symm

private theorem free_localizedModule_away_mul_right {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] (b₁ : B) {b₂ : B}
    [Module.Free (Localization.Away b₂) (LocalizedModule (Submonoid.powers b₂) M)] :
    Module.Free (Localization.Away (b₁ * b₂)) (LocalizedModule (Submonoid.powers (b₁ * b₂)) M) := by
  have h := free_localizedModule_away_mul_left (M := M) (b₁ := b₂) b₁
  rwa [mul_comm] at h

/-- Canonical `Localization.Away e`-linear isomorphism (`e ≠ 0` in a domain `B`) between
`LocalizedModule (Submonoid.powers e) (MvPolynomial σ B ⧸ I)` and
`MvPolynomial σ (Localization.Away e) ⧸ I.map (MvPolynomial.map (algebraMap B _))`. -/
private noncomputable def localizedModuleQuotientMvPolynomialEquiv {σ B : Type*} [CommRing B]
    [IsDomain B] {e : B} (he : e ≠ 0) (I : Ideal (MvPolynomial σ B)) :
    LocalizedModule (Submonoid.powers e) (MvPolynomial σ B ⧸ I) ≃ₗ[Localization.Away e]
      (MvPolynomial σ (Localization.Away e) ⧸
        I.map (MvPolynomial.map (algebraMap B (Localization.Away e)))) := by
  let S := Submonoid.powers e
  let B_e := Localization.Away e
  let I_e : Ideal (MvPolynomial σ B_e) := I.map (MvPolynomial.map (algebraMap B B_e))
  let π : MvPolynomial σ B →ₐ[B] (MvPolynomial σ B_e ⧸ I_e) :=
    (Ideal.Quotient.mkₐ B_e I_e).restrictScalars B |>.comp
      (MvPolynomial.mapAlgHom (Algebra.ofId B B_e))
  have hker : I ≤ RingHom.ker π.toRingHom := fun p hp ↦ by
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.mapAlgHom_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hp
  let g : (MvPolynomial σ B ⧸ I) →ₗ[B] (MvPolynomial σ B_e ⧸ I_e) :=
    (Ideal.Quotient.liftₐ I π hker).toLinearMap
  have hinj : Function.Injective (algebraMap B B_e) :=
    IsLocalization.injective B_e (powers_le_nonZeroDivisors_of_noZeroDivisors he)
  have _ : IsLocalizedModule S g := by
    rw [isLocalizedModule_iff]
    refine ⟨fun s ↦ ?_, fun x ↦ ?_, fun {y₁ y₂} hy ↦ ?_⟩
    · rw [Module.End.isUnit_iff]
      have hu : IsUnit (algebraMap B B_e s.1) := IsLocalization.map_units B_e s
      let uinv : B_e := ((hu.unit⁻¹ : B_eˣ) : B_e)
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ⟨uinv • q, ?_⟩⟩
      · have hq' : algebraMap B B_e s.1 • q₁ = algebraMap B B_e s.1 • q₂ := by
          simpa only [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul] using hq
        simpa only [← mul_smul, uinv, IsUnit.val_inv_mul, one_smul] using congrArg (uinv • ·) hq'
      · change (s : B) • (uinv • q) = q
        rw [← IsScalarTower.algebraMap_smul B_e (s : B), ← mul_smul, IsUnit.mul_val_inv, one_smul]
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, f₀, hf₀⟩ := exists_C_mul_eq_map_of_isLocalization S f
      refine ⟨(Ideal.Quotient.mk I f₀, s), ?_⟩
      have hsmul : (s : B) • Ideal.Quotient.mk I_e f =
          Ideal.Quotient.mk I_e (MvPolynomial.C (algebraMap B B_e s.1) * f) := by
        change (s : B) • (Ideal.Quotient.mkₐ B_e I_e) f = _
        rw [← IsScalarTower.algebraMap_smul B_e (s : B), ← map_smul,
          MvPolynomial.smul_eq_C_mul, Ideal.Quotient.mkₐ_eq_mk]
      rw [Submonoid.smul_def, hsmul, ← hf₀]
      rfl
    · obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have hsub : g (Ideal.Quotient.mk I (f₁ - f₂)) = 0 := by
        rw [map_sub (Ideal.Quotient.mk I) f₁ f₂, map_sub, hy, sub_self]
      have hmem : MvPolynomial.map (algebraMap B B_e) (f₁ - f₂) ∈ I_e :=
        Ideal.Quotient.eq_zero_iff_mem.mp hsub
      obtain ⟨s, h, hhI, hheq⟩ := exists_mem_and_map_eq_C_mul_of_mem_map S hmem
      have heq_B : h = MvPolynomial.C (s : B) * (f₁ - f₂) := by
        apply MvPolynomial.map_injective (algebraMap B B_e) hinj
        simpa only [map_mul, MvPolynomial.map_C] using hheq
      refine ⟨s, ?_⟩
      rw [← sub_eq_zero]
      change Ideal.Quotient.mk I ((s : B) • f₁) - Ideal.Quotient.mk I ((s : B) • f₂) = 0
      rw [← map_sub, ← smul_sub, MvPolynomial.smul_eq_C_mul, Ideal.Quotient.eq_zero_iff_mem,
        ← heq_B]
      exact hhI
  exact (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (MvPolynomial σ B ⧸ I)) g)
    |>.extendScalarsOfIsLocalization S B_e

/-- Cyclic case of generic freeness over an arbitrary integral domain `B`: for any ideal
`I : Ideal (MvPolynomial σ B)` in finitely many variables, there exists `e ≠ 0` in `B` such that
`LocalizedModule (Submonoid.powers e) (MvPolynomial σ B ⧸ I)` is free over `Localization.Away e`. -/
private theorem exists_ne_zero_free_localizedModule_quotient_mvPolynomial {σ B : Type*} [Finite σ]
    [CommRing B] [IsDomain B] (I : Ideal (MvPolynomial σ B)) :
    ∃ e : B, e ≠ 0 ∧
      Module.Free (Localization.Away e)
        (LocalizedModule (Submonoid.powers e) (MvPolynomial σ B ⧸ I)) := by
  let ord : MonomialOrder σ := monomialOrderOfFinite σ
  obtain ⟨e, -, G_e, he, -, hmonic, hGB, -⟩ :=
    MonomialOrder.exists_ne_zero_monic_isGroebnerBasis_away ord I
  refine ⟨e, he, ?_⟩
  have hunit : ∀ g ∈ (G_e : Set (MvPolynomial σ (Localization.Away e))),
      g ≠ 0 → IsUnit (ord.leadingCoeff g) :=
    fun g hg _ ↦ (hmonic g hg).leadingCoeff_eq_one ▸ isUnit_one
  have _ : Module.Free (Localization.Away e)
      (MvPolynomial σ (Localization.Away e) ⧸
        I.map (MvPolynomial.map (algebraMap B (Localization.Away e)))) :=
    Module.Free.of_basis (hGB.basisQuotient hunit)
  exact Module.Free.of_equiv (localizedModuleQuotientMvPolynomialEquiv he I).symm

/-- Exactness helper: localizing a `B`-submodule `N ≤ M` at `S` realizes `LocalizedModule S N` as
the kernel of `LocalizedModule.map S N.mkQ`, giving freeness of `LocalizedModule S M` whenever
`LocalizedModule S N` and `LocalizedModule S (M ⧸ N)` are free over `Localization S`. -/
private theorem free_localizedModule_of_submodule_quotient {B M : Type*} [CommRing B]
    [AddCommGroup M] [Module B M] (S : Submonoid B) (N : Submodule B M)
    [Module.Free (Localization S) (LocalizedModule S N)]
    [Module.Free (Localization S) (LocalizedModule S (M ⧸ N))] :
    Module.Free (Localization S) (LocalizedModule S M) := by
  let ι := LocalizedModule.map S N.subtype
  let π := LocalizedModule.map S N.mkQ
  have hι : Function.Injective ι := LocalizedModule.map_injective S N.subtype N.injective_subtype
  have hπ : Function.Surjective π := LocalizedModule.map_surjective S N.mkQ N.mkQ_surjective
  have hrange_eq_ker : LinearMap.range ι = LinearMap.ker π := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      induction z using LocalizedModule.induction_on with
      | h y s =>
        rw [LinearMap.mem_ker]
        simp only [ι, π, LocalizedModule.map_mk, Submodule.coe_subtype, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N).mpr y.2, LocalizedModule.zero_mk]
    · intro x hx
      induction x using LocalizedModule.induction_on with
      | h m s =>
        rw [LinearMap.mem_ker, LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1,
          LocalizedModule.mk_eq] at hx
        obtain ⟨t, ht⟩ := hx
        simp only [Submonoid.smul_def, one_smul, smul_zero, ← map_smul] at ht
        have htm : (t : B) • m ∈ N := by
          rw [← N.ker_mkQ, LinearMap.mem_ker]
          exact ht
        refine ⟨LocalizedModule.mk ⟨(t : B) • m, htm⟩ (t * s), ?_⟩
        simp only [ι, LocalizedModule.map_mk, Submodule.coe_subtype, LocalizedModule.mk_eq]
        exact ⟨1, by simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul,
          smul_smul, mul_comm (s : B) (t : B)]⟩
  let L : Submodule (Localization S) (LocalizedModule S M) := LinearMap.range ι
  have _ : Module.Free (Localization S) L :=
    Module.Free.of_equiv (LinearEquiv.ofInjective ι hι)
  have _ : Module.Free (Localization S) (LocalizedModule S M ⧸ L) :=
    Module.Free.of_equiv
      ((Submodule.quotEquivOfEq L (LinearMap.ker π) hrange_eq_ker).trans
        (LinearMap.quotKerEquivOfSurjective π hπ)).symm
  exact free_of_submodule_quotient L

/-- Induction on the number of polynomial-algebra module generators `t : ℕ` proving generic
freeness over an arbitrary integral domain `B`. -/
private theorem exists_ne_zero_free_localizedModule_of_span_fin {B : Type*} [CommRing B]
    [IsDomain B] {n : ℕ} :
    ∀ (t : ℕ) {M : Type*} [AddCommGroup M] [Module B M] [Module (MvPolynomial (Fin n) B) M]
      [IsScalarTower B (MvPolynomial (Fin n) B) M] (v : Fin t → M),
      Submodule.span (MvPolynomial (Fin n) B) (Set.range v) = ⊤ →
      ∃ b : B, b ≠ 0 ∧ Module.Free (Localization.Away b) (LocalizedModule (Submonoid.powers b) M)
  | 0, M, _, _, _, _, v, hv => by
    have _ : Subsingleton M := by
      rw [Set.range_eq_empty, Submodule.span_empty] at hv
      exact ⟨fun x y ↦ by
        rw [(Submodule.mem_bot _).mp (hv ▸ Submodule.mem_top : x ∈ _),
          (Submodule.mem_bot _).mp (hv ▸ Submodule.mem_top : y ∈ _)]⟩
    have _ : Subsingleton (LocalizedModule (Submonoid.powers (1 : B)) M) :=
      ⟨fun x y ↦ by
        induction x using LocalizedModule.induction_on with
        | h m₁ s₁ =>
          induction y using LocalizedModule.induction_on with
          | h m₂ s₂ =>
            rw [Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0, LocalizedModule.zero_mk,
              LocalizedModule.zero_mk]⟩
    exact ⟨1, one_ne_zero,
      free_of_subsingleton (Localization.Away (1 : B))
        (LocalizedModule (Submonoid.powers (1 : B)) M)⟩
  | t + 1, M, _, _, _, _, v, hv => by
    let P := MvPolynomial (Fin n) B
    let N : Submodule P M := Submodule.span P (Set.range fun i : Fin t ↦ v i.castSucc)
    have hN_span : Submodule.span P (Set.range fun i : Fin t ↦
        (⟨v i.castSucc, Submodule.subset_span ⟨i, rfl⟩⟩ : N)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      rintro ⟨x, hx⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
      | smul p x _ ihx => exact Submodule.smul_mem _ p ihx
    obtain ⟨b₁, hb₁, hfree₁⟩ := exists_ne_zero_free_localizedModule_of_span_fin t
      (M := N) (fun i ↦ ⟨v i.castSucc, Submodule.subset_span ⟨i, rfl⟩⟩) hN_span
    let q₀ : M ⧸ N := N.mkQ (v (Fin.last t))
    let φ : P →ₗ[P] M ⧸ N := LinearMap.toSpanSingleton P (M ⧸ N) q₀
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨x, rfl⟩ := N.mkQ_surjective q
      have hx : x ∈ Submodule.span P (Set.range v) := hv ▸ Submodule.mem_top
      change N.mkQ x ∈ LinearMap.range φ
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · rw [Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨j, rfl⟩)]
          exact ⟨0, map_zero φ⟩
        · exact ⟨1, one_smul P q₀⟩
      | zero => rw [map_zero]; exact (LinearMap.range φ).zero_mem
      | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
      | smul p y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ p ihy
    let I : Ideal P := LinearMap.ker φ
    let e_quot_B : (P ⧸ I) ≃ₗ[B] (M ⧸ N) :=
      (LinearMap.quotKerEquivOfSurjective φ hφ_surj).restrictScalars B
    obtain ⟨b₂, hb₂, hfree_PI⟩ := exists_ne_zero_free_localizedModule_quotient_mvPolynomial I
    have _ : Module.Free (Localization.Away b₂)
        (LocalizedModule (Submonoid.powers b₂) (M ⧸ N)) :=
      Module.Free.of_equiv
        (IsLocalizedModule.mapEquiv (Submonoid.powers b₂)
          (LocalizedModule.mkLinearMap (Submonoid.powers b₂) (P ⧸ I))
          (LocalizedModule.mkLinearMap (Submonoid.powers b₂) (M ⧸ N))
          (Localization.Away b₂) e_quot_B)
    let N_B : Submodule B M := N.restrictScalars B
    have _ : Module.Free (Localization.Away b₁) (LocalizedModule (Submonoid.powers b₁) N_B) :=
      hfree₁
    have _ : Module.Free (Localization.Away b₂)
        (LocalizedModule (Submonoid.powers b₂) (M ⧸ N_B)) :=
      Module.Free.of_equiv
        (IsLocalizedModule.mapEquiv (Submonoid.powers b₂)
          (LocalizedModule.mkLinearMap (Submonoid.powers b₂) (M ⧸ N))
          (LocalizedModule.mkLinearMap (Submonoid.powers b₂) (M ⧸ N_B))
          (Localization.Away b₂) (Submodule.Quotient.restrictScalarsEquiv B N).symm)
    have _ : Module.Free (Localization.Away (b₁ * b₂))
        (LocalizedModule (Submonoid.powers (b₁ * b₂)) N_B) :=
      free_localizedModule_away_mul_left (M := N_B) b₂
    have _ : Module.Free (Localization.Away (b₁ * b₂))
        (LocalizedModule (Submonoid.powers (b₁ * b₂)) (M ⧸ N_B)) :=
      free_localizedModule_away_mul_right (M := M ⧸ N_B) b₁
    exact ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂,
      free_localizedModule_of_submodule_quotient (Submonoid.powers (b₁ * b₂)) N_B⟩

/-- Canonical `B_b`-linear equivalence `(B_b ⊗[B] A) ≃ₗ[B_b] A_b` for compatible away localizations
`B_b` at `b` and `A_b` at `algebraMap B A b`. -/
private noncomputable def tensorAwayLinearEquiv {B A B_b A_b : Type*} [CommRing B] [CommRing A]
    [Algebra B A] {b : B} [CommRing B_b] [Algebra B B_b] [IsLocalization.Away b B_b]
    [CommRing A_b] [Algebra B A_b] [Algebra A A_b] [IsScalarTower B A A_b]
    [IsLocalization.Away (algebraMap B A b) A_b] [Algebra B_b A_b] [IsScalarTower B B_b A_b] :
    (B_b ⊗[B] A) ≃ₗ[B_b] A_b := by
  let e_alg : (A ⊗[B] B_b) ≃ₐ[A] A_b :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap B A b)) (A ⊗[B] B_b) A_b
  let e_right : (A ⊗[B] B_b) ≃ₗ[B] A_b :=
    { toFun := e_alg
      invFun := e_alg.symm
      map_add' := map_add e_alg
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply B A (A ⊗[B] B_b) r, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply B A A_b r, ← Algebra.smul_def]
      left_inv := e_alg.left_inv
      right_inv := e_alg.right_inv }
  exact ((Algebra.TensorProduct.comm B B_b A).toLinearEquiv.trans e_right)
    |>.extendScalarsOfIsLocalization (Submonoid.powers b) B_b

end NonNoetherianGenericFreeness

namespace Algebra.FiniteType

/-- **Grothendieck's Generic Freeness over an arbitrary integral domain**: let `B` be an integral
domain (not assumed Noetherian), `A` a commutative finite-type `B`-algebra, and `M` a finitely
generated `A`-module. There exists a nonzero element `b ∈ B` such that
`LocalizedModule (Submonoid.powers b) M` is a **free** `Localization.Away b`-module, and in
particular `PrimeSpectrum.basicOpen b ⊆ Module.freeLocus B M`. -/
theorem exists_ne_zero_free_localizedModule_away {B A : Type*} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] (M : Type*) [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower B A M] [Module.Finite A M] :
    ∃ b : B, b ≠ 0 ∧
      Module.Free (Localization.Away b) (LocalizedModule (Submonoid.powers b) M) ∧
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) ⊆ Module.freeLocus B M := by
  obtain ⟨n, ρ, hρ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType B A›
  let P := MvPolynomial (Fin n) B
  let _ : Module P M := Module.compHom M ρ.toRingHom
  have _ : IsScalarTower B P M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change ρ (algebraMap B P r) • x = r • x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
  obtain ⟨t, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  have hvP : Submodule.span P (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ Submodule.span A (Set.range v) := hv ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul a y _ ihy =>
      obtain ⟨p, rfl⟩ := hρ a
      exact Submodule.smul_mem (Submodule.span P (Set.range v)) p ihy
  obtain ⟨b, hb, hfree⟩ := exists_ne_zero_free_localizedModule_of_span_fin t v hvP
  refine ⟨b, hb, hfree, ?_⟩
  intro q hq
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away b) b] at hq
  obtain ⟨x, rfl⟩ := hq
  rw [← Set.mem_preimage, ← Module.freeLocus_localization (Submonoid.powers b),
    Module.mem_freeLocus]
  have _ : Module.Free (Localization.AtPrime x.asIdeal)
      (Localization.AtPrime x.asIdeal ⊗[Localization.Away b]
        LocalizedModule (Submonoid.powers b) M) := inferInstance
  exact Module.Free.of_equiv (LocalizedModule.equivTensorProduct x.asIdeal.primeCompl _).symm

/-- **Generic flatness for modules over an arbitrary integral domain**: let `B` be an integral
domain (not assumed Noetherian), `A` a commutative finite-type `B`-algebra, and `M` a finitely
generated `A`-module. There exists a nonzero element `b ∈ B` such that
`LocalizedModule (Submonoid.powers b) M` is a **flat** `Localization.Away b`-module. -/
theorem exists_ne_zero_flat_localizedModule_away {B A : Type*} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] (M : Type*) [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower B A M] [Module.Finite A M] :
    ∃ b : B, b ≠ 0 ∧
      Module.Flat (Localization.Away b) (LocalizedModule (Submonoid.powers b) M) := by
  obtain ⟨b, hb, hfree, -⟩ := exists_ne_zero_free_localizedModule_away (B := B) (A := A) M
  exact ⟨b, hb, inferInstance⟩

/-- Internal helper deducing freeness of `E_b` over `S_b` once `Localization.Away b ⊗[B] A` is free
over `Localization.Away b`. -/
private theorem free_baseChange_away_of_free {B : Type u} {A : Type v} [CommRing B]
    [CommRing A] [Algebra B A] {b : B}
    [Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A)]
    (S : Type u₁) (E : Type u₂) [CommRing S] [Algebra B S] [CommRing E] [Algebra B E]
    [Algebra S E] [IsScalarTower B S E] (eSE : E ≃ₐ[S] S ⊗[B] A)
    (S_b : Type u₃) (E_b : Type u₄) [CommRing S_b] [Algebra S S_b]
    [IsLocalization.Away (algebraMap B S b) S_b]
    [CommRing E_b] [Algebra S E_b] [Algebra E E_b] [IsScalarTower S E E_b]
    [IsLocalization.Away (algebraMap B E b) E_b]
    [Algebra S_b E_b] [IsScalarTower S S_b E_b] :
    Module.Free S_b E_b := by
  let B_b := Localization.Away b
  let _ : Algebra B S_b := ((algebraMap S S_b).comp (algebraMap B S)).toAlgebra
  have _ : IsScalarTower B S S_b := IsScalarTower.of_algebraMap_eq' rfl
  have hb_unit : IsUnit (algebraMap B S_b b) := by
    rw [IsScalarTower.algebraMap_apply B S S_b b]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap B S b)
  let _ : Algebra B_b S_b := (IsLocalization.Away.lift b hb_unit).toAlgebra
  have _ : IsScalarTower B B_b S_b :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq b hb_unit x).symm
  have _ : Module.Free S_b (S_b ⊗[B] A) :=
    Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange B B_b S_b S_b A)
  have _ : Module.Free S_b (S_b ⊗[S] E) := by
    let e1 : (S_b ⊗[S] E) ≃ₗ[S_b] S_b ⊗[S] (S ⊗[B] A) :=
      AlgebraTensorModule.congr (LinearEquiv.refl S_b S_b) eSE.toLinearEquiv
    let e2 : S_b ⊗[S] (S ⊗[B] A) ≃ₗ[S_b] S_b ⊗[B] A :=
      AlgebraTensorModule.cancelBaseChange B S S_b S_b A
    exact Module.Free.of_equiv (e1.trans e2).symm
  have _ : IsLocalization.Away (algebraMap S E (algebraMap B S b)) E_b := by
    rwa [← IsScalarTower.algebraMap_apply B S E b]
  exact Module.Free.of_equiv
    (tensorAwayLinearEquiv (B := S) (A := E) (B_b := S_b) (A_b := E_b) (b := algebraMap B S b))

/-- Internal helper deducing flatness of `Localization.awayMap (algebraMap S E) (algebraMap B S b)`
from `Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A)`. -/
private theorem flat_awayMap_of_free {B : Type u} {A : Type v} [CommRing B] [CommRing A]
    [Algebra B A] {b : B}
    [Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A)]
    (S : Type u₁) (E : Type u₂) [CommRing S] [Algebra B S] [CommRing E] [Algebra B E]
    [Algebra S E] [IsScalarTower B S E] (eSE : E ≃ₐ[S] S ⊗[B] A) :
    (Localization.awayMap (algebraMap S E) (algebraMap B S b)).Flat := by
  rw [RingHom.Flat]
  let S_b := Localization.Away (algebraMap B S b)
  let E_b := Localization.Away (algebraMap S E (algebraMap B S b))
  let _ : Algebra S_b E_b := (Localization.awayMap (algebraMap S E) (algebraMap B S b)).toAlgebra
  have _ : IsScalarTower S S_b E_b := Localization.isScalarTower_awayMap E (algebraMap B S b)
  have _ : IsLocalization.Away (algebraMap B E b) E_b := by
    rw [IsScalarTower.algebraMap_apply B S E b]
    infer_instance
  have _ : Module.Free S_b E_b :=
    free_baseChange_away_of_free (B := B) (A := A) (b := b) S E eSE S_b E_b
  infer_instance

/-- **Algebra generic freeness over an arbitrary integral domain**: for any integral domain `B` (not
assumed Noetherian) and any commutative finite-type `B`-algebra `A`, there exists a nonzero element
`b ∈ B` such that for any away localizations `B_b` of `B` at `b` and `A_b` of `A` at
`algebraMap B A b` forming a compatible `B`-algebra tower, `A_b` is a **free** `B_b`-module. -/
theorem exists_ne_zero_free_away (B : Type u) (A : Type v) [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] :
    ∃ b : B, b ≠ 0 ∧
      ∀ (B_b : Type u₁) (A_b : Type u₂) [CommRing B_b] [Algebra B B_b] [IsLocalization.Away b B_b]
        [CommRing A_b] [Algebra B A_b] [Algebra A A_b] [IsScalarTower B A A_b]
        [IsLocalization.Away (algebraMap B A b) A_b]
        [Algebra B_b A_b] [IsScalarTower B B_b A_b],
        Module.Free B_b A_b := by
  obtain ⟨b, hb, hfree, -⟩ := exists_ne_zero_free_localizedModule_away (B := B) (A := A) A
  have _ : Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers b) A)
  refine ⟨b, hb, fun B_b A_b _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  have hId : IsLocalization.Away (algebraMap B B b) B_b := by simpa
  exact free_baseChange_away_of_free (B := B) (A := A) (b := b) B A
    (Algebra.TensorProduct.lid B A).symm B_b A_b

/-- **Algebra generic flatness over an arbitrary integral domain**: for any integral domain `B` (not
assumed Noetherian) and any commutative finite-type `B`-algebra `A`, there exists a nonzero element
`b ∈ B` such that `Localization.awayMap (algebraMap B A) b` is a flat ring homomorphism and `A_b` is
a **flat** `B_b`-module for every compatible pair of away localizations `B_b` and `A_b`. -/
theorem exists_ne_zero_flat_away (B : Type u) (A : Type v) [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] :
    ∃ b : B, b ≠ 0 ∧
      (Localization.awayMap (algebraMap B A) b).Flat ∧
      ∀ (B_b : Type u₁) (A_b : Type u₂) [CommRing B_b] [Algebra B B_b] [IsLocalization.Away b B_b]
        [CommRing A_b] [Algebra B A_b] [Algebra A A_b] [IsScalarTower B A A_b]
        [IsLocalization.Away (algebraMap B A b) A_b]
        [Algebra B_b A_b] [IsScalarTower B B_b A_b],
        Module.Flat B_b A_b := by
  obtain ⟨b, hb, hfree, -⟩ := exists_ne_zero_free_localizedModule_away (B := B) (A := A) A
  have _ : Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers b) A)
  refine ⟨b, hb, ?_, fun B_b A_b _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  · simpa using flat_awayMap_of_free (B := B) (A := A) (b := b) B A
      (Algebra.TensorProduct.lid B A).symm
  · have _ : IsLocalization.Away (algebraMap B B b) B_b := by simpa
    have _ : Module.Free B_b A_b :=
      free_baseChange_away_of_free (B := B) (A := A) (b := b) B A
        (Algebra.TensorProduct.lid B A).symm B_b A_b
    infer_instance

/-- **Base-change generic freeness over an arbitrary integral domain**: for any integral domain `B`
(not assumed Noetherian) and any commutative finite-type `B`-algebra `A`, there exists a single
nonzero element `b ∈ B` (depending only on `B` and `A`) such that for **every** commutative
`B`-algebra `S`, every commutative `S`-algebra `E` equipped with an `S`-algebra isomorphism
`E ≃ₐ[S] S ⊗[B] A`, and all compatible away localizations `S_b` of `S` at `algebraMap B S b` and
`E_b` of `E` at `algebraMap B E b`, `E_b` is a **free** `S_b`-module. -/
theorem exists_ne_zero_free_baseChange_away (B : Type u) (A : Type v) [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] :
    ∃ b : B, b ≠ 0 ∧
      ∀ (S : Type u₁) (E : Type u₂) [CommRing S] [Algebra B S] [CommRing E] [Algebra B E]
        [Algebra S E] [IsScalarTower B S E],
        (E ≃ₐ[S] S ⊗[B] A) →
        ∀ (S_b : Type u₃) (E_b : Type u₄) [CommRing S_b] [Algebra S S_b]
          [IsLocalization.Away (algebraMap B S b) S_b]
          [CommRing E_b] [Algebra S E_b] [Algebra E E_b] [IsScalarTower S E E_b]
          [IsLocalization.Away (algebraMap B E b) E_b]
          [Algebra S_b E_b] [IsScalarTower S S_b E_b],
          Module.Free S_b E_b := by
  obtain ⟨b, hb, hfree, -⟩ := exists_ne_zero_free_localizedModule_away (B := B) (A := A) A
  have _ : Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers b) A)
  exact ⟨b, hb, fun S E _ _ _ _ _ _ eSE S_b E_b _ _ _ _ _ _ _ _ _ _ ↦
    free_baseChange_away_of_free (B := B) (A := A) (b := b) S E eSE S_b E_b⟩

/-- **Base-change generic flatness over an arbitrary integral domain**: for any integral domain `B`
(not assumed Noetherian) and any commutative finite-type `B`-algebra `A`, there exists a single
nonzero element `b ∈ B` such that for every commutative `B`-algebra `S`:
1. `Localization.awayMap (algebraMap S (S ⊗[B] A)) (algebraMap B S b)` is a flat ring homomorphism;
2. for every commutative `S`-algebra `E` with `E ≃ₐ[S] S ⊗[B] A`,
   `Localization.awayMap (algebraMap S E) (algebraMap B S b)` is flat and `E_b` is a flat
   `S_b`-module for all compatible away localizations `S_b` and `E_b`. -/
theorem exists_ne_zero_flat_baseChange_away (B : Type u) (A : Type v) [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] :
    ∃ b : B, b ≠ 0 ∧
      (∀ (S : Type u₁) [CommRing S] [Algebra B S],
        (Localization.awayMap (algebraMap S (S ⊗[B] A)) (algebraMap B S b)).Flat) ∧
      ∀ (S : Type u₁) (E : Type u₂) [CommRing S] [Algebra B S] [CommRing E] [Algebra B E]
        [Algebra S E] [IsScalarTower B S E],
        (E ≃ₐ[S] S ⊗[B] A) →
        (Localization.awayMap (algebraMap S E) (algebraMap B S b)).Flat ∧
        ∀ (S_b : Type u₃) (E_b : Type u₄) [CommRing S_b] [Algebra S S_b]
          [IsLocalization.Away (algebraMap B S b) S_b]
          [CommRing E_b] [Algebra S E_b] [Algebra E E_b] [IsScalarTower S E E_b]
          [IsLocalization.Away (algebraMap B E b) E_b]
          [Algebra S_b E_b] [IsScalarTower S S_b E_b],
          Module.Flat S_b E_b := by
  obtain ⟨b, hb, hfree_mod, -⟩ := exists_ne_zero_free_localizedModule_away (B := B) (A := A) A
  have _ : Module.Free (Localization.Away b) (Localization.Away b ⊗[B] A) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers b) A)
  refine ⟨b, hb, fun S _ _ ↦ flat_awayMap_of_free (B := B) (A := A) (b := b) S (S ⊗[B] A)
      (AlgEquiv.refl (A₁ := S ⊗[B] A)),
    fun S E _ _ _ _ _ _ eSE ↦ ⟨flat_awayMap_of_free (B := B) (A := A) (b := b) S E eSE,
      fun S_b E_b _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩⟩
  have _ : Module.Free S_b E_b :=
    free_baseChange_away_of_free (B := B) (A := A) (b := b) S E eSE S_b E_b
  infer_instance

end Algebra.FiniteType

/-! ### Sharpness and Non-Noetherian Witnesses -/

section SharpnessWitnesses

/-- If a nonzero element `r` of an integral domain `B` annihilates a nonzero element `a ≠ 0` of a
`B`-module `M`, then `M` is not flat over `B`. -/
private theorem not_flat_of_smul_eq_zero {B M : Type*} [CommRing B] [IsDomain B] [AddCommGroup M]
    [Module B M] {r : B} {a : M} (hr : r ≠ 0) (ha : a ≠ 0) (hra : r • a = 0) :
    ¬ Module.Flat B M := by
  intro hflat
  let lr : B →ₗ[B] B := LinearMap.lsmul B B r
  have hlr_inj : Function.Injective lr := fun p₁ p₂ h ↦ mul_left_cancel₀ hr h
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M) lr hlr_inj
  have hkill : LinearMap.rTensor M lr ((1 : B) ⊗ₜ[B] a) = 0 := by
    rw [LinearMap.rTensor_tmul, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
    calc r ⊗ₜ[B] a = (r • (1 : B)) ⊗ₜ[B] a := by rw [smul_eq_mul, mul_one]
      _ = (1 : B) ⊗ₜ[B] (r • a) := TensorProduct.smul_tmul _ _ _
      _ = 0 := by rw [hra, TensorProduct.tmul_zero]
  have h0 : ((1 : B) ⊗ₜ[B] a) = 0 := hinj (hkill.trans (map_zero _).symm)
  exact ha (by simpa using congrArg (TensorProduct.lid B M) h0)

/-- **Torsion quotient witness over `ℚ[X]`**: the finite-type `ℚ[X]`-algebra
`A = Polynomial ℚ ⧸ Ideal.span {Polynomial.X}` is nontrivial and neither flat nor free over
`ℚ[X]`, showing that the localization step in generic freeness and generic flatness cannot be
omitted; yet after inverting `b = Polynomial.X ≠ 0`, `A_b` is free and flat over `(ℚ[X])_b`. -/
theorem Polynomial.not_flat_quotient_span_X_and_flat_away :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))) ∧
      Algebra.FiniteType (Polynomial ℚ)
        (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))) ∧
      ¬ Module.Flat (Polynomial ℚ)
          (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))) ∧
      ¬ Module.Free (Polynomial ℚ)
          (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))) ∧
      (Polynomial.X : Polynomial ℚ) ≠ 0 ∧
      Module.Free (Localization.Away (Polynomial.X : Polynomial ℚ))
        (LocalizedModule (Submonoid.powers (Polynomial.X : Polynomial ℚ))
          (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) ∧
      (@Localization.awayMap _ CommRing.toCommSemiring _ CommRing.toCommSemiring
        (algebraMap (Polynomial ℚ)
          (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))))
        Polynomial.X).Flat := by
  let B := Polynomial ℚ
  let I : Ideal B := Ideal.span ({Polynomial.X} : Set B)
  let A := B ⧸ I
  have hnt : Nontrivial A := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    have h1 : (1 : Polynomial ℚ) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have h0 := congrArg (Polynomial.eval (0 : ℚ)) hq
    simp at h0
  have hX0 : (Polynomial.X : B) • (1 : A) = 0 := by
    change Ideal.Quotient.mk I Polynomial.X * 1 = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hnot_flat : ¬ Module.Flat B A :=
    not_flat_of_smul_eq_zero Polynomial.X_ne_zero one_ne_zero hX0
  have hnot_free : ¬ Module.Free B A := fun _ ↦ hnot_flat inferInstance
  have _ : Subsingleton (LocalizedModule (Submonoid.powers (Polynomial.X : B)) A) := by
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : LocalizedModule (Submonoid.powers (Polynomial.X : B)) A, z = 0 := by
      intro z
      induction z using LocalizedModule.induction_on with
      | h a s =>
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        refine ⟨⟨Polynomial.X, 1, pow_one _⟩, ?_⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        simp only [Submonoid.smul_def, smul_zero, one_smul]
        change Ideal.Quotient.mk I Polynomial.X * Ideal.Quotient.mk I p = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [h0 x, h0 y]
  have hfree_away :
      Module.Free (Localization.Away (Polynomial.X : B))
        (LocalizedModule (Submonoid.powers (Polynomial.X : B)) A) :=
    free_of_subsingleton (Localization.Away (Polynomial.X : B))
      (LocalizedModule (Submonoid.powers (Polynomial.X : B)) A)
  have hflat_away :
      (@Localization.awayMap B CommRing.toCommSemiring A CommRing.toCommSemiring
        (algebraMap B A) Polynomial.X).Flat := by
    rw [RingHom.Flat]
    let _ : Algebra (Localization.Away (Polynomial.X : B))
        (Localization.Away (algebraMap B A Polynomial.X)) :=
      (@Localization.awayMap B CommRing.toCommSemiring A CommRing.toCommSemiring
        (algebraMap B A) Polynomial.X).toAlgebra
    have hA0 : algebraMap B A Polynomial.X = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hunit0 : IsUnit (0 : Localization.Away (algebraMap B A Polynomial.X)) := by
      simpa only [hA0, map_zero] using
        IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (algebraMap B A Polynomial.X)) (algebraMap B A Polynomial.X)
    obtain ⟨u, hu⟩ := hunit0
    have h01 : (0 : Localization.Away (algebraMap B A Polynomial.X)) = 1 := by
      calc (0 : Localization.Away (algebraMap B A Polynomial.X))
          = 0 * ((u⁻¹ : (Localization.Away (algebraMap B A Polynomial.X))ˣ) :
              Localization.Away (algebraMap B A Polynomial.X)) := (zero_mul _).symm
        _ = (u : Localization.Away (algebraMap B A Polynomial.X)) * ↑u⁻¹ := by rw [hu]
        _ = 1 := Units.mul_inv u
    have _ : Subsingleton (Localization.Away (algebraMap B A Polynomial.X)) :=
      subsingleton_of_zero_eq_one h01
    have _ : Module.Free (Localization.Away (Polynomial.X : B))
        (Localization.Away (algebraMap B A Polynomial.X)) :=
      free_of_subsingleton (Localization.Away (Polynomial.X : B))
        (Localization.Away (algebraMap B A Polynomial.X))
    infer_instance
  exact ⟨hnt, inferInstance, hnot_flat, hnot_free, Polynomial.X_ne_zero, hfree_away, hflat_away⟩

/-- **Intersecting-axes nontrivial-fiber witness over `ℚ[X]`**: the coordinate ring
`A = Polynomial (Polynomial ℚ) ⧸ Ideal.span {C X * X}` of the union of two axes over `B = ℚ[X]` is
finite-type over `B` and neither flat nor free over `B` (since `X ≠ 0` kills the vertical
coordinate), yet after inverting `b = Polynomial.X ≠ 0`, `Localization.awayMap (algebraMap B A) X`
is bijective, so `Localization.Away (algebraMap B A X)` is **nontrivial** and flat over
`Localization.Away (X : ℚ[X])`. -/
theorem Polynomial.not_flat_quotient_span_C_X_mul_X_and_nontrivial_free_away :
    Algebra.FiniteType (Polynomial ℚ)
        (Polynomial (Polynomial ℚ) ⧸
          Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
            Set (Polynomial (Polynomial ℚ)))) ∧
      ¬ Module.Flat (Polynomial ℚ)
          (Polynomial (Polynomial ℚ) ⧸
            Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
              Set (Polynomial (Polynomial ℚ)))) ∧
      ¬ Module.Free (Polynomial ℚ)
          (Polynomial (Polynomial ℚ) ⧸
            Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
              Set (Polynomial (Polynomial ℚ)))) ∧
      Nontrivial (Localization.Away
        (@algebraMap (Polynomial ℚ)
          (Polynomial (Polynomial ℚ) ⧸
            Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
              Set (Polynomial (Polynomial ℚ))))
          CommRing.toCommSemiring CommRing.toCommSemiring.toSemiring _ Polynomial.X)) ∧
      Function.Bijective
        (@Localization.awayMap _ CommRing.toCommSemiring
          (Polynomial (Polynomial ℚ) ⧸
            Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
              Set (Polynomial (Polynomial ℚ))))
          CommRing.toCommSemiring
          (@algebraMap (Polynomial ℚ)
            (Polynomial (Polynomial ℚ) ⧸
              Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
                Set (Polynomial (Polynomial ℚ))))
            CommRing.toCommSemiring CommRing.toCommSemiring.toSemiring _)
          Polynomial.X) ∧
      RingHom.Flat
        (@Localization.awayMap _ CommRing.toCommSemiring
          (Polynomial (Polynomial ℚ) ⧸
            Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
              Set (Polynomial (Polynomial ℚ))))
          CommRing.toCommSemiring
          (@algebraMap (Polynomial ℚ)
            (Polynomial (Polynomial ℚ) ⧸
              Ideal.span ({Polynomial.C Polynomial.X * Polynomial.X} :
                Set (Polynomial (Polynomial ℚ))))
            CommRing.toCommSemiring CommRing.toCommSemiring.toSemiring _)
          Polynomial.X) := by
  let B := Polynomial ℚ
  let I : Ideal (Polynomial B) :=
    Ideal.span ({Polynomial.C (Polynomial.X : B) * Polynomial.X} : Set (Polynomial B))
  let A := Polynomial B ⧸ I
  have hy_ne : (Ideal.Quotient.mk I Polynomial.X : A) ≠ 0 := by
    intro hy0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy0)
    have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom (0 : ℚ))) hq
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul] at hmap
    exact Polynomial.X_ne_zero hmap
  have hXy0 : (Polynomial.X : B) • (Ideal.Quotient.mk I Polynomial.X : A) = 0 := by
    have hmul : Ideal.Quotient.mk I (Polynomial.C Polynomial.X) *
        Ideal.Quotient.mk I Polynomial.X = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    exact (Algebra.smul_def (Polynomial.X : B) (Ideal.Quotient.mk I Polynomial.X : A)).trans hmul
  have hnot_flat : ¬ Module.Flat B A :=
    not_flat_of_smul_eq_zero Polynomial.X_ne_zero hy_ne hXy0
  have hnot_free : ¬ Module.Free B A := fun _ ↦ hnot_flat inferInstance
  -- Evaluation at `Y = 0` gives a `B`-algebra retraction `ε : A →ₐ[B] B`:
  let ev0 : Polynomial B →ₐ[B] B := Polynomial.aeval 0
  have hker_ev0 : I ≤ RingHom.ker ev0.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Polynomial.aeval (0 : B) (Polynomial.C Polynomial.X * Polynomial.X) = 0
    simp
  let ε : A →ₐ[B] B := Ideal.Quotient.liftₐ I ev0 hker_ev0
  have hε_comp : ∀ p : B, ε (algebraMap B A p) = p := fun p ↦ ε.commutes p
  -- Every polynomial `f : Polynomial B` satisfies `C X * (f - C (f.coeff 0)) ∈ I`:
  have hdiv : ∀ f : Polynomial B,
      Polynomial.C (Polynomial.X : B) * (f - Polynomial.C (f.coeff 0)) ∈ I := by
    intro f
    have hX_dvd : Polynomial.X ∣ (f - Polynomial.C (f.coeff 0)) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
    obtain ⟨g, hg⟩ := hX_dvd
    rw [hg, ← mul_assoc]
    exact Ideal.mul_mem_right g I (Ideal.subset_span rfl)
  have hbij : Function.Bijective
      (@Localization.awayMap B CommRing.toCommSemiring A CommRing.toCommSemiring
        (algebraMap B A) Polynomial.X) := by
    refine ⟨Localization.awayMap_injective_iff.mpr fun p hp ↦ ⟨0, ?_⟩,
      Localization.awayMap_surjective_iff.mpr fun z ↦ ?_⟩
    · rw [pow_zero, one_mul, ← hε_comp p, hp, map_zero]
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨Polynomial.X * f.coeff 0, 1, ?_⟩
      rw [pow_one]
      change Ideal.Quotient.mk I (Polynomial.C (Polynomial.X * f.coeff 0)) =
        Ideal.Quotient.mk I (Polynomial.C Polynomial.X) * Ideal.Quotient.mk I f
      rw [← map_mul, eq_comm, Ideal.Quotient.eq]
      simpa only [Polynomial.C_mul, mul_sub] using hdiv f
  have hX_ne : (Polynomial.X : B) ≠ 0 := Polynomial.X_ne_zero
  have _ : IsDomain (Localization.Away (Polynomial.X : B)) :=
    IsLocalization.Away.isDomain (Localization.Away (Polynomial.X : B)) hX_ne
  let eRing : Localization.Away (Polynomial.X : B) ≃+*
      Localization.Away (algebraMap B A Polynomial.X) :=
    RingEquiv.ofBijective _ hbij
  have hnt_away : Nontrivial (Localization.Away (algebraMap B A Polynomial.X)) :=
    eRing.symm.toRingHom.domain_nontrivial
  exact ⟨inferInstance, hnot_flat, hnot_free, hnt_away, hbij, RingHom.Flat.of_bijective hbij⟩

/-- **Non-Noetherian generic ideal finite generation witness**: over the countably-infinite-variable
polynomial integral domain `B = MvPolynomial ℕ ℚ` and the univariate finite-type `B`-algebra
`A = Polynomial B`, let `L` be the ideal generated by `{C (X n) * Polynomial.X | n : ℕ}`. Then:
1. `L` is **not** finitely generated in `A` (and `B` is not Noetherian);
2. yet for `e = X 0 ≠ 0` in `B` and the singleton generator `g₀ = C (X 0) * Polynomial.X ∈ L`,
   every `f ∈ L` satisfies `X 0 • f ∈ Ideal.span {g₀}` (with uniform exponent `m = 1`), and
   `L` becomes principal after inverting `X 0`. -/
theorem MvPolynomial.not_fg_span_C_X_mul_X_and_smul_mem_span_singleton :
    let B := MvPolynomial ℕ ℚ
    let A := Polynomial B
    let L : Ideal A :=
      Ideal.span (Set.range fun n : ℕ ↦ Polynomial.C (MvPolynomial.X n : B) * Polynomial.X)
    let g₀ : A := Polynomial.C (MvPolynomial.X 0 : B) * Polynomial.X
    ¬ L.FG ∧
      ¬ IsNoetherianRing B ∧
      (MvPolynomial.X 0 : B) ≠ 0 ∧
      g₀ ∈ L ∧
      (∀ f ∈ L, (MvPolynomial.X 0 : B) • f ∈ Ideal.span ({g₀} : Set A)) ∧
      L.map (algebraMap A (Localization.Away (algebraMap B A (MvPolynomial.X 0)))) =
        Ideal.span ({algebraMap A (Localization.Away (algebraMap B A (MvPolynomial.X 0))) g₀} :
          Set (Localization.Away (algebraMap B A (MvPolynomial.X 0)))) := by
  let B := MvPolynomial ℕ ℚ
  let A := Polynomial B
  let L : Ideal A :=
    Ideal.span (Set.range fun n : ℕ ↦ Polynomial.C (MvPolynomial.X n : B) * Polynomial.X)
  let g₀ : A := Polynomial.C (MvPolynomial.X 0 : B) * Polynomial.X
  have hmul_c1 : ∀ q x : A, x.coeff 0 = 0 → (q * x).coeff 1 = q.coeff 0 * x.coeff 1 := by
    intro q x hx0
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ q.coeff i * x.coeff j) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hx0]
  have hcoeff0 : ∀ f ∈ L, f.coeff 0 = 0 ∧ MvPolynomial.constantCoeff (f.coeff 1) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine ⟨by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero], ?_⟩
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, MvPolynomial.constantCoeff_X]
    | zero =>
      simp
    | add x y _ _ ihx ihy =>
      rw [Polynomial.coeff_add, ihx.1, ihy.1, add_zero, Polynomial.coeff_add, map_add, ihx.2, ihy.2,
        add_zero]
      exact ⟨rfl, rfl⟩
    | smul q x _ ihx =>
      rw [smul_eq_mul]
      refine ⟨by rw [Polynomial.mul_coeff_zero, ihx.1, mul_zero], ?_⟩
      rw [hmul_c1 q x ihx.1, map_mul, ihx.2, mul_zero]
  have hnot_fg : ¬ L.FG := by
    classical
    rintro ⟨S, hS⟩
    have hS_mem : (S : Set A) ⊆ L := hS ▸ Ideal.subset_span
    let V : Finset ℕ := S.biUnion fun g ↦ (g.coeff 1).vars
    let N : ℕ := V.sup id + 1
    have hN_not_mem : ∀ g ∈ S, N ∉ (g.coeff 1).vars := by
      intro g hg hmem
      have hle : N ≤ V.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩)
      omega
    let evN : B →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun k : ℕ ↦ if k = N then (1 : ℚ) else 0)
    have hev_zero : ∀ f ∈ Ideal.span (S : Set A), evN (f.coeff 1) = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        have hg_vars := hN_not_mem g hg
        have hg_c0 := (hcoeff0 g (hS_mem hg)).2
        rw [(g.coeff 1).as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        by_cases hd0 : d = 0
        · subst hd0
          have hc0 : (g.coeff 1).coeff 0 = 0 := by
            rwa [← MvPolynomial.constantCoeff_eq]
          simp [hc0]
        · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hk_vars : k ∈ (g.coeff 1).vars :=
            (MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨d, hd, hk⟩
          have hkN : k ≠ N := fun hEq ↦ hg_vars (hEq ▸ hk_vars)
          rw [MvPolynomial.aeval_monomial, Finsupp.prod]
          have hprod0 : (∏ i ∈ d.support, (if i = N then (1 : ℚ) else 0) ^ d i) = 0 :=
            Finset.prod_eq_zero hk (by simp [hkN, Finsupp.mem_support_iff.mp hk])
          rw [hprod0, mul_zero]
      | zero =>
        rw [Polynomial.coeff_zero, map_zero]
      | add x y _ _ ihx ihy =>
        rw [Polynomial.coeff_add, map_add, ihx, ihy, add_zero]
      | smul q x hx ihx =>
        rw [smul_eq_mul]
        have hx0 : x.coeff 0 = 0 := (hcoeff0 x (hS ▸ hx)).1
        rw [hmul_c1 q x hx0, map_mul, ihx, mul_zero]
    have hXN_mem : Polynomial.C (MvPolynomial.X N : B) * Polynomial.X ∈ Ideal.span (S : Set A) := by
      rw [hS]
      exact Ideal.subset_span ⟨N, rfl⟩
    have h0 := hev_zero _ hXN_mem
    have h1 : (Polynomial.C (MvPolynomial.X N : B) * Polynomial.X).coeff 1 = MvPolynomial.X N := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    rw [h1] at h0
    have h1_ne : evN (MvPolynomial.X N) = 1 := by
      change (MvPolynomial.aeval (fun k : ℕ ↦ if k = N then (1 : ℚ) else 0)) (MvPolynomial.X N) = 1
      rw [MvPolynomial.aeval_X]
      simp
    exact one_ne_zero (h1_ne.symm.trans h0)
  have hnot_noeth : ¬ IsNoetherianRing B := fun _ ↦
    hnot_fg (IsNoetherian.noetherian L)
  have hX0_ne : (MvPolynomial.X 0 : B) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hg₀_mem : g₀ ∈ L := Ideal.subset_span ⟨0, rfl⟩
  have hsmul : ∀ f ∈ L, (MvPolynomial.X 0 : B) • f ∈ Ideal.span ({g₀} : Set A) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have heq : (MvPolynomial.X 0 : B) • (Polynomial.C (MvPolynomial.X n : B) * Polynomial.X) =
          Polynomial.C (MvPolynomial.X n : B) * g₀ := by
        rw [Algebra.smul_def, Polynomial.algebraMap_eq]
        dsimp only [g₀]
        ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [smul_add]
      exact Ideal.add_mem _ ihx ihy
    | smul q x _ ihx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ q ihx
  let A_e := Localization.Away (algebraMap B A (MvPolynomial.X 0))
  have hloc : L.map (algebraMap A A_e) = Ideal.span ({algebraMap A A_e g₀} : Set A_e) := by
    rw [← Set.image_singleton]
    exact map_eq_span_image_of_pow_mul_mem (algebraMap A A_e)
      (r := algebraMap B A (MvPolynomial.X 0)) (Set.singleton_subset_iff.mpr hg₀_mem)
      (IsLocalization.Away.algebraMap_isUnit (algebraMap B A (MvPolynomial.X 0)))
      fun f hf ↦ ⟨1, by simpa only [pow_one, ← Algebra.smul_def] using hsmul f hf⟩
  exact ⟨hnot_fg, hnot_noeth, hX0_ne, hg₀_mem, hsmul, hloc⟩

end SharpnessWitnesses

end PaperLib
