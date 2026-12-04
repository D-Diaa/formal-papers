module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.BaseCases
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Sharpness
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import PaperLib.NumberTheory.GaloisDeformation.SerreInvariants

/-!
# Serre's Modularity Conjecture (Khare–Wintenberger Theorem)

This module derives Serre's modularity conjecture (proved by Khare–Wintenberger and Kisin, 2009)
and its standard corollaries from the stronger conductor-level Serre modularity megatheorem
`PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor` (in
`PaperLib.NumberTheory.GaloisDeformation.SerreInvariants`), building on the unconditional
(standard Lean axioms) infrastructure in its sibling modules:

1. **Archimedean conjugacy, integral newform invariants, and mod-$p$ modularity**
   (`PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs`): conjugacy of archimedean
   complex conjugations, total oddness equivalence, integral Fourier coefficients and nebentypus
   values in $\mathcal{O}_{K_f}$, and `Matrix.GeneralLinearGroup.IsModularModP` with conjugation
   and scalar-extension invariance.
2. **Serre's modularity theorem and corollaries** (this file): the weak Khare–Wintenberger
   statement `Matrix.GeneralLinearGroup.serre_modularity` (proved directly from the stronger
   conductor-level megatheorem
   `PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor`), its
   `@[megatheorem_corollary]` consequences for prime-field coefficients, conjugation, scalar
   extension, characteristic polynomials, and infinitely many unramified Frobenius primes, and
   universe-polymorphic non-vacuity and sharpness verifications under standard Lean axioms.
3. **Base-case witnesses under standard Lean axioms**
   (`PaperLib.NumberTheory.ModularityLifting.SerreModularity.BaseCases`): explicit continuous
   odd representations factoring through $\mathbb{Q}(i)$ over $\mathbb{F}_p$ and the continuous odd
   absolutely irreducible $S_3$-representation over $\mathbb{F}_5$ attached to $X^3 - 2$.
4. **Hypothesis-sharpness obstructions under standard Lean axioms**
   (`PaperLib.NumberTheory.ModularityLifting.SerreModularity.Sharpness`): the general
   determinant-$1$ obstruction in odd characteristic and the continuous even absolutely irreducible
   $S_3$-representation over $\mathbb{F}_5$ attached to $X^3 - 4X + 1$ that is not mod-$5$ modular.

## Main results

- `Matrix.GeneralLinearGroup.serre_modularity`: Khare–Wintenberger modularity theorem for
  continuous, totally odd, absolutely irreducible mod-$p$ representations
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ over any finite field
  $k$ of characteristic $p$, proved directly from
  `PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor`.
- `Matrix.GeneralLinearGroup.serre_modularity_zmod`: specialization to $k = \mathbb{F}_p$.
- `Matrix.GeneralLinearGroup.serre_modularity_conjRep`: invariance under $\mathrm{GL}_2(k)$
  conjugation.
- `Matrix.GeneralLinearGroup.serre_modularity_map`: invariance under scalar extension along any
  field homomorphism $k \to k'$.
- `Matrix.GeneralLinearGroup.serre_modularity_charpoly`: matching of Frobenius characteristic
  polynomials at every prime ideal above $\ell \nmid p N$.
- `Matrix.GeneralLinearGroup.serre_modularity_exists_infinitely_many_frobenius_primes`: existence
  of arbitrarily large unramified Frobenius primes matching the newform Hecke eigenvalue and
  nebentypus.

## References

- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. **178**
  (2009), no. 3, 485–504 (DOI: `10.1007/s00222-009-0205-7`).
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. **178**
  (2009), no. 3, 505–586 (DOI: `10.1007/s00222-009-0206-6`).
- M. Kisin, *The Fontaine–Mazur conjecture for $\mathrm{GL}_2$*, J. Amer. Math. Soc. **22**
  (2009), no. 3, 641–690 (DOI: `10.1090/S0894-0347-09-00628-6`).
- C. Khare, *Serre's modularity conjecture: The level one case*, Duke Math. J. **134** (2006),
  no. 3, 557–589 (DOI: `10.1215/S0012-7094-06-13434-8`).
- J.-P. Serre, *Sur les représentations modulaires de degré $2$ de
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Duke Math. J. **54** (1987), no. 1,
  179–230 (DOI: `10.1215/S0012-7094-87-05413-5`).
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer, 2005 (DOI: `10.1007/b138781`, ISBN `978-0-387-23229-4`).
- W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics **79**,
  American Mathematical Society, 2007 (DOI: `10.1090/gsm/079`, ISBN `978-0-8218-3960-7`).
- H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Studies in Advanced Mathematics **69**,
  Cambridge University Press, 2000 (DOI: `10.1017/CBO9780511526046`, ISBN `978-0-521-77036-1`).
-/

public section

universe u v

open scoped MatrixGroups NumberField Polynomial

namespace Matrix.GeneralLinearGroup

/-! ### Serre's modularity conjecture (Khare–Wintenberger 2009) and corollaries -/

section SerreModularityMegatheorem

/-- **Serre's modularity conjecture (Khare–Wintenberger theorem)**: for every prime $p$ and every
finite field $k$ of characteristic $p$, every continuous (open-kernel in the Krull topology),
totally odd ($\det \rho(c) = -1$ for every archimedean complex conjugation $c$; automatically
satisfied when $p = 2$), absolutely irreducible $2$-dimensional representation
$\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ is modular modulo
$p$ (`IsModularModP p ρ`).

Derived directly from the stronger conductor-level Serre modularity megatheorem
`PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor` via
`PaperLib.Matrix.GeneralLinearGroup.IsModularModPAt.toIsModularModP`.

Literature references:
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. **178**
  (2009), no. 3, 485–504 (DOI: `10.1007/s00222-009-0205-7`), Theorem 1.2;
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. **178**
  (2009), no. 3, 505–586 (DOI: `10.1007/s00222-009-0206-6`), Theorem 1.2;
- M. Kisin, *The Fontaine–Mazur conjecture for $\mathrm{GL}_2$*, J. Amer. Math. Soc. **22**
  (2009), no. 3, 641–690 (DOI: `10.1090/S0894-0347-09-00628-6`);
- J.-P. Serre, *Sur les représentations modulaires de degré $2$ de
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Duke Math. J. **54** (1987), no. 1,
  179–230 (DOI: `10.1215/S0012-7094-87-05413-5`). -/
@[megatheorem_corollary]
theorem serre_modularity
    {p : ℕ} (hp : p.Prime) {k : Type u} [Field k] [Finite k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    IsModularModP p ρ :=
  let ⟨_, _, hmod⟩ :=
    PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor hp ρ hcont hodd hirr
  hmod.toIsModularModP

/-- Specialization of Serre's modularity theorem to representations valued in
$\mathrm{GL}_2(\mathbb{F}_p)$. -/
@[megatheorem_corollary]
theorem serre_modularity_zmod {p : ℕ} [Fact p.Prime]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod p))
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    IsModularModP p ρ :=
  serre_modularity Fact.out ρ hcont hodd hirr

/-- Conjugation invariance corollary of Serre's modularity theorem. -/
@[megatheorem_corollary]
theorem serre_modularity_conjRep
    {p : ℕ} (hp : p.Prime) {k : Type u} [Field k] [Finite k] [CharP k p]
    (u : GL (Fin 2) k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    IsModularModP p (conjRep u ρ) :=
  (serre_modularity hp ρ hcont hodd hirr).conjRep u

/-- Scalar-extension corollary of Serre's modularity theorem along any field homomorphism
$\varphi : k \to k'$. -/
@[megatheorem_corollary]
theorem serre_modularity_map
    {p : ℕ} (hp : p.Prime) {k : Type u} {k' : Type v} [Field k] [Finite k] [CharP k p] [Field k']
    (φ : k →+* k')
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    IsModularModP p ((map φ).comp ρ) :=
  (serre_modularity hp ρ hcont hodd hirr).map φ

/-- For any continuous, totally odd, absolutely irreducible mod-$p$ Galois representation $\rho$,
the associated modular datum matches the characteristic polynomial of arithmetic Frobenius
$X^2 - \lambda(a_\ell(f)) X + \lambda(\chi_f(\ell)) \ell^{w - 1}$ at every prime ideal $Q$ above
a rational prime $\ell$ coprime to $p N$. -/
@[megatheorem_corollary]
theorem serre_modularity_charpoly
    {p : ℕ} (hp : p.Prime) {k : Type u} [Field k] [Finite k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k),
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ρ σ = ρL (AlgEquiv.restrictNormal σ L)) ∧
      ∃ (N : ℕ) (_ : NeZero N) (_ : p.Coprime N) (w : ℕ) (hw : 2 ≤ w)
        (f : HeckeRing.GL2.Newform N (w : ℤ))
        (lam : NumberField.RingOfIntegers (TauCeti.CoefficientField f) →+* AlgebraicClosure k),
        ∀ (ℓ : ℕ), ℓ.Prime → (hℓpN : ℓ.Coprime (p * N)) →
          ∀ (Q : Ideal (NumberField.RingOfIntegers L)) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            Algebra.IsUnramifiedAt ℤ Q ∧
            ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q →
              ((ρL σ : Matrix (Fin 2) (Fin 2) k).map
                (algebraMap k (AlgebraicClosure k))).charpoly =
                Polynomial.X ^ 2 -
                  Polynomial.C (lam (newformCoeffInt f hw ℓ)) * Polynomial.X +
                  Polynomial.C (lam (newformCharInt f
                    (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                    (ℓ : AlgebraicClosure k) ^ (w - 1)) := by
  rcases isModularModP_iff.mp (serre_modularity hp ρ hcont hodd hirr) with
    ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩
  refine ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, fun ℓ hℓ hℓpN Q hQ hLies ↦ ?_⟩
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  refine ⟨hur, fun σ hσ ↦ ?_⟩
  obtain ⟨htr, hdet⟩ := hmatch σ hσ
  rw [Matrix.charpoly_fin_two]
  have hmap_tr :
      ((ρL σ : Matrix (Fin 2) (Fin 2) k).map (algebraMap k (AlgebraicClosure k))).trace =
        algebraMap k (AlgebraicClosure k) (ρL σ : Matrix (Fin 2) (Fin 2) k).trace :=
    (AddMonoidHom.map_trace (algebraMap k (AlgebraicClosure k)) _).symm
  have hmap_det :
      ((ρL σ : Matrix (Fin 2) (Fin 2) k).map (algebraMap k (AlgebraicClosure k))).det =
        algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) :=
    (RingHom.map_det (algebraMap k (AlgebraicClosure k)) (ρL σ : Matrix (Fin 2) (Fin 2) k)).symm
  rw [hmap_tr, hmap_det, htr, hdet]

/-- For any continuous, totally odd, absolutely irreducible mod-$p$ Galois representation $\rho$,
the associated modular datum admits arbitrarily large primes $\ell > B$ unramified in the cutting
field $L$ together with an arithmetic Frobenius at a prime above $\ell$ matching the Hecke
eigenvalue and nebentypus of the newform $f$. -/
@[megatheorem_corollary]
theorem serre_modularity_exists_infinitely_many_frobenius_primes
    {p : ℕ} (hp : p.Prime) {k : Type u} [Field k] [Finite k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k),
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ρ σ = ρL (AlgEquiv.restrictNormal σ L)) ∧
      ∃ (N : ℕ) (_ : NeZero N) (_ : p.Coprime N) (w : ℕ) (hw : 2 ≤ w)
        (f : HeckeRing.GL2.Newform N (w : ℤ))
        (lam : NumberField.RingOfIntegers (TauCeti.CoefficientField f) →+* AlgebraicClosure k),
        ∀ B : ℕ, ∃ (ℓ : ℕ) (_ : B < ℓ) (_ : ℓ.Prime) (hℓpN : ℓ.Coprime (p * N))
          (Q : Ideal (NumberField.RingOfIntegers L)) (_ : Q.IsPrime)
          (_ : Q.LiesOver (Ideal.span {(ℓ : ℤ)})) (σ : L ≃ₐ[ℚ] L),
          Algebra.IsUnramifiedAt ℤ Q ∧ IsArithFrobAt ℤ σ Q ∧
            algebraMap k (AlgebraicClosure k)
              (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
                lam (newformCoeffInt f hw ℓ) ∧
            algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
              lam (newformCharInt f
                (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                (ℓ : AlgebraicClosure k) ^ (w - 1) := by
  rcases isModularModP_iff.mp (serre_modularity hp ρ hcont hodd hirr) with
    ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩
  refine ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, fun B ↦ ?_⟩
  obtain ⟨ℓ, hℓgt, hℓ⟩ := Nat.exists_infinite_primes (max B (p * N) + 1)
  have hBℓ : B < ℓ := lt_of_le_of_lt (le_max_left B (p * N)) (Nat.lt_of_succ_le hℓgt)
  have hpNpos : 0 < p * N := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpNlt : p * N < ℓ := lt_of_le_of_lt (le_max_right B (p * N)) (Nat.lt_of_succ_le hℓgt)
  have hℓpN : ℓ.Coprime (p * N) :=
    hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦ not_le.mpr hpNlt (Nat.le_of_dvd hpNpos hdvd)
  obtain ⟨Q, hQprime, hQlies, σ, hσ⟩ := exists_prime_and_isArithFrobAt_above L hℓ
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  obtain ⟨htr, hdet⟩ := hmatch σ hσ
  exact ⟨ℓ, hBℓ, hℓ, hℓpN, Q, hQprime, hQlies, σ, hur, hσ, htr, hdet⟩

end SerreModularityMegatheorem

/-! ### Universe-polymorphic non-vacuity and sharpness checks (standard Lean axioms) -/

section StandardAxiomsWitnessChecks

private theorem isAbsIrreducibleOnSubgroup_map_ringEquiv {G : Type*} [Group G]
    {k₁ : Type u} {k₂ : Type v} [Field k₁] [Field k₂] (e : k₁ ≃+* k₂)
    {H : Subgroup G} {ρ : G →* GL (Fin 2) k₁} (hirr : IsAbsIrreducibleOnSubgroup H ρ) :
    IsAbsIrreducibleOnSubgroup H ((map e.toRingHom).comp ρ) := by
  intro k' _ _ W hW hinvar
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := k') (V := W)).mp hW
  let φ : k₁ →+* k' := (algebraMap k₂ k').comp e.toRingHom
  have hφ_inj : Function.Injective φ := (algebraMap k₂ k').injective.comp e.injective
  have hact (h : G) (hh : h ∈ H) :
      ∃ c : k', c • v.1 = ((ρ h : Matrix (Fin 2) (Fin 2) k₁).map φ) *ᵥ v.1 := by
    obtain ⟨c, hc⟩ := hspan ⟨_, hinvar h hh v.1 v.2⟩
    refine ⟨c, ?_⟩
    have hval := congr_arg Subtype.val hc
    have hmap : (((map e.toRingHom) (ρ h) : GL (Fin 2) k₂) :
        Matrix (Fin 2) (Fin 2) k₂).map (algebraMap k₂ k') =
        ((ρ h : Matrix (Fin 2) (Fin 2) k₁).map φ) := by
      ext i j; rfl
    simpa only [Submodule.coe_smul, MonoidHom.comp_apply, hmap] using hval
  have hnot_e0 : ¬ ∀ h ∈ H, ((ρ h : Matrix (Fin 2) (Fin 2) k₁) 1 0) = 0 := by
    intro h0
    let e0 : Fin 2 → k₁ := ![1, 0]
    have he0_ne : e0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    refine hirr k₁ (Submodule.span k₁ {e0}) (finrank_span_singleton he0_ne) ?_
    intro h hh w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨r * (ρ h : Matrix (Fin 2) (Fin 2) k₁) 0 0, ?_⟩
    ext i
    fin_cases i <;>
      simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0 h hh, mul_comm]
  by_cases hv1 : v.1 1 = 0
  · apply hnot_e0
    intro h hh
    obtain ⟨c, hc⟩ := hact h hh
    have hv0_ne : v.1 0 ≠ 0 := by
      intro h0
      exact hv0 (Subtype.ext (by ext i; fin_cases i <;> assumption))
    have hrow1 := congr_fun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, hv1, mul_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, add_zero] at hrow1
    have hφ0 : φ ((ρ h : Matrix (Fin 2) (Fin 2) k₁) 1 0) = 0 :=
      (mul_eq_zero.mp hrow1.symm).resolve_right hv0_ne
    exact hφ_inj (hφ0.trans (map_zero φ).symm)
  · let x : k' := (v.1 1)⁻¹ * v.1 0
    have hquad (h : G) (hh : h ∈ H) :
        let M : Matrix (Fin 2) (Fin 2) k₁ := ρ h
        φ (M 1 0) * x ^ 2 + φ (M 1 1 - M 0 0) * x - φ (M 0 1) = 0 := by
      intro M
      obtain ⟨c, hc⟩ := hact h hh
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply] at h0 h1
      have hmul0 : c * x = φ (M 0 0) * x + φ (M 0 1) := by
        have := congr_arg ((v.1 1)⁻¹ * ·) h0
        have hinv : (v.1 1)⁻¹ * v.1 1 = 1 := inv_mul_cancel₀ hv1
        calc c * x = (v.1 1)⁻¹ * (c * v.1 0) := by simp [x]; ring
          _ = (v.1 1)⁻¹ * (φ (M 0 0) * v.1 0 + φ (M 0 1) * v.1 1) := this
          _ = φ (M 0 0) * ((v.1 1)⁻¹ * v.1 0) + φ (M 0 1) * ((v.1 1)⁻¹ * v.1 1) := by ring
          _ = φ (M 0 0) * x + φ (M 0 1) := by rw [hinv, mul_one]
      have hmul1 : c = φ (M 1 0) * x + φ (M 1 1) := by
        have := congr_arg ((v.1 1)⁻¹ * ·) h1
        have hinv : (v.1 1)⁻¹ * v.1 1 = 1 := inv_mul_cancel₀ hv1
        calc c = (v.1 1)⁻¹ * (c * v.1 1) := by rw [← mul_assoc, mul_comm (v.1 1)⁻¹ c, mul_assoc,
              hinv, mul_one]
          _ = (v.1 1)⁻¹ * (φ (M 1 0) * v.1 0 + φ (M 1 1) * v.1 1) := this
          _ = φ (M 1 0) * ((v.1 1)⁻¹ * v.1 0) + φ (M 1 1) * ((v.1 1)⁻¹ * v.1 1) := by ring
          _ = φ (M 1 0) * x + φ (M 1 1) := by rw [hinv, mul_one]
      rw [hmul1] at hmul0
      rw [map_sub]
      linear_combination hmul0
    have hnot_all_zero : ∃ h ∈ H,
        ((ρ h : Matrix (Fin 2) (Fin 2) k₁) 1 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot_e0 hall
    obtain ⟨h₀, hh₀, hc₀⟩ := hnot_all_zero
    let _ : Algebra k₁ k' := φ.toAlgebra
    let M₀ : Matrix (Fin 2) (Fin 2) k₁ := ρ h₀
    let b₁ : k₁ := (M₀ 1 0)⁻¹ * (M₀ 1 1 - M₀ 0 0)
    let b₀ : k₁ := (M₀ 1 0)⁻¹ * M₀ 0 1
    let P : Polynomial k₁ :=
      Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X - Polynomial.C b₀
    have hP_monic : P.Monic := by
      have hdeg : (Polynomial.C b₁ * Polynomial.X - Polynomial.C b₀).degree <
          (Polynomial.X ^ 2 : Polynomial k₁).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b₁) (by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hrewrite : P = Polynomial.X ^ 2 + (Polynomial.C b₁ * Polynomial.X - Polynomial.C b₀) :=
        by simp only [P, add_sub_assoc]
      rw [hrewrite]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg
    have hP_eval : Polynomial.aeval x P = 0 := by
      have hq := hquad h₀ hh₀
      have hq' := congr_arg (φ (M₀ 1 0)⁻¹ * ·) hq
      have hinv : φ (M₀ 1 0)⁻¹ * φ (M₀ 1 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
      have hcalc : x ^ 2 + φ b₁ * x - φ b₀ = 0 := by
        simp only [b₁, b₀, map_mul]
        calc x ^ 2 + φ (M₀ 1 0)⁻¹ * φ (M₀ 1 1 - M₀ 0 0) * x - φ (M₀ 1 0)⁻¹ * φ (M₀ 0 1)
            = (φ (M₀ 1 0)⁻¹ * φ (M₀ 1 0)) * x ^ 2 +
                φ (M₀ 1 0)⁻¹ * φ (M₀ 1 1 - M₀ 0 0) * x - φ (M₀ 1 0)⁻¹ * φ (M₀ 0 1) := by
              rw [hinv, one_mul]
          _ = φ (M₀ 1 0)⁻¹ *
                (φ (M₀ 1 0) * x ^ 2 + φ (M₀ 1 1 - M₀ 0 0) * x - φ (M₀ 0 1)) := by ring
          _ = φ (M₀ 1 0)⁻¹ * 0 := hq'
          _ = 0 := mul_zero _
      have halg : ∀ a : k₁, algebraMap k₁ k' a = φ a := fun _ ↦ rfl
      simpa only [P, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, halg] using hcalc
    have hx_int : IsIntegral k₁ x := ⟨P, hP_monic, hP_eval⟩
    have : Fact (Irreducible (minpoly k₁ x)) := ⟨minpoly.irreducible hx_int⟩
    let K := AdjoinRoot (minpoly k₁ x)
    let α : K := AdjoinRoot.root (minpoly k₁ x)
    let emb : K →ₐ[k₁] k' :=
      AdjoinRoot.liftAlgHom (minpoly k₁ x) (Algebra.ofId k₁ k') x
        (by simpa [Polynomial.aeval_def] using minpoly.aeval k₁ x)
    have hemb_inj : Function.Injective emb := emb.toRingHom.injective
    have hemb_α : emb α = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    let wK : Fin 2 → K := ![α, 1]
    have hwK_ne : wK ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
    refine hirr K (Submodule.span K {wK}) (finrank_span_singleton hwK_ne) ?_
    intro h hh u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    let M : Matrix (Fin 2) (Fin 2) k₁ := ρ h
    have hquadK :
        algebraMap k₁ K (M 1 0) * α ^ 2 + algebraMap k₁ K (M 1 1 - M 0 0) * α -
          algebraMap k₁ K (M 0 1) = 0 := by
      apply hemb_inj
      have halg : ∀ a : k₁, emb (algebraMap k₁ K a) = φ a := fun a ↦ emb.commutes a
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, halg, hemb_α]
      simpa only [map_sub] using hquad h hh
    refine Submodule.mem_span_singleton.mpr
      ⟨r * (algebraMap k₁ K (M 1 0) * α + algebraMap k₁ K (M 1 1)), ?_⟩
    ext i
    match i with
    | 0 =>
      simp only [Pi.smul_apply, smul_eq_mul, wK, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_one, mul_one]
      rw [map_sub] at hquadK
      linear_combination r * hquadK
    | 1 =>
      simp only [Pi.smul_apply, smul_eq_mul, wK, Matrix.cons_val_one, mul_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_zero]
      ring

-- Universe-polymorphic non-vacuity check under standard Lean axioms: for every universe `u`,
-- there exist a finite field `k : Type u` of characteristic `5` and a Galois representation `ρ`
-- jointly satisfying all hypotheses of `serre_modularity.{u}`.
example :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : CharP k 5)
      (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let e : ZMod 5 ≃+* ULift.{u} (ZMod 5) := ULift.ringEquiv.symm
  have : Nontrivial (ULift.{u} (ZMod 5)) := e.symm.toEquiv.nontrivial
  let hF : Field (ULift.{u} (ZMod 5)) :=
    Field.ofIsUnitOrEqZero fun a ↦ by
      rcases eq_or_ne (e.symm a) 0 with h0 | hne
      · exact Or.inr (e.symm.injective (h0.trans (map_zero e.symm).symm))
      · exact Or.inl ((IsUnit.mk0 _ hne).map e.toRingHom |> fun hu ↦ by simpa using hu)
  have hFin : Finite (ULift.{u} (ZMod 5)) := Finite.of_equiv (ZMod 5) Equiv.ulift.symm
  have hChar : CharP (ULift.{u} (ZMod 5)) 5 :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective 5
  obtain ⟨ρ, hopen, hodd, hirr⟩ := exists_serre_modularity_hypotheses_zmod_five
  refine ⟨ULift.{u} (ZMod 5), hF, hFin, hChar, (map e.toRingHom).comp ρ, ?_, ?_, ?_⟩
  · have hker : (((map e.toRingHom).comp ρ).ker :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) = (ρ.ker : Set _) := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
      constructor
      · intro h
        have hback := congr_arg (map e.symm.toRingHom) h
        have hid : (map e.symm.toRingHom) ((map e.toRingHom) (ρ σ)) = ρ σ := by
          apply Units.ext; ext i j; simp
        rwa [hid, map_one] at hback
      · intro h; simp [h]
    rwa [hker]
  · intro ⟨c, hc⟩
    have hdet : ((ρ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = -1 :=
      hodd ⟨c, hc⟩
    have hmap : (((map e.toRingHom) (ρ c) : GL (Fin 2) (ULift.{u} (ZMod 5))) :
        Matrix (Fin 2) (Fin 2) (ULift.{u} (ZMod 5))).det =
        e.toRingHom ((ρ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det :=
      (RingHom.map_det e.toRingHom
        ((ρ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5))).symm
    exact hmap.trans (by rw [hdet, map_neg, map_one])
  · exact isAbsIrreducibleOnSubgroup_map_ringEquiv e hirr

-- Universe-polymorphic sharpness check under standard Lean axioms: for every universe `u`,
-- dropping total oddness breaks `IsModularModP 5` even for continuous, absolutely irreducible
-- representations over a finite field `k : Type u` of characteristic `5`.
example :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : CharP k 5)
      (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ¬ IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      ¬ IsModularModP 5 ρ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let e : ZMod 5 ≃+* ULift.{u} (ZMod 5) := ULift.ringEquiv.symm
  have : Nontrivial (ULift.{u} (ZMod 5)) := e.symm.toEquiv.nontrivial
  let hF : Field (ULift.{u} (ZMod 5)) :=
    Field.ofIsUnitOrEqZero fun a ↦ by
      rcases eq_or_ne (e.symm a) 0 with h0 | hne
      · exact Or.inr (e.symm.injective (h0.trans (map_zero e.symm).symm))
      · exact Or.inl ((IsUnit.mk0 _ hne).map e.toRingHom |> fun hu ↦ by simpa using hu)
  have hFin : Finite (ULift.{u} (ZMod 5)) := Finite.of_equiv (ZMod 5) Equiv.ulift.symm
  have hChar : CharP (ULift.{u} (ZMod 5)) 5 :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective 5
  obtain ⟨ρ, hopen, hneodd, hirr, hnmod⟩ :=
    exists_even_absIrreducible_not_isModularModP_zmod_five
  refine ⟨ULift.{u} (ZMod 5), hF, hFin, hChar, (map e.toRingHom).comp ρ, ?_, ?_, ?_, ?_⟩
  · have hker : (((map e.toRingHom).comp ρ).ker :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) = (ρ.ker : Set _) := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
      constructor
      · intro h
        have hback := congr_arg (map e.symm.toRingHom) h
        have hid : (map e.symm.toRingHom) ((map e.toRingHom) (ρ σ)) = ρ σ := by
          apply Units.ext; ext i j; simp
        rwa [hid, map_one] at hback
      · intro h; simp [h]
    rwa [hker]
  · intro hodd
    apply hneodd
    intro ⟨c, hc⟩
    have hdet : (((map e.toRingHom) (ρ c) : GL (Fin 2) (ULift.{u} (ZMod 5))) :
        Matrix (Fin 2) (Fin 2) (ULift.{u} (ZMod 5))).det = -1 := hodd ⟨c, hc⟩
    have hmap : e.toRingHom
        ((ρ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det =
        (((map e.toRingHom) (ρ c) : GL (Fin 2) (ULift.{u} (ZMod 5))) :
          Matrix (Fin 2) (Fin 2) (ULift.{u} (ZMod 5))).det :=
      RingHom.map_det e.toRingHom
        ((ρ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5))
    exact e.injective (hmap.trans (hdet.trans (by rw [map_neg, map_one])))
  · exact isAbsIrreducibleOnSubgroup_map_ringEquiv e hirr
  · intro hmod
    apply hnmod
    have hback := hmod.map e.symm.toRingHom
    have hcomp : (map e.symm.toRingHom).comp ((map e.toRingHom).comp ρ) = ρ := by
      ext σ i j
      simp
    rwa [hcomp] at hback

end StandardAxiomsWitnessChecks

end Matrix.GeneralLinearGroup
