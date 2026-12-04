module

public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.NumberField.AutomorphismAction

import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Serre Modularity: Archimedean Conjugacy, Integral Newform Invariants, and Mod-$p$ Modularity

This module develops the (under standard Lean axioms) definitions and foundational functoriality
underlying Serre's
modularity conjecture (Khare–Wintenberger, 2009):

1. **Conjugacy of archimedean complex conjugations and total oddness**: any two archimedean
   complex conjugations in $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ are conjugate
   (`AlgebraicClosure.IsArchimedeanConj.exists_conj_eq`), and a $2$-dimensional representation is
   totally odd if and only if some archimedean complex conjugation has determinant $-1$
   (`Matrix.GeneralLinearGroup.isTotallyOddRep_iff_exists`).
2. **Integral Fourier coefficients and nebentypus values**: for a normalized cuspidal newform $f$
   of level $N$ and weight $w \ge 2$, we lift the Fourier coefficients $a_n(f)$ and nebentypus
   values $\chi_f(u)$ into $\mathcal{O}_{K_f}$ (`Matrix.GeneralLinearGroup.newformCoeffInt`,
   `Matrix.GeneralLinearGroup.newformCharInt`), proving the parity identity
   $\chi_f(-1) = (-1)^w$.
3. **Mod-$p$ modularity and functoriality**: we define mod-$p$ modularity
   (`Matrix.GeneralLinearGroup.IsModularModP`), prove conjugation invariance
   (`IsModularModP.conjRep`, `isModularModP_conjRep_iff`, `isOpen_ker_conjRep_iff`,
   `isAbsIrreducibleOnSubgroup_conjRep_iff`) and scalar-extension invariance
   (`IsModularModP.map`), and provide the (under standard Lean axioms) Frobenius existence lemma
   `Matrix.GeneralLinearGroup.exists_prime_and_isArithFrobAt_above`.

## Main declarations

- `AlgebraicClosure.IsArchimedeanConj.exists_conj_eq`,
  `Matrix.GeneralLinearGroup.isTotallyOddRep_iff_exists`.
- `Matrix.GeneralLinearGroup.newformCoeffInt`, `Matrix.GeneralLinearGroup.newformCharInt`,
  `Matrix.GeneralLinearGroup.newformCharInt_neg_one`.
- `Matrix.GeneralLinearGroup.IsModularModP`, `Matrix.GeneralLinearGroup.isModularModP_def`,
  `Matrix.GeneralLinearGroup.isModularModP_iff`, `Matrix.GeneralLinearGroup.IsModularModP.conjRep`,
  `Matrix.GeneralLinearGroup.isModularModP_conjRep_iff`,
  `Matrix.GeneralLinearGroup.isOpen_ker_conjRep_iff`,
  `Matrix.GeneralLinearGroup.isAbsIrreducibleOnSubgroup_conjRep_iff`,
  `Matrix.GeneralLinearGroup.IsModularModP.map`,
  `Matrix.GeneralLinearGroup.exists_prime_and_isArithFrobAt_above`.
-/

@[expose] public section

open scoped MatrixGroups NumberField

namespace AlgebraicClosure

/-- Any two archimedean complex conjugations in $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
are conjugate. -/
theorem IsArchimedeanConj.exists_conj_eq
    {c₁ c₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc₁ : IsArchimedeanConj c₁) (hc₂ : IsArchimedeanConj c₂) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ * c₁ * σ⁻¹ = c₂ := by
  rcases hc₁ with ⟨ι₁, hι₁⟩
  rcases hc₂ with ⟨ι₂, hι₂⟩
  let mkHom (ι : AlgebraicClosure ℚ →+* ℂ) : AlgebraicClosure ℚ →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { toFun := fun x ↦ ⟨ι x, (Algebra.IsIntegral.isIntegral (R := ℚ) x).map (RingHom.toRatAlgHom ι)⟩
      map_one' := Subtype.ext ι.map_one
      map_mul' := fun x y ↦ Subtype.ext (ι.map_mul x y)
      map_zero' := Subtype.ext ι.map_zero
      map_add' := fun x y ↦ Subtype.ext (ι.map_add x y)
      commutes' := fun q ↦ Subtype.ext (map_ratCast ι q) }
  let g : algebraicClosure ℚ ℂ →ₐ[ℚ] AlgebraicClosure ℚ :=
    (IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)).symm.toAlgHom
  let e₁ : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
    AlgEquiv.ofBijective (mkHom ι₁) (IsAlgClosure.isAlgebraic.algHom_bijective₂ (mkHom ι₁) g).1
  let e₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
    AlgEquiv.ofBijective (mkHom ι₂) (IsAlgClosure.isAlgebraic.algHom_bijective₂ (mkHom ι₂) g).1
  refine ⟨e₁.trans e₂.symm, ?_⟩
  ext x
  apply ι₂.injective
  have he₁ : ∀ y, ((e₁ y : algebraicClosure ℚ ℂ) : ℂ) = ι₁ y := fun _ ↦ rfl
  have he₂ : ∀ y, ((e₂ y : algebraicClosure ℚ ℂ) : ℂ) = ι₂ y := fun _ ↦ rfl
  have h1 : ι₂ (((e₁.trans e₂.symm) * c₁ * (e₁.trans e₂.symm)⁻¹) x) =
      ι₁ (c₁ (e₁.symm (e₂ x))) := by
    change ι₂ (e₂.symm (e₁ (c₁ (e₁.symm (e₂ x))))) = ι₁ (c₁ (e₁.symm (e₂ x)))
    rw [← he₂, AlgEquiv.apply_symm_apply, he₁]
  have h2 : ι₁ (e₁.symm (e₂ x)) = ι₂ x := by rw [← he₁, AlgEquiv.apply_symm_apply, he₂]
  rw [h1, hι₁, h2, hι₂]

end AlgebraicClosure

namespace Matrix.GeneralLinearGroup

/-! ### Total oddness and integral newform invariants -/

section TotallyOddEquiv

/-- A $2$-dimensional representation of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ over a
commutative ring is totally odd on archimedean complex conjugations if and only if some archimedean
complex conjugation has determinant $-1$. -/
theorem isTotallyOddRep_iff_exists {A : Type*} [CommRing A]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) A) :
    IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ↔
      ∃ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        AlgebraicClosure.IsArchimedeanConj c ∧
          ((ρ c : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).det = -1 := by
  constructor
  · intro hodd
    obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
    exact ⟨c, hc, hodd ⟨c, hc⟩⟩
  · rintro ⟨c₀, hc₀, hdet⟩ ⟨c, hc⟩
    obtain ⟨σ, hσ⟩ := hc₀.exists_conj_eq hc
    have hρ : ρ c = conjRep (ρ σ) ρ c₀ := by
      rw [← hσ, conjRep_apply, map_mul, map_mul, map_inv]
    rw [hρ, det_conjRep_apply, hdet]

end TotallyOddEquiv

section NewformIntegers

open UpperHalfPlane

/-- The $n$-th Fourier coefficient of a normalized cuspidal newform of weight $w \ge 2$ viewed as
an algebraic integer in $\mathcal{O}_{K_f}$. -/
noncomputable def newformCoeffInt {N : ℕ} [NeZero N] {w : ℕ}
    (f : HeckeRing.GL2.Newform N (w : ℤ)) (hw : 2 ≤ w) (n : ℕ) :
    NumberField.RingOfIntegers (TauCeti.CoefficientField f) :=
  ⟨⟨(qExpansion 1 f.toCuspForm).coeff n, by
      cases n with
      | zero =>
        rw [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
        exact zero_mem _
      | succ m =>
        exact TauCeti.coeff_mem_CoefficientField f ⟨m + 1, Nat.succ_pos m⟩⟩, by
    exact (isIntegral_algebraMap_iff (A := TauCeti.CoefficientField f) (B := ℂ)).mp
      (f.isIntegral_qExpansion_coeff (by exact_mod_cast hw) n)⟩

/-- Coercion of `newformCoeffInt` to $\mathbb{C}$ recovers the $q$-expansion coefficient. -/
@[simp, grind =] theorem coe_newformCoeffInt {N : ℕ} [NeZero N] {w : ℕ}
    (f : HeckeRing.GL2.Newform N (w : ℤ)) (hw : 2 ≤ w) (n : ℕ) :
    ((newformCoeffInt f hw n : TauCeti.CoefficientField f) : ℂ) =
      (qExpansion 1 f.toCuspForm).coeff n := rfl

/-- The constant Fourier coefficient of a cuspidal newform vanishes in $\mathcal{O}_{K_f}$. -/
@[simp] theorem newformCoeffInt_zero {N : ℕ} [NeZero N] {w : ℕ}
    (f : HeckeRing.GL2.Newform N (w : ℤ)) (hw : 2 ≤ w) :
    newformCoeffInt f hw 0 = 0 :=
  Subtype.ext <| Subtype.ext <| by
    change (qExpansion 1 f.toCuspForm).coeff 0 = 0
    exact CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)

/-- A normalized cuspidal newform has first Fourier coefficient $1$ in $\mathcal{O}_{K_f}$. -/
@[simp] theorem newformCoeffInt_one {N : ℕ} [NeZero N] {w : ℕ}
    (f : HeckeRing.GL2.Newform N (w : ℤ)) (hw : 2 ≤ w) :
    newformCoeffInt f hw 1 = 1 :=
  Subtype.ext <| Subtype.ext <| by
    change (qExpansion 1 f.toCuspForm).coeff 1 = 1
    exact f.isNorm

/-- A nebentypus value $\chi_f(u)$ of a cuspidal newform viewed as an algebraic integer in
$\mathcal{O}_{K_f}$. -/
noncomputable def newformCharInt {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (u : (ZMod N)ˣ) :
    NumberField.RingOfIntegers (TauCeti.CoefficientField f) :=
  ⟨⟨(f.χ u : ℂ), TauCeti.char_mem_CoefficientField f u⟩, by
    exact (isIntegral_algebraMap_iff (A := TauCeti.CoefficientField f) (B := ℂ)).mp
      (f.χ.isIntegral_coe_apply u)⟩

/-- Coercion of `newformCharInt` to $\mathbb{C}$ recovers the nebentypus value $\chi_f(u)$. -/
@[simp, grind =] theorem coe_newformCharInt {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (u : (ZMod N)ˣ) :
    ((newformCharInt f u : TauCeti.CoefficientField f) : ℂ) = (f.χ u : ℂ) := rfl

/-- The nebentypus takes value $1$ at $1 \in (\mathbb{Z}/N\mathbb{Z})^\times$ in
$\mathcal{O}_{K_f}$. -/
@[simp] theorem newformCharInt_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) :
    newformCharInt f 1 = 1 :=
  Subtype.ext <| Subtype.ext <| by change (f.χ 1 : ℂ) = 1; simp

/-- Multiplicativity of the integral nebentypus values in $\mathcal{O}_{K_f}$. -/
@[simp] theorem newformCharInt_mul {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (u v : (ZMod N)ˣ) :
    newformCharInt f (u * v) = newformCharInt f u * newformCharInt f v :=
  Subtype.ext <| Subtype.ext <| by change (f.χ (u * v) : ℂ) = (f.χ u : ℂ) * (f.χ v : ℂ); simp

/-- The parity relation $\chi_f(-1) = (-1)^w$ inside $\mathcal{O}_{K_f}$ for any normalized
cuspidal newform of weight $w \in \mathbb{N}$. -/
@[simp] theorem newformCharInt_neg_one {N : ℕ} [NeZero N] {w : ℕ}
    (f : HeckeRing.GL2.Newform N (w : ℤ)) :
    newformCharInt f (-1) = (-1) ^ w :=
  Subtype.ext <| Subtype.ext <| by
    change (f.χ (-1) : ℂ) = (-1 : ℂ) ^ w
    simpa using TauCeti.char_neg_one_of_mem_cuspFormCharSpace f.mem_charSpace f.ne_zero

end NewformIntegers

/-! ### Mod-$p$ modularity predicate and functoriality -/

section IsModularModP

/-- A representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$
is *modular modulo $p$* if it factors through a finite Galois number field
$L \subseteq \overline{\mathbb{Q}}$ and matches, at every rational prime $\ell$ coprime to $p N$
and every prime ideal $Q$ of $\mathcal{O}_L$ above $\ell$, the unramifiedness condition and the
Frobenius trace and determinant equations of a normalized cuspidal newform $f$ of level $N$
(with $\gcd(p, N) = 1$) and weight $w \ge 2$ along a ring homomorphism
$\lambda : \mathcal{O}_{K_f} \to \overline{k}$. -/
def IsModularModP {k : Type*} [Field k] (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) : Prop :=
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
            algebraMap k (AlgebraicClosure k)
              (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
                lam (newformCoeffInt f hw ℓ) ∧
            algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
              lam (newformCharInt f
                (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                (ℓ : AlgebraicClosure k) ^ (w - 1)

/-- Definitional unfolding of `IsModularModP`. -/
theorem isModularModP_def {k : Type*} [Field k] (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    IsModularModP p ρ =
      (∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ L)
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
                algebraMap k (AlgebraicClosure k)
                  (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
                    lam (newformCoeffInt f hw ℓ) ∧
                algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
                  lam (newformCharInt f
                    (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                    (ℓ : AlgebraicClosure k) ^ (w - 1)) := rfl

/-- Equational characterization of `IsModularModP`. -/
@[simp, grind =] theorem isModularModP_iff {k : Type*} [Field k] {p : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k} :
    IsModularModP p ρ ↔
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
                algebraMap k (AlgebraicClosure k)
                  (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
                    lam (newformCoeffInt f hw ℓ) ∧
                algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
                  lam (newformCharInt f
                    (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                    (ℓ : AlgebraicClosure k) ^ (w - 1) := Iff.rfl

/-- Mod-$p$ modularity is invariant under matrix conjugation `conjRep`. -/
theorem IsModularModP.conjRep {k : Type*} [Field k] {p : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (h : IsModularModP p ρ) (u : GL (Fin 2) k) :
    IsModularModP p (Matrix.GeneralLinearGroup.conjRep u ρ) := by
  rcases h with ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩
  refine ⟨L, hfin, hgal, Matrix.GeneralLinearGroup.conjRep u ρL,
    fun σ ↦ by simp [conjRep_apply, hfac σ],
    N, hN, hpN, w, hw, f, lam, fun ℓ hℓ hℓpN Q hQ hLies ↦ ?_⟩
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  refine ⟨hur, fun σ hσ ↦ ?_⟩
  obtain ⟨htr, hdet⟩ := hmatch σ hσ
  refine ⟨?_, ?_⟩
  · change algebraMap k (AlgebraicClosure k)
      ((Matrix.GeneralLinearGroup.conjRep u ρL σ : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k).trace = _
    rw [trace_conjRep_apply]
    exact htr
  · change algebraMap k (AlgebraicClosure k)
      ((Matrix.GeneralLinearGroup.conjRep u ρL σ : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k).det = _
    rw [det_conjRep_apply]
    exact hdet

/-- Mod-$p$ modularity is invariant under matrix conjugation `conjRep` in both directions. -/
theorem isModularModP_conjRep_iff {k : Type*} [Field k] (p : ℕ) (u : GL (Fin 2) k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    IsModularModP p (conjRep u ρ) ↔ IsModularModP p ρ :=
  ⟨fun h ↦ by
    have h' := h.conjRep u⁻¹
    rwa [← conjRep_mul, inv_mul_cancel, conjRep_one] at h',
   fun h ↦ h.conjRep u⟩

/-- Openness of the kernel of a representation is invariant under matrix conjugation `conjRep`. -/
@[simp] theorem isOpen_ker_conjRep_iff {G n A : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq n] [Fintype n] [CommRing A] (u : GL n A) (ρ : G →* GL n A) :
    IsOpen ((conjRep u ρ).ker : Set G) ↔ IsOpen (ρ.ker : Set G) := by
  have hker : (conjRep u ρ).ker = ρ.ker := by
    ext g
    exact map_eq_one_iff (MulAut.conj u) (MulAut.conj u).injective
  rw [hker]

/-- Absolute irreducibility on a subgroup is invariant under matrix conjugation `conjRep`. -/
theorem isAbsIrreducibleOnSubgroup_conjRep_iff {G k : Type*} [Group G] [Field k]
    (H : Subgroup G) (u : GL (Fin 2) k) (ρ : G →* GL (Fin 2) k) :
    IsAbsIrreducibleOnSubgroup H (conjRep u ρ) ↔ IsAbsIrreducibleOnSubgroup H ρ := by
  have hfwd : ∀ (v : GL (Fin 2) k) (τ : G →* GL (Fin 2) k),
      IsAbsIrreducibleOnSubgroup H τ → IsAbsIrreducibleOnSubgroup H (conjRep v τ) := by
    intro v τ hτ k' _ _ W hW hinvar
    let A : Matrix (Fin 2) (Fin 2) k' := v.val.map (algebraMap k k')
    let B : Matrix (Fin 2) (Fin 2) k' := v.inv.map (algebraMap k k')
    have hAB : A * B = 1 := by
      rw [← Matrix.map_mul, v.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have hBA : B * A = 1 := by
      rw [← Matrix.map_mul, v.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
    let e : (Fin 2 → k') ≃ₗ[k'] (Fin 2 → k') :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin B) (Matrix.mulVecLin A)
        (LinearMap.ext fun x ↦ by
          change B *ᵥ (A *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec])
        (LinearMap.ext fun x ↦ by
          change A *ᵥ (B *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec])
    have hW' : Module.finrank k' (W.map e.toLinearMap) = 1 :=
      (e.submoduleMap W).finrank_eq.symm.trans hW
    refine hτ k' (W.map e.toLinearMap) hW' fun g hg w hw ↦ ?_
    rcases hw with ⟨x, hx, rfl⟩
    refine ⟨((conjRep v τ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ x,
      hinvar g hg x hx, ?_⟩
    change B *ᵥ (((v * τ g * v⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map
        (algebraMap k k') *ᵥ x) =
      ((τ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ (B *ᵥ x)
    simp only [Units.val_mul, Matrix.map_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hB : (↑v⁻¹ : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') = B := rfl
    rw [hB, show B * A = 1 from hBA, Matrix.one_mul]
  exact ⟨fun h ↦ by
      have h' := hfwd u⁻¹ (conjRep u ρ) h
      rwa [← conjRep_mul, inv_mul_cancel, conjRep_one] at h',
    hfwd u ρ⟩

/-- Mod-$p$ modularity is preserved by scalar extension along any ring homomorphism
`φ : k →+* k'`. -/
theorem IsModularModP.map {k k' : Type*} [Field k] [Field k'] {p : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (h : IsModularModP p ρ) (φ : k →+* k') :
    IsModularModP p ((Matrix.GeneralLinearGroup.map φ).comp ρ) := by
  rcases h with ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩
  let _ : Algebra k (AlgebraicClosure k') :=
    ((algebraMap k' (AlgebraicClosure k')).comp φ).toAlgebra
  let ψ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k' :=
    IsAlgClosed.lift (R := k) (S := AlgebraicClosure k) (M := AlgebraicClosure k')
  refine ⟨L, hfin, hgal, (Matrix.GeneralLinearGroup.map φ).comp ρL,
    fun σ ↦ by simp [hfac σ],
    N, hN, hpN, w, hw, f, ψ.toRingHom.comp lam, fun ℓ hℓ hℓpN Q hQ hLies ↦ ?_⟩
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  refine ⟨hur, fun σ hσ ↦ ?_⟩
  obtain ⟨htr, hdet⟩ := hmatch σ hσ
  have hcomm : ∀ x : k,
      algebraMap k' (AlgebraicClosure k') (φ x) = ψ (algebraMap k (AlgebraicClosure k) x) :=
    fun x ↦ (ψ.commutes x).symm
  refine ⟨?_, ?_⟩
  · have hmap_tr :
        Matrix.trace (((Matrix.GeneralLinearGroup.map φ (ρL σ)) : GL (Fin 2) k') :
            Matrix (Fin 2) (Fin 2) k') =
          φ (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) := by
      change Matrix.trace ((ρL σ : Matrix (Fin 2) (Fin 2) k).map φ) = _
      exact (AddMonoidHom.map_trace φ (ρL σ : Matrix (Fin 2) (Fin 2) k)).symm
    rw [MonoidHom.comp_apply, hmap_tr, hcomm, htr]; rfl
  · have hmap_det :
        ((det (Matrix.GeneralLinearGroup.map φ (ρL σ)) : k'ˣ) : k') =
          φ ((det (ρL σ) : kˣ) : k) := by
      change (RingHom.mapMatrix φ (ρL σ : Matrix (Fin 2) (Fin 2) k)).det =
        φ (ρL σ : Matrix (Fin 2) (Fin 2) k).det
      exact (RingHom.map_det φ (ρL σ : Matrix (Fin 2) (Fin 2) k)).symm
    rw [MonoidHom.comp_apply, hmap_det, hcomm, hdet, map_mul, map_pow, map_natCast]; rfl

/-- Under standard Lean axioms, helper: for any finite Galois intermediate field $L \subseteq
\overline{\mathbb{Q}}$
and rational prime $\ell$, there exists a prime ideal $Q$ of $\mathcal{O}_L$ lying over $(\ell)$
together with an arithmetic Frobenius $\sigma \in \mathrm{Gal}(L/\mathbb{Q})$ at $Q$. -/
theorem exists_prime_and_isArithFrobAt_above
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ (Q : Ideal (NumberField.RingOfIntegers L)) (_ : Q.IsPrime)
      (_ : Q.LiesOver (Ideal.span {(ℓ : ℤ)})) (σ : L ≃ₐ[ℚ] L),
      IsArithFrobAt ℤ σ Q := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NumberField L := ⟨⟩
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  have hker : RingHom.ker (algebraMap ℤ (NumberField.RingOfIntegers L)) ≤
      Ideal.span {(ℓ : ℤ)} := fun x hx ↦ by
    have hx0 : x = 0 := Int.cast_eq_zero.mp (RingHom.mem_ker.mp hx)
    rw [hx0]
    exact zero_mem _
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := NumberField.RingOfIntegers L) (Ideal.span {(ℓ : ℤ)}) hker
  have hQlies : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨hQunder.symm⟩
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := L) (p := ℓ) Q
  exact ⟨Q, hQprime, hQlies, σ, hσ⟩

end IsModularModP

end Matrix.GeneralLinearGroup
