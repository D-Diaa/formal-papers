module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AdicCyclotomicParity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.BurnsideCommutatorIrreducibility
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DvrCompactLattice
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.EtaleTateLattice
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.NebentypusGaloisLift
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RibetNonSplitting

/-!
# Unconditional Modular Newform Galois Assembly: Lattice Descent, Oddness, and Ribet Irreducibility

For a normalized cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`) and a height-one
prime `𝔭` of `𝓞 (TauCeti.CoefficientField f)`, this module assembles our unconditional `0`-axiom
Galois-representation components (`AdicCyclotomicParity`, `NebentypusGaloisLift`,
`ChebotarevFrobeniusRigidity`, `BurnsideCommutatorIrreducibility`, `DvrCompactLattice`,
`EtaleTateLattice`, `PadicSixExponentials`, and `RibetNonSplitting`) under standard Lean axioms:

1. **Global determinant character continuity & parity**: `continuous_newformDetChar` and
   `newformDetChar_archimedeanConj` establish Krull continuity and archimedean evaluation `-1` for
   `newformDetChar f hk 𝔭 = χ_{f, Gal} · ε_𝔭^{k - 1}`.
2. **Unconditional upgrade from rational trace/determinant data**:
   `galoisRep_odd_and_absIrreducible_of_trace_det` and
   `exists_galoisRep_adicCompletion_of_trace_det` prove unconditionally that any entrywise
   continuous rational representation `ρ : Gal(ℚ̄/ℚ) →* GL (Fin 2) (𝔭.adicCompletion K_f)`
   unramified away from `N` and `𝔭` with arithmetic Frobenius trace `a_ℓ(f)` and determinant
   `χ_f(ℓ) ℓ^{k - 1}` is automatically totally odd, absolutely irreducible (Ribet 1977), and
   `GL₂(K_{f, 𝔭})`-conjugate to an entrywise continuous integral `GL₂(𝒪_{K_f, 𝔭})` lattice
   representation (Serre–Carayol).
3. **Unconditional Eichler–Shimura–Deligne–Ribet package for modular elliptic curves**:
   `exists_galoisRep_adicCompletion_of_ellipticCurve` proves the complete modular `𝔭`-adic Galois
   representation theorem—including continuity, total oddness, and Ribet's absolute
   irreducibility—unconditionally under standard Lean axioms for every weight-`2` newform attached
   to an elliptic curve `E : WeierstrassCurve ℚ` whose algorithmic conductor divides `N`.

## Main results

* `NewformGaloisAssembly.continuous_newformDetChar`,
  `NewformGaloisAssembly.newformDetChar_archimedeanConj`: continuity and total oddness of the
  global newform determinant character `newformDetChar f hk 𝔭`.
* `NewformGaloisAssembly.galoisRep_odd_and_absIrreducible_of_trace_det`: unconditional upgrade of
  any continuous good-prime trace/determinant `GL₂(K_{f, 𝔭})` representation to total oddness,
  Ribet absolute irreducibility, and integral `GL₂(𝒪_{K_f, 𝔭})` lattice conjugacy.
* `NewformGaloisAssembly.exists_galoisRep_adicCompletion_of_trace_det`: exact conclusion of
  `HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` derived unconditionally from rational
  Frobenius trace/determinant existence alone.
* `NewformGaloisAssembly.exists_galoisRep_adicCompletion_of_ellipticCurve`: unconditional full
  Eichler–Shimura–Deligne–Ribet theorem for modular elliptic curves over `ℚ`.

## References

* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Lecture Notes in
  Math. **601**, Springer (1977), 17–51.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 7.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform
open scoped MatrixGroups NumberField WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.NewformGaloisAssembly

/-- Krull-to-`𝔭`-adic continuity of the global newform determinant character
`newformDetChar f hk 𝔭 = χ_{f, Gal} · ε_𝔭^{k - 1}`. -/
theorem continuous_newformDetChar {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    Continuous (fun σ ↦
      (newformDetChar f hk 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f))) := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (by exact_mod_cast hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  obtain ⟨hcyc_cont, _, _⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨hneb_open, _, _⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  have hfn :
      (fun σ ↦ (newformDetChar f hk 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f))) =
      fun σ ↦
        (fun u : (𝓞 (TauCeti.CoefficientField f))ˣ ↦
          algebraMap (TauCeti.CoefficientField f)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))
            ((u : 𝓞 (TauCeti.CoefficientField f)) : TauCeti.CoefficientField f))
          (galoisNebentypusChar f σ) *
        (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) :=
    funext (coe_newformDetChar_apply f hk 𝔭)
  rw [hfn]
  have hcont_neb : Continuous
      ((fun u : (𝓞 (TauCeti.CoefficientField f))ˣ ↦
        algebraMap (TauCeti.CoefficientField f)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))
          ((u : 𝓞 (TauCeti.CoefficientField f)) : TauCeti.CoefficientField f)) ∘
        galoisNebentypusChar f) := by
    rw [continuous_def]
    intro U _
    let S := (fun u : (𝓞 (TauCeti.CoefficientField f))ˣ ↦
      algebraMap (TauCeti.CoefficientField f)
        (𝔭.adicCompletion (TauCeti.CoefficientField f))
        ((u : 𝓞 (TauCeti.CoefficientField f)) : TauCeti.CoefficientField f)) ⁻¹' U
    have hunion : (galoisNebentypusChar f) ⁻¹' S =
        ⋃ σ ∈ (galoisNebentypusChar f) ⁻¹' S,
          (fun τ ↦ σ * τ) '' ((galoisNebentypusChar f).ker :
            Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe,
        MonoidHom.mem_ker]
      refine ⟨fun hτ ↦ ⟨τ, hτ, 1, map_one _, mul_one τ⟩, ?_⟩
      rintro ⟨σ, hσ, g, hg, rfl⟩
      simpa [map_mul, hg] using hσ
    rw [Set.preimage_comp, hunion]
    refine isOpen_biUnion fun σ _ ↦ ?_
    have heq : (fun τ ↦ σ * τ) '' ((galoisNebentypusChar f).ker :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) =
        (fun τ ↦ σ⁻¹ * τ) ⁻¹' ((galoisNebentypusChar f).ker :
          Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨g, hg, hgx⟩ ↦ hgx ▸ (inv_mul_cancel_left σ g).symm ▸ hg,
        fun hx ↦ ⟨σ⁻¹ * x, hx, mul_inv_cancel_left σ x⟩⟩
    rw [heq]
    exact hneb_open.preimage (continuous_const.mul continuous_id)
  exact hcont_neb.mul (hcyc_cont.pow (k - 1))

/-- Every archimedean complex conjugation `c` maps to `-1` under `newformDetChar f hk 𝔭`, since
`χ_f(-1) (-1)^{k - 1} = (-1)^k (-1)^{k - 1} = -1`. -/
theorem newformDetChar_archimedeanConj {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hc : AlgebraicClosure.IsArchimedeanConj c) :
    (newformDetChar f hk 𝔭 c : 𝔭.adicCompletion (TauCeti.CoefficientField f)) = -1 := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (by exact_mod_cast hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  obtain ⟨_, hcyc_odd, _⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨_, hneb_odd, _⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  rw [coe_newformDetChar_apply, hneb_odd c hc, hcyc_odd c hc]
  have hcast :
      algebraMap (TauCeti.CoefficientField f)
        (𝔭.adicCompletion (TauCeti.CoefficientField f))
        (((-1 : 𝓞 (TauCeti.CoefficientField f)) ^ k :
          𝓞 (TauCeti.CoefficientField f)) : TauCeti.CoefficientField f) =
      (-1 : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ k := by
    simp
  rw [hcast, ← pow_add]
  have hexp : k + (k - 1) = 2 * (k - 1) + 1 := by omega
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]

/-- **Unconditional Chebotarev–Ribet–Carayol Upgrade**: any entrywise continuous representation
`ρ : Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})` unramified outside `N` and `𝔭` with arithmetic Frobenius trace
`a_ℓ(f)` and determinant `χ_f(ℓ) ℓ^{k - 1}` is totally odd, absolutely irreducible, and
`GL₂(K_{f, 𝔭})`-conjugate to an entrywise continuous integral `GL₂(𝒪_{K_f, 𝔭})` representation. -/
theorem galoisRep_odd_and_absIrreducible_of_trace_det {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hcont : Continuous (fun σ ↦
      (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))))
    (hfrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
              (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
            algebraMap (TauCeti.CoefficientField f)
              (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
          Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
              (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
            algebraMap (TauCeti.CoefficientField f)
              (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCharInt f
                (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                TauCeti.CoefficientField f) *
              (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1)) :
    Matrix.GeneralLinearGroup.IsTotallyOddRep
      (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
    ∃ (P : GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))
      (ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))),
      Continuous (fun σ ↦
        (ρ₀ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        P * intLatticePushforward 𝔭 ρ₀ σ * P⁻¹ = ρ σ := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (by exact_mod_cast hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  obtain ⟨_, _, hcyc_frob⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨_, _, hneb_frob⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  let _ : NeZero (N * residuePrime 𝔭) :=
    ⟨mul_ne_zero (NeZero.ne N) (prime_residuePrime 𝔭).ne_zero⟩
  have hdet_frob : ∀ σ ∈ goodArithFrobSet (N * residuePrime 𝔭),
      (ρ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletion (TauCeti.CoefficientField f))).det =
      (newformDetChar f hk 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) := by
    rintro σ ⟨ℓ, hℓ, hℓM, Q, hQprime, hQlies, hσ⟩
    have hℓN : ¬ ℓ ∣ N := fun hd ↦ hℓM (dvd_mul_of_dvd_left hd _)
    have hℓp : ℓ ≠ residuePrime 𝔭 := fun heq ↦ hℓM (heq ▸ dvd_mul_left _ N)
    have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
      (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
    have hdet_ρ := ((hfrob ℓ hℓ hℓN hℓ𝔭 Q).2 σ hσ).2
    have hneb_σ := (hneb_frob ℓ hℓ hℓN Q).2 σ hσ
    have hcyc_σ := (hcyc_frob ℓ hℓ hℓ𝔭 Q).2 σ hσ
    rw [hdet_ρ, coe_newformDetChar_apply, hneb_σ, hcyc_σ]
  have hodd : Matrix.GeneralLinearGroup.IsTotallyOddRep
      (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ :=
    (ChebotarevFrobeniusRigidity.chebotarev_det_and_oddness_of_goodArithFrob
      (N * residuePrime 𝔭) hcont
      (continuous_newformDetChar f hk 𝔭) hdet_frob (newformDetChar_archimedeanConj f hk 𝔭)).2.2
  have hirr : Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ := by
    refine BurnsideCommutatorIrreducibility.isAbsIrreducible_of_no_continuous_character_split
      ρ hcont ?_
    intro L _ _ _ _ _ ψ₁ ψ₂ hcont₁ hcont₂ hker₁ hker₂ htrdet
    refine RibetNonSplitting.not_exists_continuous_characters_matching_newform
      f hk 𝔭 L ψ₁ ψ₂ hcont₁ hcont₂ ?_
    intro ℓ hℓ hℓN hℓp Q _ _
    have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
      (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
    obtain ⟨hinert_ρ, hfrob_ρ⟩ := hfrob ℓ hℓ hℓN hℓ𝔭 Q
    refine ⟨hinert_ρ.trans hker₁, hinert_ρ.trans hker₂, fun σ hσ ↦ ?_⟩
    obtain ⟨htr_σ, hdet_σ⟩ := hfrob_ρ σ hσ
    obtain ⟨hsum_σ, hprod_σ⟩ := htrdet σ
    exact ⟨hsum_σ.symm.trans (congrArg (algebraMap _ L) htr_σ),
      hprod_σ.symm.trans (congrArg (algebraMap _ L) hdet_σ)⟩
  obtain ⟨P, ρ₀, hcont₀, hconj, _, _, _⟩ :=
    DvrCompactLattice.exists_galois_intLattice_of_adicCompletion 𝔭 hcont
  exact ⟨hodd, hirr, P, ρ₀, hcont₀, fun σ ↦ DFunLike.congr_fun hconj σ⟩

/-- **Exact Modular Galois Assembly from Rational Trace/Determinant Data**: given only the
existence of an entrywise continuous rational representation `ρ : Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})`
unramified away from `N` and `𝔭` with Frobenius trace `a_ℓ(f)` and determinant `χ_f(ℓ) ℓ^{k - 1}`,
the full conclusion of `HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` holds
unconditionally under standard Lean axioms. -/
theorem exists_galoisRep_adicCompletion_of_trace_det {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hex :
      let _ : NumberField (TauCeti.CoefficientField f) :=
        TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
      ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
        Continuous (fun σ ↦
          (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
          (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
              Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                  (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
                algebraMap (TauCeti.CoefficientField f)
                  (𝔭.adicCompletion (TauCeti.CoefficientField f))
                  (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
              Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                  (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
                algebraMap (TauCeti.CoefficientField f)
                  (𝔭.adicCompletion (TauCeti.CoefficientField f))
                  (Matrix.GeneralLinearGroup.newformCharInt f
                    (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                    TauCeti.CoefficientField f) *
                  (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  obtain ⟨ρ, hcont, hfrob⟩ := hex
  obtain ⟨hodd, hirr, _⟩ := galoisRep_odd_and_absIrreducible_of_trace_det f hk 𝔭 hcont hfrob
  exact ⟨ρ, hcont, hodd, hirr, hfrob⟩

/-- **Unconditional Eichler–Shimura–Deligne–Ribet Theorem for Modular Elliptic Curves**: for every
elliptic curve `E : WeierstrassCurve ℚ` whose algorithmic conductor divides `N` and whose good-prime
Dirichlet coefficients match a weight-`2` trivial-nebentypus newform `f`, there exists an entrywise
continuous, totally odd, absolutely irreducible Galois representation
`ρ : Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})` unramified outside `N` and `𝔭` matching `a_ℓ(f)` and `χ_f(ℓ) ℓ`. -/
theorem exists_galoisRep_adicCompletion_of_ellipticCurve {N : ℕ} [NeZero N]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (f : HeckeRing.GL2.Newform N ((2 : ℕ) : ℤ))
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (hfχ : f.χ = 1)
    (hcond : Ideal.absNorm (E.algorithmicConductor ℤ) ∣ N)
    (hq : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N →
      (qExpansion 1 f.toCuspForm).coeff ℓ = (E.LFunction ℓ : ℂ)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by norm_num)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
                  TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (2 - 1) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by norm_num)
  refine exists_galoisRep_adicCompletion_of_trace_det f (le_refl 2) 𝔭 ?_
  obtain ⟨ρ₀, hcont₀, hfrob₀⟩ :=
    EtaleTateLattice.exists_eichlerShimura_intLattice_of_conductor_dvd E f 𝔭 hcond hfχ hq
  refine ⟨intLatticePushforward 𝔭 ρ₀, continuous_intLatticePushforward 𝔭 hcont₀,
    fun ℓ hℓ hℓN hℓ𝔭 Q _ _ ↦ ?_⟩
  have hℓp : ℓ ≠ residuePrime 𝔭 := (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mp hℓ𝔭
  obtain ⟨hinert₀, hmatch₀⟩ := hfrob₀ ℓ hℓ hℓN hℓp Q
  refine ⟨(ker_intLatticePushforward_eq 𝔭 ρ₀).symm ▸ hinert₀, fun σ hσ ↦ ?_⟩
  obtain ⟨htr₀, hdet₀⟩ := hmatch₀ σ hσ
  exact ⟨(trace_intLatticePushforward 𝔭 ρ₀ σ).trans htr₀,
    (det_intLatticePushforward 𝔭 ρ₀ σ).trans hdet₀⟩

end PaperLib.GaloisRepresentation.ModularNewform.NewformGaloisAssembly

end
