module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AdicCyclotomicParity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DvrCompactLattice
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.NebentypusGaloisLift
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion

/-!
# Deligne–Eichler–Shimura Integral Lattice Realizations and Conditional Kuga–Sato Descent

For a normalized cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`) and a height-one
prime `𝔭` of `𝓞 (TauCeti.CoefficientField f)`, this module establishes the unconditional weight-`2`
Eichler–Shimura Tate-module realization for elliptic curves over `ℚ` together with the conditional
Deligne–Kuga–Sato descent from rational `GL₂(K_{f, 𝔭})` representations to integral
`GL₂(𝒪_{K_f, 𝔭})` lattice representations:

1. **Integral `p`-adic scalar inclusion**: `padicIntToAdicCompletionIntegers 𝔭` restricts
   `padicIntToAdicCompletion 𝔭` continuously from `ℤ_[residuePrime 𝔭]` into the discrete valuation
   ring `𝔭.adicCompletionIntegers K`.
2. **Unconditional elliptic Tate-module `GL₂` Galois realization**: for any elliptic curve
   `E : WeierstrassCurve ℚ` `[E.IsElliptic]`, `ellipticPadicIntRep E p` and
   `ellipticAdicIntRep E 𝔭` furnish entrywise continuous Galois representations into
   `GL (Fin 2) ℤ_[p]` and `GL (Fin 2) (𝔭.adicCompletionIntegers K)` that are unramified at every
   rational prime `ℓ ≠ p` not dividing `Ideal.absNorm (E.algorithmicConductor ℤ)`, with arithmetic
   Frobenius trace `E.LFunction ℓ` and determinant `ℓ`.
3. **Unconditional weight-`2` Eichler–Shimura newform realization**: whenever `E` matches a
   weight-`2` trivial-nebentypus newform `f` at good primes (in particular at conductor level where
   `Ideal.absNorm (E.algorithmicConductor ℤ) ∣ N`), `ellipticAdicIntRep E 𝔭` realizes the full
   integral `GL₂(𝒪_{K_f, 𝔭})` Galois representation of `f` away from `N` and `residuePrime 𝔭`.
4. **Conditional general-weight Deligne–Kuga–Sato assembly**: combining
   `DvrCompactLattice.exists_galois_intLattice_of_adicCompletion` with `AdicCyclotomicParity` and
   `NebentypusGaloisLift` reduces integral `GL₂(𝒪_{K_f, 𝔭})` realization for arbitrary `(N, k)` to
   rational `GL₂(K_{f, 𝔭})` Kuga–Sato realization.

## Main definitions

* `EtaleTateLattice.padicIntToAdicCompletionIntegers`: continuous ring homomorphism
  `ℤ_[residuePrime 𝔭] →+* 𝔭.adicCompletionIntegers K`.
* `EtaleTateLattice.tateModuleBasis`: chosen rank-`2` `ℤ_[p]`-basis of the `p`-adic Tate
  module `T_p E` over `ℚ̄`.
* `EtaleTateLattice.ellipticPadicIntRep`,
  `EtaleTateLattice.ellipticAdicIntRep`: `GL₂(ℤ_[p])` and `GL₂(𝒪_{K, 𝔭})` Tate-module
  Galois representations of an elliptic curve `E` over `ℚ`.

## Main results

* `EtaleTateLattice.continuous_ellipticPadicIntRep`,
  `EtaleTateLattice.ellipticPadicIntRep_inertia_le_ker`,
  `EtaleTateLattice.trace_ellipticPadicIntRep_isArithFrobAt`,
  `EtaleTateLattice.det_ellipticPadicIntRep_isArithFrobAt`:
  continuity, conductor-away unramifiedness, and Frobenius trace/determinant on `T_p E`.
* `EtaleTateLattice.exists_eichlerShimura_intLattice_of_ellipticCurve`,
  `EtaleTateLattice.exists_eichlerShimura_intLattice_of_conductor_dvd`,
  `EtaleTateLattice.exists_eichlerShimura_intLattice_of_integralWeierstrass`:
  unconditional weight-`2` integral `GL₂(𝒪_{K_f, 𝔭})` realization for modular elliptic curves.
* `EtaleTateLattice.exists_carayol_intLattice_of_adicCompletionRep`,
  `EtaleTateLattice.exists_carayol_intLattice_of_trace_and_detChar`:
  general-weight conditional Deligne–Kuga–Sato integral lattice assembly.

## References

* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM **106**, Springer (2009),
  Chapters III, V, VII.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform
open scoped MatrixGroups NumberField WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.EtaleTateLattice

/-! ### 1. Continuous Ring Inclusion `ℤ_[residuePrime 𝔭] →+* 𝔭.adicCompletionIntegers K` -/

/-- Every `p`-adic integer in `ℤ_[residuePrime 𝔭]` maps into `𝔭.adicCompletionIntegers K` under
`padicIntToAdicCompletion 𝔭`. -/
theorem padicIntToAdicCompletion_mem_integers {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (x : ℤ_[residuePrime 𝔭]) :
    padicIntToAdicCompletion 𝔭 x ∈ 𝔭.adicCompletionIntegers K := by
  let S : Set ℤ_[residuePrime 𝔭] :=
    (padicIntToAdicCompletion 𝔭) ⁻¹'
      (𝔭.adicCompletionIntegers K : Set (𝔭.adicCompletion K))
  have hclosed : IsClosed S :=
    (Valued.isClosed_valuationSubring (𝔭.adicCompletion K)).preimage
      (continuous_padicIntToAdicCompletion 𝔭)
  have hrange : Set.range (Nat.cast : ℕ → ℤ_[residuePrime 𝔭]) ⊆ S := by
    rintro _ ⟨n, rfl⟩
    change padicIntToAdicCompletion 𝔭 (n : ℤ_[residuePrime 𝔭]) ∈ 𝔭.adicCompletionIntegers K
    rw [map_natCast]
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact (𝔭.adicCompletionIntegers K).zero_mem
    | succ m ih =>
      rw [Nat.cast_succ]
      exact add_mem ih (𝔭.adicCompletionIntegers K).one_mem
  have huniv : (Set.univ : Set ℤ_[residuePrime 𝔭]) ⊆ S := by
    rw [← PadicInt.denseRange_natCast.closure_eq]
    exact closure_minimal hrange hclosed
  exact huniv (Set.mem_univ x)

/-- Canonical continuous ring homomorphism from `ℤ_[residuePrime 𝔭]` into the discrete valuation
ring `𝔭.adicCompletionIntegers K`. -/
@[expose]
noncomputable def padicIntToAdicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ℤ_[residuePrime 𝔭] →+* 𝔭.adicCompletionIntegers K :=
  (padicIntToAdicCompletion 𝔭).codRestrict (𝔭.adicCompletionIntegers K).toSubring
    (padicIntToAdicCompletion_mem_integers 𝔭)

/-- Coercion of `padicIntToAdicCompletionIntegers 𝔭 x` to `𝔭.adicCompletion K` equals
`padicIntToAdicCompletion 𝔭 x`. -/
@[simp]
theorem coe_padicIntToAdicCompletionIntegers_apply {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (x : ℤ_[residuePrime 𝔭]) :
    (padicIntToAdicCompletionIntegers 𝔭 x : 𝔭.adicCompletion K) =
      padicIntToAdicCompletion 𝔭 x :=
  rfl

/-- Continuity of `padicIntToAdicCompletionIntegers 𝔭`. -/
theorem continuous_padicIntToAdicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Continuous (padicIntToAdicCompletionIntegers 𝔭) :=
  Continuous.subtype_mk (continuous_padicIntToAdicCompletion 𝔭)
    (padicIntToAdicCompletion_mem_integers 𝔭)

/-! ### 2. `2 × 2` Cayley–Hamilton Trace Extraction over Commutative Rings -/

private theorem matrix_fin_two_cayley_hamilton {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - Matrix.trace A • A + Matrix.det A • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring

private theorem trace_eq_of_quad_eq_zero_of_det_eq {R : Type*} [CommRing R]
    (U : GL (Fin 2) R) {a d : R}
    (hquad : (U : Matrix (Fin 2) (Fin 2) R) * (U : Matrix (Fin 2) (Fin 2) R) -
      a • (U : Matrix (Fin 2) (Fin 2) R) + d • (1 : Matrix (Fin 2) (Fin 2) R) = 0)
    (hdet : Matrix.det (U : Matrix (Fin 2) (Fin 2) R) = d) :
    Matrix.trace (U : Matrix (Fin 2) (Fin 2) R) = a := by
  let A : Matrix (Fin 2) (Fin 2) R := (U : Matrix (Fin 2) (Fin 2) R)
  have hch := matrix_fin_two_cayley_hamilton A
  rw [hdet] at hch
  have hdiff : (Matrix.trace A - a) • A = 0 := by
    have hsub : (A * A - a • A + d • (1 : Matrix (Fin 2) (Fin 2) R)) -
        (A * A - Matrix.trace A • A + d • (1 : Matrix (Fin 2) (Fin 2) R)) = 0 := by
      rw [hquad, hch, sub_self]
    have halg : (A * A - a • A + d • (1 : Matrix (Fin 2) (Fin 2) R)) -
        (A * A - Matrix.trace A • A + d • (1 : Matrix (Fin 2) (Fin 2) R)) =
        (Matrix.trace A - a) • A := by
      rw [sub_smul]
      abel
    rwa [halg] at hsub
  have hmul : ((Matrix.trace A - a) • A) * ((U⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      0 := by
    rw [hdiff, Matrix.zero_mul]
  rw [Matrix.smul_mul, show A * ((U⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 from
    Units.mul_inv U] at hmul
  have h00 : (((Matrix.trace A - a) • (1 : Matrix (Fin 2) (Fin 2) R)) 0 0) = 0 :=
    congr_fun (congr_fun hmul 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact sub_eq_zero.mp h00

/-! ### 3. Finite-Extension Valuation, Good-Reduction Descent, and `L`-Function Bridges -/

private theorem valuation_apply_sub_pow_lt_one_of_forall_mem_asIdeal
    {M : Type*} [Field M] [NumberField M]
    (u : HeightOneSpectrum (𝓞 M)) (g : M ≃ₐ[ℚ] M)
    {m : ℕ} (hm : 0 < m)
    (hcong : ∀ c : 𝓞 M,
      NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c - c ^ m ∈ u.asIdeal) :
    (∀ y : M, u.valuation M (g y) = u.valuation M y) ∧
      ∀ y : M, u.valuation M y ≤ 1 → u.valuation M (g y - y ^ m) < 1 := by
  let gO : 𝓞 M ≃+* 𝓞 M := NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv
  have hgO_coe : ∀ c : 𝓞 M, algebraMap (𝓞 M) M (gO c) = g (algebraMap (𝓞 M) M c) :=
    fun _ ↦ rfl
  have hmap_le : u.asIdeal.map gO.toRingHom ≤ u.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    have hpow : c ^ m ∈ u.asIdeal := Ideal.pow_mem_of_mem u.asIdeal hc m hm
    have hsum : (gO c - c ^ m) + c ^ m ∈ u.asIdeal := add_mem (hcong c) hpow
    rwa [sub_add_cancel] at hsum
  have hmap_max : (u.asIdeal.map gO.toRingHom).IsMaximal :=
    Ideal.map_isMaximal_of_equiv gO
  have hmap_eq : u.asIdeal.map gO.toRingHom = u.asIdeal :=
    hmap_max.eq_of_le u.isMaximal.ne_top hmap_le
  have hmem_iff : ∀ c : 𝓞 M, gO c ∈ u.asIdeal ↔ c ∈ u.asIdeal := by
    intro c
    refine ⟨fun hc ↦ ?_, fun hc ↦ hmap_le (Ideal.mem_map_of_mem gO.toRingHom hc)⟩
    rw [← hmap_eq] at hc
    rcases (Ideal.mem_map_iff_of_surjective gO.toRingHom gO.surjective).mp hc with ⟨_, hc', heq⟩
    rwa [← gO.injective heq]
  let w : Valuation M (WithZero (Multiplicative ℤ)) := (u.valuation M).comap g.toRingHom
  have hw_surj : Function.Surjective w :=
    (u.valuation_surjective M).comp g.surjective
  have hw_eq : u.valuation M = w := by
    refine Valuation.eq_valuation_of_forall_mem_asIdeal_iff hw_surj fun c ↦ ?_
    change c ∈ u.asIdeal ↔ u.valuation M (g (algebraMap (𝓞 M) M c)) < 1
    rw [← hgO_coe, u.valuation_lt_one_iff_mem, hmem_iff]
  have hval_inv : ∀ y : M, u.valuation M (g y) = u.valuation M y :=
    fun y ↦ (congr_fun (congrArg DFunLike.coe hw_eq) y).symm
  refine ⟨hval_inv, fun y hy ↦ ?_⟩
  have hfrac : ∃ a d : 𝓞 M, d ∉ u.asIdeal ∧
      algebraMap (𝓞 M) M d * y = algebraMap (𝓞 M) M a := by
    rcases u.exists_primeCompl_mul_eq_or_mul_eq y with ⟨a, d, had | had⟩
    · refine ⟨a, d.1, d.2, ?_⟩
      simpa [mul_comm] using had
    · by_cases ha : a ∈ u.asIdeal
      · exfalso
        have hva : u.valuation M (algebraMap (𝓞 M) M a) < 1 :=
          (u.valuation_lt_one_iff_mem a).mpr ha
        have hvd : u.valuation M (algebraMap (𝓞 M) M d.1) = 1 :=
          u.valuation_eq_one_iff_notMem.mpr d.2
        have hprod : u.valuation M y * u.valuation M (algebraMap (𝓞 M) M a) = 1 := by
          rw [← map_mul, had, hvd]
        have hlt : u.valuation M y * u.valuation M (algebraMap (𝓞 M) M a) < 1 :=
          calc
            u.valuation M y * u.valuation M (algebraMap (𝓞 M) M a) ≤
                1 * u.valuation M (algebraMap (𝓞 M) M a) :=
              mul_le_mul_left hy _
            _ = u.valuation M (algebraMap (𝓞 M) M a) := one_mul _
            _ < 1 := hva
        exact hlt.ne hprod
      · refine ⟨d.1, a, ha, ?_⟩
        simpa [mul_comm] using had
  obtain ⟨a, d, hd, hdy⟩ := hfrac
  have hvd : u.valuation M (algebraMap (𝓞 M) M d) = 1 :=
    u.valuation_eq_one_iff_notMem.mpr hd
  have hvgd : u.valuation M (g (algebraMap (𝓞 M) M d)) = 1 := by
    rw [hval_inv, hvd]
  have hdenom :
      u.valuation M (g (algebraMap (𝓞 M) M d) * (algebraMap (𝓞 M) M d) ^ m) = 1 := by
    rw [map_mul, map_pow, hvgd, hvd, one_pow, mul_one]
  let numO : 𝓞 M := (gO a - a ^ m) * d ^ m - a ^ m * (gO d - d ^ m)
  have hnum_mem : numO ∈ u.asIdeal :=
    sub_mem (u.asIdeal.mul_mem_right (d ^ m) (hcong a))
      (u.asIdeal.mul_mem_left (a ^ m) (hcong d))
  have hident :
      (g y - y ^ m) * (g (algebraMap (𝓞 M) M d) * (algebraMap (𝓞 M) M d) ^ m) =
        algebraMap (𝓞 M) M numO := by
    have hgy : g (algebraMap (𝓞 M) M d) * g y = g (algebraMap (𝓞 M) M a) := by
      rw [← map_mul, hdy]
    have hpowy : (algebraMap (𝓞 M) M d) ^ m * y ^ m = (algebraMap (𝓞 M) M a) ^ m := by
      rw [← mul_pow, hdy]
    dsimp only [numO]
    simp only [map_sub, map_mul, map_pow, hgO_coe]
    calc
      (g y - y ^ m) * (g (algebraMap (𝓞 M) M d) * (algebraMap (𝓞 M) M d) ^ m) =
          (g (algebraMap (𝓞 M) M d) * g y) * (algebraMap (𝓞 M) M d) ^ m -
            ((algebraMap (𝓞 M) M d) ^ m * y ^ m) * g (algebraMap (𝓞 M) M d) := by
        ring
      _ = g (algebraMap (𝓞 M) M a) * (algebraMap (𝓞 M) M d) ^ m -
            (algebraMap (𝓞 M) M a) ^ m * g (algebraMap (𝓞 M) M d) := by
        rw [hgy, hpowy]
      _ = (g (algebraMap (𝓞 M) M a) - (algebraMap (𝓞 M) M a) ^ m) *
            (algebraMap (𝓞 M) M d) ^ m -
          (algebraMap (𝓞 M) M a) ^ m *
            (g (algebraMap (𝓞 M) M d) - (algebraMap (𝓞 M) M d) ^ m) := by
        ring
  have hv_prod :
      u.valuation M ((g y - y ^ m) *
        (g (algebraMap (𝓞 M) M d) * (algebraMap (𝓞 M) M d) ^ m)) < 1 := by
    rw [hident]
    exact (u.valuation_lt_one_iff_mem numO).mpr hnum_mem
  rwa [map_mul, hdenom, mul_one] at hv_prod

private theorem frobeniusTrace_baseChange_of_bijective {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] [Algebra F₁ F₂]
    (hbij : Function.Bijective (algebraMap F₁ F₂)) (C : WeierstrassCurve F₁) :
    (C.baseChange F₂).frobeniusTrace = C.frobeniusTrace := by
  let e : F₁ ≃+* F₂ := RingEquiv.ofBijective (algebraMap F₁ F₂) hbij
  have hcardF : Nat.card F₂ = Nat.card F₁ := (Nat.card_congr e.toEquiv).symm
  have hcardSol :
      Nat.card {p : F₂ × F₂ // (C.baseChange F₂).toAffine.Equation p.1 p.2} =
        Nat.card {p : F₁ × F₁ // C.toAffine.Equation p.1 p.2} := by
    refine (Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p ↦ ?_)).symm
    change C.toAffine.Equation p.1 p.2 ↔
      (C.map (algebraMap F₁ F₂)).toAffine.Equation (algebraMap F₁ F₂ p.1) (algebraMap F₁ F₂ p.2)
    exact (WeierstrassCurve.Affine.map_equation C (algebraMap F₁ F₂).injective p.1 p.2).symm
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def, hcardF, hcardSol]

private theorem natCard_residueField_localization_span_prime {ℓ : ℕ}
    {v : HeightOneSpectrum ℤ} (hv : v.asIdeal = Ideal.span {(ℓ : ℤ)}) :
    Nat.card (ResidueField (Localization.AtPrime v.asIdeal)) = ℓ := by
  let R₀ := Localization.AtPrime v.asIdeal
  let eqR : ResidueField R₀ ≃+* ZMod ℓ :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R₀).toRingEquiv.symm.trans
      ((Ideal.quotEquivOfEq hv).trans (Int.quotientSpanNatEquivZMod ℓ))
  exact (Nat.card_congr eqR.toEquiv).trans (Nat.card_zmod ℓ)

private theorem lFunction_prime_eq_frobeniusTrace_minimal (E : WeierstrassCurve ℚ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {v : HeightOneSpectrum ℤ}
    (hv : v.asIdeal = Ideal.span {(ℓ : ℤ)})
    (hgood : (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal)) :
    let _ : Finite (ResidueField (Localization.AtPrime v.asIdeal)) :=
      Nat.finite_of_card_ne_zero
        ((natCard_residueField_localization_span_prime hv) ▸ hℓ.ne_zero)
    E.LFunction ℓ =
      ((E.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
  classical
  let R₀ := Localization.AtPrime v.asIdeal
  have hcard_R₀ : Nat.card (ResidueField R₀) = ℓ :=
    natCard_residueField_localization_span_prime hv
  let _ : Finite (ResidueField R₀) := Nat.finite_of_card_ne_zero (hcard_R₀ ▸ hℓ.ne_zero)
  let eZ : ℤ ≃+* 𝓞 ℚ := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm
  have heZ_alg : ∀ z : ℤ, eZ z = algebraMap ℤ (𝓞 ℚ) z := map_intCast eZ
  have hmap_prime : (v.asIdeal.map eZ.toRingHom).IsPrime :=
    Ideal.map_isPrime_of_equiv eZ
  have hmap_ne_bot : v.asIdeal.map eZ.toRingHom ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hm : eZ z ∈ (⊥ : Ideal (𝓞 ℚ)) := hbot ▸ Ideal.mem_map_of_mem eZ.toRingHom hz
    have hz0 : eZ z = 0 := Ideal.mem_bot.mp hm
    exact eZ.injective (hz0.trans (map_zero eZ).symm)
  let w₀ : HeightOneSpectrum (𝓞 ℚ) := ⟨v.asIdeal.map eZ.toRingHom, hmap_prime, hmap_ne_bot⟩
  have hw₀_under : w₀.under ℤ = v := by
    ext z
    rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, ← heZ_alg z]
    refine ⟨fun hz ↦ ?_, fun hz ↦ Ideal.mem_map_of_mem eZ.toRingHom hz⟩
    rcases (Ideal.mem_map_iff_of_surjective eZ.toRingHom eZ.surjective).mp hz with ⟨_, hz', heq⟩
    rwa [← eZ.injective heq]
  let qOf : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w ↦ Nat.card (ResidueField (w.adicCompletionIntegers ℚ))
  have hqOf_eq : ∀ w : HeightOneSpectrum (𝓞 ℚ), qOf w = residuePrime w := by
    intro w
    have hspan_w : (w.under ℤ).asIdeal = Ideal.span {((residuePrime w : ℕ) : ℤ)} :=
      under_asIdeal_eq_span_residuePrime w
    have hmap_u : (w.under ℤ).asIdeal.map eZ.toRingHom = w.asIdeal := by
      ext y
      obtain ⟨z, rfl⟩ := eZ.surjective y
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases (Ideal.mem_map_iff_of_surjective eZ.toRingHom eZ.surjective).mp hz with
          ⟨z', hz', heq⟩
        obtain rfl := eZ.injective heq
        rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, ← heZ_alg z'] at hz'
        exact hz'
      · refine Ideal.mem_map_of_mem eZ.toRingHom ?_
        rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, ← heZ_alg z]
        exact hz
    let eqQ : ℤ ⧸ (w.under ℤ).asIdeal ≃+* 𝓞 ℚ ⧸ w.asIdeal :=
      Ideal.quotientEquiv (w.under ℤ).asIdeal w.asIdeal eZ hmap_u.symm
    have hc1 : qOf w = Nat.card (𝓞 ℚ ⧸ w.asIdeal) :=
      Nat.card_congr w.residueFieldEquivAdicCompletionIntegers.symm.toEquiv
    have hc2 : Nat.card (𝓞 ℚ ⧸ w.asIdeal) = Nat.card (ℤ ⧸ (w.under ℤ).asIdeal) :=
      Nat.card_congr eqQ.symm.toEquiv
    have hc3 : Nat.card (ℤ ⧸ (w.under ℤ).asIdeal) = residuePrime w := by
      rw [hspan_w]
      exact (Nat.card_congr (Int.quotientSpanNatEquivZMod (residuePrime w)).toEquiv).trans
        (Nat.card_zmod (residuePrime w))
    exact hc1.trans (hc2.trans hc3)
  have hqOf_inj : Function.Injective qOf := by
    intro w₁ w₂ hq
    rw [hqOf_eq w₁, hqOf_eq w₂] at hq
    have hu_eq : w₁.under ℤ = w₂.under ℤ :=
      Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hq)
    ext y
    obtain ⟨z, rfl⟩ := eZ.surjective y
    rw [heZ_alg z, ← Ideal.mem_under, ← Ideal.mem_under]
    exact congrArg (z ∈ ·.asIdeal) hu_eq |>.to_iff
  have hqOf_prime : ∀ w : HeightOneSpectrum (𝓞 ℚ), (qOf w).Prime := by
    intro w
    rw [hqOf_eq w]
    exact prime_residuePrime w
  have hq_w₀ : qOf w₀ = ℓ := by
    rw [hqOf_eq w₀]
    have hspan_v : v.asIdeal = Ideal.span {((residuePrime w₀ : ℕ) : ℤ)} := by
      rw [← hw₀_under]
      exact under_asIdeal_eq_span_residuePrime w₀
    have hdvd : ((residuePrime w₀ : ℕ) : ℤ) ∣ (ℓ : ℤ) := by
      rw [← Ideal.mem_span_singleton, ← hspan_v, hv]
      exact Ideal.mem_span_singleton_self (ℓ : ℤ)
    exact ((Nat.dvd_prime hℓ).mp (Int.ofNat_dvd.mp hdvd)).resolve_left
      (prime_residuePrime w₀).ne_one
  let fac : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun w ↦ (E.baseChange (w.adicCompletion ℚ)).localEulerFactor (w.adicCompletionIntegers ℚ)
  have hfac_one : ∀ w : HeightOneSpectrum (𝓞 ℚ), fac w 1 = 1 :=
    fun w ↦ ((E.baseChange (w.adicCompletion ℚ)).isMultiplicative_localEulerFactor
      (w.adicCompletionIntegers ℚ)).1
  have hfac_prime_zero : ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ w₀ → fac w ℓ = 0 := by
    intro w hw
    have hqw : qOf w ≠ ℓ := fun heq ↦ hw (hqOf_inj (heq.trans hq_w₀.symm))
    change ArithmeticFunction.ofPowerSeries (qOf w) _ ℓ = 0
    rw [ArithmeticFunction.ofPowerSeries_apply (hqOf_prime w).one_lt,
      Function.extend_apply', Pi.zero_apply]
    rintro ⟨k, hk⟩
    rcases k with _ | k
    · exact hℓ.ne_one hk.symm
    · have hdvd : qOf w ∣ ℓ := ⟨(qOf w) ^ k, by rw [← hk, pow_succ']⟩
      exact hqw (((Nat.dvd_prime hℓ).mp hdvd).resolve_left (hqOf_prime w).ne_one)
  have hcofin : ∀ n : ℕ, ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      fac w n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases n with _ | _ | m
    · exact Filter.Eventually.of_forall fun _ ↦ by simp
    · exact Filter.Eventually.of_forall fun w ↦ by simp [hfac_one w]
    · have hfin : {w : HeightOneSpectrum (𝓞 ℚ) | qOf w ≤ m + 2}.Finite :=
        (Set.finite_le_nat (m + 2)).preimage hqOf_inj.injOn
      refine Filter.mem_cofinite.mpr (hfin.subset fun w hw ↦ ?_)
      simp only [Set.mem_compl_iff, Set.mem_ofPred] at hw
      by_contra hlt
      have hgt : m + 2 < qOf w := Nat.lt_of_not_ge hlt
      apply hw
      change ArithmeticFunction.ofPowerSeries (qOf w) _ (m + 2) =
        (1 : ArithmeticFunction ℤ) (m + 2)
      rw [ArithmeticFunction.ofPowerSeries_apply (hqOf_prime w).one_lt,
        Function.extend_apply', Pi.zero_apply, ArithmeticFunction.one_apply_ne (by omega)]
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero] at hk
        omega
      · have hle : qOf w ≤ (qOf w) ^ (k + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero k) (qOf w)
        exact absurd (hk ▸ hle) (not_le.mpr hgt)
  have htend := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo fac hcofin ℓ
  rw [Filter.eventually_atTop] at htend
  obtain ⟨s₀, hs₀⟩ := htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert w₀ s₀
  have hdiv_anti : ℓ.divisorsAntidiagonal = {(1, ℓ), (ℓ, 1)} := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, ne_eq, hℓ.ne_zero, not_false_eq_true, and_true]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases (Nat.dvd_prime hℓ).mp ⟨b, h.symm⟩ with ha | ha
      · rw [ha, one_mul] at h
        exact Or.inl ⟨ha, h⟩
      · rw [ha] at h
        exact Or.inr ⟨ha, mul_left_cancel₀ hℓ.ne_zero (h.trans (mul_one ℓ).symm)⟩
    · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, one_mul]
      · rw [ha, hb, mul_one]
  have hprod_erase : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), w₀ ∉ t →
      (∏ w ∈ t, fac w) 1 = 1 ∧ (∏ w ∈ t, fac w) ℓ = 0 := by
    intro t
    refine Finset.induction_on t
      (fun _ ↦ ⟨rfl, by simp [ArithmeticFunction.one_apply_ne hℓ.ne_one]⟩)
      fun w t hwt ih hnotMem ↦ ?_
    have hww₀ : w ≠ w₀ := fun h ↦ hnotMem (h ▸ Finset.mem_insert_self w t)
    have hw₀t : w₀ ∉ t := fun h ↦ hnotMem (Finset.mem_insert_of_mem h)
    obtain ⟨ih1, ihℓ⟩ := ih hw₀t
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_insert hwt, ArithmeticFunction.mul_apply,
        Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hfac_one w, ih1, mul_one]
    · rw [Finset.prod_insert hwt, ArithmeticFunction.mul_apply,
        hdiv_anti, Finset.sum_pair (fun hp ↦ hℓ.ne_one (congrArg Prod.fst hp).symm)]
      simp [hfac_one w, hfac_prime_zero w hww₀, ih1, ihℓ]
  have hs_val : (∏ w ∈ s, fac w) ℓ = fac w₀ ℓ := by
    have herase : insert w₀ (s.erase w₀) = s :=
      Finset.insert_erase (Finset.mem_insert_self w₀ s₀)
    obtain ⟨hp1, hpℓ⟩ := hprod_erase (s.erase w₀) (Finset.notMem_erase w₀ s)
    rw [← herase, Finset.prod_insert (Finset.notMem_erase w₀ s),
      ArithmeticFunction.mul_apply, hdiv_anti,
      Finset.sum_pair (fun hp ↦ hℓ.ne_one (congrArg Prod.fst hp).symm)]
    simp [hfac_one w₀, hp1, hpℓ]
  have hL_unfold : E.LFunction = ArithmeticFunction.eulerProduct fac := by
    rw [WeierstrassCurve.LFunction]
    congr 1
    funext w
    congr 1
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange]
    exact congrArg E.map (RingHom.ext fun q ↦ (map_ratCast _ q).trans (map_ratCast _ q).symm)
  have hL_eq_fac : E.LFunction ℓ = fac w₀ ℓ := by
    rw [hL_unfold]
    exact (hs₀ s (Finset.subset_insert w₀ s₀)).symm.trans hs_val
  let K_ℓ := w₀.adicCompletion ℚ
  let O_ℓ := w₀.adicCompletionIntegers ℚ
  have hcard_O_ℓ : Nat.card (ResidueField O_ℓ) = ℓ := hq_w₀
  let _ : Finite (ResidueField O_ℓ) := Nat.finite_of_card_ne_zero (hcard_O_ℓ ▸ hℓ.ne_zero)
  have hfac_trace : fac w₀ ℓ = (((E.baseChange K_ℓ).minimal O_ℓ).reduction O_ℓ).frobeniusTrace := by
    change ArithmeticFunction.ofPowerSeries (qOf w₀)
      ((E.baseChange K_ℓ).localPowerSeries O_ℓ) ℓ = _
    rw [hq_w₀]
    nth_rw 2 [show ℓ = ℓ ^ 1 from (pow_one ℓ).symm]
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hℓ.one_lt]
    let P_loc := (E.baseChange K_ℓ).localPolynomial O_ℓ
    let PS_loc := (E.baseChange K_ℓ).localPowerSeries O_ℓ
    have hP_coeff : P_loc.coeff 0 = 1 ∧
        P_loc.coeff 1 = -(((E.baseChange K_ℓ).minimal O_ℓ).reduction O_ℓ).frobeniusTrace := by
      by_cases hg : ((E.baseChange K_ℓ).minimal O_ℓ).HasGoodReduction O_ℓ
      · have hpol := WeierstrassCurve.localPolynomial_eq_of_hasGoodReduction O_ℓ
          (E.baseChange K_ℓ) hg
        dsimp only [P_loc]
        rw [hpol]
        simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · have hpol := WeierstrassCurve.localPolynomial_eq_of_not_hasGoodReduction O_ℓ
          (E.baseChange K_ℓ) hg
        dsimp only [P_loc]
        rw [hpol]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
    have hPS_zero : PS_loc.coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact (E.baseChange K_ℓ).constantCoeff_localPowerSeries O_ℓ
    have hmul_inv : (P_loc : PowerSeries ℤ) * PS_loc = 1 := by
      dsimp only [PS_loc]
      rw [WeierstrassCurve.localPowerSeries]
      exact PowerSeries.mul_invOfUnit (P_loc : PowerSeries ℤ) 1 (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hP_coeff.1]
        rfl)
    have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    have hc1 := congrArg (PowerSeries.coeff 1) hmul_inv
    rw [PowerSeries.coeff_mul, hant1, Finset.sum_pair (by simp), PowerSeries.coeff_one] at hc1
    simp only [Polynomial.coeff_coe, hP_coeff.1, hP_coeff.2, hPS_zero, one_mul, mul_one,
      one_ne_zero, ↓reduceIte] at hc1
    linarith
  have htrace_cmp :
      (((E.baseChange K_ℓ).minimal O_ℓ).reduction O_ℓ).frobeniusTrace =
        ((E.minimal R₀).reduction R₀).frobeniusTrace := by
    let W := E.minimal R₀
    have _ : W.IsMinimal R₀ := inferInstance
    have _ : W.IsElliptic := hgood.isElliptic
    have hintZ_units : ∀ s : v.asIdeal.primeCompl, IsUnit ((s.1 : ℤ) : O_ℓ) := by
      intro s
      have hs_not : eZ s.1 ∉ w₀.asIdeal := by
        intro hm
        have hm' : s.1 ∈ (w₀.under ℤ).asIdeal := by
          rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, ← heZ_alg s.1]
          exact hm
        rw [hw₀_under] at hm'
        exact s.2 hm'
      have hu := (w₀.isUnit_algebraMap_adicCompletionIntegers_iff (K := ℚ) (eZ s.1)).mpr hs_not
      have heq_alg : algebraMap (𝓞 ℚ) O_ℓ (eZ s.1) = ((s.1 : ℤ) : O_ℓ) :=
        map_intCast ((algebraMap (𝓞 ℚ) O_ℓ).comp eZ.toRingHom) s.1
      rwa [heq_alg] at hu
    let ψ : R₀ →+* O_ℓ := IsLocalization.lift (M := v.asIdeal.primeCompl)
      (g := Int.castRingHom O_ℓ) hintZ_units
    let _ : Algebra R₀ O_ℓ := ψ.toAlgebra
    have hψ_comp : (algebraMap O_ℓ K_ℓ).comp (algebraMap R₀ O_ℓ) =
        (algebraMap ℚ K_ℓ).comp (algebraMap R₀ ℚ) := by
      apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
      ext z
      simp [RingHom.algebraMap_toAlgebra, ψ]
    have _ : IsLocalHom (algebraMap R₀ O_ℓ) := by
      refine ⟨fun x hx ↦ ?_⟩
      obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj v.asIdeal.primeCompl x
      dsimp only at hnd
      have hd_unit : IsUnit (algebraMap ℤ R₀ d.1) := IsLocalization.map_units R₀ d
      have hn_unit_O : IsUnit (algebraMap R₀ O_ℓ (algebraMap ℤ R₀ n)) := by
        rw [← hnd, map_mul]
        exact hx.mul (hd_unit.map (algebraMap R₀ O_ℓ))
      have hn_not_v : n ∉ v.asIdeal := by
        intro hn_v
        have hn_w : eZ n ∈ w₀.asIdeal := Ideal.mem_map_of_mem eZ.toRingHom hn_v
        have hn_not_u : ¬ IsUnit (algebraMap (𝓞 ℚ) O_ℓ (eZ n)) := by
          rw [w₀.isUnit_algebraMap_adicCompletionIntegers_iff (K := ℚ) (eZ n)]
          exact fun hc ↦ hc hn_w
        have heq_n : algebraMap R₀ O_ℓ (algebraMap ℤ R₀ n) = algebraMap (𝓞 ℚ) O_ℓ (eZ n) := by
          change ψ (algebraMap ℤ R₀ n) = algebraMap (𝓞 ℚ) O_ℓ (eZ n)
          rw [IsLocalization.lift_eq]
          exact (map_intCast ((algebraMap (𝓞 ℚ) O_ℓ).comp eZ.toRingHom) n).symm
        rw [heq_n] at hn_unit_O
        exact hn_not_u hn_unit_O
      have hn_unit_R₀ : IsUnit (algebraMap ℤ R₀ n) :=
        IsLocalization.map_units R₀ ⟨n, show n ∈ v.asIdeal.primeCompl from hn_not_v⟩
      exact isUnit_of_mul_isUnit_left (hnd ▸ hn_unit_R₀)
    have hgood_O : (W.baseChange K_ℓ).HasGoodReduction O_ℓ :=
      WeierstrassCurve.HasGoodReduction.baseChange R₀ O_ℓ hψ_comp hgood
    have _ : (W.baseChange K_ℓ).IsMinimal O_ℓ := hgood_O.toIsMinimal
    have hred_bc : (W.baseChange K_ℓ).reduction O_ℓ =
        (W.reduction R₀).baseChange (ResidueField O_ℓ) :=
      WeierstrassCurve.reduction_baseChange R₀ O_ℓ hψ_comp W
    have hbij_res : Function.Bijective (algebraMap (ResidueField R₀) (ResidueField O_ℓ)) := by
      have hinj := RingHom.injective (algebraMap (ResidueField R₀) (ResidueField O_ℓ))
      have hcard_eq : Nat.card (ResidueField R₀) = Nat.card (ResidueField O_ℓ) :=
        hcard_R₀.trans hcard_O_ℓ.symm
      let _ : Fintype (ResidueField R₀) := Fintype.ofFinite (ResidueField R₀)
      let _ : Fintype (ResidueField O_ℓ) := Fintype.ofFinite (ResidueField O_ℓ)
      have hfintype_eq : Fintype.card (ResidueField R₀) = Fintype.card (ResidueField O_ℓ) := by
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hfintype_eq⟩
    obtain ⟨C₁, hC₁⟩ := E.exists_smul_eq_minimal R₀
    obtain ⟨C₂, hC₂⟩ := (E.baseChange K_ℓ).exists_smul_eq_minimal O_ℓ
    have hC₁_bc : C₁.baseChange K_ℓ • E.baseChange K_ℓ = W.baseChange K_ℓ := by
      rw [WeierstrassCurve.baseChange_smul_baseChange, hC₁]
    have hsmul_min : (C₂ * (C₁.baseChange K_ℓ)⁻¹) • (W.baseChange K_ℓ) =
        (E.baseChange K_ℓ).minimal O_ℓ := by
      rw [mul_smul, ← hC₁_bc, inv_smul_smul, hC₂]
    obtain ⟨Cred, hCred⟩ :=
      WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul O_ℓ
        (C₂ * (C₁.baseChange K_ℓ)⁻¹) hsmul_min
    rw [← hCred, WeierstrassCurve.variableChange_frobeniusTrace, hred_bc,
      frobeniusTrace_baseChange_of_bijective hbij_res]
  exact hL_eq_fac.trans (hfac_trace.trans htrace_cmp)

private theorem point_inertia_and_frobenius_at_good_prime
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓcond : ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ)) (hℓp : ℓ ≠ p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      ∀ (k : ℕ) (P : (E⁄(AlgebraicClosure ℚ)).toAffine.Point), p ^ k • P = 0 →
        WeierstrassCurve.Affine.Point.map τ.toAlgHom P = P) ∧
    ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
      ∀ (k : ℕ) (P : (E⁄(AlgebraicClosure ℚ)).toAffine.Point), p ^ k • P = 0 →
        WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
          E.LFunction ℓ • WeierstrassCurve.Affine.Point.map σ.toAlgHom P - ℓ • P := by
  let v : HeightOneSpectrum ℤ :=
    HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hℓ))
  have hv : v.asIdeal = Ideal.span {(ℓ : ℤ)} := HeightOneSpectrum.ofPrime_asIdeal _
  let R₀ := Localization.AtPrime v.asIdeal
  have hcard_R₀ : Nat.card (ResidueField R₀) = ℓ :=
    natCard_residueField_localization_span_prime hv
  let _ : Finite (ResidueField R₀) := Nat.finite_of_card_ne_zero (hcard_R₀ ▸ hℓ.ne_zero)
  let _ : Fintype (ResidueField R₀) := Fintype.ofFinite (ResidueField R₀)
  have hfintype_R₀ : Fintype.card (ResidueField R₀) = ℓ := by
    rwa [← Nat.card_eq_fintype_card]
  have hgood : (E.minimal R₀).HasGoodReduction R₀ := by
    by_contra hbad
    have hdvd_id : v.asIdeal ∣ E.algorithmicConductor ℤ :=
      (E.dvd_algorithmicConductor_iff v).mpr hbad
    have hdvd_pow : ℓ ^ 1 ∣ Ideal.absNorm (E.algorithmicConductor ℤ) :=
      (WeierstrassCurve.pow_dvd_absNorm_algorithmicConductor_iff hv 1).mpr
        ((E.pow_dvd_algorithmicConductor_iff v 1).mp (by simpa using hdvd_id))
    exact hℓcond (by simpa using hdvd_pow)
  have hLF : E.LFunction ℓ = ((E.minimal R₀).reduction R₀).frobeniusTrace :=
    lFunction_prime_eq_frobeniusTrace_minimal E hℓ hv hgood
  obtain ⟨C, hC⟩ := E.exists_smul_eq_minimal R₀
  let W := C • E
  have hW_good : W.HasGoodReduction R₀ := by
    dsimp only [W]
    rwa [hC]
  have _ : W.IsMinimal R₀ := hW_good.toIsMinimal
  have _ : W.IsElliptic := hW_good.isElliptic
  have ha_W : E.LFunction ℓ = (W.reduction R₀).frobeniusTrace := by
    have hsmul_W : (1 : WeierstrassCurve.VariableChange ℚ) • W = E.minimal R₀ := by
      rw [one_smul]
      exact hC
    obtain ⟨Cred, hCred⟩ :=
      WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul R₀ 1 hsmul_W
    rw [hLF, ← hCred, WeierstrassCurve.variableChange_frobeniusTrace]
  let ePt := E.pointEquivVariableChange (AlgebraicClosure ℚ) C
  have hlocal : ∀ (k : ℕ) (P' : (W⁄(AlgebraicClosure ℚ)).toAffine.Point), p ^ k • P' = 0 →
      (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        WeierstrassCurve.Affine.Point.map τ.toAlgHom P' = P') ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
        WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.map σ.toAlgHom P') =
          (W.reduction R₀).frobeniusTrace •
            WeierstrassCurve.Affine.Point.map σ.toAlgHom P' - ℓ • P' := by
    intro k P' hP'
    obtain ⟨M, hfinM, hnormM, hexQ⟩ :=
      WeierstrassCurve.Affine.Point.exists_finiteDimensional_normal_map_val_eq P'
    let _ : FiniteDimensional ℚ M := hfinM
    let _ : Normal ℚ M := hnormM
    let _ : DecidableEq M := Classical.decEq M
    let _ : NumberField M := ⟨⟩
    obtain ⟨PM, hPM⟩ := hexQ
    have hPM_tors : p ^ k • PM = 0 :=
      WeierstrassCurve.Affine.Point.map_injective M.val
        (by rw [map_nsmul, hPM, hP', map_zero])
    let ιM : 𝓞 M →+* 𝓞 (AlgebraicClosure ℚ) :=
      NumberField.RingOfIntegers.mapRingHom M.val.toRingHom
    have hιM_coe : ∀ x : 𝓞 M, ((ιM x : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) =
        M.val (x : M) := fun _ ↦ rfl
    have hu_ne_bot : Q.comap ιM ≠ ⊥ := by
      intro hbot
      have hℓQ : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ Q := by
        have hℓZ : (ℓ : ℤ) ∈ Q.under ℤ := by
          rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
          exact Ideal.mem_span_singleton_self (ℓ : ℤ)
        exact hℓZ
      have hℓM : (ℓ : 𝓞 M) ∈ Q.comap ιM := by
        change ιM (ℓ : 𝓞 M) ∈ Q
        rwa [map_natCast]
      rw [hbot, Ideal.mem_bot] at hℓM
      exact hℓ.ne_zero (Nat.cast_eq_zero.mp hℓM)
    let u : HeightOneSpectrum (𝓞 M) := ⟨Q.comap ιM, Q.comap_isPrime ιM, hu_ne_bot⟩
    have hu_under : ∀ z : ℤ, (z : 𝓞 M) ∈ u.asIdeal ↔ z ∈ v.asIdeal := by
      intro z
      rw [hv]
      change ιM (z : 𝓞 M) ∈ Q ↔ z ∈ Ideal.span {(ℓ : ℤ)}
      rw [Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}), map_intCast]
      rfl
    let B := (u.valuation M).valuationSubring
    have hB_units : ∀ s : v.asIdeal.primeCompl, IsUnit ((s.1 : ℤ) : B) := by
      intro s
      have hs_not : (s.1 : 𝓞 M) ∉ u.asIdeal := fun hm ↦ s.2 ((hu_under s.1).mp hm)
      have hvs : u.valuation M (algebraMap (𝓞 M) M (s.1 : 𝓞 M)) = 1 :=
        u.valuation_eq_one_iff_notMem.mpr hs_not
      have hvs' : u.valuation M ((s.1 : ℤ) : M) = 1 := by simpa using hvs
      have hs0 : ((s.1 : ℤ) : M) ≠ 0 := by
        intro h0
        have h01 : (0 : WithZero (Multiplicative ℤ)) = 1 := by
          rw [← map_zero (u.valuation M), ← h0, hvs']
        exact zero_ne_one h01
      have hinv_le : u.valuation M (((s.1 : ℤ) : M)⁻¹) ≤ 1 := by
        rw [map_inv₀, hvs', inv_one]
      refine IsUnit.of_mul_eq_one
        ⟨(((s.1 : ℤ) : M)⁻¹), ((u.valuation M).mem_valuationSubring_iff _).mpr hinv_le⟩
        (Subtype.ext (mul_inv_cancel₀ hs0))
    let φ : R₀ →+* B := IsLocalization.lift (M := v.asIdeal.primeCompl)
      (g := Int.castRingHom B) hB_units
    let _ : Algebra R₀ B := φ.toAlgebra
    have hφ_comp : (algebraMap B M).comp (algebraMap R₀ B) =
        (algebraMap ℚ M).comp (algebraMap R₀ ℚ) := by
      apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
      ext z
      simp [RingHom.algebraMap_toAlgebra, φ]
    have _ : IsLocalHom (algebraMap R₀ B) := by
      refine ⟨fun x hx ↦ ?_⟩
      obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj v.asIdeal.primeCompl x
      dsimp only at hnd
      have hd_unit : IsUnit (algebraMap ℤ R₀ d.1) := IsLocalization.map_units R₀ d
      have hn_unit_B : IsUnit (algebraMap R₀ B (algebraMap ℤ R₀ n)) := by
        rw [← hnd, map_mul]
        exact hx.mul (hd_unit.map (algebraMap R₀ B))
      have hn_not_v : n ∉ v.asIdeal := by
        intro hn_v
        have hn_u : (n : 𝓞 M) ∈ u.asIdeal := (hu_under n).mpr hn_v
        have hvn : u.valuation M (algebraMap (𝓞 M) M (n : 𝓞 M)) < 1 :=
          (u.valuation_lt_one_iff_mem (n : 𝓞 M)).mpr hn_u
        have hval_B : ((algebraMap R₀ B (algebraMap ℤ R₀ n)) : M) =
            algebraMap (𝓞 M) M (n : 𝓞 M) := by
          change ((φ (algebraMap ℤ R₀ n) : B) : M) = _
          rw [IsLocalization.lift_eq]
          simp
        rcases hn_unit_B with ⟨uB, huB⟩
        have h1 : u.valuation M (((uB * uB⁻¹ : Bˣ) : B) : M) = 1 := by simp
        have hle : u.valuation M (((uB⁻¹ : Bˣ) : B) : M) ≤ 1 :=
          ((u.valuation M).mem_valuationSubring_iff _).mp ((uB⁻¹ : Bˣ) : B).2
        have hprod : u.valuation M (((uB : B) : M) * (((uB⁻¹ : Bˣ) : B) : M)) < 1 := by
          rw [map_mul, huB, hval_B]
          exact mul_lt_one_of_lt_of_le hvn hle
        exact hprod.ne h1
      have hn_unit_R₀ : IsUnit (algebraMap ℤ R₀ n) :=
        IsLocalization.map_units R₀ ⟨n, show n ∈ v.asIdeal.primeCompl from hn_not_v⟩
      exact isUnit_of_mul_isUnit_left (hnd ▸ hn_unit_R₀)
    have hgood_B : (W⁄M).HasGoodReduction B :=
      WeierstrassCurve.HasGoodReduction.baseChange R₀ B hφ_comp hW_good
    have _ : WeierstrassCurve.IsMinimal B (W⁄M) := hgood_B.toIsMinimal
    have _ : (WeierstrassCurve.integralModel B (W⁄M)).IsElliptic :=
      ⟨(WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ B (W⁄M)).mp hgood_B⟩
    have hred_B : (WeierstrassCurve.integralModel B (W⁄M)).map (residue B) =
        (W.reduction R₀).baseChange (ResidueField B) :=
      WeierstrassCurve.reduction_baseChange R₀ B hφ_comp W
    have hpk_notMem : ((p ^ k : ℕ) : 𝓞 M) ∉ u.asIdeal := by
      intro hmem
      have hZ : ((p ^ k : ℕ) : ℤ) ∈ v.asIdeal := by
        have hcast : (((p ^ k : ℕ) : ℤ) : 𝓞 M) = ((p ^ k : ℕ) : 𝓞 M) :=
          Int.cast_natCast (p ^ k)
        exact (hu_under ((p ^ k : ℕ) : ℤ)).mp (hcast ▸ hmem)
      rw [hv, Ideal.mem_span_singleton] at hZ
      have hdvd : ℓ ∣ p := hℓ.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hZ)
      exact hℓp ((hp.dvd_iff_eq hℓ.ne_one).mp hdvd).symm
    refine ⟨fun τ hτ ↦ ?_, fun σ hσ ↦ ?_⟩
    · let g : M ≃ₐ[ℚ] M := τ.restrictNormal M
      have hcong : ∀ c : 𝓞 M,
          NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c - c ^ 1 ∈ u.asIdeal := by
        intro c
        change ιM (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c - c ^ 1) ∈ Q
        rw [pow_one, map_sub]
        have hcomm : ιM (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c) = τ • ιM c := by
          apply NumberField.RingOfIntegers.ext
          rw [hιM_coe]
          exact AlgEquiv.restrictNormal_commutes τ M (c : M)
        rw [hcomm]
        exact Ideal.mem_inertia.mp hτ (ιM c)
      obtain ⟨hval_inv, hlt_sub⟩ :=
        valuation_apply_sub_pow_lt_one_of_forall_mem_asIdeal u g zero_lt_one hcong
      have hg_dec : g ∈ B.decompositionSubgroup ℚ :=
        Valuation.mem_decompositionSubgroup_valuationSubring (u.valuation M) hval_inv
      have hg_in : (⟨g, hg_dec⟩ : B.decompositionSubgroup ℚ) ∈ B.inertiaSubgroup ℚ := by
        rw [Valuation.mem_inertiaSubgroup_valuationSubring_iff]
        intro y hy
        simpa [pow_one] using hlt_sub y hy
      have hPM_fix : WeierstrassCurve.Affine.Point.map g.toAlgHom PM = PM :=
        WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup u hpk_notMem hg_in
          (by rw [hPM_tors, map_zero])
      rw [← hPM, WeierstrassCurve.Affine.Point.map_map_val_eq_map_val_map_restrictNormal, hPM_fix]
    · let g : M ≃ₐ[ℚ] M := σ.restrictNormal M
      have hcard_Q : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
        rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
        exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
      have hcong : ∀ c : 𝓞 M,
          NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c - c ^ ℓ ∈ u.asIdeal := by
        intro c
        change ιM (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c - c ^ ℓ) ∈ Q
        rw [map_sub, map_pow]
        have hcomm : ιM (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv c) = σ • ιM c := by
          apply NumberField.RingOfIntegers.ext
          rw [hιM_coe]
          exact AlgEquiv.restrictNormal_commutes σ M (c : M)
        rw [hcomm]
        have h := hσ (ιM c)
        rwa [MulSemiringAction.toAlgHom_apply, hcard_Q] at h
      obtain ⟨_, hlt_frob⟩ :=
        valuation_apply_sub_pow_lt_one_of_forall_mem_asIdeal u g hℓ.pos hcong
      have hfrob_val : ∀ x : M, u.valuation M x ≤ 1 →
          u.valuation M (g.toAlgHom x - x ^ Fintype.card (ResidueField R₀)) < 1 := by
        intro x hx
        rw [hfintype_R₀]
        exact hlt_frob x hx
      have hPM_quad := WeierstrassCurve.Affine.Point.map_map_eq_of_nsmul_eq_zero u hred_B
        hfrob_val hpk_notMem hPM_tors
      rw [hcard_R₀] at hPM_quad
      rw [← hPM, WeierstrassCurve.Affine.Point.map_map_val_eq_map_val_map_restrictNormal,
        WeierstrassCurve.Affine.Point.map_map_val_eq_map_val_map_restrictNormal, hPM_quad,
        map_sub, map_zsmul, map_nsmul]
  refine ⟨fun τ hτ k P hP ↦ ?_, fun σ hσ k P hP ↦ ?_⟩
  · have hP' : p ^ k • ePt.symm P = 0 := by
      rw [← map_nsmul, hP, map_zero]
    have hfix' := (hlocal k (ePt.symm P) hP').1 τ hτ
    have heq := congrArg ePt hfix'
    rw [← WeierstrassCurve.map_pointEquivVariableChange, AddEquiv.apply_symm_apply] at heq
    exact heq
  · have hP' : p ^ k • ePt.symm P = 0 := by
      rw [← map_nsmul, hP, map_zero]
    have hq' := (hlocal k (ePt.symm P) hP').2 σ hσ
    have heq := congrArg ePt hq'
    rw [← WeierstrassCurve.map_pointEquivVariableChange,
      ← WeierstrassCurve.map_pointEquivVariableChange, map_sub, map_zsmul, map_nsmul,
      ← WeierstrassCurve.map_pointEquivVariableChange, AddEquiv.apply_symm_apply, ← ha_W] at heq
    exact heq

/-! ### 4. Elliptic Tate-Module `GL₂(ℤ_p)` and `GL₂(𝒪_{K, 𝔭})` Realizations -/

/-- Chosen rank-`2` `ℤ_[p]`-basis of the `p`-adic Tate module `T_p E` of an elliptic curve `E`
over `ℚ̄`. -/
@[expose]
noncomputable def tateModuleBasis (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
    Module.Basis (Fin 2) ℤ_[p]
      (TauCeti.TateModule p (E⁄(AlgebraicClosure ℚ)).toAffine.Point) :=
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  have hp0 : (p : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  (Pi.basisFun ℤ_[p] (Fin 2)).map
    (((E⁄(AlgebraicClosure ℚ)).nonempty_linearEquiv_tateModule hp0).some).symm

/-- `2`-dimensional `p`-adic Galois representation `Gal(ℚ̄/ℚ) →* GL (Fin 2) ℤ_[p]` on the `p`-adic
Tate module `T_p E` of an elliptic curve `E` over `ℚ`. -/
@[expose]
noncomputable def ellipticPadicIntRep (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℤ_[p] :=
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  (Matrix.GeneralLinearGroup.toLin' (tateModuleBasis E p)).symm.toMonoidHom.comp
    (E.tateModuleGaloisRepresentation p).asGroupHom

/-- Concrete ground evaluation: on `WeierstrassCurve.conductor11` at `p = 2`, the identity
automorphism maps to `1 : GL (Fin 2) ℤ_[2]`. -/
theorem ellipticPadicIntRep_conductor11_one :
    let _ : WeierstrassCurve.conductor11.IsElliptic := WeierstrassCurve.isElliptic_conductor11
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ellipticPadicIntRep WeierstrassCurve.conductor11 2 1 = 1 := by
  let _ : WeierstrassCurve.conductor11.IsElliptic := WeierstrassCurve.isElliptic_conductor11
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact map_one (ellipticPadicIntRep WeierstrassCurve.conductor11 2)

private theorem coe_ellipticPadicIntRep_eq_toMatrix
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
    (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      LinearMap.toMatrix (tateModuleBasis E p) (tateModuleBasis E p)
        (E.tateModuleGaloisRepresentation p σ) := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  let b := tateModuleBasis E p
  have hlin : (Matrix.GeneralLinearGroup.toLin' b (ellipticPadicIntRep E p σ)).1 =
      E.tateModuleGaloisRepresentation p σ := by
    change (Matrix.GeneralLinearGroup.toLin' b
      ((Matrix.GeneralLinearGroup.toLin' b).symm
        ((E.tateModuleGaloisRepresentation p).asGroupHom σ))).1 = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  apply (LinearMap.toMatrix b b).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  refine b.ext fun j ↦ ?_
  have h := congrArg (fun f ↦ f (b j)) hlin
  have h2 : ((Matrix.GeneralLinearGroup.toLin' b (ellipticPadicIntRep E p σ)).1) (b j) =
      Fintype.linearCombination ℤ_[p] ⇑b
        ((ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) *ᵥ b.repr (b j)) :=
    Matrix.GeneralLinearGroup.toLin'_apply b (ellipticPadicIntRep E p σ) (b j)
  change (Matrix.toLin b b (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p])) (b j) =
    (E.tateModuleGaloisRepresentation p σ) (b j)
  rw [← h, h2, Matrix.toLin_self, Module.Basis.repr_self, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.single_eq_pi_single, Matrix.mulVec_single_one]
  rfl

/-- Entrywise Krull-to-`p`-adic continuity of `ellipticPadicIntRep E p`. -/
theorem continuous_ellipticPadicIntRep (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    Continuous (fun σ ↦ (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p])) := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let b := tateModuleBasis E p
  have hsymm_cont : Continuous b.equivFun.symm := by
    have hfn : (b.equivFun.symm : (Fin 2 → ℤ_[p]) →
        TauCeti.TateModule p (E⁄(AlgebraicClosure ℚ)).toAffine.Point) =
        fun w ↦ w 0 • b 0 + w 1 • b 1 := by
      funext w
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    rw [hfn]
    exact (((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const))
  let homeo := hsymm_cont.homeoOfEquivCompactToT2 (f := b.equivFun.symm.toEquiv)
  have hequiv_cont : Continuous b.equivFun := homeo.symm.continuous
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry : (fun σ ↦ (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) =
      fun σ ↦ b.equivFun (E.tateModuleGaloisRepresentation p σ (b j)) i := by
    funext σ
    rw [coe_ellipticPadicIntRep_eq_toMatrix, LinearMap.toMatrix_apply,
      Module.Basis.equivFun_apply]
  rw [hentry]
  have horbit : Continuous (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      E.tateModuleGaloisRepresentation p σ (b j)) :=
    (E.continuous_tateModuleGaloisRepresentation_apply p).comp
      (continuous_id.prodMk continuous_const)
  exact (continuous_apply i).comp (hequiv_cont.comp horbit)

/-- Kernel characterization of `ellipticPadicIntRep E p`. -/
theorem mem_ker_ellipticPadicIntRep_iff [hdec : DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    σ ∈ (ellipticPadicIntRep E p).ker ↔ E.tateModuleGaloisRepresentation p σ = 1 := by
  have heq_dec : hdec = (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst heq_dec
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  rw [MonoidHom.mem_ker]
  change (Matrix.GeneralLinearGroup.toLin' (tateModuleBasis E p)).symm
      ((E.tateModuleGaloisRepresentation p).asGroupHom σ) = 1 ↔
    E.tateModuleGaloisRepresentation p σ = 1
  rw [MulEquiv.map_eq_one_iff, Units.ext_iff]
  rfl

/-- Determinant of `ellipticPadicIntRep E p σ` equals the `p`-adic cyclotomic character. -/
theorem det_ellipticPadicIntRep (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Matrix.det (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      ((cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  have hp0 : (p : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [coe_ellipticPadicIntRep_eq_toMatrix, LinearMap.det_toMatrix]
  exact TauCeti.det_tateModuleGaloisRepresentation hp0 σ

/-- At every prime `ℓ` not dividing `Ideal.absNorm (E.algorithmicConductor ℤ)` with `ℓ ≠ p`,
inertia at any `Q ∣ (ℓ)` acts trivially under `ellipticPadicIntRep E p`. -/
theorem ellipticPadicIntRep_inertia_le_ker (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓcond : ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ)) (hℓp : ℓ ≠ p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
      (ellipticPadicIntRep E p).ker := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  have hp : p.Prime := Fact.out
  have hp0 : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨hin, _⟩ := point_inertia_and_frobenius_at_good_prime E hp hℓ hℓcond hℓp Q
  intro τ hτ
  rw [mem_ker_ellipticPadicIntRep_iff, E.tateModuleGaloisRepresentation_eq_one_iff hp0]
  exact hin τ hτ

/-- At every prime `ℓ ≠ p`, every arithmetic Frobenius `σ` at `Q ∣ (ℓ)` has determinant
`(ℓ : ℤ_[p])` under `ellipticPadicIntRep E p`. -/
theorem det_ellipticPadicIntRep_isArithFrobAt (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    Matrix.det (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) = (ℓ : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  let vp : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  obtain ⟨wp, hwp⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 ℚ) vp
  have hres : residuePrime wp = p := by
    change (Rat.HeightOneSpectrum.primesEquiv (wp.under ℤ)).1 = p
    rw [hwp]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hℓ_notMem : (ℓ : 𝓞 ℚ) ∉ wp.asIdeal :=
    (prime_natCast_notMem_asIdeal_iff_ne wp hℓ).mpr (hres.symm ▸ hℓp)
  have hadic := AdicCyclotomicParity.adicCyclotomicChar_isArithFrobAt wp hℓ hℓ_notMem Q hσ
  rw [coe_adicCyclotomicChar_apply] at hadic
  have hinj : Function.Injective (padicIntToAdicCompletion wp) := by
    intro a b hab
    exact Subtype.ext ((padicToAdicCompletion wp).injective hab)
  have heq_cyc :
      ((cyclotomicCharacter (AlgebraicClosure ℚ) (residuePrime wp) σ.toRingEquiv :
        ℤ_[residuePrime wp]ˣ) : ℤ_[residuePrime wp]) = (ℓ : ℤ_[residuePrime wp]) :=
    hinj (hadic.trans (map_natCast (padicIntToAdicCompletion wp) ℓ).symm)
  subst hres
  have hfact : ‹Fact (residuePrime wp).Prime› = instFactPrimeResiduePrime wp :=
    Subsingleton.elim _ _
  subst hfact
  rw [det_ellipticPadicIntRep, heq_cyc]

/-- At every prime `ℓ` not dividing `Ideal.absNorm (E.algorithmicConductor ℤ)` with `ℓ ≠ p`,
every arithmetic Frobenius `σ` at `Q ∣ (ℓ)` has trace `(E.LFunction ℓ : ℤ_[p])` under
`ellipticPadicIntRep E p`. -/
theorem trace_ellipticPadicIntRep_isArithFrobAt (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓcond : ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ)) (hℓp : ℓ ≠ p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    Matrix.trace (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      (E.LFunction ℓ : ℤ_[p]) := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := fun a b ↦ Classical.propDecidable (a = b)
  have hp : p.Prime := Fact.out
  obtain ⟨_, hfrob⟩ := point_inertia_and_frobenius_at_good_prime E hp hℓ hℓcond hℓp Q
  let fT := E.tateModuleGaloisRepresentation p σ
  have hT_quad : fT.comp fT - (E.LFunction ℓ : ℤ_[p]) • fT +
      (ℓ : ℤ_[p]) • (1 : Module.End ℤ_[p]
        (TauCeti.TateModule p (E⁄(AlgebraicClosure ℚ)).toAffine.Point)) = 0 := by
    refine LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply]
    rw [Int.cast_smul_eq_zsmul ℤ_[p] (E.LFunction ℓ) (fT x),
      Nat.cast_smul_eq_nsmul ℤ_[p] ℓ x,
      map_add, map_sub, map_zsmul, map_nsmul, map_zero]
    apply Subtype.ext
    rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero,
      E.coe_proj_tateModuleGaloisRepresentation σ (fT x) k,
      E.coe_proj_tateModuleGaloisRepresentation σ x k]
    have hxk : p ^ k • (TauCeti.TateModule.proj k x).1 = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj k x).2
    rw [hfrob σ hσ k (TauCeti.TateModule.proj k x).1 hxk]
    abel
  let b := tateModuleBasis E p
  have hmat_quad :
      (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) *
        (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) -
        (E.LFunction ℓ : ℤ_[p]) • (ellipticPadicIntRep E p σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) +
        (ℓ : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) = 0 := by
    have halg := congrArg (LinearMap.toMatrix b b) hT_quad
    rw [map_add, map_sub, map_smul, map_smul, LinearMap.toMatrix_one, map_zero,
      LinearMap.toMatrix_comp b b b] at halg
    rwa [coe_ellipticPadicIntRep_eq_toMatrix]
  exact trace_eq_of_quad_eq_zero_of_det_eq (ellipticPadicIntRep E p σ) hmat_quad
    (det_ellipticPadicIntRep_isArithFrobAt E p hℓ hℓp Q hσ)

/-- Scalar extension of `ellipticPadicIntRep E (residuePrime 𝔭)` along
`padicIntToAdicCompletionIntegers 𝔭` into `GL (Fin 2) (𝔭.adicCompletionIntegers K)`. -/
@[expose]
noncomputable def ellipticAdicIntRep (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (𝔭.adicCompletionIntegers K) :=
  (Matrix.GeneralLinearGroup.map (padicIntToAdicCompletionIntegers 𝔭)).comp
    (ellipticPadicIntRep E (residuePrime 𝔭))

/-- Entrywise continuity of `ellipticAdicIntRep E 𝔭`. -/
theorem continuous_ellipticAdicIntRep (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Continuous (fun σ ↦
      (ellipticAdicIntRep E 𝔭 σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry : (fun σ ↦
      (ellipticAdicIntRep E 𝔭 σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) i j) =
      (padicIntToAdicCompletionIntegers 𝔭) ∘
        fun σ ↦ (ellipticPadicIntRep E (residuePrime 𝔭) σ :
          Matrix (Fin 2) (Fin 2) ℤ_[residuePrime 𝔭]) i j := by
    funext _
    rfl
  rw [hentry]
  exact (continuous_padicIntToAdicCompletionIntegers 𝔭).comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_ellipticPadicIntRep E (residuePrime 𝔭))))

/-! ### 5. Unconditional Weight-`2` Eichler–Shimura Realization for Modular Elliptic Curves -/

private theorem exists_eichlerShimura_intLattice_of_ellipticCurve_away {N M : ℕ} [NeZero N]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : HeckeRing.GL2.Newform N ((2 : ℕ) : ℤ))
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (hfχ : f.χ = 1)
    (hM_cond : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ¬ ℓ ∣ M →
      ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ))
    (hq : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ¬ ℓ ∣ M →
      (qExpansion 1 f.toCuspForm).coeff ℓ = (E.LFunction ℓ : ℂ)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ¬ ℓ ∣ M → ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
                  TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (2 - 1) := by
  refine ⟨ellipticAdicIntRep E 𝔭, continuous_ellipticAdicIntRep E 𝔭, ?_⟩
  intro ℓ hℓ hℓN hℓM hℓp Q _ _
  have hℓcond := hM_cond ℓ hℓ hℓN hℓM
  refine ⟨?_, fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · intro τ hτ
    have hkerp := ellipticPadicIntRep_inertia_le_ker E (residuePrime 𝔭) hℓ hℓcond hℓp Q hτ
    rw [MonoidHom.mem_ker] at hkerp ⊢
    simp [ellipticAdicIntRep, hkerp]
  · have htr_map : Matrix.trace (ellipticAdicIntRep E 𝔭 σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) =
        padicIntToAdicCompletionIntegers 𝔭 (Matrix.trace (ellipticPadicIntRep E (residuePrime 𝔭) σ :
          Matrix (Fin 2) (Fin 2) ℤ_[residuePrime 𝔭])) := by
      simpa [ellipticAdicIntRep] using
        (AddMonoidHom.map_trace (padicIntToAdicCompletionIntegers 𝔭).toAddMonoidHom
          (ellipticPadicIntRep E (residuePrime 𝔭) σ :
            Matrix (Fin 2) (Fin 2) ℤ_[residuePrime 𝔭])).symm
    rw [htr_map, coe_padicIntToAdicCompletionIntegers_apply,
      trace_ellipticPadicIntRep_isArithFrobAt E (residuePrime 𝔭) hℓ hℓcond hℓp Q hσ, map_intCast]
    have hcoeffK : (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
        TauCeti.CoefficientField f) = (E.LFunction ℓ : TauCeti.CoefficientField f) := by
      apply Subtype.ext
      rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, hq ℓ hℓ hℓN hℓM]
      rfl
    rw [hcoeffK, map_intCast]
  · have hdet_map : Matrix.det (ellipticAdicIntRep E 𝔭 σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) =
        padicIntToAdicCompletionIntegers 𝔭 (Matrix.det (ellipticPadicIntRep E (residuePrime 𝔭) σ :
          Matrix (Fin 2) (Fin 2) ℤ_[residuePrime 𝔭])) := by
      simpa [ellipticAdicIntRep] using
        (RingHom.map_det (padicIntToAdicCompletionIntegers 𝔭)
          (ellipticPadicIntRep E (residuePrime 𝔭) σ :
            Matrix (Fin 2) (Fin 2) ℤ_[residuePrime 𝔭])).symm
    rw [hdet_map, coe_padicIntToAdicCompletionIntegers_apply,
      det_ellipticPadicIntRep_isArithFrobAt E (residuePrime 𝔭) hℓ hℓp Q hσ, map_natCast]
    have hcharK : (Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
          TauCeti.CoefficientField f) = 1 := by
      apply Subtype.ext
      rw [Matrix.GeneralLinearGroup.coe_newformCharInt, hfχ, MonoidHom.one_apply, Units.val_one]
      rfl
    rw [hcharK, map_one, one_mul, pow_one]

/-- **Unconditional Weight-`2` Eichler–Shimura Integral Realization**: for any elliptic curve
`E : WeierstrassCurve ℚ` `[E.IsElliptic]` whose `L`-coefficients match a weight-`2`
trivial-nebentypus newform `f : HeckeRing.GL2.Newform N (2 : ℤ)` away from `N` and the algorithmic
conductor of `E`, `ellipticAdicIntRep E 𝔭` is an entrywise continuous integral Galois
representation into `GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))` unramified
away from `N`, `Ideal.absNorm (E.algorithmicConductor ℤ)`, and `residuePrime 𝔭`, with exact
arithmetic Frobenius trace `a_ℓ(f)` and determinant `χ_f(ℓ) ℓ`. -/
theorem exists_eichlerShimura_intLattice_of_ellipticCurve {N : ℕ} [NeZero N]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : HeckeRing.GL2.Newform N ((2 : ℕ) : ℤ))
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (hfχ : f.χ = 1)
    (hq : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ) →
      (qExpansion 1 f.toCuspForm).coeff ℓ = (E.LFunction ℓ : ℂ)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        ¬ ℓ ∣ Ideal.absNorm (E.algorithmicConductor ℤ) → ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
                  TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (2 - 1) :=
  exists_eichlerShimura_intLattice_of_ellipticCurve_away E f 𝔭 hfχ (fun _ _ _ h ↦ h) hq

/-- **Exact-Level Weight-`2` Eichler–Shimura Realization**: when `Ideal.absNorm
(E.algorithmicConductor ℤ) ∣ N` (in particular at the exact conductor level `N = N_E`), every
modular elliptic curve `E` associated to `f` realizes the integral `GL₂(𝒪_{K_f, 𝔭})`
Eichler–Shimura lattice representation (`k = 2`) at **all** primes `ℓ ∤ N`,
`ℓ ≠ residuePrime 𝔭`. -/
theorem exists_eichlerShimura_intLattice_of_conductor_dvd {N : ℕ} [NeZero N]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : HeckeRing.GL2.Newform N ((2 : ℕ) : ℤ))
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hcond : Ideal.absNorm (E.algorithmicConductor ℤ) ∣ N) (hfχ : f.χ = 1)
    (hq : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N →
      (qExpansion 1 f.toCuspForm).coeff ℓ = (E.LFunction ℓ : ℂ)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
                  TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (2 - 1) := by
  obtain ⟨ρ₀, hcont, hgood⟩ :=
    exists_eichlerShimura_intLattice_of_ellipticCurve_away (M := 1) E f 𝔭 hfχ
    (fun _ _ hℓN _ hdvd ↦ hℓN (hdvd.trans hcond)) (fun ℓ hℓ hℓN _ ↦ hq ℓ hℓ hℓN)
  exact ⟨ρ₀, hcont, fun ℓ hℓ hℓN hℓp Q _ _ ↦
    hgood ℓ hℓ hℓN (Nat.Prime.not_dvd_one hℓ) hℓp Q⟩

/-- **Integral Weierstrass Discriminant Specialization**: for any integral Weierstrass equation
`E₀ : WeierstrassCurve ℤ` whose rational generic fiber `E₀.baseChange ℚ` is elliptic and matches
`f` away from `N` and `E₀.Δ.natAbs`, `ellipticAdicIntRep (E₀.baseChange ℚ) 𝔭` is unramified with
exact Frobenius trace `a_ℓ(f)` and determinant `χ_f(ℓ) ℓ` at every prime `ℓ` away from `N`,
`E₀.Δ.natAbs`, and `residuePrime 𝔭`. -/
theorem exists_eichlerShimura_intLattice_of_integralWeierstrass {N : ℕ} [NeZero N]
    (E₀ : WeierstrassCurve ℤ) [(E₀.baseChange ℚ).IsElliptic]
    (f : HeckeRing.GL2.Newform N ((2 : ℕ) : ℤ)) [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (hfχ : f.χ = 1)
    (hq : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ¬ ℓ ∣ E₀.Δ.natAbs →
      (qExpansion 1 f.toCuspForm).coeff ℓ = ((E₀.baseChange ℚ).LFunction ℓ : ℂ)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ¬ ℓ ∣ E₀.Δ.natAbs → ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ :
                  TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (2 - 1) := by
  refine exists_eichlerShimura_intLattice_of_ellipticCurve_away (M := E₀.Δ.natAbs)
    (E₀.baseChange ℚ) f 𝔭 hfχ
    (fun ℓ hℓ _ hℓΔ hdvd_cond ↦ ?_) hq
  let v : HeightOneSpectrum ℤ :=
    HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hℓ))
  have hv : v.asIdeal = Ideal.span {(ℓ : ℤ)} := HeightOneSpectrum.ofPrime_asIdeal _
  have hdvd_v : v.asIdeal ∣ (E₀.baseChange ℚ).algorithmicConductor ℤ := by
    have hp1 := (WeierstrassCurve.pow_dvd_absNorm_algorithmicConductor_iff hv 1).mp
      (by simpa using hdvd_cond)
    simpa using ((E₀.baseChange ℚ).pow_dvd_algorithmicConductor_iff v 1).mpr hp1
  have hbad : ¬ ((E₀.baseChange ℚ).minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal) :=
    ((E₀.baseChange ℚ).dvd_algorithmicConductor_iff v).mp hdvd_v
  have hΔ_notMem : E₀.Δ ∉ v.asIdeal := by
    rw [hv, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hℓΔ
  let R₀ := Localization.AtPrime v.asIdeal
  have _ : WeierstrassCurve.IsIntegral R₀ (E₀.baseChange ℚ) :=
    ⟨E₀.map (algebraMap ℤ R₀), by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      exact congrArg _ (RingHom.ext_int _ _)⟩
  have hER₀_good : (E₀.baseChange ℚ).HasGoodReduction R₀ := by
    have hΔ_unit : IsUnit (algebraMap ℤ R₀ E₀.Δ) :=
      IsLocalization.map_units R₀ ⟨E₀.Δ, show E₀.Δ ∈ v.asIdeal.primeCompl from hΔ_notMem⟩
    have him_eq : ((E₀.baseChange ℚ).integralModel R₀).Δ = algebraMap ℤ R₀ E₀.Δ := by
      apply IsFractionRing.injective R₀ ℚ
      rw [WeierstrassCurve.integralModel_Δ_eq R₀ (E₀.baseChange ℚ),
        WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      simp
    have _ : WeierstrassCurve.IsMinimal R₀ (E₀.baseChange ℚ) :=
      WeierstrassCurve.isMinimal_of_valuation_Δ_eq_one R₀ (E₀.baseChange ℚ) (by
        rw [← WeierstrassCurve.integralModel_Δ_eq R₀ (E₀.baseChange ℚ), him_eq,
          (IsDiscreteValuationRing.maximalIdeal R₀).valuation_eq_one_iff_notMem]
        change algebraMap ℤ R₀ E₀.Δ ∉ maximalIdeal R₀
        rwa [notMem_maximalIdeal])
    rw [WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ, him_eq]
    exact hΔ_unit
  exact hbad hER₀_good.hasGoodReduction_minimal

/-! ### 6. Conditional General-Weight Deligne–Kuga–Sato Integral Lattice Assembly -/

/-- **Conditional Deligne–Kuga–Sato Integral Lattice Realization**: for any level `N ≥ 1`, integer
weight `k ≥ 2`, cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)`, and height-one prime `𝔭` of
`𝓞 (TauCeti.CoefficientField f)`, any entrywise continuous rational `GL₂(K_{f, 𝔭})` Galois
representation `ρ` unramified away from `N` and `residuePrime 𝔭` with arithmetic Frobenius trace
`a_ℓ(f)` and determinant `χ_f(ℓ) ℓ^{k - 1}` descends via Serre–Carayol compact-group DVR lattice
stabilization (`DvrCompactLattice.exists_galois_intLattice_of_adicCompletion`) to an entrywise
continuous integral `GL₂(𝒪_{K_f, 𝔭})` representation `ρ₀` matching `a_ℓ(f)` and
`χ_f(ℓ) ℓ^{k - 1}` away from `N` and `residuePrime 𝔭`. -/
theorem exists_carayol_intLattice_of_adicCompletionRep {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hcont : Continuous (fun σ ↦
      (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))))
    (hfrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
            algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
          Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
            algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCharInt f
                (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                TauCeti.CoefficientField f) *
              (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  obtain ⟨_, ρ₀, hcont₀, _, hker, htr, hdet⟩ :=
    DvrCompactLattice.exists_galois_intLattice_of_adicCompletion 𝔭 hcont
  refine ⟨ρ₀, hcont₀, fun ℓ hℓ hℓN hℓp Q _ _ ↦ ?_⟩
  obtain ⟨hin, hfr⟩ := hfrob ℓ hℓ hℓN hℓp Q
  refine ⟨hker.symm ▸ hin, fun σ hσ ↦ ?_⟩
  obtain ⟨htr_σ, hdet_σ⟩ := hfr σ hσ
  exact ⟨(htr σ).trans htr_σ, (hdet σ).trans hdet_σ⟩

/-- **Minimal-Hypothesis Deligne–Kuga–Sato Assembly**: given an entrywise continuous rational
`GL₂(K_{f, 𝔭})` representation `ρ` unramified away from `N` and `residuePrime 𝔭` with global
determinant character `newformDetChar f hk 𝔭` and Frobenius trace `a_ℓ(f)`, combining
`AdicCyclotomicParity`, `NebentypusGaloisLift`, and
`exists_carayol_intLattice_of_adicCompletionRep`
produces the full integral `GL₂(𝒪_{K_f, 𝔭})` lattice realization. -/
theorem exists_carayol_intLattice_of_trace_and_detChar {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hcont : Continuous (fun σ ↦
      (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))))
    (hdet_global : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
        (newformDetChar f hk 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f)))
    (htr_frob : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ residuePrime 𝔭 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
            algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f)) :
    ∃ ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₀.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            ((Matrix.trace (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            ((Matrix.det (ρ₀ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :
                  𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
                    𝔭.adicCompletion (TauCeti.CoefficientField f)) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  refine exists_carayol_intLattice_of_adicCompletionRep f hk 𝔭 hcont fun ℓ hℓ hℓN hℓp Q _ _ ↦ ?_
  obtain ⟨hin, htr⟩ := htr_frob ℓ hℓ hℓN hℓp Q
  refine ⟨hin, fun σ hσ ↦ ⟨htr σ hσ, ?_⟩⟩
  have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
    (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
  have hcyc := AdicCyclotomicParity.adicCyclotomicChar_isArithFrobAt 𝔭 hℓ hℓ𝔭 Q hσ
  have hneb := NebentypusGaloisLift.galoisNebentypusChar_isArithFrobAt f hℓ hℓN Q hσ
  have hnf_eq : ‹NumberField (TauCeti.CoefficientField f)› =
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk) :=
    Subsingleton.elim _ _
  subst hnf_eq
  rw [hdet_global σ, coe_newformDetChar_apply, hneb, hcyc]

end PaperLib.GaloisRepresentation.ModularNewform.EtaleTateLattice

end
