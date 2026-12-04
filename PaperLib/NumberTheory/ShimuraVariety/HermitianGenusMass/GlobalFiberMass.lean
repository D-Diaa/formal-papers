/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitProjectionFibers

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Global Orthogonal-Projection Lattice Operator and Semilocal Fiber Product

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields unramified at
all dyadic primes of $F$, and let $(V, H)$ be a Hermitian space of dimension $n \ge 2$ over
$(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `SplitProjectionFibers`,
following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura (*Euler Products and
Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ.
Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module constructs and counts the
global orthogonal-projection lattice fibers under standard Lean axioms (`0` megatheorems):

1. **Global orthogonal-projection lattice operator and genus preservation**:
   `globalOrthProj`, `globalOrthProj_adic_spec`, `globalOrthProj_equivariant`,
   `isQuasiSelfDual_globalOrthProj`, and `inSameCMHermitianGenus_globalOrthProj`.
2. **Global orthogonal-projection fiber product and exact cardinality**:
   `inertFiberCard`, `localTPrimeFiberCard_of_inert_even`,
   `localTPrimeFiberCard_of_inert_odd`, `localTPrimeFiberCard_of_not_inert`,
   `GlobalOrthFiber`, `mem_globalOrthFiber_iff`, and `natCard_globalOrthProj_fiber_eq`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters SplitFiberLattices GenusFiberGlue SplitProjectionFibers
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices LocalWittTransporters SplitFiberLattices
  GenusFiberGlue SplitProjectionFibers

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GlobalFiberMass

section SplitNormVecRealization

/-- **Local Norm-`t` Vector Realization at Split Primes**: at any split unramified prime `𝔭` in
`E / F`, for any full locally self-dual `𝓞 E`-lattice `L ⊆ V` (`1 ≤ n`, `Module.finrank E V = n`)
and any `v₀ : V` with `H.quadFForm v₀ = algebraMap (𝓞 F) F t` (`t ≠ 0`), there exists
`g ∈ localAdicUnitary H 𝔭` carrying a vector of `adicBaseLattice F 𝔭 L` to `1 ⊗ₜ v₀`. -/
theorem exists_split_localAdicUnitary_vec
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsd : adicBaseLattice F 𝔭 (cmHermitianDual H L) = adicBaseLattice F 𝔭 L)
    {t : 𝓞 F} (ht_ne : t ≠ 0) {v₀ : V} (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (hsplit : IsSplitPrime F E 𝔭) :
    ∃ g : localAdicUnitary H 𝔭,
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈
        (adicBaseLattice F 𝔭 L).map
          (g.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let P₁ := splitProjFst hσ V hsplit
  let P₂ := splitProjSnd hσ V hsplit
  let U₁ := LinearMap.range P₁
  let U₂ := LinearMap.range P₂
  let B := splitB hσ H hsplit
  have : FiniteDimensional F E := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
        omega)
  have : FiniteDimensional F V := FiniteDimensional.trans F E V
  have : FiniteDimensional K₀ U₁ := Submodule.finiteDimensional_of_le (le_top : U₁ ≤ ⊤)
  have : FiniteDimensional K₀ U₂ := Submodule.finiteDimensional_of_le (le_top : U₂ ≤ ⊤)
  obtain ⟨hp_sum, hp_idem, _, _⟩ := splitProj_algebra_props (U := V) hσ hsplit
  obtain ⟨_, _, hQ_eq, _, hB_right⟩ := split_pairing_form_props hσ H hsplit
  obtain ⟨hdim₁_V, hdim₂_V, _⟩ := split_pairing_rank_dual_props hσ H hsplit
  have hdim₁ : Module.finrank K₀ U₁ = n := hdim₁_V.trans hn
  have hdim₂ : Module.finrank K₀ U₂ = n := hdim₂_V.trans hn
  let A₁ := (adicBaseLattice F 𝔭 L).comap (U₁.subtype.restrictScalars R₀)
  have hA₁_full : IsFullLocal K₀ A₁ :=
    ((splitFull_of_full_local hσ hsplit (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 L r hz)).mp
      (adicBaseLattice_span_and_finite 𝔭 hfull)).1
  obtain ⟨b₁, bK₁, b₂, hbK₁, hb_pair, _, _⟩ :=
    splitDual_basis_and_bidual B hB_right hdim₁ hdim₂ hA₁_full
  let v₁ : U₁ := ⟨P₁ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  let v₂ : U₂ := ⟨P₂ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  let tK : K₀ := algebraMap F K₀ (algebraMap (𝓞 F) F t)
  have htK_ne : tK ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne)
  have hBv : B v₁ v₂ = tK := by
    have hq := hQ_eq ((1 : K₀) ⊗ₜ[F] v₀)
    rw [QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one] at hq
    exact hq.symm
  obtain ⟨bK₁', hbK₁'_0, hbK₁'_ne⟩ := exists_split_vec_basis B hn1 hdim₁ v₁ v₂ htK_ne hBv
  obtain ⟨α₁, α₂, hα₁_bK, hα₂_B, hB_inv⟩ := exists_split_pair_equiv B hB_right hdim₂ bK₁ bK₁'
  let g : localAdicUnitary H 𝔭 := ⟨idemSumEquiv P₁ P₂ hp_sum hp_idem α₁ α₂,
    idemSumEquiv_mem_localAdicUnitary hσ H hsplit hp_sum hp_idem α₁ α₂ hB_inv⟩
  let i₀ : Fin n := ⟨0, hn1⟩
  let tR : R₀ := algebraMap (𝓞 F) R₀ t
  have htR_coe : (tR : K₀) = tK :=
    (𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers t).symm
  let z₀ : K₀ ⊗[F] V := (b₁ i₀).1.1 + (tR • b₂ i₀).1.1
  have hz₀_mem : z₀ ∈ adicBaseLattice F 𝔭 L := by
    rw [split_selfDual_eq_sup hσ H hfull hsd hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨(b₁ i₀).1, (b₁ i₀).2, rfl⟩)
      (Submodule.mem_sup_right ⟨(tR • b₂ i₀).1, (tR • b₂ i₀).2, rfl⟩)
  refine ⟨g, Submodule.mem_map.mpr ⟨z₀, hz₀_mem, ?_⟩⟩
  dsimp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, g]
  rw [idemSumEquiv_apply]
  have hP_sub : ∀ (u₁ : U₁) (u₂ : U₂),
      P₁ (u₁.1 + u₂.1) = u₁.1 ∧ P₂ (u₁.1 + u₂.1) = u₂.1 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦
    ⟨by rw [map_add, (hp_idem z₁).1, (hp_idem z₂).2.2.1, add_zero],
      by rw [map_add, (hp_idem z₁).2.2.2, (hp_idem z₂).2.1, zero_add]⟩
  obtain ⟨h1, h2⟩ := hP_sub (b₁ i₀).1 (tR • b₂ i₀).1
  have hp1 : (⟨P₁ z₀, ⟨z₀, rfl⟩⟩ : U₁) = (b₁ i₀).1 := Subtype.ext h1
  have hp2 : (⟨P₂ z₀, ⟨z₀, rfl⟩⟩ : U₂) = (tR • b₂ i₀).1 := Subtype.ext h2
  have hα₁_z : α₁ (b₁ i₀).1 = v₁ := by rw [← hbK₁ i₀, hα₁_bK i₀, hbK₁'_0]
  have hα₂_z : α₂ (tR • b₂ i₀).1 = v₂ := sub_eq_zero.mp <|
    hB_right (α₂ (tR • b₂ i₀).1 - v₂) fun x₁ ↦ by
      rw [← bK₁'.sum_repr x₁, map_sum B, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [B.map_smul, LinearMap.smul_apply, map_sub, hα₂_B i]
      have hbi : B (bK₁ i) (tR • b₂ i₀).1 = B (bK₁' i) v₂ := by
        rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₀ tR, (B (bK₁ i)).map_smul,
          hb_pair i i₀, smul_eq_mul]
        change (tR : K₀) * (if i = i₀ then 1 else 0) = _
        rw [htR_coe]
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          subst hi_eq
          rw [ite_eq_left rfl, mul_one, hbK₁'_0, hBv]
        · rw [ite_eq_right (fun h ↦ hi0 (congrArg Fin.val h)), mul_zero, hbK₁'_ne i hi0]
      rw [hbi, sub_self, smul_zero]
  rw [hp1, hp2, hα₁_z, hα₂_z]
  exact hp_sum ((1 : K₀) ⊗ₜ[F] v₀)

end SplitNormVecRealization

/-! ### 2. Odd-Inert Support Shift and Global Norm-`t` Genus Realization -/

section NormGenusRealization

/-- Every prime `𝔭 ∈ tPrimesFinset F ht_ne` (`t - 1 ∈ badModulusIdeal F E T`) is unramified, odd,
inert or split, and outside `T`. -/
theorem tPrime_unramified_odd_notMem_T {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne) :
    𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E ∧
      (2 : 𝓞 F) ∉ 𝔭.asIdeal ∧
      (IsInertPrime F E 𝔭 ∨ IsSplitPrime F E 𝔭) ∧
      𝔭 ∉ T := by
  have hnbad : 𝔭 ∉ badModulusFinset F E T :=
    Finset.disjoint_left.mp (disjoint_tPrimesFinset_badModulusFinset ht_ne ht_mod) h𝔭
  rw [mem_badModulusFinset] at hnbad
  have hram : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E := fun h ↦ hnbad (Or.inl (Or.inl h))
  exact ⟨hram, fun h ↦ hnbad (Or.inl (Or.inr h)), unramified_prime_inert_or_split F E 𝔭 hram,
    fun h ↦ hnbad (Or.inr h)⟩

/-- Subset of inert primes `𝔭 ∈ tPrimesFinset F ht_ne` with odd valuation `tPrimeExp F t 𝔭`. -/
@[expose]
def oddInertPrimes (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {t : 𝓞 F} (ht_ne : t ≠ 0) :
    Finset (HeightOneSpectrum (𝓞 F)) := by
  classical
  exact (tPrimesFinset F ht_ne).filter fun 𝔭 ↦
    IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)

/-- Membership in `oddInertPrimes`. -/
theorem mem_oddInertPrimes_iff {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {t : 𝓞 F} (ht_ne : t ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    𝔭 ∈ oddInertPrimes F E ht_ne ↔
      𝔭 ∈ tPrimesFinset F ht_ne ∧
        IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭) := by
  classical
  simp [oddInertPrimes]

/-- Shifted odd-inert prime set `T ∪ oddInertPrimes F E ht_ne` on `orthComplement H v₀`. -/
@[expose]
def orthInertSet (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F)))
    {t : 𝓞 F} (ht_ne : t ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) := by
  classical
  exact T ∪ oddInertPrimes F E ht_ne

/-- Membership in `orthInertSet`. -/
@[scoped simp]
theorem mem_orthInertSet_iff {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F)))
    {t : 𝓞 F} (ht_ne : t ≠ 0) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    𝔭 ∈ orthInertSet F E T ht_ne ↔
      𝔭 ∈ T ∨
        (𝔭 ∈ tPrimesFinset F ht_ne ∧
          IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) := by
  classical
  simp [orthInertSet, mem_oddInertPrimes_iff]

/-- Disjointness, `IsOddInert`, and union decomposition of `orthInertSet`. -/
theorem orthInertSet_props {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (ht_mod : t - 1 ∈ badModulusIdeal F E T) :
    Disjoint T (oddInertPrimes F E ht_ne) ∧
      IsOddInert F E (orthInertSet F E T ht_ne) ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        𝔭 ∈ orthInertSet F E T ht_ne ↔
          𝔭 ∈ T ∨
            (𝔭 ∈ tPrimesFinset F ht_ne ∧
              IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭))) ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        𝔭 ∈ oddInertPrimes F E ht_ne ↔
          𝔭 ∈ tPrimesFinset F ht_ne ∧
            IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) := by
  have hdisj : Disjoint T (oddInertPrimes F E ht_ne) :=
    Finset.disjoint_left.mpr fun 𝔭 h𝔭T h𝔭O ↦
      (tPrime_unramified_odd_notMem_T ht_ne ht_mod
        ((mem_oddInertPrimes_iff ht_ne 𝔭).mp h𝔭O).1).2.2.2 h𝔭T
  refine ⟨hdisj, (isOddInert_def F E _).mpr fun 𝔮 h𝔮 ↦ ?_,
    mem_orthInertSet_iff T ht_ne, mem_oddInertPrimes_iff ht_ne⟩
  rcases (mem_orthInertSet_iff T ht_ne 𝔮).mp h𝔮 with h𝔮T | ⟨h𝔮t, hinert, _⟩
  · exact (isOddInert_def F E T).mp hT 𝔮 h𝔮T
  · exact ⟨(tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔮t).2.1, hinert⟩

end NormGenusRealization


/-! ### 1. Global Orthogonal-Projection Lattice Operator -/

section GlobalOrthProjection

/-- Local orthogonal projection at a prime divisor `𝔭` of `t`. -/
@[expose]
def tPrimeProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) := by
  classical
  exact if hinert : IsInertPrime F E 𝔭 then
    localInertProj hσ H v₀ hv₀ t hinert Λ
  else
    localSplitProj hσ H v₀ hv₀
      ((tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.1.resolve_left hinert) Λ

private theorem localTPrimeOrthProj_equivariant {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne)
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭
      (Λ.map ((extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1.toLinearMap.restrictScalars
        (𝔭.adicCompletionIntegers F))) =
      (tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 Λ).map
        (ψ.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) := by
  classical
  dsimp only [tPrimeProj]
  by_cases hinert : IsInertPrime F E 𝔭
  · rw [dite_eq_left_of_eq_true (eq_true hinert), dite_eq_left_of_eq_true (eq_true hinert)]
    exact localInertProj_equivariant hσ H v₀ hv₀ t hinert ψ Λ
  · rw [dite_eq_right_of_eq_false (eq_false hinert), dite_eq_right_of_eq_false (eq_false hinert)]
    exact localSplitProj_equivariant hσ H v₀ hv₀ _ ψ Λ

private theorem localTPrimeOrthProj_properties {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne)
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ)
    (hspan : Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤)
    (hfin : Module.Finite (𝔭.adicCompletionIntegers F) Λ)
    (hsd : localHermitianDual H 𝔭 Λ = Λ)
    (hv₀_mem : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ) :
    let NW := tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 Λ
    let HW := orthComplementSpace H v₀ hv₀
    (∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW) ∧
    Submodule.span (𝔭.adicCompletion F) (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) =
      ⊤ ∧
    Module.Finite (𝔭.adicCompletionIntegers F) NW ∧
    NW ≤ localHermitianDual HW 𝔭 NW ∧
    (¬ (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) →
      localHermitianDual HW 𝔭 NW = NW) ∧
    (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭) →
      Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) 𝔭.asIdeal •
        localHermitianDual HW 𝔭 NW ≤ NW ∧
      Nat.card (↥(localHermitianDual HW 𝔭 NW) ⧸ NW.comap (localHermitianDual HW 𝔭 NW).subtype) =
        (Ideal.absNorm 𝔭.asIdeal) ^ 2) := by
  classical
  intro NW HW
  by_cases hinert : IsInertPrime F E 𝔭
  · have hNW_def : NW = localInertProj hσ H v₀ hv₀ t hinert Λ := by
      dsimp only [NW, tPrimeProj]
      exact dite_eq_left_of_eq_true (eq_true hinert)
    obtain ⟨hOE_W, hsp_W, hfin_W, heven, hodd⟩ :=
      localInertProj_properties hσ H hv₀ ht_ne hv₀_quad hinert hOE hspan hfin hsd hv₀_mem
    rw [← hNW_def] at hOE_W hsp_W hfin_W heven hodd
    have hle : NW ≤ localHermitianDual HW 𝔭 NW := by
      rcases Nat.even_or_odd (tPrimeExp F t 𝔭) with he | ho
      · exact (heven he).symm.le
      · exact (hodd ho).1
    exact ⟨hOE_W, hsp_W, hfin_W, hle,
      fun hnot ↦ heven (Nat.not_odd_iff_even.mp fun ho ↦ hnot ⟨hinert, ho⟩),
      fun ⟨_, ho⟩ ↦ ⟨(hodd ho).2.1, (hodd ho).2.2⟩⟩
  · have hNW_def : NW = localSplitProj hσ H v₀ hv₀
        ((tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.1.resolve_left hinert) Λ := by
      dsimp only [NW, tPrimeProj]
      exact dite_eq_right_of_eq_false (eq_false hinert)
    obtain ⟨hOE_W, hsp_W, hfin_W, hsd_W⟩ := localSplitProj_properties hσ H hv₀ ht_ne hv₀_quad
      ((tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.1.resolve_left hinert) hOE hspan hfin
    rw [← hNW_def] at hOE_W hsp_W hfin_W hsd_W
    exact ⟨hOE_W, hsp_W, hfin_W, hsd_W.symm.le, fun _ ↦ hsd_W,
      fun ⟨hi, _⟩ ↦ False.elim (hinert hi)⟩

/-- Existence of the global orthogonal projection lattice across `tPrimesFinset`. -/
theorem exists_globalOrthProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (M : Submodule (𝓞 E) V) (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M) :
    ∃ N : Submodule (𝓞 E) (orthComplement H v₀),
      IsFullOELattice (E := E) N ∧
      (∀ 𝔭 (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne),
        adicBaseLattice F 𝔭 N =
          tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 M)) ∧
      (∀ 𝔭, 𝔭 ∉ tPrimesFinset F ht_ne →
        adicBaseLattice F 𝔭 N =
          adicBaseLattice F 𝔭
            (M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E)))) := by
  classical
  have hM_full := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen
  have hM_qsd := isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen
  let MW := M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
  have hMW_full : IsFullOELattice (E := E) MW :=
    (isFullOELattice_comap_orthComplement hσ H hv₀ ht_ne hv₀_quad hM_full
      ((isQuasiUnimodular_def H T M).mp hM_qsd).1 hv₀_M).1
  let S := tPrimesFinset F ht_ne
  let Λ : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :=
    fun 𝔭 ↦ if h𝔭 : 𝔭 ∈ S then
      tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 M)
    else adicBaseLattice F 𝔭 MW
  have hΛ_props : ∀ 𝔭, 𝔭 ∈ S →
      (∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ Λ 𝔭 →
        (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
          F).baseChange (𝔭.adicCompletion F)) y ∈ Λ 𝔭) ∧
      Submodule.span (𝔭.adicCompletion F)
        (Λ 𝔭 : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) = ⊤ ∧
      Module.Finite (𝔭.adicCompletionIntegers F) (Λ 𝔭) := fun 𝔭 h𝔭 ↦ by
    have hΛ_eq : Λ 𝔭 = tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 M) :=
      dite_eq_left_of_eq_true (eq_true h𝔭)
    rw [hΛ_eq]
    obtain ⟨hsp_M, hfin_M⟩ := adicBaseLattice_span_and_finite 𝔭 hM_full
    have hsd_M : localHermitianDual H 𝔭 (adicBaseLattice F 𝔭 M) = adicBaseLattice F 𝔭 M := by
      rw [← adicBaseLattice_cmHermitianDual_eq H hM_full 𝔭]
      exact ((isQuasiUnimodular_def H T M).mp hM_qsd).2.1 𝔭
        (tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.2
    obtain ⟨hOE_W, hsp_W, hfin_W, _, _, _⟩ := localTPrimeOrthProj_properties hσ H hv₀ ht_ne ht_mod
      hv₀_quad h𝔭 (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M r hz) hsp_M hfin_M hsd_M
      (Submodule.subset_span ⟨v₀, hv₀_M, rfl⟩)
    exact ⟨hOE_W, hsp_W, hfin_W⟩
  obtain ⟨N, ⟨hN_full, hS, hnotS⟩, _⟩ := exists_fullOELattice_with_local_modifications
    MW hMW_full S Λ (fun 𝔭 h𝔭 ↦ (hΛ_props 𝔭 h𝔭).1)
    (fun 𝔭 h𝔭 ↦ (commensurable_of_full_local_submodule hMW_full 𝔭 (hΛ_props 𝔭 h𝔭).1
      (hΛ_props 𝔭 h𝔭).2.1 (hΛ_props 𝔭 h𝔭).2.2).1)
    (fun 𝔭 h𝔭 ↦ (commensurable_of_full_local_submodule hMW_full 𝔭 (hΛ_props 𝔭 h𝔭).1
      (hΛ_props 𝔭 h𝔭).2.1 (hΛ_props 𝔭 h𝔭).2.2).2)
  exact ⟨N, hN_full, fun 𝔭 h𝔭 ↦ (hS 𝔭 h𝔭).trans (dite_eq_left_of_eq_true (eq_true h𝔭)), hnotS⟩

/-- **Global Orthogonal-Projection Lattice Operator**: assigns to each `M` in the genus of `L`
containing `v₀` the unique full `𝓞 E`-lattice in `orthComplement H v₀` glued from
`tPrimeProj` at `𝔭 ∈ tPrimesFinset F ht_ne` and `M ∩ orthComplement H v₀` outside. -/
@[expose]
def globalOrthProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (M : Submodule (𝓞 E) V) (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M) :
    Submodule (𝓞 E) (orthComplement H v₀) :=
  (exists_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M).choose

/-- Fullness and adic specification of `globalOrthProj` outside `tPrimesFinset F ht_ne`. -/
theorem globalOrthProj_adic_spec {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (M : Submodule (𝓞 E) V) (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M) :
    let N := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M
    IsFullOELattice (E := E) N ∧
      ∀ 𝔭, 𝔭 ∉ tPrimesFinset F ht_ne →
        adicBaseLattice F 𝔭 N =
          adicBaseLattice F 𝔭
            (M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))) := by
  obtain ⟨hfull_N, _, hnotS⟩ :=
    (exists_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M).choose_spec
  exact ⟨hfull_N, hnotS⟩

private theorem globalOrthProj_adic_tPrime {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (M : Submodule (𝓞 E) V) (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne) :
    adicBaseLattice F 𝔭
      (globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M) =
      tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 M) :=
  (exists_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M).choose_spec.2.1
    𝔭 h𝔭

private theorem adicBaseLattice_eq_map_of_isometry {F E U : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U] [Module (𝓞 E) U]
    (HU : CMHermitianSpace F E σ U) (𝔭 : HeightOneSpectrum (𝓞 F))
    {M₁ M₂ : Submodule (𝓞 E) U} (Φ : U ≃ₗ[E] U)
    (hΦ_form : ∀ u w : U, HU.form (Φ u) (Φ w) = HU.form u w)
    (hΦ_lat : ∀ w : U, Φ w ∈ M₂ ↔ w ∈ M₁) :
    adicBaseLattice F 𝔭 M₂ =
      (adicBaseLattice F 𝔭 M₁).map
        ((toAdicUnitary HU 𝔭 Φ hΦ_form).1.toLinearMap.restrictScalars
          (𝔭.adicCompletionIntegers F)) := by
  ext z
  rw [Submodule.mem_map]
  let g := (toAdicUnitary HU 𝔭 Φ hΦ_form).1
  exact ⟨fun hz ↦ ⟨g.symm z, (toAdicUnitary_mem_adicBaseLattice_iff HU 𝔭 Φ hΦ_form
      hΦ_lat (g.symm z)).mp (by change g (g.symm z) ∈ _
                                rwa [g.apply_symm_apply]),
      g.apply_symm_apply z⟩,
    fun ⟨w, hw, heq⟩ ↦ heq ▸ (toAdicUnitary_mem_adicBaseLattice_iff HU 𝔭 Φ hΦ_form
      hΦ_lat w).mpr hw⟩

/-- Equivariance of `globalOrthProj` under global unitary automorphisms fixing `v₀`. -/
theorem globalOrthProj_equivariant {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {M₁ M₂ : Submodule (𝓞 E) V} (hgen₁ : InSameCMHermitianGenus H L M₁) (hv₀₁ : v₀ ∈ M₁)
    (hgen₂ : InSameCMHermitianGenus H L M₂) (hv₀₂ : v₀ ∈ M₂)
    (Φ : V ≃ₗ[E] V) (hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y)
    (hΦ_v₀ : Φ v₀ = v₀) (hΦ_lat : ∀ x : V, Φ x ∈ M₂ ↔ x ∈ M₁) :
    let ψ := restrictOrthIsometry H v₀ Φ hΦ_form hΦ_v₀
    let N₁ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁
    let N₂ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂
    N₂ = N₁.map (ψ.toLinearMap.restrictScalars (𝓞 E)) ∧
      ∀ u : orthComplement H v₀, ψ u ∈ N₂ ↔ u ∈ N₁ := by
  intro ψ N₁ N₂
  let HW := orthComplementSpace H v₀ hv₀
  have hψ_form := restrictOrthComplementIsometry_form H v₀ hv₀ Φ hΦ_form hΦ_v₀
  obtain ⟨_, hnotS₁⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁
  obtain ⟨_, hnotS₂⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂
  have hN₁'_lat : ∀ u : orthComplement H v₀,
      ψ u ∈ N₁.map (ψ.toLinearMap.restrictScalars (𝓞 E)) ↔ u ∈ N₁ := fun u ↦ by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ ψ.injective heq ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have heq : N₂ = N₁.map (ψ.toLinearMap.restrictScalars (𝓞 E)) := by
    rw [eq_iff_forall_adicBaseLattice_eq (F := F) (E := E)]
    intro 𝔭
    rw [adicBaseLattice_eq_map_of_isometry HW 𝔭 ψ hψ_form hN₁'_lat]
    by_cases h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne
    · rw [globalOrthProj_adic_tPrime hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂ h𝔭,
        globalOrthProj_adic_tPrime hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁ h𝔭,
        adicBaseLattice_eq_map_of_isometry H 𝔭 Φ hΦ_form hΦ_lat]
      have hg_eq : toAdicUnitary H 𝔭 Φ hΦ_form =
          extendAdicUnitary hσ H v₀ hv₀ 𝔭 (toAdicUnitary HW 𝔭 ψ hψ_form) := by
        have hΦ_ext := (extend_restrictOrthComplementIsometry H v₀ hv₀ Φ hΦ_form hΦ_v₀).symm
        conv_lhs =>
          rw [show toAdicUnitary H 𝔭 Φ hΦ_form =
            toAdicUnitary H 𝔭 (extendOrthIsometry H v₀ hv₀ ψ)
              (extendOrthComplementIsometry_form H v₀ hv₀ ψ hψ_form) by
            apply Subtype.ext
            rw [coe_toLocalAdicUnitary, coe_toLocalAdicUnitary, ← hΦ_ext]]
        exact toAdicUnitary_extendOrthIsometry hσ H v₀ hv₀ 𝔭 ψ hψ_form
      rw [hg_eq, localTPrimeOrthProj_equivariant]
    · rw [hnotS₂ 𝔭 h𝔭, hnotS₁ 𝔭 h𝔭]
      exact adicBaseLattice_eq_map_of_isometry HW 𝔭 ψ hψ_form fun u ↦ by
        change (ψ u).1 ∈ M₂ ↔ u.1 ∈ M₁
        rw [restrictOrthIsometry_coe]
        exact hΦ_lat u.1
  exact ⟨heq, fun u ↦ heq ▸ hN₁'_lat u⟩

/-- `globalOrthProj` maps `T`-quasi-self-dual lattices containing `v₀` to
`(orthInertSet F E T ht_ne)`-quasi-self-dual lattices in `orthComplement H v₀`. -/
theorem isQuasiSelfDual_globalOrthProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (M : Submodule (𝓞 E) V) (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M) :
    IsQuasiUnimodular (orthComplementSpace H v₀ hv₀) (orthInertSet F E T ht_ne)
      (globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M) := by
  let HW := orthComplementSpace H v₀ hv₀
  let N := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M
  let MW := M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
  have hM_full := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen
  have hM_qsd := isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen
  obtain ⟨hM_int, hM_sd, hM_T⟩ := (isQuasiUnimodular_def H T M).mp hM_qsd
  obtain ⟨hMW_full, hMW_int⟩ :=
    isFullOELattice_comap_orthComplement hσ H hv₀ ht_ne hv₀_quad hM_full hM_int hv₀_M
  obtain ⟨hN_full, hnotS⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M
  have hS_loc : ∀ 𝔭 (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne),
      adicBaseLattice F 𝔭 N ≤ adicBaseLattice F 𝔭 (cmHermitianDual HW N) ∧
      (¬ (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) →
        adicBaseLattice F 𝔭 (cmHermitianDual HW N) = adicBaseLattice F 𝔭 N) ∧
      (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭) →
        Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) 𝔭.asIdeal •
          adicBaseLattice F 𝔭 (cmHermitianDual HW N) ≤ adicBaseLattice F 𝔭 N ∧
        Nat.card (↥(adicBaseLattice F 𝔭 (cmHermitianDual HW N)) ⧸
          (adicBaseLattice F 𝔭 N).comap (adicBaseLattice F 𝔭 (cmHermitianDual HW N)).subtype) =
          (Ideal.absNorm 𝔭.asIdeal) ^ 2) := fun 𝔭 h𝔭 ↦ by
    have hS_𝔭 :=
      globalOrthProj_adic_tPrime hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M h𝔭
    obtain ⟨hsp_M, hfin_M⟩ := adicBaseLattice_span_and_finite 𝔭 hM_full
    have hsd_M : localHermitianDual H 𝔭 (adicBaseLattice F 𝔭 M) = adicBaseLattice F 𝔭 M := by
      rw [← adicBaseLattice_cmHermitianDual_eq H hM_full 𝔭]
      exact hM_sd 𝔭 (tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.2
    obtain ⟨_, _, _, hle, hev, hod⟩ := localTPrimeOrthProj_properties hσ H hv₀ ht_ne ht_mod
      hv₀_quad h𝔭 (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M r hz) hsp_M hfin_M hsd_M
      (Submodule.subset_span ⟨v₀, hv₀_M, rfl⟩)
    have hD_eq : adicBaseLattice F 𝔭 (cmHermitianDual HW N) =
        localHermitianDual HW 𝔭 (tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭
          (adicBaseLattice F 𝔭 M)) := by
      rw [adicBaseLattice_cmHermitianDual_eq HW hN_full 𝔭, hS_𝔭]
    rw [hD_eq, hS_𝔭]
    exact ⟨hle, hev, hod⟩
  have hnotS_dual : ∀ 𝔭, 𝔭 ∉ tPrimesFinset F ht_ne →
      adicBaseLattice F 𝔭 (cmHermitianDual HW N) = adicBaseLattice F 𝔭 (cmHermitianDual HW MW) :=
    fun 𝔭 hnot ↦ by
      rw [adicBaseLattice_cmHermitianDual_eq HW hN_full 𝔭, hnotS 𝔭 hnot,
        ← adicBaseLattice_cmHermitianDual_eq HW hMW_full 𝔭]
  refine (isQuasiUnimodular_def HW _ N).mpr ⟨?_, fun 𝔭 hnot_orth ↦ ?_, fun 𝔮 h𝔮_orth ↦ ?_⟩
  · refine (le_iff_forall_adicBaseLattice_le (F := F) (E := E) N _).mpr fun 𝔭 ↦ ?_
    by_cases h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne
    · exact (hS_loc 𝔭 h𝔭).1
    · rw [hnotS 𝔭 h𝔭, hnotS_dual 𝔭 h𝔭]
      exact (le_iff_forall_adicBaseLattice_le (F := F) (E := E) MW _).mp hMW_int 𝔭
  · by_cases h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne
    · exact (hS_loc 𝔭 h𝔭).2.1 fun ho ↦
        hnot_orth ((mem_orthInertSet_iff T ht_ne 𝔭).mpr (Or.inr ⟨h𝔭, ho⟩))
    · have hnotT : 𝔭 ∉ T := fun hmT ↦
        hnot_orth ((mem_orthInertSet_iff T ht_ne 𝔭).mpr (Or.inl hmT))
      obtain ⟨hcM, _, hcD, _, _⟩ :=
        adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM_int hv₀_M h𝔭
      rw [hnotS 𝔭 h𝔭, hnotS_dual 𝔭 h𝔭, ← hcM, ← hcD, hM_sd 𝔭 hnotT]
  · rcases (mem_orthInertSet_iff T ht_ne 𝔮).mp h𝔮_orth with h𝔮T | ⟨h𝔮t, ho⟩
    · have hnot_t : 𝔮 ∉ tPrimesFinset F ht_ne :=
        fun hmt ↦ (tPrime_unramified_odd_notMem_T ht_ne ht_mod hmt).2.2.2 h𝔮T
      obtain ⟨hcM, _, hcD, _, ⟨qEqv⟩⟩ :=
        adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM_int hv₀_M hnot_t
      obtain ⟨hsmulM, hcardM⟩ := hM_T 𝔮 h𝔮T
      rw [hnotS 𝔮 hnot_t, hnotS_dual 𝔮 hnot_t]
      refine ⟨Submodule.smul_le.mpr fun r hr y hy ↦ ?_,
        (Nat.card_congr qEqv.symm).trans hcardM⟩
      rw [← hcM, Submodule.mem_comap, LinearMap.map_smul]
      exact hsmulM (Submodule.smul_mem_smul hr (by rw [← hcD] at hy
                                                   exact hy))
    · exact (hS_loc 𝔮 h𝔮t).2.2 ho

/-- `globalOrthProj` sends any two lattices `M₁, M₂` in the genus of `L` containing `v₀` into a
single Hermitian genus on `orthComplementSpace H v₀ hv₀`. -/
theorem inSameCMHermitianGenus_globalOrthProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {M₁ M₂ : Submodule (𝓞 E) V} (hgen₁ : InSameCMHermitianGenus H L M₁) (hv₀₁ : v₀ ∈ M₁)
    (hgen₂ : InSameCMHermitianGenus H L M₂) (hv₀₂ : v₀ ∈ M₂) :
    InSameCMHermitianGenus (orthComplementSpace H v₀ hv₀)
      (globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁)
      (globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂) := by
  let HW := orthComplementSpace H v₀ hv₀
  let N₁ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁
  let N₂ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂
  have hdimW : Module.finrank E (orthComplement H v₀) = n - 1 := by
    have := finrank_orthComplement_add_one H hv₀
    omega
  obtain ⟨hN₁_full, hnotS₁⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₁ hgen₁ hv₀₁
  obtain ⟨hN₂_full, hnotS₂⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M₂ hgen₂ hv₀₂
  have hN₁_qsd := isQuasiSelfDual_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
    M₁ hgen₁ hv₀₁
  have hN₂_qsd := isQuasiSelfDual_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
    M₂ hgen₂ hv₀₂
  have hT_orth := (orthInertSet_props hT ht_ne ht_mod).2.1
  intro 𝔭
  have hex_tr : Nonempty (AdicTransporter HW N₁ N₂ 𝔭) := by
    by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
    · have hnot_t : 𝔭 ∉ tPrimesFinset F ht_ne := fun hmt ↦
        (tPrime_unramified_odd_notMem_T ht_ne ht_mod hmt).1 hram
      have hM₁_int := ((isQuasiUnimodular_def H T M₁).mp
        (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen₁)).1
      have hM₂_int := ((isQuasiUnimodular_def H T M₂).mp
        (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen₂)).1
      obtain ⟨fM, hfM_c, hfM_q, hfM_l⟩ := (hgen₁.symm.trans hgen₂) 𝔭
      obtain ⟨⟨ψ, hψ_l⟩⟩ := exists_nonSplit_localAdicTransporter_of_notMem hσ hndyad H hv₀ ht_ne
        hv₀_quad hM₁_int hv₀₁ hM₂_int hv₀₂ hnot_t (Or.inl hram)
        ⟨⟨⟨fM, mem_localAdicUnitary_iff.mpr ⟨hfM_c, hfM_q⟩⟩, hfM_l⟩⟩
      exact ⟨⟨ψ, fun y ↦ by
        rw [hnotS₂ 𝔭 hnot_t, hnotS₁ 𝔭 hnot_t]
        exact hψ_l y⟩⟩
    · rcases unramified_prime_inert_or_split F E 𝔭 hram with hinert | hsplit
      · by_cases h2 : (2 : 𝓞 F) ∉ 𝔭.asIdeal
        · exact exists_oddInert_localAdicUnitary_of_qsd hσ HW (by omega : 1 ≤ n - 1) hdimW
            hN₁_full hN₁_qsd hN₂_full hN₂_qsd h2 hinert
        · rw [not_not] at h2
          have hnot_t : 𝔭 ∉ tPrimesFinset F ht_ne := fun hmt ↦
            (tPrime_unramified_odd_notMem_T ht_ne ht_mod hmt).2.1 h2
          have hM₁_int := ((isQuasiUnimodular_def H T M₁).mp
            (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen₁)).1
          have hM₂_int := ((isQuasiUnimodular_def H T M₂).mp
            (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen₂)).1
          obtain ⟨fM, hfM_c, hfM_q, hfM_l⟩ := (hgen₁.symm.trans hgen₂) 𝔭
          obtain ⟨⟨ψ, hψ_l⟩⟩ := exists_nonSplit_localAdicTransporter_of_notMem hσ hndyad H hv₀
            ht_ne hv₀_quad hM₁_int hv₀₁ hM₂_int hv₀₂ hnot_t (Or.inr hinert)
            ⟨⟨⟨fM, mem_localAdicUnitary_iff.mpr ⟨hfM_c, hfM_q⟩⟩, hfM_l⟩⟩
          exact ⟨⟨ψ, fun y ↦ by
            rw [hnotS₂ 𝔭 hnot_t, hnotS₁ 𝔭 hnot_t]
            exact hψ_l y⟩⟩
      · have hnot_orth : 𝔭 ∉ orthInertSet F E T ht_ne := fun hm ↦ by
          have hc1 := ((isInertPrime_def F E 𝔭).mp
            (((isOddInert_def F E _).mp hT_orth 𝔭 hm).2)).2
          have hc2 := ((isSplitPrime_def F E 𝔭).mp hsplit).2
          omega
        exact exists_split_localAdicUnitary_of_selfDual hσ HW hdimW hN₁_full
          (((isQuasiUnimodular_def HW _ N₁).mp hN₁_qsd).2.1 𝔭 hnot_orth) hN₂_full
          (((isQuasiUnimodular_def HW _ N₂).mp hN₂_qsd).2.1 𝔭 hnot_orth) hsplit
  obtain ⟨⟨g, hg_lat⟩⟩ := hex_tr
  obtain ⟨hg_c, hg_q⟩ := mem_localAdicUnitary_iff.mp g.2
  exact ⟨g.1, hg_c, hg_q, hg_lat⟩

/-! ### 2. Semilocal Fiber Product and Exact Global Fiber Count -/

private def LocalTPrimeFiber {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne)
    (NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) :
    Set (Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :=
  {Λ | (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
        (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ) ∧
      Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤ ∧
      Module.Finite (𝔭.adicCompletionIntegers F) Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ ∧
      tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 Λ = NW}

/-- Local lattice fiber cardinality factor at a prime `𝔭` dividing `t`. -/
@[expose]
def inertFiberCard (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (n : ℕ) (t : 𝓞 F)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ℕ := by
  classical
  let q := Ideal.absNorm 𝔭.asIdeal
  let k := tPrimeExp F t 𝔭
  exact if IsInertPrime F E 𝔭 then
    if Even k then
      (1 + ∑ s ∈ Finset.range (k / 2),
        (q : ℤ) ^ ((2 * s + 1) * (n - 1)) * ((q : ℤ) ^ (n - 1) - (-1 : ℤ) ^ (n - 1))).toNat
    else
      ∑ s ∈ Finset.range (k / 2 + 1), (q + 1) * q ^ (2 * s * (n - 1))
  else
    ∑ r ∈ Finset.range (k + 1), q ^ (r * (n - 1))

/-- Value of `inertFiberCard` at an inert unramified prime with even valuation. -/
theorem localTPrimeFiberCard_of_inert_even {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (n : ℕ) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (hev : Even (tPrimeExp F t 𝔭)) :
    inertFiberCard F E n t 𝔭 =
      (1 + ∑ s ∈ Finset.range (tPrimeExp F t 𝔭 / 2),
        (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ ((2 * s + 1) * (n - 1)) *
          ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (n - 1) - (-1 : ℤ) ^ (n - 1))).toNat := by
  classical
  dsimp only [inertFiberCard]
  rw [ite_eq_left hinert, ite_eq_left hev]

/-- Value of `inertFiberCard` at an inert unramified prime with odd valuation. -/
theorem localTPrimeFiberCard_of_inert_odd {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (n : ℕ) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (hod : Odd (tPrimeExp F t 𝔭)) :
    inertFiberCard F E n t 𝔭 =
      ∑ s ∈ Finset.range (tPrimeExp F t 𝔭 / 2 + 1),
        (Ideal.absNorm 𝔭.asIdeal + 1) * (Ideal.absNorm 𝔭.asIdeal) ^ (2 * s * (n - 1)) := by
  classical
  dsimp only [inertFiberCard]
  rw [ite_eq_left hinert, ite_eq_right (Nat.not_even_iff_odd.mpr hod)]

/-- Value of `inertFiberCard` at a non-inert prime. -/
theorem localTPrimeFiberCard_of_not_inert {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (n : ℕ) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hninert : ¬ IsInertPrime F E 𝔭) :
    inertFiberCard F E n t 𝔭 =
      ∑ r ∈ Finset.range (tPrimeExp F t 𝔭 + 1),
        (Ideal.absNorm 𝔭.asIdeal) ^ (r * (n - 1)) := by
  classical
  dsimp only [inertFiberCard]
  rw [ite_eq_right hninert]

private theorem natCard_localTPrimeFiber_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {N : Submodule (𝓞 E) (orthComplement H v₀)} (hN_full : IsFullOELattice (E := E) N)
    (hN_qsd : IsQuasiUnimodular (orthComplementSpace H v₀ hv₀)
      (orthInertSet F E T ht_ne) N)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ tPrimesFinset F ht_ne) :
    Finite (LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 N)) ∧
      Nat.card (LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod h𝔭 (adicBaseLattice F 𝔭 N)) =
        inertFiberCard F E n t 𝔭 := by
  classical
  let HW := orthComplementSpace H v₀ hv₀
  let NW := adicBaseLattice F 𝔭 N
  obtain ⟨hNW_sp, hNW_fin⟩ := adicBaseLattice_span_and_finite 𝔭 hN_full
  have hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW :=
    fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz
  obtain ⟨hN_int, hN_sd, hN_T⟩ := (isQuasiUnimodular_def HW _ N).mp hN_qsd
  obtain ⟨_, h2_not, _, hnotT⟩ := tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭
  by_cases hinert : IsInertPrime F E 𝔭
  · have hset_eq : LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod h𝔭 NW =
        InertLocalFiber hσ H v₀ hv₀ t hinert NW := by
      ext Λ
      rw [mem_inertLocalFiber_iff, isFullAdic_iff, and_assoc]
      change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 Λ = NW) ↔ _
      dsimp only [tPrimeProj]
      rw [dite_eq_left_of_eq_true (eq_true hinert)]
    rw [hset_eq]
    rcases Nat.even_or_odd (tPrimeExp F t 𝔭) with hev | hod
    · rw [localTPrimeFiberCard_of_inert_even n t hinert hev]
      obtain ⟨m, hm⟩ := hev
      have hm2 : tPrimeExp F t 𝔭 = 2 * m := by omega
      have hdiv : tPrimeExp F t 𝔭 / 2 = m := by omega
      have hsd_NW : localHermitianDual HW 𝔭 NW = NW := by
        rw [← adicBaseLattice_cmHermitianDual_eq HW hN_full 𝔭]
        exact hN_sd 𝔭 fun hm_o ↦
          Nat.not_odd_iff_even.mpr ⟨m, hm⟩
            ((((mem_orthInertSet_iff T ht_ne 𝔭).mp hm_o).resolve_left hnotT).2.2)
      obtain ⟨hfin, hcardZ⟩ := natCard_inertLocalFiber_even hσ H hn2 hn hv₀ ht_ne hv₀_quad h2_not
        hinert hm2 hNW_OE hNW_sp hNW_fin hsd_NW
      refine ⟨hfin, ?_⟩
      rw [hdiv, ← hcardZ, Int.toNat_natCast]
    · rw [localTPrimeFiberCard_of_inert_odd n t hinert hod]
      obtain ⟨m, hm⟩ := hod
      have hdiv : tPrimeExp F t 𝔭 / 2 = m := by omega
      obtain ⟨hsmul, hcard⟩ := hN_T 𝔭
        ((mem_orthInertSet_iff T ht_ne 𝔭).mpr (Or.inr ⟨h𝔭, hinert, ⟨m, hm⟩⟩))
      have hD_eq := adicBaseLattice_cmHermitianDual_eq HW hN_full 𝔭
      have hNW_le : NW ≤ localHermitianDual HW 𝔭 NW := by
        rw [← hD_eq]
        exact (le_iff_forall_adicBaseLattice_le (F := F) (E := E) N _).mp hN_int 𝔭
      rw [hD_eq] at hsmul hcard
      obtain ⟨hfin, hcardZ⟩ := natCard_inertLocalFiber_odd hσ H hn2 hn hv₀ ht_ne hv₀_quad h2_not
        hinert hm hNW_OE hNW_sp hNW_fin hNW_le hsmul hcard
      refine ⟨hfin, Nat.cast_injective (R := ℤ) ?_⟩
      rw [hcardZ, hdiv, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        push_cast
        rfl
  · have hsplit := (tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭).2.2.1.resolve_left hinert
    have hset_eq : LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod h𝔭 NW =
        SplitLocalFiber hσ H v₀ hv₀ hsplit NW := by
      ext Λ
      rw [mem_splitLocalFiber_iff, isFullAdic_iff, and_assoc]
      change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ tPrimeProj hσ H v₀ hv₀ ht_ne ht_mod h𝔭 Λ = NW) ↔ _
      dsimp only [tPrimeProj]
      rw [dite_eq_right_of_eq_false (eq_false hinert)]
    rw [hset_eq, localTPrimeFiberCard_of_not_inert n t hinert]
    have hsd_NW : localHermitianDual HW 𝔭 NW = NW := by
      rw [← adicBaseLattice_cmHermitianDual_eq HW hN_full 𝔭]
      exact hN_sd 𝔭 fun hm_o ↦
        hinert ((((mem_orthInertSet_iff T ht_ne 𝔭).mp hm_o).resolve_left hnotT).2.1)
    exact natCard_splitLocalFiber_eq hσ H hn2 hn hv₀ ht_ne hv₀_quad hsplit hNW_OE hNW_sp hNW_fin
      hsd_NW

/-- Global fiber of lattices `M` in the genus of `L` containing `v₀` whose `globalOrthProj` equals
`N`. -/
@[expose]
def GlobalOrthFiber {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (N : Submodule (𝓞 E) (orthComplement H v₀)) : Set (Submodule (𝓞 E) V) :=
  {M | ∃ (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M),
    globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M = N}

/-- Membership in `GlobalOrthFiber`. -/
theorem mem_globalOrthFiber_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    (N : Submodule (𝓞 E) (orthComplement H v₀)) (M : Submodule (𝓞 E) V) :
    M ∈ GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N ↔
      ∃ (hgen : InSameCMHermitianGenus H L M) (hv₀_M : v₀ ∈ M),
        globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen hv₀_M = N := Iff.rfl

private theorem vecSpanLattice_eq_of_notMem {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {L₀ : Submodule (𝓞 E) V} (hL₀_int : L₀ ≤ cmHermitianDual H L₀) (hv₀_L₀ : v₀ ∈ L₀)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hnot : 𝔭 ∉ tPrimesFinset F ht_ne) :
    vecSpanLattice F E v₀ 𝔭 = adicBaseLattice F 𝔭 (Submodule.span (𝓞 E) {v₀}) := by
  let B₀ : Submodule (𝓞 E) V := Submodule.span (𝓞 E) {v₀}
  have hB₀_le : B₀ ≤ L₀ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_L₀)
  have hB₀_int : B₀ ≤ cmHermitianDual H B₀ :=
    fun x hx y hy ↦ hL₀_int (hB₀_le hx) y (hB₀_le hy)
  have hB₀_comap : B₀.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E)) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu
    have h0 : H.form u.1 v₀ = 0 := mem_orthComplement_iff.mp u.2
    have hrv : u.1 = algebraMap (𝓞 E) E r • v₀ :=
      hr.symm.trans (algebraMap_smul E r v₀).symm
    rw [hrv, H.form_smul_left, mul_eq_zero] at h0
    have hr0 : r = 0 := FaithfulSMul.algebraMap_injective (𝓞 E) E (h0.resolve_right hv₀)
    change r • v₀ = u.1 at hr
    exact (Submodule.mem_bot (𝓞 E)).mpr (Subtype.ext (by rw [← hr, hr0, zero_smul]
                                                         rfl))
  have hab_bot : adicBaseLattice F 𝔭 (⊥ : Submodule (𝓞 E) (orthComplement H v₀)) = ⊥ := by
    rw [eq_bot_iff]
    change Submodule.span _ _ ≤ ⊥
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [(Submodule.mem_bot (𝓞 E)).mp hu, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  obtain ⟨_, hsup, _, _, _⟩ := adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad
    hB₀_int (Submodule.subset_span rfl) hnot
  rw [hB₀_comap, hab_bot, Submodule.map_bot, sup_bot_eq] at hsup
  exact hsup.symm

private theorem orthSpanSup_full_and_adic {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {N : Submodule (𝓞 E) (orthComplement H v₀)} (hN_full : IsFullOELattice (E := E) N) :
    let M_base := Submodule.span (𝓞 E) {v₀} ⊔
      N.map ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
    IsFullOELattice (E := E) M_base ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        adicBaseLattice F 𝔭 M_base =
          adicBaseLattice F 𝔭 (Submodule.span (𝓞 E) {v₀}) ⊔
            (adicBaseLattice F 𝔭 N).map
              ((orthInclAdic H v₀ 𝔭).restrictScalars (𝔭.adicCompletionIntegers F)) := by
  intro M_base
  have hsp : Submodule.span E (M_base : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    let a : E := H.form x v₀ / H.form v₀ v₀
    let u : orthComplement H v₀ := ⟨x - a • v₀, by
      rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H.form_smul_left,
        div_mul_cancel₀ _ hv₀, sub_self]⟩
    have hu_sp : u ∈ Submodule.span E (N : Set (orthComplement H v₀)) := by
      rw [hN_full.1]
      exact Submodule.mem_top
    have hin_M : ∀ w ∈ Submodule.span E (N : Set (orthComplement H v₀)),
        w.1 ∈ Submodule.span E (M_base : Set V) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem z hz =>
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨z, hz, rfl⟩))
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih
    rw [show x = a • v₀ + u.1 by dsimp [u]
                                 abel]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span
        (Submodule.mem_sup_left (Submodule.subset_span rfl))))
      (hin_M u hu_sp)
  have : Module.Finite (𝓞 E) N := hN_full.2
  obtain ⟨m, gN, hgN⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := N)
  let genM : Option (Fin m) → V := fun o ↦ o.elim v₀ (fun i ↦ (gN i).1.1)
  have hM_eq_sp : M_base = Submodule.span (𝓞 E) (Set.range genM) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx₂
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hgN ▸ Submodule.mem_top : (⟨u, hu⟩ : N) ∈ _)
      have hu_eq : ∑ i ∈ c.support, c i • (gN i).1.1 = u.1 := by
        simpa [Finsupp.sum] using congrArg (fun z : N ↦ z.1.1) hc
      change r • v₀ + u.1 ∈ Submodule.span (𝓞 E) (Set.range genM)
      rw [← hu_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ r (Submodule.subset_span ⟨none, rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨some i, rfl⟩))
    · rintro _ ⟨_ | i, rfl⟩
      · exact Submodule.mem_sup_left (Submodule.subset_span rfl)
      · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨(gN i).1, (gN i).2, rfl⟩)
  refine ⟨⟨hsp, hM_eq_sp ▸ Module.Finite.span_of_finite (𝓞 E) (Set.finite_range genM)⟩,
    fun 𝔭 ↦ le_antisymm ?_ (sup_le ?_ ?_)⟩
  · change Submodule.span (𝔭.adicCompletionIntegers F) _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx₂
    dsimp only
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨x₁, hx₁, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_map.mpr
        ⟨(1 : 𝔭.adicCompletion F) ⊗ₜ[F] u, Submodule.subset_span ⟨u, hu, rfl⟩,
          orthInclAdic_tmul H v₀ 𝔭 1 u⟩))
  · change Submodule.span (𝔭.adicCompletionIntegers F) _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨x₁, hx₁, rfl⟩
    exact Submodule.subset_span ⟨x₁, Submodule.mem_sup_left hx₁, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    change w ∈ Submodule.span (𝔭.adicCompletionIntegers F) _ at hw
    induction hw using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨u, huN, rfl⟩ := hu
      change orthInclAdic H v₀ 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) ∈ _
      rw [orthInclAdic_tmul]
      exact Submodule.subset_span
        ⟨u.1, Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨u, huN, rfl⟩), rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ ih =>
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ c ih

/-- **Exact Global Orthogonal-Projection Fiber Cardinality**: over every lattice `N` in the genus
of `globalOrthProj ... L₀`, `GlobalOrthFiber ... N` is finite of uniform cardinality
`∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭`. -/
theorem natCard_globalOrthProj_fiber_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {L₀ : Submodule (𝓞 E) V} (hL₀_gen : InSameCMHermitianGenus H L L₀) (hv₀_L₀ : v₀ ∈ L₀)
    {N : Submodule (𝓞 E) (orthComplement H v₀)}
    (hN_gen : InSameCMHermitianGenus (orthComplementSpace H v₀ hv₀)
      (globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀) N) :
    Finite (GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N) ∧
      Nat.card (GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N) =
        ∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 := by
  classical
  let HW := orthComplementSpace H v₀ hv₀
  let N₀ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀
  let S := tPrimesFinset F ht_ne
  let B₀ : Submodule (𝓞 E) V := Submodule.span (𝓞 E) {v₀}
  have hL₀_full := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hL₀_gen
  have hL₀_qsd := isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hL₀_gen
  obtain ⟨hL₀_int, hL₀_sd, hL₀_T⟩ := (isQuasiUnimodular_def H T L₀).mp hL₀_qsd
  obtain ⟨hN₀_full, hnotS₀⟩ :=
    globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀
  have hN₀_qsd := isQuasiSelfDual_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
    L₀ hL₀_gen hv₀_L₀
  have hN_full := isFullOELattice_of_inSameCMHermitianGenus hσ HW hN₀_full hN_gen
  have hN_qsd := isQuasiUnimodular_of_inSameCMHermitianGenus hσ HW hN₀_full hN₀_qsd hN_gen
  let M_base := B₀ ⊔ N.map ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
  obtain ⟨hM_base_full, hM_base_adic⟩ := orthSpanSup_full_and_adic H hv₀ hN_full
  let FibProd := ∀ 𝔭 : S, LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod 𝔭.2 (adicBaseLattice F 𝔭.1 N)
  have hex_inv : ∀ Λ : FibProd, ∃ M : Submodule (𝓞 E) V,
      IsFullOELattice (E := E) M ∧
      (∀ 𝔭 : S, adicBaseLattice F 𝔭.1 M = (Λ 𝔭).1) ∧
      (∀ 𝔭, 𝔭 ∉ S → adicBaseLattice F 𝔭 M = adicBaseLattice F 𝔭 M_base) := fun Λ ↦ by
    let tΛ : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) :=
      fun 𝔭 ↦ if h : 𝔭 ∈ S then (Λ ⟨𝔭, h⟩).1 else adicBaseLattice F 𝔭 M_base
    have htΛ : ∀ 𝔭, 𝔭 ∈ S →
        (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ tΛ 𝔭 →
          (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
            (𝔭.adicCompletion F)) z ∈ tΛ 𝔭) ∧
        Submodule.span (𝔭.adicCompletion F)
          (tΛ 𝔭 : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤ ∧
        Module.Finite (𝔭.adicCompletionIntegers F) (tΛ 𝔭) := fun 𝔭 h ↦ by
      have htΛ_eq : tΛ 𝔭 = (Λ ⟨𝔭, h⟩).1 := dite_eq_left_of_eq_true (eq_true h)
      rw [htΛ_eq]
      obtain ⟨h1, h2, h3, _⟩ := (Λ ⟨𝔭, h⟩).2
      exact ⟨h1, h2, h3⟩
    obtain ⟨M, ⟨hM_f, hS_M, hnotS_M⟩, _⟩ := exists_fullOELattice_with_local_modifications
      M_base hM_base_full S tΛ (fun 𝔭 h ↦ (htΛ 𝔭 h).1)
      (fun 𝔭 h ↦ (commensurable_of_full_local_submodule hM_base_full 𝔭 (htΛ 𝔭 h).1
        (htΛ 𝔭 h).2.1 (htΛ 𝔭 h).2.2).1)
      (fun 𝔭 h ↦ (commensurable_of_full_local_submodule hM_base_full 𝔭 (htΛ 𝔭 h).1
        (htΛ 𝔭 h).2.1 (htΛ 𝔭 h).2.2).2)
    exact ⟨M, hM_f, fun 𝔭 ↦ (hS_M 𝔭.1 𝔭.2).trans (dite_eq_left_of_eq_true (eq_true 𝔭.2)), hnotS_M⟩
  have hmem_fib : ∀ (Λ : FibProd) {M : Submodule (𝓞 E) V}, IsFullOELattice (E := E) M →
      (∀ 𝔭 : S, adicBaseLattice F 𝔭.1 M = (Λ 𝔭).1) →
      (∀ 𝔭, 𝔭 ∉ S → adicBaseLattice F 𝔭 M = adicBaseLattice F 𝔭 M_base) →
      M ∈ GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N :=
    fun Λ {M} hM_f hS_M hnotS_M ↦ by
      have hv₀_M : v₀ ∈ M :=
        (mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E) M v₀).mpr fun 𝔭 ↦ by
          by_cases h𝔭 : 𝔭 ∈ S
          · rw [hS_M ⟨𝔭, h𝔭⟩]
            exact (Λ ⟨𝔭, h𝔭⟩).2.2.2.2.2.1
          · rw [hnotS_M 𝔭 h𝔭, hM_base_adic 𝔭]
            exact Submodule.mem_sup_left
              (Submodule.subset_span ⟨v₀, Submodule.subset_span rfl, rfl⟩)
      have hgen_L₀ : InSameCMHermitianGenus H L₀ M := fun 𝔭 ↦ by
        by_cases h𝔭 : 𝔭 ∈ S
        · obtain ⟨_, h2_not, his, hnotT⟩ := tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭
          have hM_sd : adicBaseLattice F 𝔭 (cmHermitianDual H M) = adicBaseLattice F 𝔭 M := by
            rw [adicBaseLattice_cmHermitianDual_eq H hM_f 𝔭, hS_M ⟨𝔭, h𝔭⟩]
            exact (Λ ⟨𝔭, h𝔭⟩).2.2.2.2.1
          rcases his with hinert | hsplit
          · let t₁ : ∀ w : HeightOneSpectrum (𝓞 F),
                Submodule (w.adicCompletionIntegers F) (w.adicCompletion F ⊗[F] V) :=
              fun w ↦ if h : w = 𝔭 then h ▸ (Λ ⟨𝔭, h𝔭⟩).1 else adicBaseLattice F w L₀
            have ht₁_OE : ∀ w ∈ ({𝔭} : Finset _), ∀ (r : 𝓞 E) z, z ∈ t₁ w →
                (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
                  (w.adicCompletion F)) z ∈ t₁ w := by
              intro w hw
              rw [Finset.mem_singleton.mp hw]
              have ht₁_eq : t₁ 𝔭 = (Λ ⟨𝔭, h𝔭⟩).1 := dite_eq_left_of_eq_true (eq_true rfl)
              rw [ht₁_eq]
              exact (Λ ⟨𝔭, h𝔭⟩).2.1
            have ht₁_comm := commensurable_of_full_local_submodule hL₀_full 𝔭
              (Λ ⟨𝔭, h𝔭⟩).2.1 (Λ ⟨𝔭, h𝔭⟩).2.2.1 (Λ ⟨𝔭, h𝔭⟩).2.2.2.1
            obtain ⟨M₁, ⟨hM₁_f, hM₁_eq, hM₁_ne⟩, _⟩ :=
              exists_fullOELattice_with_local_modifications L₀ hL₀_full {𝔭} t₁ ht₁_OE
                (fun w hw ↦ by
                  rw [Finset.mem_singleton] at hw
                  subst hw
                  have ht₁_eq : t₁ w = (Λ ⟨w, h𝔭⟩).1 := dite_eq_left_of_eq_true (eq_true rfl)
                  rw [ht₁_eq]
                  exact ht₁_comm.1)
                (fun w hw ↦ by
                  rw [Finset.mem_singleton] at hw
                  subst hw
                  have ht₁_eq : t₁ w = (Λ ⟨w, h𝔭⟩).1 := dite_eq_left_of_eq_true (eq_true rfl)
                  rw [ht₁_eq]
                  exact ht₁_comm.2)
            have hM₁_𝔭 : adicBaseLattice F 𝔭 M₁ = (Λ ⟨𝔭, h𝔭⟩).1 :=
              (hM₁_eq 𝔭 (Finset.mem_singleton_self 𝔭)).trans
                (dite_eq_left_of_eq_true (eq_true rfl))
            have hM₁_other : ∀ w, w ≠ 𝔭 →
                adicBaseLattice F w M₁ = adicBaseLattice F w L₀ ∧
                adicBaseLattice F w (cmHermitianDual H M₁) =
                  adicBaseLattice F w (cmHermitianDual H L₀) := fun w hw ↦ by
              have h1 := hM₁_ne w (Finset.notMem_singleton.mpr hw)
              refine ⟨h1, ?_⟩
              rw [adicBaseLattice_cmHermitianDual_eq H hM₁_f w, h1,
                ← adicBaseLattice_cmHermitianDual_eq H hL₀_full w]
            have hM₁_qsd : IsQuasiUnimodular H T M₁ :=
              (isQuasiUnimodular_def H T M₁).mpr ⟨
                (le_iff_forall_adicBaseLattice_le (F := F) (E := E) M₁ _).mpr fun w ↦ by
                  by_cases hw : w = 𝔭
                  · subst hw
                    rw [adicBaseLattice_cmHermitianDual_eq H hM₁_f w, hM₁_𝔭,
                      (Λ ⟨w, h𝔭⟩).2.2.2.2.1]
                  · rw [(hM₁_other w hw).1, (hM₁_other w hw).2]
                    exact (le_iff_forall_adicBaseLattice_le (F := F) (E := E) L₀ _).mp hL₀_int w,
                fun w hwT ↦ by
                  by_cases hw : w = 𝔭
                  · subst hw
                    rw [adicBaseLattice_cmHermitianDual_eq H hM₁_f w, hM₁_𝔭,
                      (Λ ⟨w, h𝔭⟩).2.2.2.2.1]
                  · rw [(hM₁_other w hw).1, (hM₁_other w hw).2]
                    exact hL₀_sd w hwT,
                fun 𝔮 h𝔮T ↦ by
                  have hne : 𝔮 ≠ 𝔭 := fun he ↦ hnotT (he ▸ h𝔮T)
                  rw [(hM₁_other 𝔮 hne).1, (hM₁_other 𝔮 hne).2]
                  exact hL₀_T 𝔮 h𝔮T⟩
            obtain ⟨⟨g, hg_lat⟩⟩ := exists_oddInert_localAdicUnitary_of_qsd hσ H
              (by omega : 1 ≤ n) hn hL₀_full hL₀_qsd hM₁_f hM₁_qsd h2_not hinert
            obtain ⟨hg_c, hg_q⟩ := mem_localAdicUnitary_iff.mp g.2
            exact ⟨g.1, hg_c, hg_q, fun z ↦ by
              rw [hS_M ⟨𝔭, h𝔭⟩, ← hM₁_𝔭]
              exact hg_lat z⟩
          · obtain ⟨⟨g, hg_lat⟩⟩ := exists_split_localAdicUnitary_of_selfDual hσ H hn
              hL₀_full (hL₀_sd 𝔭 hnotT) hM_f hM_sd hsplit
            obtain ⟨hg_c, hg_q⟩ := mem_localAdicUnitary_iff.mp g.2
            exact ⟨g.1, hg_c, hg_q, hg_lat⟩
        · obtain ⟨fW, hfW_c, hfW_q, hfW_l⟩ := hN_gen 𝔭
          let ψ : localAdicUnitary HW 𝔭 := ⟨fW, mem_localAdicUnitary_iff.mpr ⟨hfW_c, hfW_q⟩⟩
          let g := extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ
          obtain ⟨hg_c, hg_q⟩ := mem_localAdicUnitary_iff.mp g.2
          let ιR := (orthInclAdic H v₀ 𝔭).restrictScalars (𝔭.adicCompletionIntegers F)
          have hv₀_eq := vecSpanLattice_eq_of_notMem hσ H hv₀ ht_ne hv₀_quad hL₀_int hv₀_L₀ h𝔭
          have hL₀_sup : adicBaseLattice F 𝔭 L₀ =
              adicBaseLattice F 𝔭 B₀ ⊔ (adicBaseLattice F 𝔭 N₀).map ιR := by
            rw [hnotS₀ 𝔭 h𝔭, ← hv₀_eq]
            exact (adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hL₀_int
              hv₀_L₀ h𝔭).2.1
          have hM_sup : adicBaseLattice F 𝔭 M =
              adicBaseLattice F 𝔭 B₀ ⊔ (adicBaseLattice F 𝔭 N).map ιR := by
            rw [hnotS_M 𝔭 h𝔭, hM_base_adic 𝔭]
          have hmap_sup : ∀ (φ : localAdicUnitary HW 𝔭)
              {A B : Submodule (𝔭.adicCompletionIntegers F)
                (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)},
              (∀ y ∈ A, φ.1 y ∈ B) →
              ∀ z ∈ adicBaseLattice F 𝔭 B₀ ⊔ A.map ιR,
                (extendAdicUnitary hσ H v₀ hv₀ 𝔭 φ).1 z ∈
                  adicBaseLattice F 𝔭 B₀ ⊔ B.map ιR := fun φ {A B} hAB z hz ↦ by
            have hv₀_fix : ∀ z₁ ∈ adicBaseLattice F 𝔭 B₀,
                (extendAdicUnitary hσ H v₀ hv₀ 𝔭 φ).1 z₁ ∈ adicBaseLattice F 𝔭 B₀ :=
              fun z₁ hz₁ ↦ by
                change z₁ ∈ Submodule.span (𝔭.adicCompletionIntegers F) _ at hz₁
                induction hz₁ using Submodule.span_induction with
                | mem _ hx =>
                  obtain ⟨x, hxB, rfl⟩ := hx
                  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxB
                  dsimp only
                  rw [← algebraMap_smul E r v₀, extendAdicUnitary_vec, algebraMap_smul E r v₀]
                  exact Submodule.subset_span ⟨r • v₀, hxB, rfl⟩
                | zero =>
                  rw [map_zero]
                  exact Submodule.zero_mem _
                | add _ _ _ _ h₁ h₂ =>
                  rw [map_add]
                  exact Submodule.add_mem _ h₁ h₂
                | smul c _ _ ih =>
                  rw [← algebraMap_smul (𝔭.adicCompletion F) c, LinearEquiv.map_smul,
                    algebraMap_smul]
                  exact Submodule.smul_mem _ c ih
            obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
            obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz₂
            rw [map_add]
            exact Submodule.add_mem _ (Submodule.mem_sup_left (hv₀_fix z₁ hz₁))
              (Submodule.mem_sup_right (Submodule.mem_map.mpr
                ⟨φ.1 y, hAB y hy, (extendAdicUnitary_orthIncl hσ H v₀ hv₀ 𝔭 φ y).symm⟩))
          refine ⟨g.1, hg_c, hg_q, fun z ↦ ?_⟩
          rw [hM_sup, hL₀_sup]
          refine ⟨fun hgz ↦ ?_, hmap_sup ψ (fun y hy ↦ (hfW_l y).mpr hy) z⟩
          have hsym := hmap_sup ψ⁻¹ (fun y hy ↦ by
            have := hfW_l (ψ.1.symm y)
            rw [ψ.1.apply_symm_apply] at this
            exact this.mp hy)
            (g.1 z) hgz
          have hinv : (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ⁻¹).1 (g.1 z) = z := by
            have hcomp : ∀ w, (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ⁻¹).1 (g.1 w) = w := fun w ↦ by
              induction w using TensorProduct.inductionOn with
              | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
              | tmul c x =>
                let a : E := H.form x v₀ / H.form v₀ v₀
                let u : orthComplement H v₀ := ⟨x - a • v₀, by
                  rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H.form_smul_left,
                    div_mul_cancel₀ _ hv₀, sub_self]⟩
                have hx_eq : c ⊗ₜ[F] x =
                    c • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • v₀)) +
                      orthInclAdic H v₀ 𝔭 (c ⊗ₜ[F] u) := by
                  rw [orthInclAdic_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
                    ← TensorProduct.tmul_add]
                  congr 1
                  dsimp [u]
                  abel
                rw [hx_eq, map_add, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
                dsimp only [g]
                rw [extendAdicUnitary_vec, extendAdicUnitary_vec,
                  extendAdicUnitary_orthIncl, extendAdicUnitary_orthIncl]
                change _ + orthInclAdic H v₀ 𝔭 (ψ.1.symm (ψ.1 (c ⊗ₜ[F] u))) = _
                rw [ψ.1.symm_apply_apply]
            exact hcomp z
          rwa [hinv] at hsym
      have hgen_M : InSameCMHermitianGenus H L M := hL₀_gen.trans hgen_L₀
      refine ⟨hgen_M, hv₀_M, ?_⟩
      obtain ⟨_, hnotS_pr⟩ :=
        globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen_M hv₀_M
      rw [eq_iff_forall_adicBaseLattice_eq (F := F) (E := E)]
      intro 𝔭
      by_cases h𝔭 : 𝔭 ∈ S
      · rw [globalOrthProj_adic_tPrime hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M hgen_M hv₀_M
          h𝔭, hS_M ⟨𝔭, h𝔭⟩]
        exact (Λ ⟨𝔭, h𝔭⟩).2.2.2.2.2.2
      · rw [hnotS_pr 𝔭 h𝔭]
        have hM_int := ((isQuasiUnimodular_def H T M).mp
          (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen_M)).1
        obtain ⟨hcM, _, _, _, _⟩ :=
          adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM_int hv₀_M h𝔭
        rw [← hcM, hnotS_M 𝔭 h𝔭, hM_base_adic 𝔭]
        ext y
        rw [Submodule.mem_comap]
        refine ⟨fun hy ↦ ?_, fun hy ↦ Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)⟩
        obtain ⟨z₁, hz₁, z₂, hz₂, heq⟩ := Submodule.mem_sup.mp hy
        obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.mp hz₂
        have hpr0 : ∀ z ∈ adicBaseLattice F 𝔭 B₀, orthProjAdic H v₀ hv₀ 𝔭 z = 0 :=
          fun z hz ↦ by
            change z ∈ Submodule.span (𝔭.adicCompletionIntegers F) _ at hz
            induction hz using Submodule.span_induction with
            | mem _ hx =>
              obtain ⟨x, hxB, rfl⟩ := hx
              obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxB
              dsimp only
              rw [← algebraMap_smul E r v₀]
              exact orthProjAdic_vec H v₀ hv₀ 𝔭 _
            | zero => exact map_zero _
            | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
            | smul c _ _ ih =>
              rw [← algebraMap_smul (𝔭.adicCompletion F) c, LinearMap.map_smul, ih, smul_zero]
        have hpr_eq := congrArg (orthProjAdic H v₀ hv₀ 𝔭) heq
        change orthProjAdic H v₀ hv₀ 𝔭 (z₁ + orthInclAdic H v₀ 𝔭 y₀) =
          orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 y) at hpr_eq
        rw [map_add, hpr0 z₁ hz₁, zero_add, orthProjAdic_comp_orthInclAdic,
          orthProjAdic_comp_orthInclAdic] at hpr_eq
        exact hpr_eq ▸ hy₀
  let fwd : GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N → FibProd :=
    fun M 𝔭 ↦
      ⟨adicBaseLattice F 𝔭.1 M.1, by
        obtain ⟨hgen_M, hv₀_M, hpr_M⟩ := M.2
        have hM_f := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen_M
        have hM_q := isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen_M
        obtain ⟨hsp, hfin⟩ := adicBaseLattice_span_and_finite 𝔭.1 hM_f
        refine ⟨fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭.1 M.1 r hz, hsp, hfin, ?_,
          Submodule.subset_span ⟨v₀, hv₀_M, rfl⟩, ?_⟩
        · rw [← adicBaseLattice_cmHermitianDual_eq H hM_f 𝔭.1]
          exact ((isQuasiUnimodular_def H T M.1).mp hM_q).2.1 𝔭.1
            (tPrime_unramified_odd_notMem_T ht_ne ht_mod 𝔭.2).2.2.2
        · rw [← globalOrthProj_adic_tPrime hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M.1
            hgen_M hv₀_M 𝔭.2, hpr_M]⟩
  let bwd : FibProd → GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N :=
    fun Λ ↦ ⟨(hex_inv Λ).choose,
      hmem_fib Λ (hex_inv Λ).choose_spec.1 (hex_inv Λ).choose_spec.2.1 (hex_inv Λ).choose_spec.2.2⟩
  let eqv : GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad N ≃ FibProd :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun M ↦ Subtype.ext <| by
        obtain ⟨hgen_M, hv₀_M, hpr_M⟩ := M.2
        rw [eq_iff_forall_adicBaseLattice_eq (F := F) (E := E)]
        intro 𝔭
        by_cases h𝔭 : 𝔭 ∈ S
        · exact (hex_inv (fwd M)).choose_spec.2.1 ⟨𝔭, h𝔭⟩
        · rw [(hex_inv (fwd M)).choose_spec.2.2 𝔭 h𝔭, hM_base_adic 𝔭,
            ← vecSpanLattice_eq_of_notMem hσ H hv₀ ht_ne hv₀_quad hL₀_int hv₀_L₀ h𝔭]
          obtain ⟨_, hnotS_pr⟩ :=
            globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M.1 hgen_M hv₀_M
          have hMW_eq : adicBaseLattice F 𝔭 N = adicBaseLattice F 𝔭
              (M.1.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))) :=
            (congrArg (adicBaseLattice F 𝔭) hpr_M.symm).trans (hnotS_pr 𝔭 h𝔭)
          have hM_int := ((isQuasiUnimodular_def H T M.1).mp
            (isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen_M)).1
          conv_lhs => rw [hMW_eq]
          exact ((adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM_int hv₀_M
            h𝔭).2.1).symm
      right_inv := fun Λ ↦ funext fun 𝔭 ↦ Subtype.ext ((hex_inv Λ).choose_spec.2.1 𝔭) }
  have hfin_each : ∀ 𝔭 : S,
      Finite (LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod 𝔭.2 (adicBaseLattice F 𝔭.1 N)) :=
    fun 𝔭 ↦ (natCard_localTPrimeFiber_eq hσ H hn2 hn hv₀ ht_ne ht_mod hv₀_quad hN_full
      hN_qsd 𝔭.2).1
  have : Finite FibProd := Pi.finite
  refine ⟨Finite.of_equiv FibProd eqv.symm, (Nat.card_congr eqv).trans ?_⟩
  let : ∀ 𝔭 : S,
      Fintype (LocalTPrimeFiber hσ H v₀ hv₀ ht_ne ht_mod 𝔭.2 (adicBaseLattice F 𝔭.1 N)) :=
    fun 𝔭 ↦ Fintype.ofFinite _
  rw [Nat.card_pi, ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦
    (natCard_localTPrimeFiber_eq hσ H hn2 hn hv₀ ht_ne ht_mod hv₀_quad hN_full hN_qsd 𝔭.2).2

end GlobalOrthProjection

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GlobalFiberMass
