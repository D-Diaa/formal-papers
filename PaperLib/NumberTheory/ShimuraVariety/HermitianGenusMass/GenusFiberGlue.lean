/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitFiberLattices
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction

/-!
# Split Semilocal Isotropic Pairings, Unitary Transitivity, and Norm-`t` Realization

Building on `SplitFiberLattices` and following Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465),
Shimura (CBMS **93**, 1997, §17), and Gan–Hanke–Yu (*Publ. Math. IHÉS* **93** (2001), 149–196),
this module establishes the split isotropic projectors `(splitProjFst, splitProjSnd, splitB)`, split
dual biduality (`splitDual_basis_and_bidual`), split unitary transitivity
(`exists_split_localAdicUnitary_of_selfDual`), and local norm-`t` realization
(`exists_split_localAdicUnitary_vec`) (`0` megatheorems).

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters SplitFiberLattices
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices LocalWittTransporters SplitFiberLattices

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusFiberGlue
/-! ### 2. Split Semilocal Isotropic Decomposition, Transitivity, and Split Fibers -/

section SplitSemilocalLattice

/-- Existence of two distinct primes of `𝓞 E` above a split prime `𝔭` of `𝓞 F`. -/
theorem split_two_places {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (_hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    ∃ p : HeightOneSpectrum (𝓞 E) × HeightOneSpectrum (𝓞 E),
      ∃ (h₁ : p.1.asIdeal.LiesOver 𝔭.asIdeal) (h₂ : p.2.asIdeal.LiesOver 𝔭.asIdeal),
        p.1 ≠ p.2 ∧
        (∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal},
          w = ⟨p.1, h₁⟩ ∨ w = ⟨p.2, h₂⟩) ∧
        have _ : p.1.asIdeal.LiesOver 𝔭.asIdeal := h₁
        have _ : p.2.asIdeal.LiesOver 𝔭.asIdeal := h₂
        Function.Bijective
          (algebraMap (𝔭.adicCompletionIntegers F) (p.1.adicCompletionIntegers E)) ∧
        Function.Bijective
          (algebraMap (𝔭.adicCompletionIntegers F) (p.2.adicCompletionIntegers E)) ∧
        Function.Surjective (algebraMap (𝔭.adicCompletion F) (p.1.adicCompletion E)) ∧
        Function.Surjective (algebraMap (𝔭.adicCompletion F) (p.2.adicCompletion E)) := by
  obtain ⟨P₁, P₂, hP_ne, hfin_eq⟩ :=
    Finset.card_eq_two.mp ((isSplitPrime_def F E 𝔭).mp hsplit).2
  have hP₁_mem : P₁ ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [hfin_eq]
    simp
  have hP₂_mem : P₂ ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [hfin_eq]
    simp
  obtain ⟨hP₁_pr, hP₁_ov⟩ := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP₁_mem
  obtain ⟨hP₂_pr, hP₂_ov⟩ := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP₂_mem
  have hne_bot : ∀ (P : Ideal (𝓞 E)), P.LiesOver 𝔭.asIdeal → P ≠ ⊥ := fun P hov h0 ↦
    𝔭.ne_bot (by have h := (Ideal.liesOver_iff P 𝔭.asIdeal).mp hov
                 rwa [h0, Ideal.under_bot] at h)
  let Q₁ : HeightOneSpectrum (𝓞 E) := ⟨P₁, hP₁_pr, hne_bot P₁ hP₁_ov⟩
  let Q₂ : HeightOneSpectrum (𝓞 E) := ⟨P₂, hP₂_pr, hne_bot P₂ hP₂_ov⟩
  have hQ_ne : Q₁ ≠ Q₂ := fun h ↦ hP_ne (congrArg HeightOneSpectrum.asIdeal h)
  have hall_w : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal},
      w = ⟨Q₁, hP₁_ov⟩ ∨ w = ⟨Q₂, hP₂_ov⟩ := fun w ↦ by
    have hm : w.1.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
      (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨w.1.isPrime, w.2⟩
    rw [hfin_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact Or.inl (Subtype.ext (HeightOneSpectrum.ext h1))
    · exact Or.inr (Subtype.ext (HeightOneSpectrum.ext (Finset.mem_singleton.mp h2)))
  classical
  let _ : Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} :=
    Fintype.ofFinite _
  have hsum := 𝔭.sum_finrank_adicCompletion_of_finite (K := F) (B := 𝓞 E) (L := E)
  have huniv_w : (Finset.univ :
      Finset {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal}) =
      {⟨Q₁, hP₁_ov⟩, ⟨Q₂, hP₂_ov⟩} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall_w w
  have hw_ne : (⟨Q₁, hP₁_ov⟩ :
      {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal}) ≠ ⟨Q₂, hP₂_ov⟩ :=
    fun h ↦ hQ_ne (congrArg Subtype.val h)
  have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal := hP₁_ov
  have _ : Q₂.asIdeal.LiesOver 𝔭.asIdeal := hP₂_ov
  rw [huniv_w, Finset.sum_pair hw_ne, Algebra.IsQuadraticExtension.finrank_eq_two F E] at hsum
  dsimp only at hsum
  have hd1_pos : 0 < Module.finrank (𝔭.adicCompletion F) (Q₁.adicCompletion E) := Module.finrank_pos
  have hd2_pos : 0 < Module.finrank (𝔭.adicCompletion F) (Q₂.adicCompletion E) := Module.finrank_pos
  have hd1 : Module.finrank (𝔭.adicCompletion F) (Q₁.adicCompletion E) = 1 := by omega
  have hd2 : Module.finrank (𝔭.adicCompletion F) (Q₂.adicCompletion E) = 1 := by omega
  have hbij_int : ∀ (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal],
      Module.finrank (𝔭.adicCompletion F) (Q.adicCompletion E) = 1 →
      Function.Bijective
        (algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E)) ∧
      Function.Surjective (algebraMap (𝔭.adicCompletion F) (Q.adicCompletion E)) := by
    intro Q _ hdQ
    let K₀ := 𝔭.adicCompletion F
    let K₁ := Q.adicCompletion E
    have : FiniteDimensional K₀ K₁ :=
      Module.finite_of_finrank_pos (by rw [hdQ]
                                       exact Nat.one_pos)
    have hdimK : Module.finrank K₀ K₀ = Module.finrank K₀ K₁ := by rw [Module.finrank_self, hdQ]
    have hinjK : Function.Injective (Algebra.linearMap K₀ K₁) := (algebraMap K₀ K₁).injective
    have hsurjK : Function.Surjective (Algebra.linearMap K₀ K₁) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimK).mp hinjK
    refine ⟨⟨fun a b hab ↦ Subtype.ext <| (algebraMap K₀ K₁).injective <| by
      have hc := congrArg (fun x : Q.adicCompletionIntegers E ↦ (x : K₁)) hab
      simpa only [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
        HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] using hc, fun y ↦ ?_⟩,
      hsurjK⟩
    obtain ⟨c, hc⟩ := hsurjK y.1
    have hc_mem : c ∈ 𝔭.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hy_val : Valued.v (y : K₁) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp y.2
      have hval_ext : Valued.v (algebraMap K₀ K₁ c) = Valued.v c := by
        rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
          HeightOneSpectrum.valued_adicCompletionExtension,
          Ideal.ramificationIdx'_eq_ramificationIdx 𝔭.asIdeal Q.asIdeal 𝔭.ne_bot,
          (split_ramification_and_inertiaDeg hsplit Q.asIdeal).1, pow_one]
      have hc_eq : algebraMap K₀ K₁ c = y.1 := hc
      rwa [← hval_ext, hc_eq]
    refine ⟨⟨c, hc_mem⟩, Subtype.ext ?_⟩
    change (algebraMap _ (Q.adicCompletionIntegers E)
      (⟨c, hc_mem⟩ : 𝔭.adicCompletionIntegers F) : K₁) = y.1
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension,
      ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact hc
  exact ⟨(Q₁, Q₂), hP₁_ov, hP₂_ov, hQ_ne, hall_w, (hbij_int Q₁ hd1).1, (hbij_int Q₂ hd2).1,
    (hbij_int Q₁ hd1).2, (hbij_int Q₂ hd2).2⟩

/-- First integral semilocal idempotent lift in `R_𝔭 ⊗[𝓞 F] 𝓞 E` at a split prime `𝔭`. -/
@[expose]
def splitXiFst {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] 𝓞 E := by
  classical
  let p := (split_two_places hσ hsplit).choose
  let h₁ := (split_two_places hσ hsplit).choose_spec.choose
  exact (𝔭.adicCompletionIntegersSemilocalEquiv F (𝓞 E) E).symm (Pi.single ⟨p.1, h₁⟩ 1)

/-- Second integral semilocal idempotent lift in `R_𝔭 ⊗[𝓞 F] 𝓞 E` at a split prime `𝔭`. -/
@[expose]
def splitXiSnd {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] 𝓞 E := by
  classical
  let p := (split_two_places hσ hsplit).choose
  let h₂ := (split_two_places hσ hsplit).choose_spec.choose_spec.choose
  exact (𝔭.adicCompletionIntegersSemilocalEquiv F (𝓞 E) E).symm (Pi.single ⟨p.2, h₂⟩ 1)

/-- First rational semilocal idempotent in `F_𝔭 ⊗[F] E` at a split prime `𝔭`. -/
@[expose]
def splitIdempFst {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) : 𝔭.adicCompletion F ⊗[F] E :=
  𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E (splitXiFst hσ hsplit)

/-- Second rational semilocal idempotent in `F_𝔭 ⊗[F] E` at a split prime `𝔭`. -/
@[expose]
def splitIdempSnd {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) : 𝔭.adicCompletion F ⊗[F] E :=
  𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E (splitXiSnd hσ hsplit)

private theorem split_idempotents_props {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    let K₀ := 𝔭.adicCompletion F
    let R₀ := 𝔭.adicCompletionIntegers F
    let e₁ := splitIdempFst hσ hsplit
    let e₂ := splitIdempSnd hσ hsplit
    (e₁ = 𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E (splitXiFst hσ hsplit) ∧
      e₂ = 𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E (splitXiSnd hσ hsplit)) ∧
    (e₁ + e₂ = 1 ∧ e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0) ∧
    ((∀ c : K₀, c • e₁ = 0 → c = 0) ∧ (∀ c : K₀, c • e₂ = 0 → c = 0)) ∧
    ((∀ r : 𝓞 E, ∃ c₁ c₂ : R₀,
      (1 : K₀) ⊗ₜ[F] algebraMap (𝓞 E) E r = (c₁ : K₀) • e₁ + (c₂ : K₀) • e₂) ∧
      (∀ a : E, ∃ k₁ k₂ : K₀, (1 : K₀) ⊗ₜ[F] a = k₁ • e₁ + k₂ • e₂)) ∧
    (∃ δ₀ : E, ∃ kδ : K₀, σ δ₀ = -δ₀ ∧ kδ ≠ 0 ∧ (1 : K₀) ⊗ₜ[F] δ₀ = kδ • e₁ - kδ • e₂) := by
  intro K₀ R₀ e₁ e₂
  classical
  let p := (split_two_places hσ hsplit).choose
  let h₁ := (split_two_places hσ hsplit).choose_spec.choose
  let h₂ := (split_two_places hσ hsplit).choose_spec.choose_spec.choose
  obtain ⟨hp_ne, hall_w, hbij₁, hbij₂, hsurj₁, hsurj₂⟩ :=
    (split_two_places hσ hsplit).choose_spec.choose_spec.choose_spec
  have _ : p.1.asIdeal.LiesOver 𝔭.asIdeal := h₁
  have _ : p.2.asIdeal.LiesOver 𝔭.asIdeal := h₂
  let w₁ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} := ⟨p.1, h₁⟩
  let w₂ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} := ⟨p.2, h₂⟩
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hp_ne (congrArg Subtype.val h)
  let Φ := 𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E
  have hΦ₁ : Φ e₁ = Pi.single w₁ 1 := funext fun w ↦ by
    have hc := congrFun ((𝔭.adicCompletionIntegersSemilocalEquiv_fieldCompatibility (K := F) (B := 𝓞
      E) (L := E)) (splitXiFst hσ hsplit)) w
    dsimp only [e₁, splitIdempFst, splitXiFst] at hc ⊢
    rw [AlgEquiv.apply_symm_apply] at hc
    rw [hc]
    dsimp only [w₁, p, h₁]
    by_cases hw : w = ⟨(split_two_places hσ hsplit).choose.1,
        (split_two_places hσ hsplit).choose_spec.choose⟩
    · subst hw
      simp only [Pi.single_eq_same, OneMemClass.coe_one]
    · simp only [Pi.single_eq_of_ne hw, ZeroMemClass.coe_zero]
  have hΦ₂ : Φ e₂ = Pi.single w₂ 1 := funext fun w ↦ by
    have hc := congrFun ((𝔭.adicCompletionIntegersSemilocalEquiv_fieldCompatibility (K := F) (B := 𝓞
      E) (L := E)) (splitXiSnd hσ hsplit)) w
    dsimp only [e₂, splitIdempSnd, splitXiSnd] at hc ⊢
    rw [AlgEquiv.apply_symm_apply] at hc
    rw [hc]
    dsimp only [w₂, p, h₂]
    by_cases hw : w = ⟨(split_two_places hσ hsplit).choose.2,
        (split_two_places hσ hsplit).choose_spec.choose_spec.choose⟩
    · subst hw
      simp only [Pi.single_eq_same, OneMemClass.coe_one]
    · simp only [Pi.single_eq_of_ne hw, ZeroMemClass.coe_zero]
  have hw_all : ∀ w, w = w₁ ∨ w = w₂ := hall_w
  have hsum1 : e₁ + e₂ = 1 := Φ.injective <| by
    rw [map_add, map_one, hΦ₁, hΦ₂]
    funext w
    rcases hw_all w with rfl | rfl
    · simp only [Pi.add_apply, Pi.one_apply, Pi.single_eq_same, Pi.single_eq_of_ne hw_ne, add_zero]
    · simp only [Pi.add_apply, Pi.one_apply, Pi.single_eq_same, Pi.single_eq_of_ne hw_ne.symm,
        zero_add]
  have he11 : e₁ * e₁ = e₁ := Φ.injective <| by
    rw [map_mul, hΦ₁]
    funext w
    by_cases hw : w = w₁
    · subst hw
      simp only [Pi.mul_apply, Pi.single_eq_same, mul_one]
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hw, mul_zero]
  have he22 : e₂ * e₂ = e₂ := Φ.injective <| by
    rw [map_mul, hΦ₂]
    funext w
    by_cases hw : w = w₂
    · subst hw
      simp only [Pi.mul_apply, Pi.single_eq_same, mul_one]
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hw, mul_zero]
  have he12 : e₁ * e₂ = 0 := Φ.injective <| by
    rw [map_mul, map_zero, hΦ₁, hΦ₂]
    funext w
    rcases hw_all w with rfl | rfl
    · simp only [Pi.mul_apply, Pi.zero_apply, Pi.single_eq_of_ne hw_ne, mul_zero]
    · simp only [Pi.mul_apply, Pi.zero_apply, Pi.single_eq_of_ne hw_ne.symm, zero_mul]
  have he21 : e₂ * e₁ = 0 := by rw [mul_comm, he12]
  have hce₁ : ∀ c : K₀, c • e₁ = 0 → c = 0 := fun c hc ↦ by
    have h0 := congrFun (congrArg Φ hc) w₁
    rw [map_smul Φ, hΦ₁, map_zero, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same,
      Algebra.smul_def, mul_one] at h0
    exact (algebraMap K₀ (p.1.adicCompletion E)).injective (h0.trans (map_zero _).symm)
  have hce₂ : ∀ c : K₀, c • e₂ = 0 → c = 0 := fun c hc ↦ by
    have h0 := congrFun (congrArg Φ hc) w₂
    rw [map_smul Φ, hΦ₂, map_zero, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same,
      Algebra.smul_def, mul_one] at h0
    exact (algebraMap K₀ (p.2.adicCompletion E)).injective (h0.trans (map_zero _).symm)
  have hr_decomp : ∀ r : 𝓞 E, ∃ c₁ c₂ : R₀,
      (1 : K₀) ⊗ₜ[F] algebraMap (𝓞 E) E r = (c₁ : K₀) • e₁ + (c₂ : K₀) • e₂ := fun r ↦ by
    obtain ⟨c₁, hc₁⟩ := hbij₁.2 (algebraMap (𝓞 E) (p.1.adicCompletionIntegers E) r)
    obtain ⟨c₂, hc₂⟩ := hbij₂.2 (algebraMap (𝓞 E) (p.2.adicCompletionIntegers E) r)
    refine ⟨c₁, c₂, Φ.injective ?_⟩
    rw [map_add, map_smul Φ, map_smul Φ, hΦ₁, hΦ₂]
    dsimp only [Φ]
    funext w
    rcases hw_all w with rfl | rfl
    · rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, Pi.add_apply,
      Pi.smul_apply,
        Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hw_ne, smul_zero, add_zero,
        Algebra.smul_def, mul_one]
      change algebraMap E (p.1.adicCompletion E) (algebraMap (𝓞 E) E r) =
        algebraMap K₀ (p.1.adicCompletion E) (c₁ : K₀)
      rw [HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
        ← HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        ← HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra, hc₁]
      rfl
    · rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, Pi.add_apply,
      Pi.smul_apply,
        Pi.smul_apply, Pi.single_eq_of_ne hw_ne.symm, Pi.single_eq_same, smul_zero, zero_add,
        Algebra.smul_def, mul_one]
      change algebraMap E (p.2.adicCompletion E) (algebraMap (𝓞 E) E r) =
        algebraMap K₀ (p.2.adicCompletion E) (c₂ : K₀)
      rw [HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
        ← HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        ← HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra, hc₂]
      rfl
  have ha_decomp : ∀ a : E, ∃ k₁ k₂ : K₀, (1 : K₀) ⊗ₜ[F] a = k₁ • e₁ + k₂ • e₂ := fun a ↦ by
    obtain ⟨k₁, hk₁⟩ := hsurj₁ (algebraMap E (p.1.adicCompletion E) a)
    obtain ⟨k₂, hk₂⟩ := hsurj₂ (algebraMap E (p.2.adicCompletion E) a)
    refine ⟨k₁, k₂, Φ.injective ?_⟩
    rw [map_add, map_smul Φ, map_smul Φ, hΦ₁, hΦ₂]
    dsimp only [Φ]
    funext w
    rcases hw_all w with rfl | rfl
    · rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, Pi.add_apply,
      Pi.smul_apply,
        Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hw_ne, smul_zero, add_zero,
        Algebra.smul_def, mul_one]
      exact hk₁.symm
    · rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, Pi.add_apply,
      Pi.smul_apply,
        Pi.smul_apply, Pi.single_eq_of_ne hw_ne.symm, Pi.single_eq_same, smul_zero, zero_add,
        Algebra.smul_def, mul_one]
      exact hk₂.symm
  have hθ_ex : ∃ θ : E, σ θ ≠ θ := by
    by_contra! hall
    exact hσ (AlgEquiv.ext hall)
  obtain ⟨θ, hθ⟩ := hθ_ex
  let δ₀ : E := θ - σ θ
  have hδ_ne : δ₀ ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hσδ : σ δ₀ = -δ₀ := by
    dsimp [δ₀]
    rw [map_sub, cmInvolutive_of_ne_one hσ θ, neg_sub]
  have hσδ_sq : σ (δ₀ ^ 2) = δ₀ ^ 2 := by rw [map_pow, hσδ, neg_sq]
  let d : F := toBaseOfFixed hσ hσδ_sq
  have hd_alg : algebraMap F E d = δ₀ ^ 2 := algebraMap_toBaseOfFixed hσ hσδ_sq
  have hd_ne : d ≠ 0 := fun h0 ↦ pow_ne_zero 2 hδ_ne (by rw [← hd_alg, h0, map_zero])
  have hdK_ne : algebraMap F K₀ d ≠ 0 := (map_ne_zero (algebraMap F K₀)).mpr hd_ne
  obtain ⟨k₁, k₂, hkδ⟩ := ha_decomp δ₀
  have hsq_eq : (k₁ ^ 2) • e₁ + (k₂ ^ 2) • e₂ =
      (algebraMap F K₀ d) • e₁ + (algebraMap F K₀ d) • e₂ := by
    have lhs_sq : ((1 : K₀) ⊗ₜ[F] δ₀) * ((1 : K₀) ⊗ₜ[F] δ₀) =
        (algebraMap F K₀ d) • e₁ + (algebraMap F K₀ d) • e₂ := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← sq, ← hd_alg,
        Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
        ← IsScalarTower.algebraMap_smul K₀ d (1 : K₀), ← TensorProduct.smul_tmul',
        ← Algebra.TensorProduct.one_def, ← hsum1, smul_add]
    rw [← lhs_sq, hkδ, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, he11, he12, he21, he22, smul_zero, smul_zero,
      add_zero, zero_add, ← sq, ← sq]
  have hk₁_sq : k₁ ^ 2 = algebraMap F K₀ d := by
    have hm := congrArg (· * e₁) hsq_eq
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      he11, he21, smul_zero, smul_zero, add_zero, add_zero] at hm
    exact sub_eq_zero.mp (hce₁ _ (by rw [sub_smul, hm, sub_self]))
  have hk₂_sq : k₂ ^ 2 = algebraMap F K₀ d := by
    have hm := congrArg (· * e₂) hsq_eq
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      he12, he22, smul_zero, smul_zero, zero_add, zero_add] at hm
    exact sub_eq_zero.mp (hce₂ _ (by rw [sub_smul, hm, sub_self]))
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ hdK_ne (by rw [← hk₁_sq, h0, zero_pow two_ne_zero])
  have hk_ne : k₁ ≠ k₂ := fun heq ↦ by
    subst heq
    have h1 : (1 : K₀) ⊗ₜ[F] δ₀ = k₁ ⊗ₜ[F] (1 : E) := by
      rw [hkδ, ← smul_add, hsum1, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    let σK : (K₀ ⊗[F] E) →ₐ[K₀] (K₀ ⊗[F] E) :=
      Algebra.TensorProduct.map (AlgHom.id K₀ K₀) σ.toAlgHom
    have hσK_eq := congrArg σK h1
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, show σ.toAlgHom δ₀ = σ δ₀ from rfl,
      hσδ, TensorProduct.tmul_neg, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      h1] at hσK_eq
    have h2 : ((2 : K₀) * k₁) • e₁ = 0 := by
      have hsum0 : (k₁ + k₁) ⊗ₜ[F] (1 : E) = 0 := by
        rw [TensorProduct.add_tmul]
        exact add_eq_zero_iff_eq_neg.mpr hσK_eq.symm
      have hm := congrArg (· * e₁) hsum0
      rw [zero_mul,
        show (k₁ + k₁) ⊗ₜ[F] (1 : E) = (k₁ + k₁) • ((1 : K₀) ⊗ₜ[F] (1 : E)) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul, ← two_mul] at hm
      exact hm
    exact mul_ne_zero two_ne_zero hk₁_ne (hce₁ _ h2)
  have hk₂_neg : k₂ = -k₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk₂_sq.trans hk₁_sq.symm) with h | h
    · exact False.elim (hk_ne h.symm)
    · exact h
  refine ⟨⟨rfl, rfl⟩, ⟨hsum1, he11, he22, he12, he21⟩, ⟨hce₁, hce₂⟩, ⟨hr_decomp, ha_decomp⟩,
    ⟨δ₀, k₁, hσδ, hk₁_ne, ?_⟩⟩
  rw [hkδ, hk₂_neg, neg_smul, sub_eq_add_neg]

end SplitSemilocalLattice


/-! ### 1. Split Semilocal Projectors, Isotropic Pairings, and Unitary Transitivity -/

section SplitUnitaryTransitivity

/-- Action of `(F_𝔭 ⊗[F] E)` on `F_𝔭 ⊗[F] U` by `F_𝔭`-linear endomorphisms. -/
@[expose]
def etaleEnd {F E : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    (U : Type*) [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭.adicCompletion F ⊗[F] E) →ₐ[𝔭.adicCompletion F]
      Module.End (𝔭.adicCompletion F) (𝔭.adicCompletion F ⊗[F] U) :=
  let K₀ := 𝔭.adicCompletion F
  let actEK₀ : E →ₐ[F] Module.End K₀ (K₀ ⊗[F] U) :=
    { toFun := fun a ↦ ((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀
      map_one' := LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun c u ↦ by
        dsimp only [LinearMap.coe_restrictScalars]
        rw [LinearMap.baseChange_tmul]
        change c ⊗ₜ[F] ((1 : E) • u) = c ⊗ₜ[F] u
        rw [one_smul]
      map_mul' := fun a b ↦ LinearMap.restrictScalars_injective F <|
        TensorProduct.ext' fun c u ↦ by
          change (((LinearMap.lsmul E U (a * b)).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u) =
            (((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀)
              ((((LinearMap.lsmul E U b).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u))
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change c ⊗ₜ[F] ((a * b) • u) = c ⊗ₜ[F] (a • (b • u))
          rw [mul_smul]
      map_zero' := LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun c u ↦ by
        dsimp only [LinearMap.coe_restrictScalars]
        rw [LinearMap.baseChange_tmul]
        change c ⊗ₜ[F] ((0 : E) • u) = 0
        rw [zero_smul, TensorProduct.tmul_zero]
      map_add' := fun a b ↦ LinearMap.restrictScalars_injective F <|
        TensorProduct.ext' fun c u ↦ by
          change (((LinearMap.lsmul E U (a + b)).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u) =
            (((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u) +
              (((LinearMap.lsmul E U b).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u)
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change c ⊗ₜ[F] ((a + b) • u) = c ⊗ₜ[F] (a • u) + c ⊗ₜ[F] (b • u)
          rw [add_smul, TensorProduct.tmul_add]
      commutes' := fun f ↦ LinearMap.restrictScalars_injective F <|
        TensorProduct.ext' fun c u ↦ by
          dsimp only [LinearMap.coe_restrictScalars]
          rw [LinearMap.baseChange_tmul]
          change c ⊗ₜ[F] (algebraMap F E f • u) =
            ((algebraMap F (Module.End K₀ (K₀ ⊗[F] U))) f) (c ⊗ₜ[F] u)
          rw [IsScalarTower.algebraMap_smul E f u, ← TensorProduct.smul_tmul,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
          change (f • c) ⊗ₜ[F] u = f • (c ⊗ₜ[F] u)
          rw [TensorProduct.smul_tmul'] }
  Algebra.TensorProduct.lift (Algebra.ofId K₀ (Module.End K₀ (K₀ ⊗[F] U))) actEK₀
    (fun c _ ↦ Algebra.commutes c _)

private theorem etaleEnd_tmul {F E : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    (U : Type*) [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (c : 𝔭.adicCompletion F) (a : E) :
    etaleEnd U 𝔭 (c ⊗ₜ[F] a) =
      c • (((LinearMap.lsmul E U a).restrictScalars F).baseChange (𝔭.adicCompletion F)) :=
  (show etaleEnd U 𝔭 (c ⊗ₜ[F] a) =
      algebraMap (𝔭.adicCompletion F)
          (Module.End (𝔭.adicCompletion F) (𝔭.adicCompletion F ⊗[F] U)) c *
        (((LinearMap.lsmul E U a).restrictScalars F).baseChange (𝔭.adicCompletion F)) from
    rfl).trans (Algebra.smul_def c _).symm

/-- First canonical semilocal idempotent projector `P₁` on `F_𝔭 ⊗[F] U` at a split prime `𝔭`. -/
@[expose]
def splitProjFst {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (U : Type*)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    (𝔭.adicCompletion F ⊗[F] U) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] U) :=
  etaleEnd U 𝔭 (splitIdempFst hσ hsplit)

/-- Second canonical semilocal idempotent projector `P₂` on `F_𝔭 ⊗[F] U` at a split prime `𝔭`. -/
@[expose]
def splitProjSnd {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (U : Type*)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    (𝔭.adicCompletion F ⊗[F] U) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] U) :=
  etaleEnd U 𝔭 (splitIdempSnd hσ hsplit)

/-- Completeness, orthogonal idempotence, and `E` / `𝓞 E`-eigenvalue expansion for
`splitProjFst` and `splitProjSnd`. -/
theorem splitProj_algebra_props {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    let K₀ := 𝔭.adicCompletion F
    let R₀ := 𝔭.adicCompletionIntegers F
    let P₁ := splitProjFst hσ U hsplit
    let P₂ := splitProjSnd hσ U hsplit
    (∀ z : K₀ ⊗[F] U, P₁ z + P₂ z = z) ∧
    (∀ z : K₀ ⊗[F] U, P₁ (P₁ z) = P₁ z ∧ P₂ (P₂ z) = P₂ z ∧ P₁ (P₂ z) = 0 ∧ P₂ (P₁ z) = 0) ∧
    (∀ a : E, ∃ k₁ k₂ : K₀, ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) z = k₁ • P₁ z + k₂ • P₂ z) ∧
    (∀ r : 𝓞 E, ∃ c₁ c₂ : R₀, ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀) z =
        (c₁ : K₀) • P₁ z + (c₂ : K₀) • P₂ z) := by
  intro K₀ R₀ P₁ P₂
  obtain ⟨_, ⟨hsum1, he11, he22, he12, he21⟩, _, ⟨hr_dec, ha_dec⟩, _⟩ :=
    split_idempotents_props hσ hsplit
  have het_1a : ∀ a : E, etaleEnd U 𝔭 ((1 : K₀) ⊗ₜ[F] a) =
      ((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀ := fun a ↦ by
    rw [etaleEnd_tmul, one_smul]
  have hp_sum : ∀ z : K₀ ⊗[F] U, P₁ z + P₂ z = z := fun z ↦ by
    change (etaleEnd U 𝔭 (splitIdempFst hσ hsplit) + etaleEnd U 𝔭 (splitIdempSnd hσ hsplit)) z = z
    rw [← map_add, hsum1, map_one]
    rfl
  have hp_idem : ∀ z : K₀ ⊗[F] U,
      P₁ (P₁ z) = P₁ z ∧ P₂ (P₂ z) = P₂ z ∧ P₁ (P₂ z) = 0 ∧ P₂ (P₁ z) = 0 := fun z ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (etaleEnd U 𝔭 _ * etaleEnd U 𝔭 _) z = P₁ z
      rw [← map_mul, he11]
      rfl
    · change (etaleEnd U 𝔭 _ * etaleEnd U 𝔭 _) z = P₂ z
      rw [← map_mul, he22]
      rfl
    · change (etaleEnd U 𝔭 _ * etaleEnd U 𝔭 _) z = 0
      rw [← map_mul, he12, map_zero]
      rfl
    · change (etaleEnd U 𝔭 _ * etaleEnd U 𝔭 _) z = 0
      rw [← map_mul, he21, map_zero]
      rfl
  have ha_act : ∀ a : E, ∃ k₁ k₂ : K₀, ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) z = k₁ • P₁ z + k₂ • P₂ z :=
    fun a ↦ by
      obtain ⟨k₁, k₂, hk⟩ := ha_dec a
      refine ⟨k₁, k₂, fun z ↦ ?_⟩
      rw [← het_1a a, hk, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower]
      rfl
  have hr_act : ∀ r : 𝓞 E, ∃ c₁ c₂ : R₀, ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀) z =
        (c₁ : K₀) • P₁ z + (c₂ : K₀) • P₂ z := fun r ↦ by
    obtain ⟨c₁, c₂, hc⟩ := hr_dec r
    refine ⟨c₁, c₂, fun z ↦ ?_⟩
    rw [← het_1a, hc, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower]
    rfl
  exact ⟨hp_sum, hp_idem, ha_act, hr_act⟩

/-- Direct-sum decomposition of `𝓞 E`-stable `R_𝔭`-submodules along `splitProjFst` and
`splitProjSnd`. -/
theorem splitProj_lattice_props {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    let K₀ := 𝔭.adicCompletion F
    let R₀ := 𝔭.adicCompletionIntegers F
    let P₁ := splitProjFst hσ U hsplit
    let P₂ := splitProjSnd hσ U hsplit
    let U₁ := LinearMap.range P₁
    let U₂ := LinearMap.range P₂
    (∀ (Λ : Submodule R₀ (K₀ ⊗[F] U)),
      (∀ (r : 𝓞 E) (z : K₀ ⊗[F] U), z ∈ Λ →
        (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀) z ∈ Λ) →
      (∀ z ∈ Λ, P₁ z ∈ Λ ∧ P₂ z ∈ Λ) ∧
      Λ = (Λ.comap (U₁.subtype.restrictScalars R₀)).map (U₁.subtype.restrictScalars R₀) ⊔
          (Λ.comap (U₂.subtype.restrictScalars R₀)).map (U₂.subtype.restrictScalars R₀)) ∧
    (∀ (A₁ : Submodule R₀ U₁) (A₂ : Submodule R₀ U₂),
      let Λ := A₁.map (U₁.subtype.restrictScalars R₀) ⊔ A₂.map (U₂.subtype.restrictScalars R₀)
      (∀ (r : 𝓞 E) (z : K₀ ⊗[F] U), z ∈ Λ →
        (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀) z ∈ Λ) ∧
      Λ.comap (U₁.subtype.restrictScalars R₀) = A₁ ∧
      Λ.comap (U₂.subtype.restrictScalars R₀) = A₂) := by
  intro K₀ R₀ P₁ P₂ U₁ U₂
  obtain ⟨⟨he₁_def, he₂_def⟩, _, _, _, _⟩ := split_idempotents_props hσ hsplit
  obtain ⟨hp_sum, hp_idem, _, hr_act⟩ := splitProj_algebra_props (U := U) hσ hsplit
  have hint_mem : ∀ (Λ : Submodule R₀ (K₀ ⊗[F] U)),
      (∀ (r : 𝓞 E) (z : K₀ ⊗[F] U), z ∈ Λ →
        (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀) z ∈ Λ) →
      ∀ (t₀ : R₀ ⊗[𝓞 F] 𝓞 E), ∀ z ∈ Λ,
        etaleEnd U 𝔭 (𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E t₀) z ∈ Λ := by
    intro Λ hOE t₀
    induction t₀ using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ =>
      intro z hz
      rw [map_add, map_add, LinearMap.add_apply]
      exact Λ.add_mem (ih₁ z hz) (ih₂ z hz)
    | tmul c₀ r =>
      intro z hz
      rw [HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul, etaleEnd_tmul]
      exact Λ.smul_mem c₀ (hOE r z hz)
  refine ⟨fun Λ hOE ↦ ?_, fun A₁ A₂ ↦ ?_⟩
  · have hPΛ : ∀ z ∈ Λ, P₁ z ∈ Λ ∧ P₂ z ∈ Λ := fun z hz ↦
      ⟨by change etaleEnd U 𝔭 (splitIdempFst hσ hsplit) z ∈ Λ
          rw [he₁_def]
          exact hint_mem Λ hOE (splitXiFst hσ hsplit) z hz,
       by change etaleEnd U 𝔭 (splitIdempSnd hσ hsplit) z ∈ Λ
          rw [he₂_def]
          exact hint_mem Λ hOE (splitXiSnd hσ hsplit) z hz⟩
    refine ⟨hPΛ, le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)⟩
    · rw [← hp_sum z]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨⟨P₁ z, ⟨z, rfl⟩⟩, (hPΛ z hz).1, rfl⟩)
        (Submodule.mem_sup_right ⟨⟨P₂ z, ⟨z, rfl⟩⟩, (hPΛ z hz).2, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩
      exact hu
    · rintro _ ⟨u, hu, rfl⟩
      exact hu
  · intro Λ
    have hP₁_u₁ : ∀ u₁ : U₁, P₁ u₁.1 = u₁.1 ∧ P₂ u₁.1 = 0 :=
      fun ⟨_, z, rfl⟩ ↦ ⟨(hp_idem z).1, (hp_idem z).2.2.2⟩
    have hP₂_u₂ : ∀ u₂ : U₂, P₂ u₂.1 = u₂.1 ∧ P₁ u₂.1 = 0 :=
      fun ⟨_, z, rfl⟩ ↦ ⟨(hp_idem z).2.1, (hp_idem z).2.2.1⟩
    refine ⟨fun r z hz ↦ ?_, ?_, ?_⟩
    · obtain ⟨c₁, c₂, hc⟩ := hr_act r
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨u₂, hu₂, rfl⟩ := Submodule.mem_map.mp hx₂
      rw [hc]
      change (c₁ : K₀) • P₁ (u₁.1 + u₂.1) + (c₂ : K₀) • P₂ (u₁.1 + u₂.1) ∈ Λ
      rw [map_add, map_add, (hP₁_u₁ u₁).1, (hP₂_u₂ u₂).2, add_zero,
        (hP₁_u₁ u₁).2, (hP₂_u₂ u₂).1, zero_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨c₁ • u₁, A₁.smul_mem c₁ hu₁, rfl⟩)
        (Submodule.mem_sup_right ⟨c₂ • u₂, A₂.smul_mem c₂ hu₂, rfl⟩)
    · ext u₁
      rw [Submodule.mem_comap]
      refine ⟨fun hu ↦ ?_, fun hu ↦ Submodule.mem_sup_left ⟨u₁, hu, rfl⟩⟩
      obtain ⟨x₁, hx₁, x₂, hx₂, heq⟩ := Submodule.mem_sup.mp hu
      obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨v₂, _, rfl⟩ := Submodule.mem_map.mp hx₂
      have hp := congrArg P₁ heq
      change P₁ (v₁.1 + v₂.1) = P₁ u₁.1 at hp
      rw [map_add, (hP₁_u₁ v₁).1, (hP₂_u₂ v₂).2, add_zero, (hP₁_u₁ u₁).1] at hp
      exact (Subtype.ext hp : v₁ = u₁) ▸ hv₁
    · ext u₂
      rw [Submodule.mem_comap]
      refine ⟨fun hu ↦ ?_, fun hu ↦ Submodule.mem_sup_right ⟨u₂, hu, rfl⟩⟩
      obtain ⟨x₁, hx₁, x₂, hx₂, heq⟩ := Submodule.mem_sup.mp hu
      obtain ⟨v₁, _, rfl⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨v₂, hv₂, rfl⟩ := Submodule.mem_map.mp hx₂
      have hp := congrArg P₂ heq
      change P₂ (v₁.1 + v₂.1) = P₂ u₂.1 at hp
      rw [map_add, (hP₁_u₁ v₁).2, (hP₂_u₂ v₂).1, zero_add, (hP₂_u₂ u₂).1] at hp
      exact (Subtype.ext hp : v₂ = u₂) ▸ hv₂

/-- `E`-linear maps base-changed to `F_𝔭` intertwine `splitProjFst` and `splitProjSnd`, and every
`ψ ∈ localAdicUnitary` commutes with `splitProjFst` and `splitProjSnd`. -/
private theorem etaleEnd_intertwine {F E U W : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E]
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (g : (𝔭.adicCompletion F ⊗[F] U) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] W))
    (hg : ∀ a : E, g.comp
        (((LinearMap.lsmul E U a).restrictScalars F).baseChange (𝔭.adicCompletion F)) =
      (((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F)).comp g)
    (ξ : 𝔭.adicCompletion F ⊗[F] E) (y : 𝔭.adicCompletion F ⊗[F] U) :
    g (etaleEnd U 𝔭 ξ y) = etaleEnd W 𝔭 ξ (g y) := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ₁ ξ₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ih₁, ih₂]
  | tmul c a =>
    rw [etaleEnd_tmul, etaleEnd_tmul, LinearMap.smul_apply, LinearMap.smul_apply, g.map_smul]
    exact congrArg (c • ·) (LinearMap.congr_fun (hg a) y)

theorem splitProj_intertwine {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    (∀ {U W : Type*} [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
      [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]
      (f : U →ₗ[E] W) (y : 𝔭.adicCompletion F ⊗[F] U),
      ((f.restrictScalars F).baseChange (𝔭.adicCompletion F)) (splitProjFst hσ U hsplit y) =
        splitProjFst hσ W hsplit (((f.restrictScalars F).baseChange (𝔭.adicCompletion F)) y) ∧
      ((f.restrictScalars F).baseChange (𝔭.adicCompletion F)) (splitProjSnd hσ U hsplit y) =
        splitProjSnd hσ W hsplit (((f.restrictScalars F).baseChange (𝔭.adicCompletion F)) y)) ∧
    (∀ {U : Type*} [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
      {HU : CMHermitianSpace F E σ U} (ψ : localAdicUnitary HU 𝔭)
      (z : 𝔭.adicCompletion F ⊗[F] U),
      ψ.1 (splitProjFst hσ U hsplit z) = splitProjFst hσ U hsplit (ψ.1 z) ∧
      ψ.1 (splitProjSnd hσ U hsplit z) = splitProjSnd hσ U hsplit (ψ.1 z)) := by
  let K₀ := 𝔭.adicCompletion F
  refine ⟨fun {U W} _ _ _ _ _ _ _ _ f y ↦ ?_, fun {U₀} _ _ _ _ {HU} ψ z ↦ ?_⟩
  · have hf_comm : ∀ a : E, ((f.restrictScalars F).baseChange K₀).comp
        (((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) =
        (((LinearMap.lsmul E W a).restrictScalars F).baseChange K₀).comp
          ((f.restrictScalars F).baseChange K₀) := fun a ↦
      LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun c u ↦ by
        change (((f.restrictScalars F).baseChange K₀)
          ((((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u))) =
          ((((LinearMap.lsmul E W a).restrictScalars F).baseChange K₀)
            (((f.restrictScalars F).baseChange K₀) (c ⊗ₜ[F] u)))
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        exact congrArg (c ⊗ₜ[F] ·) (f.map_smul a u)
    exact ⟨etaleEnd_intertwine _ hf_comm (splitIdempFst hσ hsplit) y,
      etaleEnd_intertwine _ hf_comm (splitIdempSnd hσ hsplit) y⟩
  · obtain ⟨hψ_comm, _⟩ := mem_localAdicUnitary_iff.mp ψ.2
    exact ⟨etaleEnd_intertwine ψ.1.toLinearMap hψ_comm (splitIdempFst hσ hsplit) z,
      etaleEnd_intertwine ψ.1.toLinearMap hψ_comm (splitIdempSnd hσ hsplit) z⟩

/-- Bilinear pairing `B : range P₁ →ₗ[F_𝔭] range P₂ →ₗ[F_𝔭] F_𝔭` induced by `HU.symmFForm`. -/
@[expose]
def splitB {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    (HU : CMHermitianSpace F E σ U) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    LinearMap.range (splitProjFst hσ U hsplit) →ₗ[𝔭.adicCompletion F]
      LinearMap.range (splitProjSnd hσ U hsplit) →ₗ[𝔭.adicCompletion F] 𝔭.adicCompletion F :=
  let K₀ := 𝔭.adicCompletion F
  let S := HU.symmFForm.baseChange K₀
  { toFun := fun x₁ ↦
      { toFun := fun x₂ ↦ S x₁.1 x₂.1
        map_add' := fun a b ↦ map_add (S x₁.1) a.1 b.1
        map_smul' := fun c a ↦ (S x₁.1).map_smul c a.1 }
    map_add' := fun a b ↦ LinearMap.ext fun x₂ ↦ by
      change S (a.1 + b.1) x₂.1 = S a.1 x₂.1 + S b.1 x₂.1
      rw [map_add S, LinearMap.add_apply]
    map_smul' := fun c a ↦ LinearMap.ext fun x₂ ↦ by
      change S (c • a.1) x₂.1 = c • S a.1 x₂.1
      rw [S.map_smul, LinearMap.smul_apply] }

/-- Left `R₀`-linear dual lattice in `U₁` with respect to `B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀`. -/
@[expose]
def splitDualL {R₀ K₀ U₁ U₂ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup U₁] [Module K₀ U₁] [Module R₀ U₁] [IsScalarTower R₀ K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [Module R₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀) (A₂ : Submodule R₀ U₂) : Submodule R₀ U₁ :=
  { carrier := {x₁ : U₁ | ∀ x₂ ∈ A₂, B x₁ x₂ ∈ Set.range (algebraMap R₀ K₀)}
    zero_mem' := fun x₂ _ ↦ ⟨0, by simp only [map_zero, LinearMap.zero_apply]⟩
    add_mem' := fun {a b} ha hb x₂ hx₂ ↦ by
      obtain ⟨ra, hra⟩ := ha x₂ hx₂
      obtain ⟨rb, hrb⟩ := hb x₂ hx₂
      exact ⟨ra + rb, by rw [map_add, map_add, LinearMap.add_apply, hra, hrb]⟩
    smul_mem' := fun r {a} ha x₂ hx₂ ↦ by
      obtain ⟨ra, hra⟩ := ha x₂ hx₂
      refine ⟨r * ra, ?_⟩
      rw [← algebraMap_smul K₀ r a, B.map_smul, LinearMap.smul_apply, smul_eq_mul, ← hra, map_mul] }

/-- Right `R₀`-linear dual lattice in `U₂` with respect to `B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀`. -/
@[expose]
def splitDualR {R₀ K₀ U₁ U₂ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup U₁] [Module K₀ U₁] [Module R₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [Module R₀ U₂] [IsScalarTower R₀ K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀) (A₁ : Submodule R₀ U₁) : Submodule R₀ U₂ :=
  { carrier := {x₂ : U₂ | ∀ x₁ ∈ A₁, B x₁ x₂ ∈ Set.range (algebraMap R₀ K₀)}
    zero_mem' := fun x₁ _ ↦ ⟨0, by simp only [map_zero]⟩
    add_mem' := fun {a b} ha hb x₁ hx₁ ↦ by
      obtain ⟨ra, hra⟩ := ha x₁ hx₁
      obtain ⟨rb, hrb⟩ := hb x₁ hx₁
      exact ⟨ra + rb, by rw [map_add, map_add, hra, hrb]⟩
    smul_mem' := fun r {a} ha x₁ hx₁ ↦ by
      obtain ⟨ra, hra⟩ := ha x₁ hx₁
      refine ⟨r * ra, ?_⟩
      rw [← algebraMap_smul K₀ r a, (B x₁).map_smul, smul_eq_mul, ← hra, map_mul] }

/-- Evaluation of `splitB`. -/
@[scoped simp]
theorem splitB_apply {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    (HU : CMHermitianSpace F E σ U) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭)
    (x₁ : LinearMap.range (splitProjFst hσ U hsplit))
    (x₂ : LinearMap.range (splitProjSnd hσ U hsplit)) :
    splitB hσ HU hsplit x₁ x₂ = HU.symmFForm.baseChange (𝔭.adicCompletion F) x₁.1 x₂.1 := by rfl

/-- Membership in `splitDualL`. -/
theorem mem_splitDualL_iff {R₀ K₀ U₁ U₂ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup U₁] [Module K₀ U₁] [Module R₀ U₁] [IsScalarTower R₀ K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [Module R₀ U₂]
    {B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀} {A₂ : Submodule R₀ U₂} {x₁ : U₁} :
    x₁ ∈ splitDualL B A₂ ↔ ∀ x₂ ∈ A₂, B x₁ x₂ ∈ Set.range (algebraMap R₀ K₀) := by rfl

/-- Membership in `splitDualR`. -/
theorem mem_splitDualR_iff {R₀ K₀ U₁ U₂ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup U₁] [Module K₀ U₁] [Module R₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [Module R₀ U₂] [IsScalarTower R₀ K₀ U₂]
    {B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀} {A₁ : Submodule R₀ U₁} {x₂ : U₂} :
    x₂ ∈ splitDualR B A₁ ↔ ∀ x₁ ∈ A₁, B x₁ x₂ ∈ Set.range (algebraMap R₀ K₀) := by rfl

/-- Total isotropy, quadratic-form factorization, and left/right nondegeneracy of `splitB`. -/
theorem split_pairing_form_props {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    (HU : CMHermitianSpace F E σ U) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    let K₀ := 𝔭.adicCompletion F
    let P₁ := splitProjFst hσ U hsplit
    let P₂ := splitProjSnd hσ U hsplit
    let U₁ := LinearMap.range P₁
    let U₂ := LinearMap.range P₂
    let B := splitB hσ HU hsplit
    (∀ x₁ y₁ : U₁, HU.symmFForm.baseChange K₀ x₁.1 y₁.1 = 0) ∧
    (∀ x₂ y₂ : U₂, HU.symmFForm.baseChange K₀ x₂.1 y₂.1 = 0) ∧
    (∀ z : K₀ ⊗[F] U,
      HU.quadFForm.baseChange K₀ z = B ⟨P₁ z, ⟨z, rfl⟩⟩ ⟨P₂ z, ⟨z, rfl⟩⟩) ∧
    (∀ x₁ : U₁, (∀ x₂ : U₂, B x₁ x₂ = 0) → x₁ = 0) ∧
    (∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0) := by
  intro K₀ P₁ P₂ U₁ U₂ B
  obtain ⟨_, _, _, _, ⟨δ₀, kδ, hσδ, hkδ_ne, hkδ_eq⟩⟩ := split_idempotents_props hσ hsplit
  obtain ⟨hp_sum, hp_idem, _, _⟩ := splitProj_algebra_props (U := U) hσ hsplit
  let S := HU.symmFForm.baseChange K₀
  have hS_symm : ∀ z₁ z₂ : K₀ ⊗[F] U, S z₁ z₂ = S z₂ z₁ := by
    intro z₁
    induction z₁ using TensorProduct.inductionOn with
    | add a b iha ihb =>
      intro z₂
      rw [map_add, LinearMap.add_apply, map_add, iha z₂, ihb z₂]
    | tmul c₁ u₁ =>
      intro z₂
      induction z₂ using TensorProduct.inductionOn with
      | add a b iha ihb => rw [map_add, map_add, LinearMap.add_apply, iha, ihb]
      | tmul c₂ u₂ =>
        dsimp only [S]
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          mul_comm c₁ c₂, (symmFForm_isSymm hσ HU).eq u₁ u₂]
  have hS_adj : ∀ (a : E) (z₁ z₂ : K₀ ⊗[F] U),
      S ((((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) z₁) z₂ =
        S z₁ ((((LinearMap.lsmul E U (σ a)).restrictScalars F).baseChange K₀) z₂) := by
    intro a z₁
    induction z₁ using TensorProduct.inductionOn with
    | add x y ihx ihy =>
      intro z₂
      rw [map_add, map_add S, map_add S, LinearMap.add_apply, LinearMap.add_apply, ihx z₂, ihy z₂]
    | tmul c₁ u₁ =>
      intro z₂
      induction z₂ using TensorProduct.inductionOn with
      | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
      | tmul c₂ u₂ =>
        dsimp only [S]
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars,
          LinearMap.lsmul_apply, LinearMap.lsmul_apply,
          LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply,
          HU.form_smul_left, HU.form_smul_right, cmInvolutive_of_ne_one hσ a]
  have hact_δ : ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U δ₀).restrictScalars F).baseChange K₀) z = kδ • P₁ z - kδ • P₂ z :=
    fun z ↦ by
      have het_1a : etaleEnd U 𝔭 ((1 : K₀) ⊗ₜ[F] δ₀) =
          ((LinearMap.lsmul E U δ₀).restrictScalars F).baseChange K₀ := by
        rw [etaleEnd_tmul, one_smul]
      rw [← het_1a, hkδ_eq, map_sub, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower]
      rfl
  have hact_negδ : ∀ z : K₀ ⊗[F] U,
      (((LinearMap.lsmul E U (-δ₀)).restrictScalars F).baseChange K₀) z =
        -(((LinearMap.lsmul E U δ₀).restrictScalars F).baseChange K₀ z) := fun z ↦ by
    have h1 := LinearMap.congr_fun (map_neg (etaleEnd U 𝔭) ((1 : K₀) ⊗ₜ[F] δ₀)) z
    rw [← TensorProduct.tmul_neg, etaleEnd_tmul, one_smul, LinearMap.neg_apply,
      etaleEnd_tmul, one_smul] at h1
    exact h1
  have h2k_ne : (2 : K₀) * kδ ≠ 0 := mul_ne_zero two_ne_zero hkδ_ne
  have hiso₁ : ∀ x₁ y₁ : U₁, S x₁.1 y₁.1 = 0 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦ by
    have hadj := hS_adj δ₀ (P₁ z₁) (P₁ z₂)
    have hl : (((LinearMap.lsmul E U δ₀).restrictScalars F).baseChange K₀) (P₁ z₁) =
        kδ • P₁ z₁ := by rw [hact_δ, (hp_idem z₁).1, (hp_idem z₁).2.2.2, smul_zero, sub_zero]
    have hr : (((LinearMap.lsmul E U (σ δ₀)).restrictScalars F).baseChange K₀) (P₁ z₂) =
        -(kδ • P₁ z₂) := by
      rw [hσδ, hact_negδ, hact_δ, (hp_idem z₂).1, (hp_idem z₂).2.2.2, smul_zero, sub_zero]
    rw [hl, hr, S.map_smul, LinearMap.smul_apply, map_neg, (S (P₁ z₁)).map_smul,
      smul_eq_mul] at hadj
    exact mul_left_cancel₀ h2k_ne (by linear_combination hadj)
  have hiso₂ : ∀ x₂ y₂ : U₂, S x₂.1 y₂.1 = 0 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦ by
    have hadj := hS_adj δ₀ (P₂ z₁) (P₂ z₂)
    have hl : (((LinearMap.lsmul E U δ₀).restrictScalars F).baseChange K₀) (P₂ z₁) =
        -(kδ • P₂ z₁) := by rw [hact_δ, (hp_idem z₁).2.2.1, (hp_idem z₁).2.1, smul_zero, zero_sub]
    have hr : (((LinearMap.lsmul E U (σ δ₀)).restrictScalars F).baseChange K₀) (P₂ z₂) =
        kδ • P₂ z₂ := by
      rw [hσδ, hact_negδ, hact_δ, (hp_idem z₂).2.2.1, (hp_idem z₂).2.1, smul_zero, zero_sub,
        neg_neg]
    rw [hl, hr, map_neg, S.map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      (S (P₂ z₁)).map_smul, smul_eq_mul] at hadj
    exact mul_left_cancel₀ h2k_ne (by linear_combination -hadj)
  have hQ_zero : ∀ z : K₀ ⊗[F] U, S z z = 0 → HU.quadFForm.baseChange K₀ z = 0 := fun z hz0 ↦ by
    have hp := polar_quadFForm_baseChange hσ HU (A := K₀) z z
    rw [QuadraticMap.polar, ← two_smul K₀ z, QuadraticMap.map_smul, smul_eq_mul, hz0] at hp
    exact mul_left_cancel₀ (two_ne_zero : (2 : K₀) ≠ 0) (by linear_combination hp)
  have hQ_eq : ∀ z : K₀ ⊗[F] U,
      HU.quadFForm.baseChange K₀ z = B ⟨P₁ z, ⟨z, rfl⟩⟩ ⟨P₂ z, ⟨z, rfl⟩⟩ := fun z ↦ by
    have hp := polar_quadFForm_baseChange hσ HU (A := K₀) (P₁ z) (P₂ z)
    rw [QuadraticMap.polar, hp_sum z, hQ_zero (P₁ z) (hiso₁ ⟨P₁ z, ⟨z, rfl⟩⟩ ⟨P₁ z, ⟨z, rfl⟩⟩),
      hQ_zero (P₂ z) (hiso₂ ⟨P₂ z, ⟨z, rfl⟩⟩ ⟨P₂ z, ⟨z, rfl⟩⟩), sub_zero, sub_zero] at hp
    exact hp
  have hS_nondeg : ∀ z : K₀ ⊗[F] U, (∀ w : K₀ ⊗[F] U, S z w = 0) → z = 0 := by
    have : FiniteDimensional F E := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
          omega)
    have : FiniteDimensional F U := FiniteDimensional.trans F E U
    let mF := Module.finrank F U
    let bF : Module.Basis (Fin mF) F U := Module.finBasis F U
    have hSF_inj : Function.Injective HU.symmFForm := fun u₁ u₂ heq ↦ sub_eq_zero.mp <|
      symmFForm_nondegenerate hσ HU fun y ↦ by
        rw [map_sub, LinearMap.sub_apply, heq, sub_self]
    have hdim_dual : Module.finrank F U = Module.finrank F (Module.Dual F U) :=
      Subspace.dual_finrank_eq.symm
    have hSF_surj : Function.Surjective HU.symmFForm :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual).mp hSF_inj
    let bK : Module.Basis (Fin mF) K₀ (K₀ ⊗[F] U) := bF.baseChange K₀
    intro z hz
    rw [← bK.sum_repr z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨v_i, hv_i⟩ := hSF_surj (bF.coord i)
    have h0 := hz ((1 : K₀) ⊗ₜ[F] v_i)
    rw [← bK.sum_repr z, map_sum S, LinearMap.sum_apply] at h0
    have hsum_eq : ∑ j : Fin mF, S (bK.repr z j • bK j) ((1 : K₀) ⊗ₜ[F] v_i) = bK.repr z i := by
      rw [Finset.sum_eq_single i]
      · dsimp only [bK, S]
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, LinearMap.BilinForm.baseChange_tmul, mul_one,
          (symmFForm_isSymm hσ HU).eq (bF i) v_i, LinearMap.congr_fun hv_i (bF i),
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          Algebra.smul_def, map_one, one_mul]
      · intro j _ hji
        dsimp only [bK, S]
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, LinearMap.BilinForm.baseChange_tmul, mul_one,
          (symmFForm_isSymm hσ HU).eq (bF j) v_i, LinearMap.congr_fun hv_i (bF j),
          Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hji.symm, zero_smul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    rw [hsum_eq] at h0
    rw [h0, zero_smul]
  have hB_left : ∀ x₁ : U₁, (∀ x₂ : U₂, B x₁ x₂ = 0) → x₁ = 0 := fun x₁ hx₁ ↦ Subtype.ext <|
    hS_nondeg x₁.1 fun w ↦ by
      have h2 : S x₁.1 (P₂ w) = 0 := hx₁ ⟨P₂ w, ⟨w, rfl⟩⟩
      rw [← hp_sum w, map_add (S x₁.1), hiso₁ x₁ ⟨P₁ w, ⟨w, rfl⟩⟩, h2, add_zero]
  have hB_right : ∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0 := fun x₂ hx₂ ↦ Subtype.ext <|
    hS_nondeg x₂.1 fun w ↦ by
      have h1 : S (P₁ w) x₂.1 = 0 := hx₂ ⟨P₁ w, ⟨w, rfl⟩⟩
      rw [hS_symm, ← hp_sum w, map_add S, LinearMap.add_apply, h1, hiso₂ ⟨P₂ w, ⟨w, rfl⟩⟩ x₂,
        add_zero]
  exact ⟨hiso₁, hiso₂, hQ_eq, hB_left, hB_right⟩

/-- Isotropic factor dimensions and dual-lattice splitting for `(splitProjFst, splitProjSnd,
splitB)`. -/
theorem split_pairing_rank_dual_props {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    (HU : CMHermitianSpace F E σ U) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭) :
    let K₀ := 𝔭.adicCompletion F
    let R₀ := 𝔭.adicCompletionIntegers F
    let P₁ := splitProjFst hσ U hsplit
    let P₂ := splitProjSnd hσ U hsplit
    let U₁ := LinearMap.range P₁
    let U₂ := LinearMap.range P₂
    let B := splitB hσ HU hsplit
    Module.finrank K₀ U₁ = Module.finrank E U ∧
    Module.finrank K₀ U₂ = Module.finrank E U ∧
    (∀ (A₁ : Submodule R₀ U₁) (A₂ : Submodule R₀ U₂),
      localHermitianDual HU 𝔭
        (A₁.map (U₁.subtype.restrictScalars R₀) ⊔ A₂.map (U₂.subtype.restrictScalars R₀)) =
        (splitDualL B A₂).map (U₁.subtype.restrictScalars R₀) ⊔
          (splitDualR B A₁).map (U₂.subtype.restrictScalars R₀)) := by
  intro K₀ R₀ P₁ P₂ U₁ U₂ B
  obtain ⟨hp_sum, hp_idem, ha_act, _⟩ := splitProj_algebra_props (U := U) hσ hsplit
  obtain ⟨_, hA_sup⟩ := splitProj_lattice_props (U := U) hσ hsplit
  obtain ⟨hiso₁, hiso₂, _, _, _⟩ := split_pairing_form_props hσ HU hsplit
  let S := HU.symmFForm.baseChange K₀
  have hS_symm : ∀ z₁ z₂ : K₀ ⊗[F] U, S z₁ z₂ = S z₂ z₁ := by
    intro z₁
    induction z₁ using TensorProduct.inductionOn with
    | add a b iha ihb =>
      intro z₂
      rw [map_add, LinearMap.add_apply, map_add, iha z₂, ihb z₂]
    | tmul c₁ u₁ =>
      intro z₂
      induction z₂ using TensorProduct.inductionOn with
      | add a b iha ihb => rw [map_add, map_add, LinearMap.add_apply, iha, ihb]
      | tmul c₂ u₂ =>
        dsimp only [S]
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          mul_comm c₁ c₂, (symmFForm_isSymm hσ HU).eq u₁ u₂]
  let m := Module.finrank E U
  let bE : Module.Basis (Fin m) E U := Module.finBasis E U
  have hspan_U : ∀ (P : (K₀ ⊗[F] U) →ₗ[K₀] (K₀ ⊗[F] U)),
      (∀ a : E, ∃ k : K₀, ∀ z, P ((((LinearMap.lsmul E U a).restrictScalars F).baseChange K₀) z) =
        k • P z) →
      LinearMap.range P ≤ Submodule.span K₀ (Set.range fun i : Fin m ↦ P ((1 : K₀) ⊗ₜ[F] bE i)) :=
    fun P hPa ↦ by
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | tmul c u =>
        have hcu : c ⊗ₜ[F] u = c • ((1 : K₀) ⊗ₜ[F] u) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hcu, P.map_smul]
        refine Submodule.smul_mem _ c ?_
        rw [← bE.sum_repr u, TensorProduct.tmul_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        obtain ⟨k, hk⟩ := hPa (bE.repr u i)
        have h1 : (1 : K₀) ⊗ₜ[F] (bE.repr u i • bE i) =
            (((LinearMap.lsmul E U (bE.repr u i)).restrictScalars F).baseChange K₀)
              ((1 : K₀) ⊗ₜ[F] bE i) := rfl
        rw [h1, hk]
        exact Submodule.smul_mem _ k (Submodule.subset_span ⟨i, rfl⟩)
  have hle₁ : Module.finrank K₀ U₁ ≤ m := by
    let g₁ : Fin m → U₁ := fun i ↦ ⟨P₁ ((1 : K₀) ⊗ₜ[F] bE i), ⟨_, rfl⟩⟩
    have htop₁ : Submodule.span K₀ (Set.range g₁) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro ⟨x, hx⟩
      have hm := hspan_U P₁ (fun a ↦ by
        obtain ⟨k₁, k₂, hk⟩ := ha_act a
        exact ⟨k₁, fun z ↦ by rw [hk, map_add, P₁.map_smul, P₁.map_smul, (hp_idem z).1,
          (hp_idem z).2.2.1, smul_zero, add_zero]⟩) hx
      have himg : (Submodule.span K₀ (Set.range g₁)).map U₁.subtype =
          Submodule.span K₀ (Set.range fun i : Fin m ↦ P₁ ((1 : K₀) ⊗ₜ[F] bE i)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp (himg.symm ▸ hm)
      exact (Subtype.ext heq : u = ⟨x, hx⟩) ▸ hu
    have hle := finrank_range_le_card (R := K₀) g₁
    rwa [Set.finrank, htop₁, finrank_top, Fintype.card_fin] at hle
  have hle₂ : Module.finrank K₀ U₂ ≤ m := by
    let g₂ : Fin m → U₂ := fun i ↦ ⟨P₂ ((1 : K₀) ⊗ₜ[F] bE i), ⟨_, rfl⟩⟩
    have htop₂ : Submodule.span K₀ (Set.range g₂) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro ⟨x, hx⟩
      have hm := hspan_U P₂ (fun a ↦ by
        obtain ⟨k₁, k₂, hk⟩ := ha_act a
        exact ⟨k₂, fun z ↦ by rw [hk, map_add, P₂.map_smul, P₂.map_smul, (hp_idem z).2.2.2,
          (hp_idem z).2.1, smul_zero, zero_add]⟩) hx
      have himg : (Submodule.span K₀ (Set.range g₂)).map U₂.subtype =
          Submodule.span K₀ (Set.range fun i : Fin m ↦ P₂ ((1 : K₀) ⊗ₜ[F] bE i)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp (himg.symm ▸ hm)
      exact (Subtype.ext heq : u = ⟨x, hx⟩) ▸ hu
    have hle := finrank_range_le_card (R := K₀) g₂
    rwa [Set.finrank, htop₂, finrank_top, Fintype.card_fin] at hle
  let prodEqv : (U₁ × U₂) ≃ₗ[K₀] (K₀ ⊗[F] U) :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      invFun := fun z ↦ (⟨P₁ z, ⟨z, rfl⟩⟩, ⟨P₂ z, ⟨z, rfl⟩⟩)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
      left_inv := fun ⟨⟨_, z₁, rfl⟩, ⟨_, z₂, rfl⟩⟩ ↦ Prod.ext
        (Subtype.ext (by dsimp only
                         rw [map_add, (hp_idem z₁).1, (hp_idem z₂).2.2.1, add_zero]))
        (Subtype.ext (by dsimp only
                         rw [map_add, (hp_idem z₁).2.2.2, (hp_idem z₂).2.1, zero_add]))
      right_inv := fun z ↦ hp_sum z }
  have hsum_dim : Module.finrank K₀ U₁ + Module.finrank K₀ U₂ = 2 * m := by
    have : FiniteDimensional F E := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
          omega)
    have : FiniteDimensional F U := FiniteDimensional.trans F E U
    have : FiniteDimensional K₀ U₁ := Submodule.finiteDimensional_of_le (le_top : U₁ ≤ ⊤)
    have : FiniteDimensional K₀ U₂ := Submodule.finiteDimensional_of_le (le_top : U₂ ≤ ⊤)
    rw [← Module.finrank_prod, prodEqv.finrank_eq, Module.finrank_baseChange,
      ← Module.finrank_mul_finrank F E U, Algebra.IsQuadraticExtension.finrank_eq_two F E]
  refine ⟨by omega, by omega, fun A₁ A₂ ↦ ?_⟩
  obtain ⟨hOE, _, _⟩ := hA_sup A₁ A₂
  ext z
  rw [mem_localHermitianDual_of_unramified hσ HU
    ((isSplitPrime_def F E 𝔭).mp hsplit).1 hOE]
  constructor
  · intro hz
    rw [← hp_sum z]
    refine Submodule.add_mem _
      (Submodule.mem_sup_left ⟨⟨P₁ z, ⟨z, rfl⟩⟩, fun x₂ hx₂ ↦ ?_, rfl⟩)
      (Submodule.mem_sup_right ⟨⟨P₂ z, ⟨z, rfl⟩⟩, fun x₁ hx₁ ↦ ?_, rfl⟩)
    · have hm : S z x₂.1 ∈ R₀ := hz x₂.1 (Submodule.mem_sup_right ⟨x₂, hx₂, rfl⟩)
      rw [← hp_sum z, map_add S, LinearMap.add_apply, hiso₂ ⟨P₂ z, ⟨z, rfl⟩⟩ x₂, add_zero] at hm
      exact ⟨⟨_, hm⟩, rfl⟩
    · have hm : S z x₁.1 ∈ R₀ := hz x₁.1 (Submodule.mem_sup_left ⟨x₁, hx₁, rfl⟩)
      rw [← hp_sum z, map_add S, LinearMap.add_apply, hiso₁ ⟨P₁ z, ⟨z, rfl⟩⟩ x₁, zero_add,
        hS_symm] at hm
      exact ⟨⟨_, hm⟩, rfl⟩
  · intro hz w hw
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hd₁
    obtain ⟨u₂, hu₂, rfl⟩ := Submodule.mem_map.mp hd₂
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Submodule.mem_map.mp hy₂
    change S (u₁.1 + u₂.1) (x₁.1 + x₂.1) ∈ R₀
    rw [map_add S, LinearMap.add_apply, map_add, map_add, hiso₁ u₁ x₁, hiso₂ u₂ x₂,
      zero_add, add_zero, hS_symm u₂.1 x₁.1]
    obtain ⟨r₁, hr₁⟩ := hu₁ x₂ hx₂
    obtain ⟨r₂, hr₂⟩ := hu₂ x₁ hx₁
    change B u₁ x₂ + B x₁ u₂ ∈ R₀
    rw [← hr₁, ← hr₂]
    exact add_mem r₁.2 r₂.2

/-- Evaluation linear isomorphism from `U₂` onto `Module.Dual K₀ U₁` induced by `B`. -/
@[expose]
def evalBEquiv {K₀ U₁ U₂ : Type*} [Field K₀]
    [AddCommGroup U₁] [Module K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [FiniteDimensional K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀)
    (hB_right : ∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0)
    {m : ℕ} (hdim₂ : Module.finrank K₀ U₂ = m) (bK₁ : Module.Basis (Fin m) K₀ U₁) :
    U₂ ≃ₗ[K₀] (Fin m → K₀) :=
  let fwd : U₂ →ₗ[K₀] (Fin m → K₀) :=
    { toFun := fun x₂ i ↦ B (bK₁ i) x₂
      map_add' := fun x y ↦ funext fun i ↦ map_add (B (bK₁ i)) x y
      map_smul' := fun c x ↦ funext fun i ↦ (B (bK₁ i)).map_smul c x }
  have hinj : Function.Injective fwd := fun x₂ y₂ heq ↦ sub_eq_zero.mp <|
    hB_right (x₂ - y₂) fun x₁ ↦ by
      rw [← bK₁.sum_repr x₁, map_sum B, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : B (bK₁ i) x₂ = B (bK₁ i) y₂ := congrFun heq i
      rw [B.map_smul, LinearMap.smul_apply, map_sub, hi, sub_self, smul_zero]
  have hdim_eq : Module.finrank K₀ U₂ = Module.finrank K₀ (Fin m → K₀) := by
    rw [hdim₂, Module.finrank_pi, Fintype.card_fin]
  LinearEquiv.ofBijective fwd
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- Pointwise evaluation of `evalBEquiv`. -/
@[scoped simp]
theorem evalBEquiv_apply {K₀ U₁ U₂ : Type*} [Field K₀]
    [AddCommGroup U₁] [Module K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [FiniteDimensional K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀)
    (hB_right : ∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0)
    {m : ℕ} (hdim₂ : Module.finrank K₀ U₂ = m) (bK₁ : Module.Basis (Fin m) K₀ U₁)
    (x₂ : U₂) (i : Fin m) :
    evalBEquiv B hB_right hdim₂ bK₁ x₂ i = B (bK₁ i) x₂ := rfl

/-- Dual basis construction, fullness, and biduality `splitDualL B (splitDualR B A₁) = A₁`
for full `R₀`-lattices under a nondegenerate pairing `B`. -/
theorem splitDual_basis_and_bidual {R₀ K₀ U₁ U₂ : Type*}
    [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Field K₀]
    [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
    [AddCommGroup U₁] [Module K₀ U₁]
    [Module R₀ U₁] [IsScalarTower R₀ K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [FiniteDimensional K₀ U₂]
    [Module R₀ U₂] [IsScalarTower R₀ K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀)
    (hB_right : ∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0)
    {m : ℕ} (hdim₁ : Module.finrank K₀ U₁ = m) (hdim₂ : Module.finrank K₀ U₂ = m)
    {A₁ : Submodule R₀ U₁} (hA₁ : IsFullLocal K₀ A₁) :
    ∃ (b₁ : Module.Basis (Fin m) R₀ A₁) (bK₁ : Module.Basis (Fin m) K₀ U₁)
      (b₂ : Module.Basis (Fin m) R₀ (splitDualR B A₁)),
      (∀ i : Fin m, bK₁ i = (b₁ i).1) ∧
      (∀ i j : Fin m, B (bK₁ i) (b₂ j).1 = if i = j then 1 else 0) ∧
      IsFullLocal K₀ (splitDualR B A₁) ∧
      splitDualL B (splitDualR B A₁) = A₁ := by
  obtain ⟨b₁₀, bK₁₀, hbK₁₀⟩ := exists_finBasis_of_isFullLocal hA₁
  let b₁ : Module.Basis (Fin m) R₀ A₁ := b₁₀.reindex (finCongr hdim₁)
  let bK₁ : Module.Basis (Fin m) K₀ U₁ := bK₁₀.reindex (finCongr hdim₁)
  have hbK₁ : ∀ i : Fin m, bK₁ i = (b₁ i).1 := fun i ↦ by
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hbK₁₀]
  let ev := evalBEquiv B hB_right hdim₂ bK₁
  have hev_apply : ∀ (x₂ : U₂) (i : Fin m), ev x₂ i = B (bK₁ i) x₂ :=
    evalBEquiv_apply B hB_right hdim₂ bK₁
  let dualVec : Fin m → splitDualR B A₁ := fun j ↦
    ⟨ev.symm (Pi.single j 1), fun x₁ hx₁ ↦ by
      have hrepr : ∑ i : Fin m, (b₁.repr ⟨x₁, hx₁⟩ i • b₁ i).1 = x₁ := by
        simpa only [Submodule.coe_sum] using congrArg Subtype.val (b₁.sum_repr ⟨x₁, hx₁⟩)
      rw [← hrepr, map_sum B, LinearMap.sum_apply]
      refine Subring.sum_mem (algebraMap R₀ K₀).range fun i _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, B.map_smul, LinearMap.smul_apply,
        ← hbK₁ i, ← hev_apply, ev.apply_symm_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, mul_one]
        exact ⟨_, rfl⟩
      · rw [Pi.single_eq_of_ne hij, mul_zero]
        exact ⟨0, map_zero _⟩⟩
  have hpair : ∀ i j : Fin m, B (bK₁ i) (dualVec j).1 = if i = j then 1 else 0 := fun i j ↦ by
    rw [← hev_apply (ev.symm (Pi.single j 1)) i, ev.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hij, ite_eq_right hij]
  have hli₂ : LinearIndependent R₀ dualVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun u : splitDualR B A₁ ↦ B (bK₁ i) u.1) hc
    rw [ZeroMemClass.coe_zero, map_zero, Submodule.coe_sum, map_sum] at h0
    have hs : ∑ j : Fin m, B (bK₁ i) (c j • dualVec j).1 = algebraMap R₀ K₀ (c i) := by
      rw [Finset.sum_eq_single i]
      · rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, (B (bK₁ i)).map_smul, hpair i i,
          ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, (B (bK₁ i)).map_smul, hpair i j,
          ite_eq_right (Ne.symm hji), smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    exact FaithfulSMul.algebraMap_injective R₀ K₀ ((hs.symm.trans h0).trans (map_zero _).symm)
  have hsp₂ : Submodule.span R₀ (Set.range dualVec) = ⊤ := by
    rw [eq_top_iff]
    intro x₂ _
    choose r hr using fun i : Fin m ↦ x₂.2 (b₁ i).1 (b₁ i).2
    have hx_eq : x₂ = ∑ i : Fin m, r i • dualVec i := Subtype.ext <| ev.injective <| by
      funext i
      rw [hev_apply x₂ i, hbK₁ i, ← hr i, Submodule.coe_sum, map_sum, Finset.sum_apply]
      symm
      rw [Finset.sum_eq_single i]
      · rw [hev_apply _ i, Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, (B (bK₁ i)).map_smul,
          hpair i i, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [hev_apply _ i, Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, (B (bK₁ i)).map_smul,
          hpair i j, ite_eq_right (Ne.symm hji), smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Fin m) R₀ (splitDualR B A₁) := Module.Basis.mk hli₂ hsp₂.ge
  have hb₂_val : ∀ j : Fin m, b₂ j = dualVec j := fun j ↦ by simp [b₂]
  have hpair' : ∀ i j : Fin m, B (bK₁ i) (b₂ j).1 = if i = j then 1 else 0 := fun i j ↦ by
    rw [hb₂_val j]
    exact hpair i j
  have hfull₂ : IsFullLocal K₀ (splitDualR B A₁) := by
    refine ⟨?_, Module.Finite.of_basis b₂⟩
    rw [Submodule.eq_top_iff']
    intro x₂
    have hx_sum : x₂ = ∑ j : Fin m, ev x₂ j • (b₂ j).1 := ev.injective <| by
      funext i
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [ev.map_smul, Pi.smul_apply, hev_apply (b₂ i).1 i, hpair' i i, ite_eq_left rfl,
          smul_eq_mul, mul_one]
      · intro j _ hji
        rw [ev.map_smul, Pi.smul_apply, hev_apply (b₂ j).1 i, hpair' i j,
          ite_eq_right (Ne.symm hji), smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    rw [hx_sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b₂ j).2)
  have hbid : splitDualL B (splitDualR B A₁) = A₁ := by
    refine le_antisymm (fun x₁ hx₁ ↦ ?_) (fun x₁ hx₁ x₂ hx₂ ↦ hx₂ x₁ hx₁)
    choose c hc using fun j : Fin m ↦ hx₁ (b₂ j).1 (b₂ j).2
    have hx₁_eq : x₁ = ∑ j : Fin m, (c j • b₁ j).1 := by
      rw [← bK₁.sum_repr x₁]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrepr_j : bK₁.repr x₁ j = algebraMap R₀ K₀ (c j) := by
        have hb := hc j
        conv_rhs at hb => rw [← bK₁.sum_repr x₁, map_sum B, LinearMap.sum_apply]
        rw [Finset.sum_eq_single j] at hb
        · rw [B.map_smul, LinearMap.smul_apply, hpair' j j, ite_eq_left rfl, smul_eq_mul,
            mul_one] at hb
          exact hb.symm
        · intro i _ hij
          rw [B.map_smul, LinearMap.smul_apply, hpair' i j, ite_eq_right hij, smul_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_univ j))
      rw [hrepr_j, hbK₁ j, Submodule.coe_smul_of_tower, algebraMap_smul K₀]
    rw [hx₁_eq]
    exact A₁.sum_mem fun j _ ↦ (c j • b₁ j).2
  exact ⟨b₁, bK₁, b₂, hbK₁, hpair', hfull₂, hbid⟩

/-- Block-diagonal adic linear automorphism built from inverse-dual automorphisms on `(U₁, U₂)`. -/
@[expose]
def idemSumEquiv {K₀ W : Type*} [CommRing K₀] [AddCommGroup W] [Module K₀ W]
    (P₁ P₂ : W →ₗ[K₀] W) (hp_sum : ∀ z : W, P₁ z + P₂ z = z)
    (hp_idem : ∀ z : W, P₁ (P₁ z) = P₁ z ∧ P₂ (P₂ z) = P₂ z ∧ P₁ (P₂ z) = 0 ∧ P₂ (P₁ z) = 0)
    (α₁ : LinearMap.range P₁ ≃ₗ[K₀] LinearMap.range P₁)
    (α₂ : LinearMap.range P₂ ≃ₗ[K₀] LinearMap.range P₂) : W ≃ₗ[K₀] W :=
  let U₁ := LinearMap.range P₁
  let U₂ := LinearMap.range P₂
  have hP_sub : ∀ (u₁ : U₁) (u₂ : U₂),
      P₁ (u₁.1 + u₂.1) = u₁.1 ∧ P₂ (u₁.1 + u₂.1) = u₂.1 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦
    ⟨by rw [map_add, (hp_idem z₁).1, (hp_idem z₂).2.2.1, add_zero],
      by rw [map_add, (hp_idem z₁).2.2.2, (hp_idem z₂).2.1, zero_add]⟩
  { toFun := fun z ↦ (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1
    invFun := fun z ↦ (α₁.symm ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂.symm ⟨P₂ z, ⟨z, rfl⟩⟩).1
    map_add' := fun z₁ z₂ ↦ by
      have h1 : (⟨P₁ (z₁ + z₂), ⟨z₁ + z₂, rfl⟩⟩ : U₁) =
          ⟨P₁ z₁, ⟨z₁, rfl⟩⟩ + ⟨P₁ z₂, ⟨z₂, rfl⟩⟩ := Subtype.ext (map_add P₁ z₁ z₂)
      have h2 : (⟨P₂ (z₁ + z₂), ⟨z₁ + z₂, rfl⟩⟩ : U₂) =
          ⟨P₂ z₁, ⟨z₁, rfl⟩⟩ + ⟨P₂ z₂, ⟨z₂, rfl⟩⟩ := Subtype.ext (map_add P₂ z₁ z₂)
      rw [h1, h2, map_add, map_add, Submodule.coe_add, Submodule.coe_add]
      abel
    map_smul' := fun c z ↦ by
      have h1 : (⟨P₁ (c • z), ⟨c • z, rfl⟩⟩ : U₁) = c • ⟨P₁ z, ⟨z, rfl⟩⟩ :=
        Subtype.ext (P₁.map_smul c z)
      have h2 : (⟨P₂ (c • z), ⟨c • z, rfl⟩⟩ : U₂) = c • ⟨P₂ z, ⟨z, rfl⟩⟩ :=
        Subtype.ext (P₂.map_smul c z)
      rw [h1, h2, α₁.map_smul, α₂.map_smul, RingHom.id_apply, SetLike.val_smul,
        SetLike.val_smul, smul_add]
    left_inv := fun z ↦ by
      dsimp only
      obtain ⟨h1, h2⟩ := hP_sub (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩) (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩)
      have s1 : (⟨P₁ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₁) =
          α₁ ⟨P₁ z, ⟨z, rfl⟩⟩ := Subtype.ext h1
      have s2 : (⟨P₂ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₂) =
          α₂ ⟨P₂ z, ⟨z, rfl⟩⟩ := Subtype.ext h2
      rw [s1, s2, α₁.symm_apply_apply, α₂.symm_apply_apply, hp_sum]
    right_inv := fun z ↦ by
      dsimp only
      obtain ⟨h1, h2⟩ := hP_sub (α₁.symm ⟨P₁ z, ⟨z, rfl⟩⟩) (α₂.symm ⟨P₂ z, ⟨z, rfl⟩⟩)
      have s1 : (⟨P₁ ((α₁.symm ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂.symm ⟨P₂ z, ⟨z, rfl⟩⟩).1),
          ⟨_, rfl⟩⟩ : U₁) = α₁.symm ⟨P₁ z, ⟨z, rfl⟩⟩ := Subtype.ext h1
      have s2 : (⟨P₂ ((α₁.symm ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂.symm ⟨P₂ z, ⟨z, rfl⟩⟩).1),
          ⟨_, rfl⟩⟩ : U₂) = α₂.symm ⟨P₂ z, ⟨z, rfl⟩⟩ := Subtype.ext h2
      rw [s1, s2, α₁.apply_symm_apply, α₂.apply_symm_apply, hp_sum] }

/-- Evaluation of `idemSumEquiv` on an adic vector `z`. -/
@[scoped simp]
theorem idemSumEquiv_apply {K₀ W : Type*} [CommRing K₀] [AddCommGroup W] [Module K₀ W]
    (P₁ P₂ : W →ₗ[K₀] W) (hp_sum : ∀ z : W, P₁ z + P₂ z = z)
    (hp_idem : ∀ z : W, P₁ (P₁ z) = P₁ z ∧ P₂ (P₂ z) = P₂ z ∧ P₁ (P₂ z) = 0 ∧ P₂ (P₁ z) = 0)
    (α₁ : LinearMap.range P₁ ≃ₗ[K₀] LinearMap.range P₁)
    (α₂ : LinearMap.range P₂ ≃ₗ[K₀] LinearMap.range P₂) (z : W) :
    idemSumEquiv P₁ P₂ hp_sum hp_idem α₁ α₂ z =
      (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1 := rfl

/-- Every `idemSumEquiv` built from `splitB`-adjoint factor automorphisms is local unitary. -/
theorem idemSumEquiv_mem_localAdicUnitary {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    (HU : CMHermitianSpace F E σ U) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsplit : IsSplitPrime F E 𝔭)
    (hp_sum : ∀ z, splitProjFst hσ U hsplit z + splitProjSnd hσ U hsplit z = z)
    (hp_idem : ∀ z,
      splitProjFst hσ U hsplit (splitProjFst hσ U hsplit z) = splitProjFst hσ U hsplit z ∧
      splitProjSnd hσ U hsplit (splitProjSnd hσ U hsplit z) = splitProjSnd hσ U hsplit z ∧
      splitProjFst hσ U hsplit (splitProjSnd hσ U hsplit z) = 0 ∧
      splitProjSnd hσ U hsplit (splitProjFst hσ U hsplit z) = 0)
    (α₁ : LinearMap.range (splitProjFst hσ U hsplit) ≃ₗ[𝔭.adicCompletion F]
      LinearMap.range (splitProjFst hσ U hsplit))
    (α₂ : LinearMap.range (splitProjSnd hσ U hsplit) ≃ₗ[𝔭.adicCompletion F]
      LinearMap.range (splitProjSnd hσ U hsplit))
    (hB_inv : ∀ x₁ x₂, splitB hσ HU hsplit (α₁ x₁) (α₂ x₂) = splitB hσ HU hsplit x₁ x₂) :
    idemSumEquiv (splitProjFst hσ U hsplit) (splitProjSnd hσ U hsplit) hp_sum hp_idem α₁ α₂ ∈
      localAdicUnitary HU 𝔭 := by
  let P₁ := splitProjFst hσ U hsplit
  let P₂ := splitProjSnd hσ U hsplit
  let U₁ := LinearMap.range P₁
  let U₂ := LinearMap.range P₂
  obtain ⟨_, _, ha_act, _⟩ := splitProj_algebra_props (U := U) hσ hsplit
  obtain ⟨_, _, hQ_eq, _, _⟩ := split_pairing_form_props hσ HU hsplit
  have hP_sub : ∀ (u₁ : U₁) (u₂ : U₂),
      P₁ (u₁.1 + u₂.1) = u₁.1 ∧ P₂ (u₁.1 + u₂.1) = u₂.1 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦
    ⟨by rw [map_add, (hp_idem z₁).1, (hp_idem z₂).2.2.1, add_zero],
      by rw [map_add, (hp_idem z₁).2.2.2, (hp_idem z₂).2.1, zero_add]⟩
  refine mem_localAdicUnitary_iff.mpr ⟨fun a ↦ LinearMap.ext fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k₁, k₂, hk⟩ := ha_act a
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [idemSumEquiv_apply, idemSumEquiv_apply]
    obtain ⟨h1, h2⟩ := hP_sub (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩) (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩)
    rw [hk, hk, h1, h2]
    have p1 : (⟨P₁ (k₁ • P₁ z + k₂ • P₂ z), ⟨_, rfl⟩⟩ : U₁) = k₁ • ⟨P₁ z, ⟨z, rfl⟩⟩ :=
      Subtype.ext (by
        change P₁ (k₁ • P₁ z + k₂ • P₂ z) = k₁ • P₁ z
        rw [map_add, P₁.map_smul, P₁.map_smul, (hp_idem z).1, (hp_idem z).2.2.1,
          smul_zero, add_zero])
    have p2 : (⟨P₂ (k₁ • P₁ z + k₂ • P₂ z), ⟨_, rfl⟩⟩ : U₂) = k₂ • ⟨P₂ z, ⟨z, rfl⟩⟩ :=
      Subtype.ext (by
        change P₂ (k₁ • P₁ z + k₂ • P₂ z) = k₂ • P₂ z
        rw [map_add, P₂.map_smul, P₂.map_smul, (hp_idem z).2.2.2, (hp_idem z).2.1,
          smul_zero, zero_add])
    rw [p1, p2, α₁.map_smul, α₂.map_smul, SetLike.val_smul, SetLike.val_smul]
  · rw [hQ_eq, hQ_eq, idemSumEquiv_apply]
    obtain ⟨h1, h2⟩ := hP_sub (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩) (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩)
    have s1 : (⟨P₁ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₁) =
        α₁ ⟨P₁ z, ⟨z, rfl⟩⟩ := Subtype.ext h1
    have s2 : (⟨P₂ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₂) =
        α₂ ⟨P₂ z, ⟨z, rfl⟩⟩ := Subtype.ext h2
    rw [s1, s2, hB_inv]

/-- For any full `𝓞 E`-lattice `N ⊆ U`, `adicBaseLattice F 𝔭 N` spans `F_𝔭 ⊗[F] U` over `F_𝔭` and
is finitely generated over `R_𝔭`. -/
theorem adicBaseLattice_span_and_finite {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    [Module (𝓞 E) U] [IsScalarTower (𝓞 E) E U]
    (𝔭 : HeightOneSpectrum (𝓞 F)) {N : Submodule (𝓞 E) U} (hN : IsFullOELattice (E := E) N) :
    Submodule.span (𝔭.adicCompletion F) (adicBaseLattice F 𝔭 N : Set (𝔭.adicCompletion F ⊗[F] U)) =
      ⊤ ∧ Module.Finite (𝔭.adicCompletionIntegers F) (adicBaseLattice F 𝔭 N) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  have : Module.Finite (𝓞 E) N := hN.2
  have : IsScalarTower ℤ (𝓞 E) N := ⟨fun c r x ↦ Subtype.ext <| by
    change (c • r) • (x : U) = c • (r • (x : U))
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) c r, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) c]⟩
  have : Module.Finite ℤ N := Module.Finite.trans (𝓞 E) N
  obtain ⟨k_g, genN, hgenN⟩ := Module.Finite.exists_fin (R := ℤ) (M := N)
  have hfinN : Module.Finite R₀ (adicBaseLattice F 𝔭 N) := by
    have hle_sp : adicBaseLattice F 𝔭 N ≤
        Submodule.span R₀ (Set.range fun i : Fin k_g ↦ (1 : K₀) ⊗ₜ[F] (genN i).1) := by
      change Submodule.span R₀ _ ≤ _
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hgenN ▸ Submodule.mem_top : (⟨x, hx⟩ : N) ∈ _)
      have hx_eq : ∑ i ∈ c.support, c i • (genN i).1 = x := by
        simpa [Finsupp.sum] using congrArg Subtype.val hc
      dsimp only
      rw [← hx_eq, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul F (c i) (genN i).1, ← TensorProduct.smul_tmul,
        Algebra.smul_def, map_intCast, ← map_intCast (algebraMap R₀ K₀),
        ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ (c i : R₀) (Submodule.subset_span ⟨i, rfl⟩)
    have heq_sp : adicBaseLattice F 𝔭 N =
        Submodule.span R₀ (Set.range fun i : Fin k_g ↦ (1 : K₀) ⊗ₜ[F] (genN i).1) :=
      le_antisymm hle_sp (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(genN i).1, (genN i).2, rfl⟩))
    rw [heq_sp]
    exact Module.Finite.span_of_finite R₀ (Set.finite_range _)
  refine ⟨?_, hfinN⟩
  rw [Submodule.eq_top_iff']
  intro z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | tmul c u =>
    have hu_E : u ∈ Submodule.span E (N : Set U) := hN.1 ▸ Submodule.mem_top
    have h1u_all : ∀ b : E, (1 : K₀) ⊗ₜ[F] (b • u) ∈
        Submodule.span K₀ (adicBaseLattice F 𝔭 N : Set (K₀ ⊗[F] U)) := by
      induction hu_E using Submodule.span_induction with
      | mem x hx =>
        intro a
        obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) a
        have hax : a • x = ((d : F)⁻¹ : F) • (y • x) := by
          rw [← algebraMap_smul E y x, show algebraMap (𝓞 E) E y = (d : E) * a by
            have h1 : algebraMap (𝓞 E) E y = a * algebraMap (𝓞 E) E s := hy_eq.symm
            rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E, eq_intCast, mul_comm],
            ← IsScalarTower.algebraMap_smul E ((d : F)⁻¹), ← mul_smul, map_inv₀, map_intCast,
            ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr
              (mem_nonZeroDivisors_iff_ne_zero.mp hd)), one_mul]
        rw [hax, ← TensorProduct.smul_tmul, Algebra.smul_def,
          ← smul_eq_mul, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ (algebraMap F K₀ ((d : F)⁻¹))
          (Submodule.subset_span (Submodule.subset_span ⟨y • x, N.smul_mem y hx, rfl⟩))
      | zero =>
        intro _
        rw [smul_zero, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        intro b
        rw [smul_add, TensorProduct.tmul_add]
        exact Submodule.add_mem _ (h₁ b) (h₂ b)
      | smul a _ _ ih =>
        intro b
        rw [smul_smul]
        exact ih (b * a)
    rw [show c ⊗ₜ[F] u = c • ((1 : K₀) ⊗ₜ[F] u) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ c (by simpa only [one_smul] using h1u_all 1)



end SplitUnitaryTransitivity

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusFiberGlue
