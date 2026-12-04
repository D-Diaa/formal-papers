/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.FinitePlaceGauge
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianDuality
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianTensorExterior

/-!
# Adelic Normed Modules and Functorial Non-Archimedean Compatibility

This module proves compatibility of the canonical $\mathfrak{p}$-adic lattice norm
`HermitianLattice.finitePlaceNorm` across every adelic Hermitian lattice construction—linear
equivalences, metric scalings, fractional-ideal twists, Arakelov divisor line bundles, subspaces,
quotients, orthogonal direct sums, Riesz duals, tensor products, and exterior powers—and defines
the bundled adelic normed module `AdelicNormedModule K V`, establishing a canonical bijection
`AdelicNormedModule K V ≃ HermitianLattice K V`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.adelicUnitBallSubmodule`,
  `PaperLib.AlgebraicGeometry.Hermitian.AdelicNormedModule`,
  `PaperLib.AlgebraicGeometry.Hermitian.AdelicNormedModule.unitBall`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.toAdelicNormedModule`,
  `PaperLib.AlgebraicGeometry.Hermitian.AdelicNormedModule.toHermitianLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.AdelicNormedModule.equivHermitianLattice`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exists_subspace_retraction`: $K$-linear
  retraction onto a subspace preserving the $\mathcal{O}_K$-lattice.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.finitePlaceNorm_comapEquiv`,
  `HermitianLattice.finitePlaceNorm_scaleMetric`,
  `HermitianLattice.finitePlaceNorm_smulFractionalIdeal`,
  `HermitianLattice.finitePlaceNorm_twistDivisor`,
  `HermitianLattice.finitePlaceNorm_trivial`,
  `HermitianLattice.finitePlaceNorm_ofArakelovDivisor`,
  `HermitianLattice.finitePlaceNorm_subspace`,
  `HermitianLattice.finitePlaceNorm_quotient_le`,
  `HermitianLattice.exists_add_mem_finitePlaceNorm_eq_quotient`,
  `HermitianLattice.finitePlaceNorm_orthSum`,
  `HermitianLattice.finitePlaceNorm_apply_le_dual`,
  `HermitianLattice.exists_dual_lattice_adicAbv_eq_finitePlaceNorm`,
  `HermitianLattice.finitePlaceNorm_tensorProd_tmul`,
  `HermitianLattice.finitePlaceNorm_exteriorPower_ιMulti_le_prod`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.toAdelicNormedModule_toHermitianLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.AdelicNormedModule.toHermitianLattice_toAdelicNormedModule`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain Module NumberField
open scoped nonZeroDivisors Pointwise TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

section FinitePlaceCompatibility

private lemma submodule_smul_map_le {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [Module (𝓞 K) M₁] [IsScalarTower (𝓞 K) K M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (𝓞 K) M₂] [IsScalarTower (𝓞 K) K M₂]
    (f : M₁ →ₗ[K] M₂) (I : Submodule (𝓞 K) K) {L₁ : Submodule (𝓞 K) M₁}
    {L₂ : Submodule (𝓞 K) M₂} (hL : L₁.map (f.restrictScalars (𝓞 K)) ≤ L₂) {x : M₁}
    (hx : x ∈ I • L₁) : f x ∈ I • L₂ := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr u hu
    rw [map_smul]
    exact Submodule.smul_mem_smul hr (hL (Submodule.mem_map_of_mem hu))
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

variable {K V V₁ V₂ W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

private lemma adicAbv_eq_one_of_notMem {p : HeightOneSpectrum (𝓞 K)} {s : 𝓞 K}
    (hs : s ∉ p.asIdeal) : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K s) = 1 := by
  have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.asIdeal.zero_mem)
  have hsK0 : algebraMap (𝓞 K) K s ≠ 0 :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hs0
  rw [adicAbv_eq_absNorm_zpow_neg_count p hsK0,
    FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem (K := K) p hs,
    neg_zero, zpow_zero]

private lemma adicAbv_algebraMap_le_one (p : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K r) ≤ 1 := by
  have h1 : (p.unitOfPrime K ^ (0 : ℤ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = 1 := zpow_zero _
  refine (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p 0
    (algebraMap (𝓞 K) K r)).mpr ⟨1, p.isPrime.one_notMem, ?_⟩
  rw [map_one, one_mul, h1, Units.val_one, FractionalIdeal.mem_one_iff]
  exact ⟨r, rfl⟩

/-- Every $K$-subspace $U \subseteq V$ admits a $K$-linear retraction $\pi : V \to U$ carrying
`E.lattice` into `(E.subspace U).lattice`. -/
theorem HermitianLattice.exists_subspace_retraction (E : HermitianLattice K V)
    (U : Submodule K V) :
    ∃ π : V →ₗ[K] U, (∀ u : U, π (u : V) = u) ∧ ∀ v ∈ E.lattice, π v ∈ (E.subspace U).lattice := by
  classical
  obtain ⟨sec, hsec⟩ := E.exists_section_quotient_lattice U
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let b : Basis (Fin (Module.finrank K (V ⧸ U))) K (V ⧸ U) := Module.finBasis K (V ⧸ U)
  have hscale : ∀ i, ∃ r : 𝓞 K, r ≠ 0 ∧ r • b i ∈ (E.quotient U).lattice := fun i ↦
    Submodule.IsLattice.exists_ne_zero_smul_mem K (E.quotient U).lattice
      (E.quotient U).isLattice.span_eq_top (b i)
  choose r hr0 hrmem using hscale
  have hrK : ∀ i, algebraMap (𝓞 K) K (r i) ≠ 0 := fun i ↦
    FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne (hr0 i)
  let secK : (V ⧸ U) →ₗ[K] V :=
    b.constr K fun i ↦ (algebraMap (𝓞 K) K (r i))⁻¹ • (sec ⟨r i • b i, hrmem i⟩ : V)
  have hsecK_bi : ∀ i, secK (b i) =
      (algebraMap (𝓞 K) K (r i))⁻¹ • (sec ⟨r i • b i, hrmem i⟩ : V) := fun i ↦ by
    simp [secK]
  have hU_secK : ∀ q : V ⧸ U, U.mkQ (secK q) = q := by
    have hcomp : U.mkQ.comp secK = LinearMap.id := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.id_apply, hsecK_bi, map_smul,
        show U.mkQ (sec ⟨r i • b i, hrmem i⟩ : V) = r i • b i from hsec _,
        ← algebraMap_smul K (r i), smul_smul, inv_mul_cancel₀ (hrK i), one_smul]
    exact fun q ↦ LinearMap.congr_fun hcomp q
  have hsecK_lat : ∀ q : (E.quotient U).lattice, secK (q : V ⧸ U) = (sec q : V) := by
    intro q
    let c : Fin (Module.finrank K (V ⧸ U)) → K :=
      fun i ↦ b.repr (q : V ⧸ U) i * (algebraMap (𝓞 K) K (r i))⁻¹
    have hc_frac : ∀ i, ∃ p : 𝓞 K × (𝓞 K)⁰,
        IsLocalization.mk' K p.1 p.2 = c i := fun i ↦
      IsLocalization.mk'_surjective (𝓞 K)⁰ (c i)
    choose p hp using hc_frac
    let d : 𝓞 K := ∏ i, ((p i).2 : 𝓞 K)
    have hd0 : d ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (p i).2.2
    have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd0
    let m : Fin (Module.finrank K (V ⧸ U)) → 𝓞 K :=
      fun i ↦ (p i).1 * ∏ j ∈ Finset.univ.erase i, ((p j).2 : 𝓞 K)
    have hm_eq : ∀ i, algebraMap (𝓞 K) K (m i) = algebraMap (𝓞 K) K d * c i := fun i ↦ by
      have hpc : algebraMap (𝓞 K) K ((p i).2 : 𝓞 K) * c i = algebraMap (𝓞 K) K (p i).1 := by
        rw [← hp i, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
        exact FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne
          (nonZeroDivisors.ne_zero (p i).2.2)
      calc
        algebraMap (𝓞 K) K (m i)
            = algebraMap (𝓞 K) K (p i).1 *
                ∏ j ∈ Finset.univ.erase i, algebraMap (𝓞 K) K ((p j).2 : 𝓞 K) := by
              rw [map_mul, map_prod]
        _ = (algebraMap (𝓞 K) K ((p i).2 : 𝓞 K) * c i) *
              ∏ j ∈ Finset.univ.erase i, algebraMap (𝓞 K) K ((p j).2 : 𝓞 K) := by rw [hpc]
        _ = (algebraMap (𝓞 K) K ((p i).2 : 𝓞 K) *
              ∏ j ∈ Finset.univ.erase i, algebraMap (𝓞 K) K ((p j).2 : 𝓞 K)) * c i := by ring
        _ = (∏ j, algebraMap (𝓞 K) K ((p j).2 : 𝓞 K)) * c i := by
              rw [Finset.mul_prod_erase Finset.univ
                (fun j ↦ algebraMap (𝓞 K) K ((p j).2 : 𝓞 K)) (Finset.mem_univ i)]
        _ = algebraMap (𝓞 K) K d * c i := by rw [map_prod]
    have hq_eq : d • q = ∑ i, m i • ⟨r i • b i, hrmem i⟩ := by
      apply Subtype.ext
      rw [SetLike.val_smul, Submodule.coe_sum, ← algebraMap_smul K d]
      conv_lhs => rw [← b.sum_repr (q : V ⧸ U), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : ((⟨r i • b i, hrmem i⟩ : (E.quotient U).lattice) : V ⧸ U) = r i • b i := rfl
      rw [SetLike.val_smul, hval, ← algebraMap_smul K (m i), ← algebraMap_smul K (r i),
        smul_smul, smul_smul, hm_eq i]
      refine congrArg (· • b i) ?_
      dsimp only [c]
      field_simp [hrK i]
    have hsec_smul : algebraMap (𝓞 K) K d • (sec q : V) =
        ∑ i, algebraMap (𝓞 K) K (m i) • (sec ⟨r i • b i, hrmem i⟩ : V) := by
      have hs := congrArg (fun x : E.lattice ↦ (x : V)) (congrArg sec hq_eq)
      rw [map_smul, map_sum, SetLike.val_smul, ← algebraMap_smul K d, Submodule.coe_sum] at hs
      refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_smul, SetLike.val_smul, ← algebraMap_smul K (m i)]
    have hsecK_smul : algebraMap (𝓞 K) K d • secK (q : V ⧸ U) =
        ∑ i, algebraMap (𝓞 K) K (m i) • (sec ⟨r i • b i, hrmem i⟩ : V) := by
      conv_lhs => rw [← b.sum_repr (q : V ⧸ U), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hsecK_bi, smul_smul, smul_smul, mul_assoc,
        show b.repr (q : V ⧸ U) i * (algebraMap (𝓞 K) K (r i))⁻¹ = c i from rfl, ← hm_eq i]
    exact smul_right_injective V hdK (hsecK_smul.trans hsec_smul.symm)
  let π : V →ₗ[K] U :=
    { toFun := fun v ↦ ⟨v - secK (U.mkQ v), by
        rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, map_sub, hU_secK, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [map_add, Submodule.coe_add]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [RingHom.id_apply, map_smul, SetLike.val_smul, smul_sub]) }
  refine ⟨π, fun u ↦ Subtype.ext ?_, fun v hv ↦ ?_⟩
  · change (u : V) - secK (U.mkQ (u : V)) = (u : V)
    have h0 : U.mkQ (u : V) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr u.2
    rw [h0, map_zero, sub_zero]
  · rw [E.mem_subspace_lattice]
    change v - secK (U.mkQ v) ∈ E.lattice
    have hq_mem : U.mkQ v ∈ (E.quotient U).lattice := (E.mem_quotient_lattice U _).mpr ⟨v, hv, rfl⟩
    have hsec_mem : secK (U.mkQ v) ∈ E.lattice := by
      rw [show U.mkQ v = (⟨U.mkQ v, hq_mem⟩ : (E.quotient U).lattice).1 from rfl, hsecK_lat]
      exact (sec ⟨U.mkQ v, hq_mem⟩).2
    exact Submodule.sub_mem _ hv hsec_mem

/-- Pullback invariance of `finitePlaceNorm` along a `K`-linear equivalence. -/
lemma HermitianLattice.finitePlaceNorm_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V)
    (p : HeightOneSpectrum (𝓞 K)) (w : W) :
    (E.comapEquiv e).finitePlaceNorm p w = E.finitePlaceNorm p (e w) := by
  apply HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff
  intro n
  rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff]
  constructor <;> rintro ⟨s, hs, hmem⟩ <;> refine ⟨s, hs, ?_⟩
  · have hsub : (E.comapEquiv e).lattice.map (e.toLinearMap.restrictScalars (𝓞 K)) ≤ E.lattice := by
      rintro v ⟨x, hx, rfl⟩
      rw [E.comapEquiv_lattice, SetLike.mem_coe, Submodule.mem_comap] at hx
      exact hx
    have hmem' := submodule_smul_map_le e.toLinearMap _ hsub hmem
    change e (s • w) ∈ _ at hmem'
    rwa [← algebraMap_smul K s, map_smul, algebraMap_smul] at hmem'
  · have hsub : E.lattice.map (e.symm.toLinearMap.restrictScalars (𝓞 K)) ≤
        (E.comapEquiv e).lattice := by
      rintro x ⟨v, hv, rfl⟩
      rw [E.comapEquiv_lattice, Submodule.mem_comap]
      change e (e.symm v) ∈ E.lattice; rwa [e.apply_symm_apply]
    have hmem' := submodule_smul_map_le e.symm.toLinearMap _ hsub hmem
    change e.symm (s • e w) ∈ _ at hmem'
    rwa [← algebraMap_smul K s, map_smul, e.symm_apply_apply, algebraMap_smul] at hmem'

@[simp]
lemma HermitianLattice.finitePlaceNorm_scaleMetric (E : HermitianLattice K V)
    (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    (E.scaleMetric r hr).finitePlaceNorm p v = E.finitePlaceNorm p v :=
  HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff (E.scaleMetric r hr) E p fun n ↦ by
    rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff,
      scaleMetric_lattice]

/-- Scaling law of `finitePlaceNorm` under multiplication by an invertible fractional ideal `I`. -/
@[simp]
theorem HermitianLattice.finitePlaceNorm_smulFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    (E.smulFractionalIdeal I).finitePlaceNorm p v =
      (p.asIdeal.absNorm : ℝ) ^ (FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K)) *
        E.finitePlaceNorm p v := by
  let k : ℤ := FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K)
  have hshift : ∀ n : ℤ,
      E.memFinFiltration p (n + k) v ↔ (E.smulFractionalIdeal I).memFinFiltration p n v := by
    intro n
    rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff]
    constructor
    · rintro ⟨s, hs, hmem⟩
      obtain ⟨t, ht, htle⟩ := exists_notMem_ideal_mul_unitOfPrime_zpow_le_fractionalIdeal I p
      refine ⟨t * s, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim ht hs, ?_⟩
      have heq : (t * s) • v = algebraMap (𝓞 K) K t • (s • v) := by
        rw [mul_smul, algebraMap_smul]
      rw [heq]
      have h1 : algebraMap (𝓞 K) K t • (s • v) ∈
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t)).coeToSubmodule •
            (((p.unitOfPrime K ^ (n + k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice) :=
        Submodule.smul_mem_smul (FractionalIdeal.mem_spanSingleton_self _ _) hmem
      rw [← coeToSubmodule_smul_mul] at h1
      have hpow : (p.unitOfPrime K ^ (n + k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
          p.unitOfPrime K ^ n * p.unitOfPrime K ^ k := by rw [← zpow_add]
      rw [hpow, Units.val_mul] at h1
      have hsub : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
          (((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
            ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K)) ≤
          ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
            (I : FractionalIdeal (𝓞 K)⁰ K) := by
        calc
          _ = ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K) *
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
                  ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                    FractionalIdeal (𝓞 K)⁰ K)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htle bot_le
      have h2 := coeToSubmodule_smul_mono_left hsub E.lattice h1
      rw [coeToSubmodule_smul_mul] at h2
      simpa [smulFractionalIdeal_lattice] using h2
    · rintro ⟨s, hs, hmem⟩
      obtain ⟨t, ht, htle⟩ := exists_notMem_ideal_mul_fractionalIdeal_le_unitOfPrime_zpow I p
      refine ⟨t * s, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim ht hs, ?_⟩
      have heq : (t * s) • v = algebraMap (𝓞 K) K t • (s • v) := by
        rw [mul_smul, algebraMap_smul]
      rw [heq]
      rw [smulFractionalIdeal_lattice, ← coeToSubmodule_smul_mul] at hmem
      have h1 : algebraMap (𝓞 K) K t • (s • v) ∈
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t)).coeToSubmodule •
            ((((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) *
              (I : FractionalIdeal (𝓞 K)⁰ K)).coeToSubmodule • E.lattice) :=
        Submodule.smul_mem_smul (FractionalIdeal.mem_spanSingleton_self _ _) hmem
      rw [← coeToSubmodule_smul_mul] at h1
      have hsub : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
          (((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
            (I : FractionalIdeal (𝓞 K)⁰ K)) ≤
          ((p.unitOfPrime K ^ (n + k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by
        have hpow : ((p.unitOfPrime K ^ (n + k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) =
            ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) *
              ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) := by rw [zpow_add, Units.val_mul]
        rw [hpow]
        calc
          _ = ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K) *
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
                  (I : FractionalIdeal (𝓞 K)⁰ K)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htle bot_le
      exact coeToSubmodule_smul_mono_left hsub E.lattice h1
  have hnorm := E.finitePlaceNorm_eq_zpow_mul_of_shift (E.smulFractionalIdeal I) p k hshift
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
  calc
    (E.smulFractionalIdeal I).finitePlaceNorm p v
        = (p.asIdeal.absNorm : ℝ) ^ k *
            ((p.asIdeal.absNorm : ℝ) ^ (-k) * (E.smulFractionalIdeal I).finitePlaceNorm p v) := by
          rw [← mul_assoc, ← zpow_add₀ habs_pos.ne', add_neg_cancel, zpow_zero, one_mul]
    _ = (p.asIdeal.absNorm : ℝ) ^ k * E.finitePlaceNorm p v := by rw [← hnorm]

@[simp]
lemma HermitianLattice.finitePlaceNorm_twistDivisor (D : ArakelovDivisor K)
    (E : HermitianLattice K V) (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    (E.twistDivisor D).finitePlaceNorm p v =
      (p.asIdeal.absNorm : ℝ) ^ (-D.finPart p) * E.finitePlaceNorm p v := by
  have heq : ∀ n : ℤ,
      (E.twistDivisor D).memFinFiltration p n v ↔
        (E.smulFractionalIdeal D.fractionalIdeal).memFinFiltration p n v := fun n ↦ by
    rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff,
      twistDivisor_lattice, smulFractionalIdeal_lattice]
  rw [HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff (E.twistDivisor D)
      (E.smulFractionalIdeal D.fractionalIdeal) p heq,
    E.finitePlaceNorm_smulFractionalIdeal D.fractionalIdeal p v,
    ArakelovDivisor.count_fractionalIdeal]

/-- Finite-place norm of the trivial lattice `HermitianLattice.trivial K` equals `adicAbv`. -/
@[simp]
theorem HermitianLattice.finitePlaceNorm_trivial (p : HeightOneSpectrum (𝓞 K)) (a : K) :
    (HermitianLattice.trivial K).finitePlaceNorm p a = HeightOneSpectrum.adicAbv K p a := by
  have htriv : (HermitianLattice.trivial K).lattice =
      (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
    rw [HermitianLattice.trivial_def, ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one]
  have h1 : (HermitianLattice.trivial K).finitePlaceNorm p (1 : K) = 1 := by
    have hmem0 : (HermitianLattice.trivial K).memFinFiltration p 0 (1 : K) := by
      rw [HermitianLattice.memFinFiltration_iff]
      refine ⟨1, p.isPrime.one_notMem, ?_⟩
      rw [one_smul, zpow_zero, Units.val_one, coeToSubmodule_smul_one, htriv]
      exact FractionalIdeal.one_mem_one (𝓞 K)⁰
    have hnot1 : ¬ (HermitianLattice.trivial K).memFinFiltration p 1 (1 : K) := by
      rw [HermitianLattice.memFinFiltration_iff]
      rintro ⟨s, hs, hsm⟩
      rw [htriv, zpow_one, coeToSubmodule_smul_eq_mul, mul_one, ← algebraMap_smul K s 1,
        smul_eq_mul, mul_one] at hsm
      rw [FractionalIdeal.mem_coeToSubmodule, IsDedekindDomain.HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.mem_coeIdeal] at hsm
      obtain ⟨b, hb, hbeq⟩ := hsm
      have hsb : s = b := FaithfulSMul.algebraMap_injective (𝓞 K) K hbeq.symm
      exact hs (hsb ▸ hb)
    have hle := ((HermitianLattice.trivial K).memFinFiltration_iff_finitePlaceNorm_le p 0 1).mp
      hmem0
    have hgt : (p.asIdeal.absNorm : ℝ) ^ (-(1 : ℤ)) <
        (HermitianLattice.trivial K).finitePlaceNorm p 1 := by
      by_contra hle'
      push Not at hle'
      exact hnot1 (((HermitianLattice.trivial K).memFinFiltration_iff_finitePlaceNorm_le p 1 1).mpr
        hle')
    obtain ⟨n, hn⟩ := (HermitianLattice.trivial K).finitePlaceNorm_isLatticeValue p one_ne_zero
    have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
    rw [hn] at hle hgt ⊢
    have hle' : -n ≤ 0 := (zpow_le_zpow_iff_right₀ h1lt).mp (by simpa using hle)
    rw [zpow_lt_zpow_iff_right₀ h1lt] at hgt
    have hn0 : n = 0 := by omega
    rw [hn0, neg_zero, zpow_zero]
  calc
    (HermitianLattice.trivial K).finitePlaceNorm p a
        = (HermitianLattice.trivial K).finitePlaceNorm p (a • (1 : K)) := by simp
    _ = HeightOneSpectrum.adicAbv K p a *
          (HermitianLattice.trivial K).finitePlaceNorm p (1 : K) :=
          (HermitianLattice.trivial K).finitePlaceNorm_smul p a 1
    _ = HeightOneSpectrum.adicAbv K p a := by rw [h1, mul_one]

/-- Finite-place norm of an Arakelov divisor line bundle `ofArakelovDivisor D`. -/
@[simp]
theorem HermitianLattice.finitePlaceNorm_ofArakelovDivisor (D : ArakelovDivisor K)
    (p : HeightOneSpectrum (𝓞 K)) (a : K) :
    (HermitianLattice.ofArakelovDivisor D).finitePlaceNorm p a =
      (p.asIdeal.absNorm : ℝ) ^ (-D.finPart p) * HeightOneSpectrum.adicAbv K p a := by
  have htriv : (HermitianLattice.trivial K).lattice =
      (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
    rw [HermitianLattice.trivial_def, ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one]
  have hlat : (HermitianLattice.ofArakelovDivisor D).lattice =
      ((HermitianLattice.trivial K).twistDivisor D).lattice := by
    rw [ofArakelovDivisor_lattice, twistDivisor_lattice, htriv, coeToSubmodule_smul_eq_mul, mul_one]
  have heq : ∀ n : ℤ,
      (HermitianLattice.ofArakelovDivisor D).memFinFiltration p n a ↔
        ((HermitianLattice.trivial K).twistDivisor D).memFinFiltration p n a := fun n ↦ by
    rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff, hlat]
  rw [HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff
      (HermitianLattice.ofArakelovDivisor D) ((HermitianLattice.trivial K).twistDivisor D) p heq,
    finitePlaceNorm_twistDivisor, finitePlaceNorm_trivial]

/-- Restriction of an adelic Hermitian lattice to a subspace preserves `finitePlaceNorm`. -/
@[simp]
theorem HermitianLattice.finitePlaceNorm_subspace (E : HermitianLattice K V)
    (U : Submodule K V) (p : HeightOneSpectrum (𝓞 K)) (u : U) :
    (E.subspace U).finitePlaceNorm p u = E.finitePlaceNorm p (u : V) := by
  obtain ⟨π, hπ_ret, hπ_lat⟩ := E.exists_subspace_retraction U
  apply HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff
  intro n
  rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff]
  constructor
  · rintro ⟨s, hs, hmem⟩
    refine ⟨s, hs, ?_⟩
    have hsub : (E.subspace U).lattice.map (U.subtype.restrictScalars (𝓞 K)) ≤ E.lattice := by
      rintro v ⟨x, hx, rfl⟩; exact (E.mem_subspace_lattice U x).mp hx
    have hmem' := submodule_smul_map_le U.subtype _ hsub hmem
    change U.subtype (s • u) ∈ _ at hmem'
    rwa [← algebraMap_smul K s, map_smul, algebraMap_smul] at hmem'
  · rintro ⟨s, hs, hmem⟩
    refine ⟨s, hs, ?_⟩
    have hsub : E.lattice.map (π.restrictScalars (𝓞 K)) ≤ (E.subspace U).lattice := by
      rintro x ⟨v, hv, rfl⟩; exact hπ_lat v hv
    have hmem' := submodule_smul_map_le π _ hsub hmem
    rwa [← algebraMap_smul K s, map_smul, hπ_ret u, algebraMap_smul] at hmem'

/-- Quotient projection is non-expansive for `finitePlaceNorm` at every prime `p`. -/
theorem HermitianLattice.finitePlaceNorm_quotient_le (E : HermitianLattice K V)
    (U : Submodule K V) (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    (E.quotient U).finitePlaceNorm p (U.mkQ v) ≤ E.finitePlaceNorm p v := by
  apply HermitianLattice.finitePlaceNorm_le_of_memFinFiltration_imp
  intro n hfilt
  rw [HermitianLattice.memFinFiltration_iff] at hfilt ⊢
  obtain ⟨s, hs, hmem⟩ := hfilt
  refine ⟨s, hs, ?_⟩
  have hsub : E.lattice.map (U.mkQ.restrictScalars (𝓞 K)) ≤ (E.quotient U).lattice := by
    rintro q ⟨x, hx, rfl⟩; exact (E.mem_quotient_lattice U _).mpr ⟨x, hx, rfl⟩
  have hmem' := submodule_smul_map_le U.mkQ _ hsub hmem
  rwa [← algebraMap_smul K s, map_smul, algebraMap_smul] at hmem'

/-- Attainment of the quotient infimum norm at each finite place `p`: there exists `u ∈ U` such
that `(E.quotient U).finitePlaceNorm p (U.mkQ v) = E.finitePlaceNorm p (v + u)`. -/
theorem HermitianLattice.exists_add_mem_finitePlaceNorm_eq_quotient
    (E : HermitianLattice K V) (U : Submodule K V) (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    ∃ u ∈ U, (E.quotient U).finitePlaceNorm p (U.mkQ v) = E.finitePlaceNorm p (v + u) := by
  by_cases hqv : U.mkQ v = 0
  · have hvU : v ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hqv
    refine ⟨-v, U.neg_mem hvU, ?_⟩
    rw [hqv, add_neg_cancel, (E.quotient U).finitePlaceNorm_zero, E.finitePlaceNorm_zero]
  obtain ⟨n₀, hn₀_eq⟩ := (E.quotient U).finitePlaceNorm_isLatticeValue p hqv
  have hfilt : (E.quotient U).memFinFiltration p n₀ (U.mkQ v) :=
    ((E.quotient U).memFinFiltration_iff_finitePlaceNorm_le p n₀ (U.mkQ v)).mpr hn₀_eq.le
  rw [HermitianLattice.memFinFiltration_iff] at hfilt
  obtain ⟨s, hs, hmem⟩ := hfilt
  have hlift : ∀ q ∈ ((p.unitOfPrime K ^ n₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E.quotient U).lattice,
      ∃ w ∈ ((p.unitOfPrime K ^ n₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice, U.mkQ w = q := fun q hq ↦ by
    refine Submodule.smul_induction_on hq ?_ ?_
    · intro r hr q₀ hq₀
      obtain ⟨w₀, hw₀, rfl⟩ := (E.mem_quotient_lattice U q₀).mp hq₀
      exact ⟨r • w₀, Submodule.smul_mem_smul hr hw₀, map_smul U.mkQ r w₀⟩
    · rintro a b ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
      exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, map_add U.mkQ w₁ w₂⟩
  obtain ⟨w, hw, hwq⟩ := hlift _ hmem
  have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.asIdeal.zero_mem)
  have hsK : algebraMap (𝓞 K) K s ≠ 0 :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hs0
  have hker : w - s • v ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, map_sub, hwq,
      ← algebraMap_smul K s v, map_smul, algebraMap_smul, sub_self]
  let u : V := (algebraMap (𝓞 K) K s)⁻¹ • (w - s • v)
  have huU : u ∈ U := U.smul_mem _ hker
  have hsu : s • (v + u) = w := by
    rw [← algebraMap_smul K s, smul_add, show algebraMap (𝓞 K) K s • u = w - s • v by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsK, one_smul]]
    rw [← algebraMap_smul K s v]; abel
  have hvu_le : E.finitePlaceNorm p (v + u) ≤ (p.asIdeal.absNorm : ℝ) ^ (-n₀) :=
    (E.memFinFiltration_iff_finitePlaceNorm_le p n₀ (v + u)).mp
      ((E.memFinFiltration_iff p n₀ (v + u)).mpr ⟨s, hs, hsu ▸ hw⟩)
  have hq_le : (E.quotient U).finitePlaceNorm p (U.mkQ v) ≤ E.finitePlaceNorm p (v + u) := by
    have heq : U.mkQ (v + u) = U.mkQ v := by
      rw [map_add, Submodule.mkQ_apply U u, (Submodule.Quotient.mk_eq_zero U).mpr huU, add_zero]
    rw [← heq]
    exact E.finitePlaceNorm_quotient_le U p (v + u)
  exact ⟨u, huU, le_antisymm hq_le (hvu_le.trans hn₀_eq.symm.le)⟩

/-- Non-archimedean max-norm on orthogonal direct sums `E₁.orthSum E₂`. -/
theorem HermitianLattice.finitePlaceNorm_orthSum
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (p : HeightOneSpectrum (𝓞 K)) (v₁ : V₁) (v₂ : V₂) :
    (E₁.orthSum E₂).finitePlaceNorm p (v₁, v₂) =
      max (E₁.finitePlaceNorm p v₁) (E₂.finitePlaceNorm p v₂) := by
  have hfilt : ∀ n : ℤ,
      (E₁.orthSum E₂).memFinFiltration p n (v₁, v₂) ↔
        E₁.memFinFiltration p n v₁ ∧ E₂.memFinFiltration p n v₂ := fun n ↦ by
    rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff,
      HermitianLattice.memFinFiltration_iff]
    constructor
    · rintro ⟨s, hs, hmem⟩
      have h1 : s • v₁ ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E₁.lattice := by
        have hsub : (E₁.orthSum E₂).lattice.map ((LinearMap.fst K V₁ V₂).restrictScalars (𝓞 K)) ≤
            E₁.lattice := by
          rintro x ⟨⟨a, b⟩, hab, rfl⟩; rw [orthSum_lattice] at hab; exact hab.1
        have hmem' := submodule_smul_map_le (LinearMap.fst K V₁ V₂) _ hsub hmem
        change LinearMap.fst K V₁ V₂ (s • (v₁, v₂)) ∈ _ at hmem'
        rwa [← algebraMap_smul K s, map_smul, algebraMap_smul] at hmem'
      have h2 : s • v₂ ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E₂.lattice := by
        have hsub : (E₁.orthSum E₂).lattice.map ((LinearMap.snd K V₁ V₂).restrictScalars (𝓞 K)) ≤
            E₂.lattice := by
          rintro x ⟨⟨a, b⟩, hab, rfl⟩; rw [orthSum_lattice] at hab; exact hab.2
        have hmem' := submodule_smul_map_le (LinearMap.snd K V₁ V₂) _ hsub hmem
        change LinearMap.snd K V₁ V₂ (s • (v₁, v₂)) ∈ _ at hmem'
        rwa [← algebraMap_smul K s, map_smul, algebraMap_smul] at hmem'
      exact ⟨⟨s, hs, h1⟩, ⟨s, hs, h2⟩⟩
    · rintro ⟨⟨s₁, hs₁, hmem₁⟩, ⟨s₂, hs₂, hmem₂⟩⟩
      refine ⟨s₁ * s₂, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim hs₁ hs₂, ?_⟩
      have h1 : (s₁ * s₂) • (v₁, (0 : V₂)) ∈
          ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E₁.orthSum E₂).lattice := by
        have hsub : E₁.lattice.map ((LinearMap.inl K V₁ V₂).restrictScalars (𝓞 K)) ≤
            (E₁.orthSum E₂).lattice := by
          rintro z ⟨a, ha, rfl⟩; rw [orthSum_lattice]; exact ⟨ha, E₂.lattice.zero_mem⟩
        have hm₁ : s₂ • (s₁ • v₁) ∈
            ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E₁.lattice :=
          Submodule.smul_mem _ s₂ hmem₁
        rw [← mul_smul, mul_comm s₂ s₁] at hm₁
        have hmem' := submodule_smul_map_le (LinearMap.inl K V₁ V₂) _ hsub hm₁
        change LinearMap.inl K V₁ V₂ ((s₁ * s₂) • v₁) ∈ _ at hmem'
        rwa [← algebraMap_smul K (s₁ * s₂), map_smul, algebraMap_smul] at hmem'
      have h2 : (s₁ * s₂) • ((0 : V₁), v₂) ∈
          ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E₁.orthSum E₂).lattice := by
        have hsub : E₂.lattice.map ((LinearMap.inr K V₁ V₂).restrictScalars (𝓞 K)) ≤
            (E₁.orthSum E₂).lattice := by
          rintro z ⟨b, hb, rfl⟩; rw [orthSum_lattice]; exact ⟨E₁.lattice.zero_mem, hb⟩
        have hm₂ : s₁ • (s₂ • v₂) ∈
            ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E₂.lattice :=
          Submodule.smul_mem _ s₁ hmem₂
        rw [← mul_smul] at hm₂
        have hmem' := submodule_smul_map_le (LinearMap.inr K V₁ V₂) _ hsub hm₂
        change LinearMap.inr K V₁ V₂ ((s₁ * s₂) • v₂) ∈ _ at hmem'
        rwa [← algebraMap_smul K (s₁ * s₂), map_smul, algebraMap_smul] at hmem'
      have hsum : (s₁ * s₂) • (v₁, v₂) =
          (s₁ * s₂) • (v₁, (0 : V₂)) + (s₁ * s₂) • ((0 : V₁), v₂) := by
        rw [← smul_add]; simp
      rw [hsum]
      exact Submodule.add_mem _ h1 h2
  by_cases h12 : v₁ = 0 ∧ v₂ = 0
  · rcases h12 with ⟨rfl, rfl⟩
    rw [show ((0 : V₁), (0 : V₂)) = (0 : V₁ × V₂) from rfl, (E₁.orthSum E₂).finitePlaceNorm_zero,
      E₁.finitePlaceNorm_zero, E₂.finitePlaceNorm_zero, max_self]
  have hne : (v₁, v₂) ≠ 0 := fun h0 ↦ h12 (Prod.ext_iff.mp h0)
  obtain ⟨n₀, hn₀⟩ := (E₁.orthSum E₂).finitePlaceNorm_isLatticeValue p hne
  have hm : (E₁.orthSum E₂).memFinFiltration p n₀ (v₁, v₂) :=
    ((E₁.orthSum E₂).memFinFiltration_iff_finitePlaceNorm_le p n₀ (v₁, v₂)).mpr hn₀.le
  obtain ⟨hm1, hm2⟩ := (hfilt n₀).mp hm
  have hle : max (E₁.finitePlaceNorm p v₁) (E₂.finitePlaceNorm p v₂) ≤
      (E₁.orthSum E₂).finitePlaceNorm p (v₁, v₂) := by
    rw [hn₀]
    exact max_le ((E₁.memFinFiltration_iff_finitePlaceNorm_le p n₀ v₁).mp hm1)
      ((E₂.memFinFiltration_iff_finitePlaceNorm_le p n₀ v₂).mp hm2)
  have hge : (E₁.orthSum E₂).finitePlaceNorm p (v₁, v₂) ≤
      max (E₁.finitePlaceNorm p v₁) (E₂.finitePlaceNorm p v₂) := by
    rcases le_total (E₁.finitePlaceNorm p v₁) (E₂.finitePlaceNorm p v₂) with h | h
    · rw [max_eq_right h]
      have hv₂ : v₂ ≠ 0 := by
        intro h0; subst h0
        rw [E₂.finitePlaceNorm_zero] at h
        have hv₁0 : E₁.finitePlaceNorm p v₁ = 0 :=
          le_antisymm h (E₁.finitePlaceNorm_nonneg p v₁)
        exact h12 ⟨(E₁.finitePlaceNorm_eq_zero_iff p v₁).mp hv₁0, rfl⟩
      obtain ⟨m, hm⟩ := E₂.finitePlaceNorm_isLatticeValue p hv₂
      have hm_le : (E₁.orthSum E₂).memFinFiltration p m (v₁, v₂) :=
        (hfilt m).mpr ⟨(E₁.memFinFiltration_iff_finitePlaceNorm_le p m v₁).mpr (h.trans hm.le),
          (E₂.memFinFiltration_iff_finitePlaceNorm_le p m v₂).mpr hm.le⟩
      exact ((E₁.orthSum E₂).memFinFiltration_iff_finitePlaceNorm_le p m (v₁, v₂)).mp hm_le
        |>.trans hm.symm.le
    · rw [max_eq_left h]
      have hv₁ : v₁ ≠ 0 := by
        intro h0; subst h0
        rw [E₁.finitePlaceNorm_zero] at h
        have hv₂0 : E₂.finitePlaceNorm p v₂ = 0 :=
          le_antisymm h (E₂.finitePlaceNorm_nonneg p v₂)
        exact h12 ⟨rfl, (E₂.finitePlaceNorm_eq_zero_iff p v₂).mp hv₂0⟩
      obtain ⟨m, hm⟩ := E₁.finitePlaceNorm_isLatticeValue p hv₁
      have hm_le : (E₁.orthSum E₂).memFinFiltration p m (v₁, v₂) :=
        (hfilt m).mpr ⟨(E₁.memFinFiltration_iff_finitePlaceNorm_le p m v₁).mpr hm.le,
          (E₂.memFinFiltration_iff_finitePlaceNorm_le p m v₂).mpr (h.trans hm.le)⟩
      exact ((E₁.orthSum E₂).memFinFiltration_iff_finitePlaceNorm_le p m (v₁, v₂)).mp hm_le
        |>.trans hm.symm.le
  exact le_antisymm hge hle

/-- Non-archimedean dual pairing inequality: `|f v|_p ≤ ‖f‖_{E^∨, p} * ‖v‖_{E, p}`. -/
theorem HermitianLattice.finitePlaceNorm_apply_le_dual (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (f : Module.Dual K V) (v : V) :
    HeightOneSpectrum.adicAbv K p (f v) ≤ E.dual.finitePlaceNorm p f * E.finitePlaceNorm p v := by
  by_cases hf : f = 0
  · subst hf; rw [LinearMap.zero_apply, map_zero, E.dual.finitePlaceNorm_zero, zero_mul]
  by_cases hv : v = 0
  · subst hv; rw [map_zero, map_zero, E.finitePlaceNorm_zero, mul_zero]
  obtain ⟨nf, hnf⟩ := E.dual.finitePlaceNorm_isLatticeValue p hf
  obtain ⟨nv, hnv⟩ := E.finitePlaceNorm_isLatticeValue p hv
  obtain ⟨sf, hsf, hmemf⟩ :=
    (E.dual.memFinFiltration_iff p nf f).mp
      ((E.dual.memFinFiltration_iff_finitePlaceNorm_le p nf f).mpr hnf.le)
  obtain ⟨sv, hsv, hmemv⟩ :=
    (E.memFinFiltration_iff p nv v).mp
      ((E.memFinFiltration_iff_finitePlaceNorm_le p nv v).mpr hnv.le)
  have hprod : (algebraMap (𝓞 K) K (sf * sv)) * (f v) ∈
      ((p.unitOfPrime K ^ (nf + nv) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    have hpow : ((p.unitOfPrime K ^ (nf + nv) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) =
        ((p.unitOfPrime K ^ nf : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) *
          ((p.unitOfPrime K ^ nv : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) := by rw [zpow_add, Units.val_mul]
    rw [hpow, ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]
    have hmul : (algebraMap (𝓞 K) K (sf * sv)) * (f v) = (sf • f) (sv • v) := by
      rw [← algebraMap_smul K sf f, ← algebraMap_smul K sv v, LinearMap.smul_apply, map_smul,
        map_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [hmul]
    refine Submodule.smul_induction_on hmemf (fun rf hrf g hg ↦ ?_) (fun a b ha hb ↦ ?_)
    · refine Submodule.smul_induction_on hmemv (fun rv hrv w hw ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        obtain ⟨c, hc⟩ := (E.mem_dual_lattice g).mp hg w hw
        rw [← hc, show rf * (rv * algebraMap (𝓞 K) K c) = c • (rf * rv) by
          rw [Algebra.smul_def]; ring]
        exact Submodule.smul_mem _ c (Submodule.mul_mem_mul hrf hrv)
      · rw [map_add]; exact Submodule.add_mem _ ha hb
    · rw [LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  have habv := (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p (nf + nv) (f v)).mpr
    ⟨sf * sv, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim hsf hsv, hprod⟩
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
  refine habv.trans_eq ?_
  rw [hnf, hnv, ← zpow_add₀ habs_pos.ne']
  congr 1; ring

/-- Attainment of the `p`-adic norm of `v` by an integral dual functional `f ∈ E.dual.lattice`. -/
theorem HermitianLattice.exists_dual_lattice_adicAbv_eq_finitePlaceNorm
    (E : HermitianLattice K V) (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    ∃ f ∈ E.dual.lattice, HeightOneSpectrum.adicAbv K p (f v) = E.finitePlaceNorm p v := by
  classical
  by_cases hv : v = 0
  · subst hv; exact ⟨0, E.dual.lattice.zero_mem, by simp [E.finitePlaceNorm_zero]⟩
  let U : Submodule K V := K ∙ v
  have hvU : v ∈ U := Submodule.mem_span_singleton_self v
  let ev : K ≃ₗ[K] U :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨c • v, Submodule.smul_mem _ c hvU⟩
        map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
        map_smul' := fun r a ↦ Subtype.ext (smul_assoc r a v) }
      ⟨fun a b h ↦ by
        have h0 : (a - b) • v = 0 := by
          rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv),
       fun ⟨u, hu⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
        exact ⟨c, Subtype.ext hc⟩⟩
  have hev_one : ev 1 = ⟨v, hvU⟩ := Subtype.ext (one_smul K v)
  let J₀ : Submodule (𝓞 K) K :=
    (E.subspace U).lattice.map (ev.symm.toLinearMap.restrictScalars (𝓞 K))
  have hJ₀_lat : J₀.IsFullLattice K :=
    Submodule.isFullLattice_map (E.subspace U).lattice ev.symm.toLinearMap ev.symm.surjective
  have hJ₀_frac : _root_.IsFractional (𝓞 K)⁰ J₀ :=
    FractionalIdeal.isFractional_of_fg hJ₀_lat.fg
  let J : FractionalIdeal (𝓞 K)⁰ K := ⟨J₀, hJ₀_frac⟩
  have hJ_ne : J ≠ 0 := by
    intro hJ0
    have hx0 : ∀ x ∈ J₀, x = 0 := fun x hx ↦ by
      have hx' : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := hx
      rw [hJ0, FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot] at hx'
      exact hx'
    have hbot : Submodule.span K (J₀ : Set K) = ⊥ := Submodule.span_eq_bot.mpr hx0
    rw [hJ₀_lat.span_eq_top] at hbot
    have h1bot : (1 : K) ∈ (⊥ : Submodule K K) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1bot
    exact one_ne_zero h1bot
  let Ju : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 J hJ_ne
  let k : ℤ := FractionalIdeal.count K p (Ju : FractionalIdeal (𝓞 K)⁰ K)
  have hE_norm : E.finitePlaceNorm p v = (p.asIdeal.absNorm : ℝ) ^ k := by
    have htriv : (HermitianLattice.trivial K).lattice =
        (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
      rw [HermitianLattice.trivial_def, ofArakelovDivisor_lattice,
        ArakelovDivisor.fractionalIdeal_zero, Units.val_one]
    have hlat : ((HermitianLattice.trivial K).smulFractionalIdeal Ju).lattice = J₀ := by
      rw [smulFractionalIdeal_lattice, htriv, coeToSubmodule_smul_eq_mul, mul_one]; rfl
    have hsub_triv : ∀ n : ℤ,
        (E.subspace U).memFinFiltration p n ⟨v, hvU⟩ ↔
          ((HermitianLattice.trivial K).smulFractionalIdeal Ju).memFinFiltration p n (1 : K) := by
      intro n
      rw [HermitianLattice.memFinFiltration_iff, HermitianLattice.memFinFiltration_iff]
      constructor <;> rintro ⟨s, hs, hmem⟩ <;> refine ⟨s, hs, ?_⟩
      · have hm := submodule_smul_map_le ev.symm.toLinearMap _ (le_rfl : J₀ ≤ J₀) hmem
        have h1 : ev.symm (s • ⟨v, hvU⟩) = s • (1 : K) := by
          rw [← algebraMap_smul K s, map_smul, ← hev_one, LinearEquiv.symm_apply_apply,
            algebraMap_smul]
        change ev.symm (s • ⟨v, hvU⟩) ∈ _ at hm
        rw [hlat]
        rwa [h1] at hm
      · have hsub : J₀.map (ev.toLinearMap.restrictScalars (𝓞 K)) ≤ (E.subspace U).lattice := by
          rintro x ⟨c, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
        rw [hlat] at hmem
        have hmem' := submodule_smul_map_le ev.toLinearMap _ hsub hmem
        have h1 : ev (s • (1 : K)) = s • ⟨v, hvU⟩ := by
          rw [← algebraMap_smul K s, map_smul, hev_one, algebraMap_smul]
        change ev (s • (1 : K)) ∈ _ at hmem'
        rwa [h1] at hmem'
    rw [← E.finitePlaceNorm_subspace U p ⟨v, hvU⟩,
      (E.subspace U).finitePlaceNorm_eq_of_memFinFiltration_iff _ p hsub_triv,
      finitePlaceNorm_smulFractionalIdeal, finitePlaceNorm_trivial, map_one, mul_one]
  have hcnt_inv : FractionalIdeal.count K p ((Ju⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = -k := by
    have hdiv : ((Ju⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        1 / (Ju : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [one_div, Units.val_inv_eq_inv_val]
    rw [hdiv, FractionalIdeal.count_div K p one_ne_zero (Units.ne_zero Ju)]
    have h1 : FractionalIdeal.count K p (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
      have := count_unitOfPrime_zpow p p 0; simpa using this
    rw [h1, zero_sub]
  obtain ⟨b, _, hb_mem, hb_abv⟩ := exists_mem_unitOfPrime_zpow_adicAbv_eq (K := K) p (-k)
  obtain ⟨t, ht_notMem, htle⟩ :=
    exists_notMem_ideal_mul_unitOfPrime_zpow_le_fractionalIdeal Ju⁻¹ p
  rw [hcnt_inv] at htle
  let a : K := algebraMap (𝓞 K) K t * b
  have ha_mem : a ∈ (Ju⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := by
    apply htle
    rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]
    exact Submodule.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hb_mem
  have ha_abv : HeightOneSpectrum.adicAbv K p a = E.finitePlaceNorm p v := by
    dsimp only [a]
    rw [map_mul, adicAbv_eq_one_of_notMem ht_notMem, one_mul, hb_abv, neg_neg, hE_norm]
  obtain ⟨π, hπ_ret, hπ_lat⟩ := E.exists_subspace_retraction U
  let g : U →ₗ[K] K := (LinearMap.mul K K a).comp ev.symm.toLinearMap
  let f : Module.Dual K V := g.comp π
  refine ⟨f, (E.mem_dual_lattice f).mpr fun w hw ↦ ?_, ?_⟩
  · have hπw : π w ∈ (E.subspace U).lattice := hπ_lat w hw
    have hev_mem : ev.symm (π w) ∈ (Ju : FractionalIdeal (𝓞 K)⁰ K) :=
      Submodule.mem_map_of_mem hπw
    have hmul : a * ev.symm (π w) ∈ ((Ju⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) * (Ju : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]
      exact Submodule.mul_mem_mul ha_mem hev_mem
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, FractionalIdeal.mem_one_iff] at hmul
    exact hmul
  · have hfv : f v = a := by
      change a * ev.symm (π (⟨v, hvU⟩ : U)) = a
      rw [hπ_ret ⟨v, hvU⟩, ← hev_one, LinearEquiv.symm_apply_apply, mul_one]
    rwa [hfv]

/-- Multiplicativity of `finitePlaceNorm` on pure tensor products `v₁ ⊗ₜ[K] v₂`. -/
@[simp]
theorem HermitianLattice.finitePlaceNorm_tensorProd_tmul
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (p : HeightOneSpectrum (𝓞 K)) (v₁ : V₁) (v₂ : V₂) :
    (E₁.tensorProd E₂).finitePlaceNorm p (v₁ ⊗ₜ[K] v₂) =
      E₁.finitePlaceNorm p v₁ * E₂.finitePlaceNorm p v₂ := by
  by_cases hv₁ : v₁ = 0
  · subst hv₁; simp [TensorProduct.zero_tmul, E₁.finitePlaceNorm_zero,
      (E₁.tensorProd E₂).finitePlaceNorm_zero]
  by_cases hv₂ : v₂ = 0
  · subst hv₂; simp [TensorProduct.tmul_zero, E₂.finitePlaceNorm_zero,
      (E₁.tensorProd E₂).finitePlaceNorm_zero]
  have hle : (E₁.tensorProd E₂).finitePlaceNorm p (v₁ ⊗ₜ[K] v₂) ≤
      E₁.finitePlaceNorm p v₁ * E₂.finitePlaceNorm p v₂ := by
    obtain ⟨n₁, hn₁⟩ := E₁.finitePlaceNorm_isLatticeValue p hv₁
    obtain ⟨n₂, hn₂⟩ := E₂.finitePlaceNorm_isLatticeValue p hv₂
    obtain ⟨s₁, hs₁, hmem₁⟩ := (E₁.memFinFiltration_iff p n₁ v₁).mp
      ((E₁.memFinFiltration_iff_finitePlaceNorm_le p n₁ v₁).mpr hn₁.le)
    obtain ⟨s₂, hs₂, hmem₂⟩ := (E₂.memFinFiltration_iff p n₂ v₂).mp
      ((E₂.memFinFiltration_iff_finitePlaceNorm_le p n₂ v₂).mpr hn₂.le)
    have htm : (s₁ * s₂) • (v₁ ⊗ₜ[K] v₂) ∈
        ((p.unitOfPrime K ^ (n₁ + n₂) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E₁.tensorProd E₂).lattice := by
      have hpow : ((p.unitOfPrime K ^ (n₁ + n₂) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) =
          ((p.unitOfPrime K ^ n₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
            ((p.unitOfPrime K ^ n₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by rw [zpow_add, Units.val_mul]
      have heq : (s₁ * s₂) • (v₁ ⊗ₜ[K] v₂) = (s₁ • v₁) ⊗ₜ[K] (s₂ • v₂) := by
        rw [← algebraMap_smul K (s₁ * s₂), ← algebraMap_smul K s₁, ← algebraMap_smul K s₂,
          map_mul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
      rw [heq]
      refine Submodule.smul_induction_on hmem₁ (fun r₁ hr₁ w₁ hw₁ ↦ ?_) (fun a b ha hb ↦ ?_)
      · refine Submodule.smul_induction_on hmem₂ (fun r₂ hr₂ w₂ hw₂ ↦ ?_) (fun a b ha hb ↦ ?_)
        · rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm r₂ r₁, hpow]
          have hr : r₁ * r₂ ∈ ((p.unitOfPrime K ^ n₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
              ((p.unitOfPrime K ^ n₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]
            exact Submodule.mul_mem_mul hr₁ hr₂
          exact Submodule.smul_mem_smul hr (tmul_mem_tensorProd_lattice E₁ E₂ hw₁ hw₂)
        · rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
      · rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
    have hnorm := ((E₁.tensorProd E₂).memFinFiltration_iff_finitePlaceNorm_le p (n₁ + n₂)
      (v₁ ⊗ₜ[K] v₂)).mp (((E₁.tensorProd E₂).memFinFiltration_iff p (n₁ + n₂)
      (v₁ ⊗ₜ[K] v₂)).mpr ⟨s₁ * s₂, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim hs₁ hs₂, htm⟩)
    have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
    refine hnorm.trans_eq ?_
    rw [hn₁, hn₂, ← zpow_add₀ habs_pos.ne']
    congr 1; ring
  have hge : E₁.finitePlaceNorm p v₁ * E₂.finitePlaceNorm p v₂ ≤
      (E₁.tensorProd E₂).finitePlaceNorm p (v₁ ⊗ₜ[K] v₂) := by
    obtain ⟨f₁, hf₁, hfv₁⟩ := E₁.exists_dual_lattice_adicAbv_eq_finitePlaceNorm p v₁
    obtain ⟨f₂, hf₂, hfv₂⟩ := E₂.exists_dual_lattice_adicAbv_eq_finitePlaceNorm p v₂
    let Φ : (V₁ ⊗[K] V₂) →ₗ[K] K := TensorProduct.lift (f₁.smulRight f₂)
    have hΦ_tmul : ∀ w₁ w₂, Φ (w₁ ⊗ₜ[K] w₂) = f₁ w₁ * f₂ w₂ := fun w₁ w₂ ↦ by simp [Φ]
    have hΦ_lat : ∀ z ∈ (E₁.tensorProd E₂).lattice,
        ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = Φ z := fun z hz ↦ by
      rw [tensorProd_lattice, tensorLattice_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hx
        obtain ⟨a₁, ha₁⟩ := (E₁.mem_dual_lattice f₁).mp hf₁ w₁ hw₁
        obtain ⟨a₂, ha₂⟩ := (E₂.mem_dual_lattice f₂).mp hf₂ w₂ hw₂
        exact ⟨a₁ * a₂, by rw [map_mul, ha₁, ha₂, hΦ_tmul]⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
      | smul r x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨r * a, by rw [map_mul, ha, ← algebraMap_smul K r x, map_smul, smul_eq_mul]⟩
    have htm_ne : v₁ ⊗ₜ[K] v₂ ≠ 0 := by
      intro h0
      have hΦ0 : Φ (v₁ ⊗ₜ[K] v₂) = 0 := h0 ▸ map_zero Φ
      rw [hΦ_tmul, mul_eq_zero] at hΦ0
      rcases hΦ0 with h1 | h2
      · have := hfv₁.symm; rw [h1, map_zero] at this
        exact hv₁ ((E₁.finitePlaceNorm_eq_zero_iff p v₁).mp this)
      · have := hfv₂.symm; rw [h2, map_zero] at this
        exact hv₂ ((E₂.finitePlaceNorm_eq_zero_iff p v₂).mp this)
    obtain ⟨n₀, hn₀⟩ := (E₁.tensorProd E₂).finitePlaceNorm_isLatticeValue p htm_ne
    obtain ⟨s, hs, hmem⟩ := ((E₁.tensorProd E₂).memFinFiltration_iff p n₀ (v₁ ⊗ₜ[K] v₂)).mp
      (((E₁.tensorProd E₂).memFinFiltration_iff_finitePlaceNorm_le p n₀ (v₁ ⊗ₜ[K] v₂)).mpr hn₀.le)
    have hΦ_mem : (algebraMap (𝓞 K) K s) * (f₁ v₁ * f₂ v₂) ∈
        ((p.unitOfPrime K ^ n₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hΦ_tmul, ← smul_eq_mul, ← map_smul, algebraMap_smul K s]
      refine Submodule.smul_induction_on hmem (fun r hr z hz ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [map_smul]
        obtain ⟨c, hc⟩ := hΦ_lat z hz
        rw [← hc, smul_eq_mul, mul_comm, ← Algebra.smul_def c r]
        exact Submodule.smul_mem _ c hr
      · rw [map_add]; exact Submodule.add_mem _ ha hb
    have habv := (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p n₀ (f₁ v₁ * f₂ v₂)).mpr
      ⟨s, hs, hΦ_mem⟩
    rw [map_mul, hfv₁, hfv₂] at habv
    exact habv.trans hn₀.symm.le
  exact le_antisymm hle hge

/-- Non-archimedean Hadamard inequality on pure exterior blades `ιMulti K k v`. -/
theorem HermitianLattice.finitePlaceNorm_exteriorPower_ιMulti_le_prod
    (E : HermitianLattice K V) (k : ℕ) (p : HeightOneSpectrum (𝓞 K)) (v : Fin k → V) :
    (E.exteriorPower k).finitePlaceNorm p (_root_.exteriorPower.ιMulti K k v) ≤
      ∏ i, E.finitePlaceNorm p (v i) := by
  classical
  by_cases hzero : ∃ i : Fin k, v i = 0
  · obtain ⟨i, hi⟩ := hzero
    have h0 : _root_.exteriorPower.ιMulti K k v = 0 :=
      (_root_.exteriorPower.ιMulti K k).toMultilinearMap.map_coord_zero i hi
    rw [h0, (E.exteriorPower k).finitePlaceNorm_zero]
    exact Finset.prod_nonneg fun j _ ↦ E.finitePlaceNorm_nonneg p (v j)
  push Not at hzero
  have hval : ∀ i : Fin k, ∃ n : ℤ,
      E.finitePlaceNorm p (v i) = (p.asIdeal.absNorm : ℝ) ^ (-n) := fun i ↦
    E.finitePlaceNorm_isLatticeValue p (hzero i)
  choose n hn using hval
  have hs_ex : ∀ i : Fin k, ∃ s : 𝓞 K, s ∉ p.asIdeal ∧
      s • v i ∈ ((p.unitOfPrime K ^ (n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice := fun i ↦
    (E.memFinFiltration_iff p (n i) (v i)).mp
      ((E.memFinFiltration_iff_finitePlaceNorm_le p (n i) (v i)).mpr (hn i).le)
  choose s hs hsmem using hs_ex
  have hmult : ∀ (S : Finset (Fin k)) (u : Fin k → V),
      (∀ i ∈ S, u i ∈ ((p.unitOfPrime K ^ (n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice) →
      (∀ i ∉ S, u i ∈ E.lattice) →
      _root_.exteriorPower.ιMulti K k u ∈
        ((∏ i ∈ S, p.unitOfPrime K ^ (n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E.exteriorPower k).lattice := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u _ hu_lat
      rw [Finset.prod_empty, Units.val_one, coeToSubmodule_smul_one]
      exact E.ιMulti_mem_exteriorPower_lattice fun i ↦ hu_lat i (Finset.notMem_empty i)
    | insert a S' ha ih =>
      intro u huS huNotS
      have hua : u a ∈ ((p.unitOfPrime K ^ (n a) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice :=
        huS a (Finset.mem_insert_self a S')
      have hind : ∀ x ∈ ((p.unitOfPrime K ^ (n a) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice,
          _root_.exteriorPower.ιMulti K k (Function.update u a x) ∈
            ((∏ i ∈ insert a S', p.unitOfPrime K ^ (n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E.exteriorPower k).lattice := by
        intro x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr w hw
          have hupd_smul : _root_.exteriorPower.ιMulti K k (Function.update u a (r • w)) =
              r • _root_.exteriorPower.ιMulti K k (Function.update u a w) :=
            (_root_.exteriorPower.ιMulti K k).toMultilinearMap.map_update_smul u a r w
          rw [hupd_smul, Finset.prod_insert ha, Units.val_mul, coeToSubmodule_smul_mul]
          refine Submodule.smul_mem_smul hr (ih (Function.update u a w) ?_ ?_)
          · intro i hi
            have hne : i ≠ a := fun hia ↦ ha (hia ▸ hi)
            rw [Function.update_of_ne hne]
            exact huS i (Finset.mem_insert_of_mem hi)
          · intro i hi
            by_cases hia : i = a
            · subst hia; simpa using hw
            · rw [Function.update_of_ne hia]
              exact huNotS i (fun hi' ↦ (Finset.mem_insert.mp hi').elim hia hi)
        · intro x₁ x₂ hx₁ hx₂
          have hadd : _root_.exteriorPower.ιMulti K k (Function.update u a (x₁ + x₂)) =
              _root_.exteriorPower.ιMulti K k (Function.update u a x₁) +
              _root_.exteriorPower.ιMulti K k (Function.update u a x₂) :=
            (_root_.exteriorPower.ιMulti K k).toMultilinearMap.map_update_add u a x₁ x₂
          rw [hadd]
          exact Submodule.add_mem _ hx₁ hx₂
      simpa [Function.update_eq_self] using hind (u a) hua
  have hprod_s : (∏ i, s i) ∉ p.asIdeal := by
    intro hmem
    obtain ⟨i, _, hi⟩ := p.isPrime.prod_mem_iff.mp hmem
    exact hs i hi
  have hprod_unit : ∀ S : Finset (Fin k),
      (∏ i ∈ S, p.unitOfPrime K ^ (n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
        p.unitOfPrime K ^ (∑ i ∈ S, n i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S' ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add]
  have hmem_ext : (∏ i, s i) • _root_.exteriorPower.ιMulti K k v ∈
      ((p.unitOfPrime K ^ (∑ i, n i) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (E.exteriorPower k).lattice := by
    have hsm_ext : (∏ i, s i) • _root_.exteriorPower.ιMulti K k v =
        algebraMap (𝓞 K) K (∏ i, s i) • _root_.exteriorPower.ιMulti K k v :=
      (algebraMap_smul K (∏ i, s i) (_root_.exteriorPower.ιMulti K k v)).symm
    have heq1 : (∏ i, s i) • _root_.exteriorPower.ιMulti K k v =
        _root_.exteriorPower.ιMulti K k (fun i ↦ s i • v i) := by
      have hsmu := (_root_.exteriorPower.ιMulti K k).toMultilinearMap.map_smul_univ
        (fun i ↦ algebraMap (𝓞 K) K (s i)) v
      change _root_.exteriorPower.ιMulti K k (fun i ↦ algebraMap (𝓞 K) K (s i) • v i) =
        (∏ i, algebraMap (𝓞 K) K (s i)) • _root_.exteriorPower.ιMulti K k v at hsmu
      have hmp : algebraMap (𝓞 K) K (∏ i, s i) = ∏ i, algebraMap (𝓞 K) K (s i) :=
        map_prod _ _ _
      rw [hsm_ext, hmp, ← hsmu]
      congr 1; ext i; rw [algebraMap_smul]
    rw [heq1, ← hprod_unit Finset.univ]
    exact hmult Finset.univ (fun i ↦ s i • v i) (fun i _ ↦ hsmem i)
      (fun i hi ↦ absurd (Finset.mem_univ i) hi)
  have hnorm := ((E.exteriorPower k).memFinFiltration_iff_finitePlaceNorm_le p (∑ i, n i)
    (_root_.exteriorPower.ιMulti K k v)).mp
    (((E.exteriorPower k).memFinFiltration_iff p (∑ i, n i)
      (_root_.exteriorPower.ιMulti K k v)).mpr ⟨∏ i, s i, hprod_s, hmem_ext⟩)
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
  have hprod_real : ∀ S : Finset (Fin k),
      (∏ i ∈ S, (p.asIdeal.absNorm : ℝ) ^ (-n i)) =
        (p.asIdeal.absNorm : ℝ) ^ (-(∑ i ∈ S, n i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S' ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, zpow_add₀ habs_pos.ne', ih]
  refine hnorm.trans_eq ?_
  rw [← hprod_real Finset.univ]
  exact Finset.prod_congr rfl fun i _ ↦ (hn i).symm

end FinitePlaceCompatibility

section AdelicModule

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Unit-ball $\mathcal{O}_K$-submodule $\{v \in V \mid \forall \mathfrak{p},\
\lVert v \rVert_{\mathfrak{p}} \le 1\}$ attached to a family of ultrametric finite-place norms. -/
def adelicUnitBallSubmodule (finNorm : HeightOneSpectrum (𝓞 K) → V → ℝ)
    (hzero : ∀ p, finNorm p 0 = 0)
    (hadd : ∀ p u v, finNorm p (u + v) ≤ max (finNorm p u) (finNorm p v))
    (hsmul : ∀ p (a : K) v, finNorm p (a • v) = HeightOneSpectrum.adicAbv K p a * finNorm p v)
    (hnonneg : ∀ p v, 0 ≤ finNorm p v) : Submodule (𝓞 K) V where
  carrier := {v : V | ∀ p : HeightOneSpectrum (𝓞 K), finNorm p v ≤ 1}
  zero_mem' p := by rw [hzero p]; exact zero_le_one
  add_mem' {u v} hu hv p := (hadd p u v).trans (max_le (hu p) (hv p))
  smul_mem' r {v} hv p := by
    change finNorm p (r • v) ≤ 1
    rw [← algebraMap_smul K r v, hsmul p]
    exact (mul_le_mul (adicAbv_algebraMap_le_one p r) (hv p) (hnonneg p v) zero_le_one).trans_eq
      (one_mul 1)

omit [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
/-- Nonnegativity of `finNorm` derived from `hzero` and `hval`. -/
lemma finNorm_nonneg_of_isLatticeValue (finNorm : HeightOneSpectrum (𝓞 K) → V → ℝ)
    (hzero : ∀ p, finNorm p 0 = 0)
    (hval : ∀ p {v : V}, v ≠ 0 → ∃ n : ℤ, finNorm p v = (p.asIdeal.absNorm : ℝ) ^ (-n))
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : 0 ≤ finNorm p v := by
  by_cases hv : v = 0
  · subst hv; rw [hzero p]
  · obtain ⟨n, hn⟩ := hval p hv
    rw [hn]
    have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
    exact (zpow_pos habs_pos _).le

end AdelicModule

/-- An adelic normed $K$-module consists of a `HermitianMetric` at all archimedean places
together with a coherent family of ultrametric $\mathfrak{p}$-adic lattice norms whose global
unit ball is a full $\mathcal{O}_K$-lattice. -/
@[ext]
structure AdelicNormedModule (K V : Type*) [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] where
  /-- Underlying archimedean `HermitianMetric`. -/
  archMetrics : HermitianMetric K V
  /-- Family of ultrametric norms at finite places. -/
  finNorm : HeightOneSpectrum (𝓞 K) → V → ℝ
  /-- Every finite-place norm vanishes at zero. -/
  finNorm_zero : ∀ p, finNorm p 0 = 0
  /-- Definiteness of each finite-place norm. -/
  finNorm_eq_zero_iff : ∀ p v, finNorm p v = 0 ↔ v = 0
  /-- Ultrametric triangle inequality at every finite place. -/
  finNorm_add_le_max : ∀ p u v, finNorm p (u + v) ≤ max (finNorm p u) (finNorm p v)
  /-- Multiplicative scaling law with respect to `HeightOneSpectrum.adicAbv K p`. -/
  finNorm_smul : ∀ p (a : K) v,
    finNorm p (a • v) = HeightOneSpectrum.adicAbv K p a * finNorm p v
  /-- Discrete value-group property: nonzero norms lie in $N(\mathfrak{p})^{\mathbb{Z}}$. -/
  finNorm_isLatticeValue : ∀ p {v : V}, v ≠ 0 →
    ∃ n : ℤ, finNorm p v = (p.asIdeal.absNorm : ℝ) ^ (-n)
  /-- Full $\mathcal{O}_K$-lattice property of the global unit ball. -/
  isFullLattice_unitBall :
    Submodule.IsFullLattice K
      (adelicUnitBallSubmodule finNorm finNorm_zero finNorm_add_le_max finNorm_smul
        (finNorm_nonneg_of_isLatticeValue finNorm finNorm_zero finNorm_isLatticeValue))

section AdelicModuleOps

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Nonnegativity of `M.finNorm p v` at every finite place. -/
lemma AdelicNormedModule.finNorm_nonneg (M : AdelicNormedModule K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : 0 ≤ M.finNorm p v :=
  finNorm_nonneg_of_isLatticeValue M.finNorm M.finNorm_zero M.finNorm_isLatticeValue p v

/-- The global integral unit ball $\{v \in V \mid \forall \mathfrak{p},\
\lVert v \rVert_{\mathfrak{p}} \le 1\}$ of an `AdelicNormedModule`. -/
def AdelicNormedModule.unitBall (M : AdelicNormedModule K V) : Submodule (𝓞 K) V :=
  adelicUnitBallSubmodule M.finNorm M.finNorm_zero M.finNorm_add_le_max M.finNorm_smul
    M.finNorm_nonneg

lemma AdelicNormedModule.mem_unitBall (M : AdelicNormedModule K V) (v : V) :
    v ∈ M.unitBall ↔ ∀ p : HeightOneSpectrum (𝓞 K), M.finNorm p v ≤ 1 := by
  unfold unitBall adelicUnitBallSubmodule; rfl

/-- Convert an `AdelicNormedModule K V` to a `HermitianLattice K V`. -/
def AdelicNormedModule.toHermitianLattice (M : AdelicNormedModule K V) :
    HermitianLattice K V where
  lattice := M.unitBall
  isLattice := M.isFullLattice_unitBall
  metric := M.archMetrics

@[simp]
lemma AdelicNormedModule.toHermitianLattice_lattice (M : AdelicNormedModule K V) :
    M.toHermitianLattice.lattice = M.unitBall := by
  unfold toHermitianLattice; rfl

@[simp]
lemma AdelicNormedModule.toHermitianLattice_metric (M : AdelicNormedModule K V) :
    M.toHermitianLattice.metric = M.archMetrics := by
  unfold toHermitianLattice; rfl

/-- Convert a `HermitianLattice K V` to an `AdelicNormedModule K V`. -/
noncomputable def HermitianLattice.toAdelicNormedModule (E : HermitianLattice K V) :
    AdelicNormedModule K V where
  archMetrics := E.metric
  finNorm := E.finitePlaceNorm
  finNorm_zero := E.finitePlaceNorm_zero
  finNorm_eq_zero_iff := E.finitePlaceNorm_eq_zero_iff
  finNorm_add_le_max := E.finitePlaceNorm_add_le_max
  finNorm_smul := E.finitePlaceNorm_smul
  finNorm_isLatticeValue := E.finitePlaceNorm_isLatticeValue
  isFullLattice_unitBall := by
    have heq : adelicUnitBallSubmodule E.finitePlaceNorm E.finitePlaceNorm_zero
        E.finitePlaceNorm_add_le_max E.finitePlaceNorm_smul
        (finNorm_nonneg_of_isLatticeValue E.finitePlaceNorm E.finitePlaceNorm_zero
          E.finitePlaceNorm_isLatticeValue) = E.lattice := by
      ext v
      exact (E.mem_lattice_iff_forall_finitePlaceNorm_le_one v).symm
    rw [heq]
    exact E.isLattice

@[simp]
lemma HermitianLattice.toAdelicNormedModule_archMetrics (E : HermitianLattice K V) :
    E.toAdelicNormedModule.archMetrics = E.metric := by
  unfold toAdelicNormedModule; rfl

@[simp]
lemma HermitianLattice.toAdelicNormedModule_finNorm (E : HermitianLattice K V) :
    E.toAdelicNormedModule.finNorm = E.finitePlaceNorm := by
  unfold toAdelicNormedModule; rfl

/-- Round-trip identity `E.toAdelicNormedModule.toHermitianLattice = E`. -/
theorem HermitianLattice.toAdelicNormedModule_toHermitianLattice (E : HermitianLattice K V) :
    E.toAdelicNormedModule.toHermitianLattice = E := by
  refine HermitianLattice.ext ?_ ?_
  · ext v
    rw [AdelicNormedModule.toHermitianLattice_lattice, AdelicNormedModule.mem_unitBall]
    exact (E.mem_lattice_iff_forall_finitePlaceNorm_le_one v).symm
  · rw [AdelicNormedModule.toHermitianLattice_metric,
      HermitianLattice.toAdelicNormedModule_archMetrics]

/-- Round-trip identity `M.toHermitianLattice.toAdelicNormedModule = M`. -/
theorem AdelicNormedModule.toHermitianLattice_toAdelicNormedModule
    (M : AdelicNormedModule K V) :
    M.toHermitianLattice.toAdelicNormedModule = M := by
  refine AdelicNormedModule.ext ?_ ?_
  · rw [HermitianLattice.toAdelicNormedModule_archMetrics,
      AdelicNormedModule.toHermitianLattice_metric]
  · ext p v
    rw [HermitianLattice.toAdelicNormedModule_finNorm]
    let E : HermitianLattice K V := M.toHermitianLattice
    have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
    have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
    have hfilt : ∀ n : ℤ,
        E.memFinFiltration p n v ↔ M.finNorm p v ≤ (p.asIdeal.absNorm : ℝ) ^ (-n) := fun n ↦ by
      rw [HermitianLattice.memFinFiltration_iff]
      constructor
      · rintro ⟨s, hs, hmem⟩
        have hbd : ∀ x ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice,
            M.finNorm p x ≤ (p.asIdeal.absNorm : ℝ) ^ (-n) := fun x hx ↦ by
          refine Submodule.smul_induction_on hx ?_ ?_
          · intro r hr w hw
            rw [M.finNorm_smul]
            have hr_abv : HeightOneSpectrum.adicAbv K p r ≤ (p.asIdeal.absNorm : ℝ) ^ (-n) :=
              (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p n r).mpr
                ⟨1, p.isPrime.one_notMem, by rw [map_one, one_mul]; exact hr⟩
            have hw_le : M.finNorm p w ≤ 1 := (M.mem_unitBall w).mp hw p
            simpa [mul_one] using mul_le_mul hr_abv hw_le (M.finNorm_nonneg p w)
              (zpow_pos habs_pos _).le
          · intro a b ha hb
            exact (M.finNorm_add_le_max p a b).trans (max_le ha hb)
        have h1 := hbd (s • v) hmem
        rwa [← algebraMap_smul K s v, M.finNorm_smul, adicAbv_eq_one_of_notMem hs, one_mul] at h1
      · intro hle
        obtain ⟨c, hc0, hcn, hc_abv⟩ := exists_mem_unitOfPrime_zpow_adicAbv_eq (K := K) p n
        let w : V := c⁻¹ • v
        obtain ⟨d, hd0, hdw⟩ := E.exists_nonzero_smul_mem_lattice w
        have hdK0 : algebraMap (𝓞 K) K d ≠ 0 :=
          FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd0
        let du : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
          Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d))
            (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hdK0)
        let f : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
          (ArakelovDivisor.ofFractionalIdeal du).finPart.erase p
        let D : ArakelovDivisor K := ArakelovDivisor.ofFinite f
        obtain ⟨s, hs, htle⟩ :=
          exists_notMem_ideal_mul_unitOfPrime_zpow_le_fractionalIdeal D.fractionalIdeal p
        have hDp0 :
            FractionalIdeal.count K p (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
          rw [ArakelovDivisor.count_fractionalIdeal, ArakelovDivisor.ofFinite_finPart]
          simp [f]
        rw [hDp0, zpow_zero, Units.val_one, mul_one] at htle
        have hs_mem_D : algebraMap (𝓞 K) K s ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
          htle (FractionalIdeal.mem_spanSingleton_self _ _)
        have hsw : s • w ∈ E.lattice := by
          change s • w ∈ M.unitBall
          rw [M.mem_unitBall]
          intro q
          rw [← algebraMap_smul K s w, M.finNorm_smul]
          by_cases hqp : q = p
          · rw [hqp, adicAbv_eq_one_of_notMem hs, one_mul]
            dsimp only [w]
            rw [M.finNorm_smul, map_inv₀, hc_abv, ← zpow_neg, neg_neg]
            calc
              (p.asIdeal.absNorm : ℝ) ^ n * M.finNorm p v
                  ≤ (p.asIdeal.absNorm : ℝ) ^ n * (p.asIdeal.absNorm : ℝ) ^ (-n) :=
                    mul_le_mul_of_nonneg_left hle (zpow_pos habs_pos _).le
              _ = 1 := by rw [← zpow_add₀ habs_pos.ne', add_neg_cancel, zpow_zero]
          · have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.asIdeal.zero_mem)
            have hsK0 : algebraMap (𝓞 K) K s ≠ 0 :=
              FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hs0
            have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K s) ≤
                (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
              FractionalIdeal.spanSingleton_le_iff_mem.mpr hs_mem_D
            have hcnt_le := count_le_count_of_le
              (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hsK0)
              (Units.ne_zero D.fractionalIdeal) hspan_le q
            rw [ArakelovDivisor.count_fractionalIdeal, ArakelovDivisor.ofFinite_finPart] at hcnt_le
            have hfq : -f q = FractionalIdeal.count K q
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)) := by
              simp [f, Finsupp.erase_ne hqp, ArakelovDivisor.ofFractionalIdeal_finPart_apply, du]
            rw [hfq] at hcnt_le
            have h1ltq : (1 : ℝ) < (q.asIdeal.absNorm : ℝ) := by
              exact_mod_cast HeightOneSpectrum.one_lt_absNorm q
            have hs_le_d : HeightOneSpectrum.adicAbv K q (algebraMap (𝓞 K) K s) ≤
                HeightOneSpectrum.adicAbv K q (algebraMap (𝓞 K) K d) := by
              rw [adicAbv_eq_absNorm_zpow_neg_count q hsK0,
                adicAbv_eq_absNorm_zpow_neg_count q hdK0]
              exact zpow_le_zpow_right₀ h1ltq.le (neg_le_neg hcnt_le)
            have hdw_le : HeightOneSpectrum.adicAbv K q (algebraMap (𝓞 K) K d) * M.finNorm q w ≤
                1 := by
              rw [← M.finNorm_smul, algebraMap_smul]
              exact (M.mem_unitBall _).mp hdw q
            exact (mul_le_mul_of_nonneg_right hs_le_d (M.finNorm_nonneg q w)).trans hdw_le
        refine ⟨s, hs, ?_⟩
        have hsv : s • v = c • (s • w) := by
          rw [← algebraMap_smul K s v, ← algebraMap_smul K s w]
          dsimp only [w]
          rw [smul_smul, smul_smul, mul_comm c, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
        rw [hsv]
        exact Submodule.smul_mem_smul hcn hsw
    by_cases hv : v = 0
    · subst hv; rw [E.finitePlaceNorm_zero, M.finNorm_zero]
    · obtain ⟨nE, hnE⟩ := E.finitePlaceNorm_isLatticeValue p hv
      obtain ⟨nM, hnM⟩ := M.finNorm_isLatticeValue p hv
      have h1 : E.finitePlaceNorm p v ≤ (p.asIdeal.absNorm : ℝ) ^ (-nM) :=
        (E.memFinFiltration_iff_finitePlaceNorm_le p nM v).mp ((hfilt nM).mpr hnM.le)
      have h2 : M.finNorm p v ≤ (p.asIdeal.absNorm : ℝ) ^ (-nE) :=
        (hfilt nE).mp ((E.memFinFiltration_iff_finitePlaceNorm_le p nE v).mpr hnE.le)
      dsimp only [E] at hnE h1 h2
      rw [hnE] at h1 ⊢
      rw [hnM] at h2 ⊢
      rw [zpow_le_zpow_iff_right₀ h1lt] at h1 h2
      have heq : nE = nM := by omega
      rw [heq]

/-- Canonical equivalence between bundled `AdelicNormedModule K V` and `HermitianLattice K V`. -/
noncomputable def AdelicNormedModule.equivHermitianLattice :
    AdelicNormedModule K V ≃ HermitianLattice K V where
  toFun := AdelicNormedModule.toHermitianLattice
  invFun := HermitianLattice.toAdelicNormedModule
  left_inv := AdelicNormedModule.toHermitianLattice_toAdelicNormedModule
  right_inv := HermitianLattice.toAdelicNormedModule_toHermitianLattice

end AdelicModuleOps

/-- Non-degeneracy witness for `finitePlaceNorm` and `AdelicNormedModule` over `ℚ²`. -/
private theorem exists_nondegenerate_adelic_module_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)) (p : HeightOneSpectrum (𝓞 ℚ)) (v : Fin 2 → ℚ),
      v ≠ 0 ∧ E.finitePlaceNorm p v < 1 ∧
      E.toAdelicNormedModule.toHermitianLattice = E := by
  let E₀ : HermitianLattice ℚ (ℚ × ℚ) :=
    (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)
  let E : HermitianLattice ℚ (Fin 2 → ℚ) := E₀.comapEquiv (LinearEquiv.finTwoArrow ℚ ℚ)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 ℚ)
  have hM_ne : M ≠ ⊥ := by
    intro hbot
    rw [hbot] at hM
    apply NumberField.RingOfIntegers.not_isField ℚ
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
    obtain ⟨y, i, hi, hy⟩ :=
      hM.exists_inv (show x ∉ (⊥ : Ideal (𝓞 ℚ)) from fun h ↦ hx (Ideal.mem_bot.mp h))
    rw [Ideal.mem_bot.mp hi, add_zero, mul_comm] at hy
    exact ⟨y, hy⟩
  let p : HeightOneSpectrum (𝓞 ℚ) := ⟨M, hM.isPrime, hM_ne⟩
  obtain ⟨c, hc0, hc_mem, hc_abv⟩ := exists_mem_unitOfPrime_zpow_adicAbv_eq (K := ℚ) p 1
  let v : Fin 2 → ℚ := ![c, 0]
  have hv0 : v ≠ 0 := fun h ↦ hc0 (congrFun h 0)
  have hnorm : E.finitePlaceNorm p v = (p.asIdeal.absNorm : ℝ) ^ (-(1 : ℤ)) := by
    have h0 : E.finitePlaceNorm p v = E₀.finitePlaceNorm p (c, 0) :=
      E₀.finitePlaceNorm_comapEquiv (LinearEquiv.finTwoArrow ℚ ℚ) p v
    rw [h0, HermitianLattice.finitePlaceNorm_orthSum, HermitianLattice.finitePlaceNorm_trivial,
      HermitianLattice.finitePlaceNorm_trivial, map_zero,
      max_eq_left (apply_nonneg (HeightOneSpectrum.adicAbv ℚ p) c), hc_abv]
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  refine ⟨E, p, v, hv0, ?_, E.toAdelicNormedModule_toHermitianLattice⟩
  rw [hnorm, ← zpow_zero (p.asIdeal.absNorm : ℝ)]
  exact zpow_lt_zpow_right₀ h1lt (by omega)

end PaperLib.AlgebraicGeometry.Hermitian
