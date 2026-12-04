/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveBlowup
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveOrder
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupChart3D
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceTower
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DirectrixRidge
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceMultiplicity

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Separating Derivations, Closed Equimultiple Locus, and Chart Bridges for Space Curves

This module establishes the foundational global invariants and blowup chart bridges for a
3-dimensional embedded hypersurface `H : EmbeddedHypersurface W X ι`:

1. **Separating-derivation invariance (`HasNonvanishingDerivation`)**:
   - `HasNonvanishingDerivation.ofPrime`: holds on `Spec (S ⧸ (f)) ⟶ Spec S` whenever
     `E f ∉ Ideal.span {f}` for a `ℤ`-derivation `E : Derivation ℤ S S`.
   - `HasNonvanishingDerivation.strictTransform` and `.of_embeddedBlowupTower`: preserved under
     every blowup along a regular center not containing `X`, and hence along every embedded blowup
     tower.
2. **Closedness and finiteness of equimultiple curves**:
   - `isClosed_equimultipleLocus_complete`: Zariski-closedness of `equimultipleLocus H m` on any
     proper regular model over a complete Noetherian local base.
   - `equimultipleCurves`, `finite_equimultipleCurves`, `AllEquimultipleCurvesRegular`.
3. **Blowup chart helpers**:
   - `saturated_localization_eq_span_strictTransform`, `mem_range_affineBlowupι_iff`, and
     `blowupStalkChartAffineEquiv_comp_stalkMap_eq`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra MvPolynomial

namespace AlgebraicGeometry

/-! ### Section 1: `HasNonvanishingDerivation` and Closedness / Finiteness of Curves -/

section DerivationAndCurves

/-- A 3-fold embedded hypersurface `H : EmbeddedHypersurface W X ι` has a nonvanishing derivation
if at every point `w ∈ Set.range ι` and every local defining equation `f` (`ι.ker.stalkIdeal w =
Ideal.span {f}`), there exists a `ℤ`-derivation `E` on `𝒪_{W, w}` with `E f ∉ Ideal.span {f}`. -/
def HasNonvanishingDerivation {W X : Scheme.{u}} {ι : X ⟶ W}
    (_ : EmbeddedHypersurface W X ι) : Prop :=
  ∀ w ∈ Set.range ι, ∀ f : W.presheaf.stalk w,
    ι.ker.stalkIdeal w = Ideal.span {f} →
    ∃ E : Derivation ℤ (W.presheaf.stalk w) (W.presheaf.stalk w), E f ∉ Ideal.span {f}

/-- If some generator `f₀` of `Ideal.span {f₀}` in a domain `R` admits a derivation `E` with
`E f₀ ∉ Ideal.span {f₀}`, then every generator `f` of the same principal ideal satisfies
`E f ∉ Ideal.span {f}`. -/
theorem derivation_notMem_of_span_eq {R : Type u} [CommRing R] [IsDomain R]
    {f₀ f : R} (hspan : Ideal.span {f₀} = Ideal.span {f})
    (E : Derivation ℤ R R) (hE : E f₀ ∉ Ideal.span {f₀}) :
    E f ∉ Ideal.span {f} := by
  have h1 : f ∈ Ideal.span {f₀} := hspan ▸ Ideal.mem_span_singleton_self f
  have h2 : f₀ ∈ Ideal.span {f} := hspan.symm ▸ Ideal.mem_span_singleton_self f₀
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h2
  have hf₀0 : f₀ ≠ 0 := fun h0 ↦ hE (by rw [h0, map_zero]; exact zero_mem _)
  have huv : u * v = 1 := mul_left_cancel₀ hf₀0 (by
    calc f₀ * (u * v) = (f₀ * u) * v := by ring
      _ = f * v := by rw [← hu]
      _ = f₀ := hv.symm
      _ = f₀ * 1 := (mul_one f₀).symm)
  intro hEf
  rw [← hspan] at hEf
  rw [hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hEf
  have huEf₀ : u * E f₀ ∈ Ideal.span {f₀} := by
    have hsub := Ideal.sub_mem _ hEf
      (Ideal.mul_mem_right (E u) _ (Ideal.mem_span_singleton_self f₀))
    simpa [mul_comm] using hsub
  have hmem : E f₀ ∈ Ideal.span {f₀} := by
    have := Ideal.mul_mem_left _ v huEf₀
    rwa [← mul_assoc, mul_comm v u, huv, one_mul] at this
  exact hE hmem

/-- Transport a separating `ℤ`-derivation along any ring isomorphism `e : R₁ ≃+* R₂`. -/
private theorem exists_derivation_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {f₁ : R₁} (E₁ : Derivation ℤ R₁ R₁) (hE₁ : E₁ f₁ ∉ Ideal.span {f₁}) :
    ∃ E₂ : Derivation ℤ R₂ R₂, E₂ (e f₁) ∉ Ideal.span {e f₁} := by
  refine ⟨derivationRingEquiv e E₁, fun hmem ↦ hE₁ ?_⟩
  have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hmem
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, e.symm_apply_apply] at h1
  have h2 : e.symm (derivationRingEquiv e E₁ (e f₁)) = E₁ f₁ := by
    rw [derivationRingEquiv_apply, e.symm_apply_apply]
  rwa [h2] at h1

/-- Extend a separating `ℤ`-derivation on `S` to any localization `T` at a prime `P ≥ (f)`. -/
private theorem exists_derivation_localization_of_prime {S T : Type u} [CommRing S] [CommRing T]
    [Algebra S T] {P : Ideal S} [P.IsPrime] [IsLocalization P.primeCompl T] {f : S}
    (hf_prime : (Ideal.span {f}).IsPrime) (hfw : Ideal.span {f} ≤ P)
    (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f}) :
    ∃ D : Derivation ℤ T T, D (algebraMap S T f) ∉ Ideal.span {algebraMap S T f} := by
  refine ⟨derivationLocalization P.primeCompl T E, ?_⟩
  rw [derivationLocalization_algebraMap, ← Set.image_singleton, ← Ideal.map_span]
  intro hmem
  have hdisj : Disjoint (P.primeCompl : Set S) (Ideal.span {f} : Set S) :=
    Set.disjoint_left.mpr fun _ hs hf_mem ↦ hs (hfw hf_mem)
  have hunder := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl T hf_prime hdisj
  rw [Ideal.under_def] at hunder
  exact hEf (hunder ▸ hmem)

/-- `HasNonvanishingDerivation` holds for `EmbeddedHypersurface.ofPrime hdim hf hfm` whenever
there is a `ℤ`-derivation `E : Derivation ℤ S S` with `E f ∉ Ideal.span {f}`. -/
theorem HasNonvanishingDerivation.ofPrime {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {f : S} (hf : Prime f) (hfm : f ∈ maximalIdeal S)
    (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f}) :
    HasNonvanishingDerivation (EmbeddedHypersurface.ofPrime hdim hf hfm) := by
  let B := S ⧸ Ideal.span {f}
  let q : S →+* B := Ideal.Quotient.mk (Ideal.span {f})
  let ι : Spec (.of B) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom q)
  have hf_prime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  intro w hw g hg
  let p : PrimeSpectrum S := w
  have _ : p.asIdeal.IsPrime := p.2
  have _ : IsRegularLocalRing ((Spec (.of S)).presheaf.stalk w) :=
    (EmbeddedHypersurface.ofPrime hdim hf hfm).isRegularW.isRegularLocalRing_stalk w
  let e : (Spec (.of S)).presheaf.stalk w ≃+* Localization.AtPrime p.asIdeal :=
    (Spec.stalkIso (.of S) w).commRingCatIsoToRingEquiv
  have hker_eq : (ι.ker.stalkIdeal w).map e.toRingHom =
      Ideal.span {algebraMap S (Localization.AtPrime p.asIdeal) f} := by
    have hker : ι.ker = Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {f}).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
      dsimp only [ι, q]
      rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
    have hmap : (ι.ker.stalkIdeal w).map e.toRingHom =
        (Ideal.span {f}).map (algebraMap S (Localization.AtPrime p.asIdeal)) := by
      rw [hker]
      exact map_stalkIso_stalkIdeal_ofIdealTop (.of S) (Ideal.span {f}) w
    rw [hmap, Ideal.map_span, Set.image_singleton]
  have hfw : Ideal.span {f} ≤ p.asIdeal := by
    obtain ⟨x, hx⟩ := hw
    have hx_eq : p.asIdeal = x.asIdeal.comap q := congrArg PrimeSpectrum.asIdeal hx.symm
    rw [hx_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    have h0 : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    rw [h0]; exact x.asIdeal.zero_mem
  obtain ⟨D_loc, hD_loc⟩ := exists_derivation_localization_of_prime
    (T := Localization.AtPrime p.asIdeal) hf_prime hfw E hEf
  obtain ⟨D_st, hD_st⟩ := exists_derivation_of_ringEquiv e.symm D_loc hD_loc
  refine ⟨D_st, derivation_notMem_of_span_eq (f₀ := e.symm (algebraMap S _ f)) ?_ D_st hD_st⟩
  rw [← hg]
  have h1 := congrArg (Ideal.map e.symm.toRingHom) hker_eq
  simpa [Ideal.map_map, Ideal.map_span] using h1.symm

/-- In any integral domain, if `p` is prime and `c * d = p ^ k`, then `IsUnit c ∨ p ∣ c`. -/
private theorem isUnit_or_dvd_of_mul_eq_prime_pow {T : Type u} [CommRing T] [IsDomain T]
    {p c : T} (hp : Prime p) :
    ∀ {k : ℕ} {d : T}, c * d = p ^ k → IsUnit c ∨ p ∣ c
  | 0, d, h => Or.inl ⟨⟨c, d, by simpa using h, by simpa [mul_comm] using h⟩, rfl⟩
  | k + 1, d, h => by
    have hdvd : p ∣ c * d := ⟨p ^ k, by rw [h, pow_succ']⟩
    rcases hp.dvd_or_dvd hdvd with hc | ⟨d', rfl⟩
    · exact Or.inr hc
    · have h' : c * d' = p ^ k := mul_left_cancel₀ hp.ne_zero (by
        calc p * (c * d') = c * (p * d') := by ring
          _ = p ^ (k + 1) := h
          _ = p * p ^ k := pow_succ' p k)
      exact isUnit_or_dvd_of_mul_eq_prime_pow hp h'

/-- In a Noetherian domain `B`, for a prime element `a ≠ 0` and any nonzero `f : B`, there exist
`m : ℕ` and `f_B : B` with `f = a ^ m * f_B` and `f_B ∉ Ideal.span {a}`. -/
private theorem exists_pow_mul_notMem_span_prime {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] {a f : B} (ha : Prime a) (hf0 : f ≠ 0) :
    ∃ (m : ℕ) (f_B : B), f = a ^ m * f_B ∧ f_B ∉ Ideal.span {a} := by
  classical
  have ha_prime : (Ideal.span {a}).IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  let L := Localization.AtPrime (Ideal.span {a})
  have hfL0 : algebraMap B L f ≠ 0 := fun h0 ↦
    hf0 (IsLocalization.injective L (Ideal.span {a}).primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm))
  have hnot_all : ∃ n : ℕ, f ∉ Ideal.span {a} ^ n := by
    by_contra hall
    push Not at hall
    have hinf : algebraMap B L f ∈ ⨅ n : ℕ, maximalIdeal L ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {a}) L, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hall n)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal L) (maximalIdeal.isMaximal L).ne_top,
      Ideal.mem_bot] at hinf
    exact hfL0 hinf
  let n₀ := Nat.find hnot_all
  have hn₀_not : f ∉ Ideal.span {a} ^ n₀ := Nat.find_spec hnot_all
  have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn₀_not (by simp [h0])
  let m := n₀ - 1
  have hm_mem : f ∈ Ideal.span {a} ^ m := not_not.mp (Nat.find_min hnot_all (by omega))
  rw [Ideal.span_singleton_pow] at hm_mem
  obtain ⟨f_B, hf_B⟩ := Ideal.mem_span_singleton.mp hm_mem
  refine ⟨m, f_B, hf_B, fun hmem ↦ hn₀_not ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  rw [show n₀ = m + 1 by omega, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨g, by rw [hf_B, pow_succ]; ring⟩

/-- Pure-algebra identification of the localized saturated strict-transform ideal: if `f` is prime
in a local domain `A`, `a ∈ I \ (f)` gives a prime element `algebraMap A B a` of `B = I.affineBlowup
a`, `algebraMap A B f = a^m * f_B` (`f_B ∉ (a)`), and `J_B · B_Q` is a nonzero principal prime
ideal, then `J_B · B_Q = Ideal.span {algebraMap B B_Q f_B}` and its contraction to `A` is `(f)`. -/
theorem saturated_localization_eq_span_strictTransform {A : Type u} [CommRing A]
    [IsDomain A] {I : Ideal A} {a f : A} (ha : a ∈ I) (hf_prime : (Ideal.span {f}).IsPrime)
    (ha_span_prime : (Ideal.span {algebraMap A (I.affineBlowup a (Localization.Away a)) a}).IsPrime)
    {m : ℕ} {f_B : I.affineBlowup a (Localization.Away a)}
    (hf_eq : algebraMap A _ f = algebraMap A _ a ^ m * f_B)
    (hf_not_a : f_B ∉ Ideal.span {algebraMap A (I.affineBlowup a (Localization.Away a)) a})
    (Q : Ideal (I.affineBlowup a (Localization.Away a))) [Q.IsPrime]
    {f' : Localization.AtPrime Q} (hf'0 : f' ≠ 0)
    (hJT_prin : (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap (I.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap _ (Localization.AtPrime Q)) = Ideal.span {f'})
    (hJT_prime : (Ideal.span {f'}).IsPrime) :
    let B := I.affineBlowup a (Localization.Away a)
    let T := Localization.AtPrime Q
    a ≠ 0 ∧
    Ideal.span {f'} = Ideal.span {algebraMap B T f_B} ∧
    (Ideal.span {algebraMap B T f_B}).comap (algebraMap A T) = Ideal.span {f} ∧
    Prime (algebraMap B T f_B) ∧
    algebraMap A T a ∉ Ideal.span {algebraMap B T f_B} := by
  intro B T
  have _ := ha
  have haB0 : algebraMap A B a ≠ 0 := fun h0 ↦ by
    have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [h1, isUnit_zero_iff] at hu
    have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hu
    have _ : Subsingleton B := Function.Injective.subsingleton Subtype.val_injective
    exact ha_span_prime.ne_top (Subsingleton.elim _ _)
  have ha0 : a ≠ 0 := fun h0 ↦ haB0 <| by
    have : algebraMap A B a = algebraMap A B 0 := congrArg (algebraMap A B) h0
    rwa [map_zero] at this
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow_nz
  have _ : IsDomain B := Subalgebra.isDomain B
  have _ : IsDomain T := IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  let J_B : Ideal B :=
    ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap B (Localization.Away a))
  have hap : a ∉ Ideal.span {f} := fun haf ↦ hJT_prime.ne_top <| by
    have htop : (Ideal.span {f}).map (algebraMap A (Localization.Away a)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haf)
        (IsLocalization.Away.algebraMap_isUnit a)
    have hJB_top : J_B = ⊤ := by dsimp only [J_B]; rw [htop, Ideal.comap_top]
    rw [← hJT_prin]; change J_B.map (algebraMap B T) = ⊤; rw [hJB_top, Ideal.map_top]
  have hdisj_a : Disjoint (Submonoid.powers a : Set A) (Ideal.span {f} : Set A) :=
    Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hmem ↦
      hap (hf_prime.mem_of_pow_mem n (by change a ^ n = _ at hn; rwa [hn]))
  have hJB_prime : J_B.IsPrime := by
    have _ : ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a)
        (Ideal.span {f}) hf_prime hdisj_a
    exact Ideal.IsPrime.comap _
  have hJB_le_Q : J_B ≤ Q := by
    by_contra hnot
    obtain ⟨s, hsJ, hsQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    exact hJT_prime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (hJT_prin ▸ Ideal.mem_map_of_mem _ hsJ)
      (IsLocalization.map_units T (⟨s, hsQ⟩ : Q.primeCompl)))
  have haB_not_JB : algebraMap A B a ∉ J_B := fun haJ ↦ hJB_prime.ne_top <| by
    have h1 : algebraMap A (Localization.Away a) a ∈
        (Ideal.span {f}).map (algebraMap A (Localization.Away a)) := haJ
    have htop := Ideal.eq_top_of_isUnit_mem _ h1 (IsLocalization.Away.algebraMap_isUnit a)
    dsimp only [J_B]; rw [htop, Ideal.comap_top]
  have hfB_mem_JB : f_B ∈ J_B := by
    have hprod : algebraMap A B a ^ m * f_B ∈ J_B := by
      rw [← hf_eq]
      change algebraMap A (Localization.Away a) f ∈
        (Ideal.span {f}).map (algebraMap A (Localization.Away a))
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self f)
    exact (hJB_prime.mem_or_mem hprod).resolve_left fun hpow ↦
      haB_not_JB (hJB_prime.mem_of_pow_mem m hpow)
  have hJB_comap : J_B.comap (algebraMap A B) = Ideal.span {f} := by
    have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a)
      (Localization.Away a) hf_prime hdisj_a
    rw [Ideal.under_def] at h1
    ext r; exact SetLike.ext_iff.mp h1 r
  have hspan_eq : Ideal.span {f'} = Ideal.span {algebraMap B T f_B} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (hJT_prin ▸ Ideal.mem_map_of_mem _ hfB_mem_JB : algebraMap B T f_B ∈ Ideal.span {f'})
    have hf'_in : f' ∈ J_B.map (algebraMap B T) := hJT_prin.symm ▸ Ideal.mem_span_singleton_self f'
    obtain ⟨⟨b, s⟩, hmk⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl T).mp hf'_in
    have hsb : algebraMap B T s.1 * f' = algebraMap B T b.1 := by
      simpa [mul_comm] using hmk
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hkr⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers a) (Localization.Away a)).mp b.2
    obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp r.2
    have hkr_B : algebraMap A B a ^ k * b.1 = algebraMap A B f * algebraMap A B r₀ := by
      apply Subtype.ext
      change algebraMap A (Localization.Away a) a ^ k * b.1.1 =
        algebraMap A (Localization.Away a) f * algebraMap A (Localization.Away a) r₀
      rw [← map_mul, ← hr₀]
      simpa [map_pow, mul_comm] using hkr
    have hmul_T : algebraMap A T a ^ k * (algebraMap B T s.1 * f') =
        (f' * c) * (algebraMap A T a ^ m * algebraMap A T r₀) := by
      have hstep : algebraMap B T (algebraMap A B a ^ k * b.1) =
          algebraMap B T (algebraMap A B f * algebraMap A B r₀) :=
        congrArg (algebraMap B T) hkr_B
      rw [map_mul, map_pow, ← hsb, ← IsScalarTower.algebraMap_apply A B T a,
        map_mul, hf_eq, map_mul, map_pow, ← IsScalarTower.algebraMap_apply A B T a,
        ← IsScalarTower.algebraMap_apply A B T r₀, hc] at hstep
      rw [hstep]; ring
    have hc_dvd : c * (algebraMap A T a ^ m * algebraMap A T r₀ *
        (IsLocalization.map_units T s).unit⁻¹.1) = algebraMap A T a ^ k := by
      have h2 : algebraMap B T s.1 * algebraMap A T a ^ k =
          c * (algebraMap A T a ^ m * algebraMap A T r₀) :=
        mul_left_cancel₀ hf'0 (by
          calc f' * (algebraMap B T s.1 * algebraMap A T a ^ k)
              = algebraMap A T a ^ k * (algebraMap B T s.1 * f') := by ring
            _ = (f' * c) * (algebraMap A T a ^ m * algebraMap A T r₀) := hmul_T
            _ = f' * (c * (algebraMap A T a ^ m * algebraMap A T r₀)) := by ring)
      have hus : algebraMap B T s.1 * (IsLocalization.map_units T s).unit⁻¹.1 = 1 := by
        simp
      calc c * (algebraMap A T a ^ m * algebraMap A T r₀ *
            (IsLocalization.map_units T s).unit⁻¹.1)
          = (c * (algebraMap A T a ^ m * algebraMap A T r₀)) *
            (IsLocalization.map_units T s).unit⁻¹.1 := by ring
        _ = (algebraMap B T s.1 * algebraMap A T a ^ k) *
            (IsLocalization.map_units T s).unit⁻¹.1 := by rw [← h2]
        _ = (algebraMap B T s.1 * (IsLocalization.map_units T s).unit⁻¹.1) *
            algebraMap A T a ^ k := by ring
        _ = algebraMap A T a ^ k := by rw [hus, one_mul]
    have hc_unit : IsUnit c := by
      by_cases haQ : algebraMap A B a ∈ Q
      · have hdisj_aQ : Disjoint (Q.primeCompl : Set B)
            (Ideal.span {algebraMap A B a} : Set B) :=
          Set.disjoint_left.mpr fun _ ht hm ↦ ht ((Ideal.span_singleton_le_iff_mem _).mpr haQ hm)
        have haT_prime : Prime (algebraMap A T a) := by
          rw [IsScalarTower.algebraMap_apply A B T a]
          have hsp : (Ideal.span {algebraMap B T (algebraMap A B a)}).IsPrime := by
            rw [← Set.image_singleton, ← Ideal.map_span]
            exact IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl T
              (Ideal.span {algebraMap A B a}) ha_span_prime hdisj_aQ
          refine (Ideal.span_singleton_prime ?_).mp hsp
          intro h0
          exact haB0 (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors
            (h0.trans (map_zero _).symm))
        rcases isUnit_or_dvd_of_mul_eq_prime_pow haT_prime hc_dvd with hu | ⟨c', rfl⟩
        · exact hu
        · exfalso
          have hfB_in_aT : algebraMap B T f_B ∈
              (Ideal.span {algebraMap A B a}).map (algebraMap B T) := by
            rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
            exact ⟨f' * c', by rw [hc, ← IsScalarTower.algebraMap_apply A B T a]; ring⟩
          have hcom := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl T
            ha_span_prime hdisj_aQ
          rw [Ideal.under_def] at hcom
          exact hf_not_a (hcom ▸ hfB_in_aT)
      · have haT_unit : IsUnit (algebraMap A T a) := by
          rw [IsScalarTower.algebraMap_apply A B T a]
          exact IsLocalization.map_units T (⟨algebraMap A B a, haQ⟩ : Q.primeCompl)
        exact isUnit_of_mul_isUnit_left (hc_dvd.symm ▸ haT_unit.pow k)
    rw [hc]
    exact (Ideal.span_singleton_mul_right_unit hc_unit f').symm
  have hdisj_JQ : Disjoint (Q.primeCompl : Set B) (J_B : Set B) :=
    Set.disjoint_left.mpr fun _ hs hJ ↦ hs (hJB_le_Q hJ)
  have hcomap_span : (Ideal.span {algebraMap B T f_B}).comap (algebraMap A T) = Ideal.span {f} := by
    rw [← hspan_eq, ← hJT_prin, IsScalarTower.algebraMap_eq A B T, ← Ideal.comap_comap]
    have hcom := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl T hJB_prime hdisj_JQ
    rw [Ideal.under_def] at hcom
    rw [hcom]
    exact hJB_comap
  have hfB_T_prime : Prime (algebraMap B T f_B) := by
    refine (Ideal.span_singleton_prime ?_).mp (hspan_eq ▸ hJT_prime)
    intro h0
    exact hf'0 (Ideal.span_singleton_eq_bot.mp
      (hspan_eq.trans (Ideal.span_singleton_eq_bot.mpr h0)))
  have haT_not_span : algebraMap A T a ∉ Ideal.span {algebraMap B T f_B} := by
    rw [← hspan_eq, ← hJT_prin, IsScalarTower.algebraMap_apply A B T a]
    intro hmem
    have hcom := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl T hJB_prime hdisj_JQ
    rw [Ideal.under_def] at hcom
    exact haB_not_JB (hcom ▸ hmem)
  exact ⟨ha0, hspan_eq, hcomap_span, hfB_T_prime, haT_not_span⟩

/-- Abstract-ring step for `HasNonvanishingDerivation.strictTransform`: given a chart isomorphism
`e_st : R' ≃+* Localization.AtPrime Q` identifying the strict-transform ideal with `Ideal.span
{e_st f'}`, produce a separating `ℤ`-derivation on `R'`. -/
private theorem exists_derivation_of_chart_equiv {A : Type u} [CommRing A] [IsDomain A]
    {I : Ideal A} {a f : A} (ha : a ∈ I)
    (hf_prime : (Ideal.span {f}).IsPrime) (hf0 : f ≠ 0)
    (E : Derivation ℤ A A) (hEf : E f ∉ Ideal.span {f})
    (ha_span_prime : (Ideal.span {algebraMap A (I.affineBlowup a (Localization.Away a)) a}).IsPrime)
    [IsNoetherianRing (I.affineBlowup a (Localization.Away a))]
    (Q : Ideal (I.affineBlowup a (Localization.Away a))) [Q.IsPrime]
    {R' : Type u} [CommRing R'] [IsDomain R']
    (e_st : R' ≃+* Localization.AtPrime Q) {f' : R'} (hf'0 : f' ≠ 0)
    (hJT_prin : (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap (I.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
      (algebraMap _ (Localization.AtPrime Q)) = Ideal.span {e_st f'})
    (hJT_prime : (Ideal.span {e_st f'}).IsPrime) :
    ∃ E' : Derivation ℤ R' R', E' f' ∉ Ideal.span {f'} := by
  let B := I.affineBlowup a (Localization.Away a)
  let T := Localization.AtPrime Q
  have haB0 : algebraMap A B a ≠ 0 := fun h0 ↦ by
    have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [h1, isUnit_zero_iff] at hu
    have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hu
    have _ : Subsingleton B := Function.Injective.subsingleton Subtype.val_injective
    exact ha_span_prime.ne_top (Subsingleton.elim _ _)
  have ha0 : a ≠ 0 := fun h0 ↦ haB0 <| by
    have : algebraMap A B a = algebraMap A B 0 := congrArg (algebraMap A B) h0
    rwa [map_zero] at this
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow_nz
  have _ : IsDomain B := Subalgebra.isDomain B
  have hfB0 : algebraMap A B f ≠ 0 := fun h0 ↦ hf0
    (IsLocalization.injective (Localization.Away a) hpow_nz
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  obtain ⟨m, f_B, hf_eq, hf_not_a⟩ :=
    exists_pow_mul_notMem_span_prime ((Ideal.span_singleton_prime haB0).mp ha_span_prime) hfB0
  have he_f'0 : e_st f' ≠ 0 := fun h0 ↦ hf'0 (e_st.injective (h0.trans (map_zero _).symm))
  obtain ⟨_, hspan_eq, hcomap_span, hfB_T_prime, haT_not_span⟩ :=
    saturated_localization_eq_span_strictTransform ha hf_prime ha_span_prime hf_eq hf_not_a
      Q he_f'0 hJT_prin hJT_prime
  obtain ⟨D_T, hD_T⟩ := exists_derivation_strictTransform_notMem_affineBlowup_atPrime
    I ha0 Q (T := T) (E := E) hf_eq hcomap_span hEf (Or.inr ⟨hfB_T_prime, haT_not_span⟩)
  obtain ⟨D_R', hD_R'⟩ := exists_derivation_of_ringEquiv e_st.symm D_T hD_T
  refine ⟨D_R', derivation_notMem_of_span_eq (f₀ := e_st.symm (algebraMap B T f_B)) ?_ D_R' hD_R'⟩
  have h1 := congrArg (Ideal.map e_st.symm.toRingHom) hspan_eq.symm
  simpa [Ideal.map_span] using h1

/-- Local chart step for `HasNonvanishingDerivation.strictTransform` when `w ∈ I.support`. -/
private theorem strictTransform_derivation_of_mem_support {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w' : I.blowup} (hw'_range : w' ∈ Set.range (I.blowupMap ι))
    {f' : I.blowup.presheaf.stalk w'} (hf' : (I.blowupMap ι).ker.stalkIdeal w' = Ideal.span {f'})
    {f : W.presheaf.stalk (I.blowupToBase w')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase w') = Ideal.span {f})
    (E : Derivation ℤ (W.presheaf.stalk (I.blowupToBase w')) (W.presheaf.stalk (I.blowupToBase w')))
    (hEf : E f ∉ Ideal.span {f}) (hw_supp : I.blowupToBase w' ∈ (I.support : Set W))
    (hw_range : I.blowupToBase w' ∈ Set.range ι) :
    ∃ E' : Derivation ℤ (I.blowup.presheaf.stalk w') (I.blowup.presheaf.stalk w'),
      E' f' ∉ Ideal.span {f'} := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  have _ := (H.strictTransform I hI).isNoetherianW
  have _ := (H.strictTransform I hI).isRegularW
  have _ := (H.strictTransform I hI).isIntegralX
  have _ := (H.strictTransform I hI).isClosedImmersion
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  have hf'0 : f' ≠ 0 := fun h0 ↦
    (H.strictTransform I hI).ker_stalkIdeal_ne_bot w' (by rw [hf', h0, Ideal.span_singleton_zero])
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hw_range
  have _ : IsRegularLocalRing (A ⧸ I.stalkIdeal w) :=
    (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw_supp
  obtain ⟨d, r, x, hr, hx_span, hx_rank, hJ⟩ :=
    Ideal.exists_regularSystem_of_quotient (I.stalkIdeal w)
  let gen : Fin r → A := fun i ↦ x (Fin.castLE hr i)
  have hgen_span : Ideal.span (Set.range gen) = I.stalkIdeal w := by
    rw [hJ]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, gen]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.castLE hr i, i.2, hi⟩, fun ⟨j, hj, hjt⟩ ↦ ⟨⟨j.1, hj⟩, hjt⟩⟩
  obtain ⟨u₀, hu₀, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
  obtain ⟨k, Q, hQk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hgen_span).ge
      (show u₀ ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
  let a : A := gen k
  have ha : a ∈ I.stalkIdeal w := hgen_span ▸ Ideal.subset_span ⟨k, rfl⟩
  let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
  let ψ : Spec (.of B) ⟶ I.blowup :=
    affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
  have hψQ : ψ Q = w' := by
    change blowupStalkChart I w (affineBlowupι (Localization.Away a) ha Q) = w'
    rw [hQk, hu₀]
  have _ : IsRegularRing B :=
    IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem hr hx_span hx_rank hJ k
  let q : PrimeSpectrum B := Q
  have _ : q.asIdeal.IsPrime := q.2
  have ha_span_prime : (Ideal.span {algebraMap A B a}).IsPrime := by
    let _ : Algebra (A ⧸ I.stalkIdeal w) (B ⧸ Ideal.span {algebraMap A B a}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha
    let eQuot := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient
      hr hx_span hx_rank hJ k
    have _ : IsDomain (A ⧸ I.stalkIdeal w) := inferInstance
    have _ : IsDomain (B ⧸ Ideal.span {algebraMap A B a}) := eQuot.symm.injective.isDomain
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  let eCongr : I.blowup.presheaf.stalk w' ≃+* I.blowup.presheaf.stalk (ψ q) :=
    (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψQ.symm)).commRingCatIsoToRingEquiv
  let e_st : I.blowup.presheaf.stalk w' ≃+* Localization.AtPrime q.asIdeal :=
    eCongr.trans (blowupStalkChartAffineEquiv I w ha q)
  have hJT_eq : ((I.blowupMap ι).ker.stalkIdeal w').map e_st.toRingHom =
      (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap B (Localization.Away a))).map
        (algebraMap B (Localization.AtPrime q.asIdeal)) := by
    have hcongr_map : ((I.blowupMap ι).ker.stalkIdeal w').map eCongr.toRingHom =
        (I.blowupMap ι).ker.stalkIdeal (ψ q) := by
      have hgen : ∀ {y₁ y₂ : I.blowup} (hy : y₁ = y₂),
          ((I.blowupMap ι).ker.stalkIdeal y₂).map
            (I.blowup.presheaf.stalkCongr
              (Inseparable.of_eq hy.symm)).commRingCatIsoToRingEquiv.toRingHom =
            (I.blowupMap ι).ker.stalkIdeal y₁ := by
        intro y₁ y₂ hy; subst hy; simp
      exact hgen hψQ
    have hmap_tr : ∀ {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
        (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃) (J : Ideal R₁),
        J.map (e₁.trans e₂).toRingHom = (J.map e₁.toRingHom).map e₂.toRingHom :=
      fun e₁ e₂ J ↦ (Ideal.map_map e₁.toRingHom e₂.toRingHom).symm
    rw [hmap_tr eCongr (blowupStalkChartAffineEquiv I w ha q), hcongr_map]
    have hst := stalkIdeal_strictTransform_affineBlowup_eq ι I w ha q
    rw [hf] at hst
    exact hst
  have hJT_prin : (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
      (algebraMap B (Localization.Away a))).map (algebraMap B (Localization.AtPrime q.asIdeal)) =
      Ideal.span {e_st f'} := by
    rw [← hJT_eq, hf', Ideal.map_span, Set.image_singleton]
    rfl
  have hJT_prime : (Ideal.span {e_st f'}).IsPrime := by
    rw [← hJT_prin, ← hJT_eq]
    have _ : ((I.blowupMap ι).ker.stalkIdeal w').IsPrime :=
      isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hw'_range
    exact Ideal.map_isPrime_of_equiv e_st
  exact exists_derivation_of_chart_equiv ha hf_prime hf0 E hEf ha_span_prime q.asIdeal
    e_st hf'0 hJT_prin hJT_prime

/-- `HasNonvanishingDerivation` is preserved under any ambient blowup along a regular center
`I` (`[IsRegular I.subscheme]`) not containing `X` (`I.comap ι ≠ ⊥`). -/
theorem HasNonvanishingDerivation.strictTransform {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hD : HasNonvanishingDerivation H)
    (I : W.IdealSheafData) [IsRegular I.subscheme] (hI : I.comap ι ≠ ⊥) :
    HasNonvanishingDerivation (H.strictTransform I hI) := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  have _ := (H.strictTransform I hI).isNoetherianW
  have _ := (H.strictTransform I hI).isRegularW
  have _ := (H.strictTransform I hI).isIntegralX
  have _ := (H.strictTransform I hI).isClosedImmersion
  intro w' hw'_range f' hf'
  let w := I.blowupToBase w'
  have hw_range : w ∈ Set.range ι := by
    obtain ⟨z', hz'⟩ := hw'_range
    refine ⟨(I.comap ι).blowupToBase z', ?_⟩
    change ((I.comap ι).blowupToBase ≫ ι) z' = w
    rw [← I.blowupMap_blowupToBase]
    change I.blowupToBase (I.blowupMap ι z') = w
    rw [hz']
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  obtain ⟨E, hEf⟩ := hD w hw_range f hf
  by_cases hw_supp : w ∈ (I.support : Set W)
  · exact strictTransform_derivation_of_mem_support H I hI hw'_range hf' hf E hEf hw_supp hw_range
  · obtain ⟨e, _, hker_map, _⟩ := stalkIso_of_notMem_support ι I hw_supp
    obtain ⟨D_w', hD_w'⟩ := exists_derivation_of_ringEquiv e E hEf
    refine ⟨D_w', derivation_notMem_of_span_eq (f₀ := e f) ?_ D_w' hD_w'⟩
    rw [← hf', ← hker_map, hf, Ideal.map_span, Set.image_singleton]; rfl

/-- `HasNonvanishingDerivation` is preserved along any embedded blowup tower. -/
theorem HasNonvanishingDerivation.of_embeddedBlowupTower
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    (htower : IsEmbeddedBlowupTower H_n H_0) (hD : HasNonvanishingDerivation H_0) :
    HasNonvanishingDerivation H_n := by
  induction htower with
  | refl => exact hD
  | step I hI _ ih => exact ih (HasNonvanishingDerivation.strictTransform _ hD I hI)

/-- **Zariski-closedness of the equimultiple locus over a complete Noetherian local base**:
theorem under standard Lean axioms (no J-2 assumption on `W`) combining
`isClosed_equimultipleLocus_of_isProper_specComplete` with the Zariski–Nagata height-2 order
inequality `mem_maximalIdeal_pow_of_mem_heightTwo_pow`. -/
theorem isClosed_equimultipleLocus_complete {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι)
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (π : W ⟶ Spec (.of S)) [IsProper π]
    (hregX : HasNonemptyOpenRegular X) (m : ℕ) :
    IsClosed (equimultipleLocus H m) :=
  PaperLib.AlgebraicGeometry.isClosed_equimultipleLocus_of_isProper_specComplete H π hregX
    (fun hdim p _ hp_dim _ _ _ hf ↦ mem_maximalIdeal_pow_of_mem_heightTwo_pow hdim p hp_dim hf) m

/-- The set of generic points of equimultiple curves of multiplicity `≥ m` in `W`. -/
def equimultipleCurves {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) : Set W :=
  {η : W | η ∈ equimultipleLocus H m ∧ Order.coheight η = 2}

@[simp]
theorem mem_equimultipleCurves_iff {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) {η : W} :
    η ∈ equimultipleCurves H m ↔ η ∈ equimultipleLocus H m ∧ Order.coheight η = 2 :=
  Iff.rfl

/-- Predicate stating that every equimultiple curve of multiplicity `≥ m` is regular. -/
def AllEquimultipleCurvesRegular {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) : Prop :=
  ∀ η ∈ equimultipleCurves H m, IsRegularCurve W η

/-- If `equimultipleLocus H m` is closed (`2 ≤ m`), then `equimultipleCurves H m` is finite. -/
theorem finite_equimultipleCurves {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m)
    (hclosed : IsClosed (equimultipleLocus H m)) :
    (equimultipleCurves H m).Finite := by
  have _ := H.isNoetherianW
  let Z := equimultipleLocus H m
  have hfin_ic : (irreducibleComponents Z).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₀_mem : ∀ η : equimultipleCurves H m,
      (closure ({⟨η.1, η.2.1⟩} : Set Z)) ∈ irreducibleComponents Z := fun ⟨η, hη_mem, hη_co⟩ ↦ by
    let C₀ : Set Z := closure ({⟨η, hη_mem⟩} : Set Z)
    have hcl_sub : closure ({η} : Set W) ⊆ Z :=
      hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_mem)
    have hC₀_img : Subtype.val '' C₀ = closure ({η} : Set W) := by
      have hpre : C₀ = Subtype.val ⁻¹' closure ({η} : Set W) := by
        dsimp only [C₀]
        rw [hclosed.isClosedEmbedding_subtypeVal.closure_eq_preimage_closure_image,
          Set.image_singleton]
      rw [hpre]
      ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hcl_sub h, h⟩⟩
    obtain ⟨C, hC_comp, hC₀_le⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible C₀ isIrreducible_singleton.closure
    have hC_val_irred : IsIrreducible (Subtype.val '' C) :=
      hC_comp.1.image Subtype.val continuous_subtype_val.continuousOn
    have hC_val_closed : IsClosed (Subtype.val '' C) :=
      hclosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
        (isClosed_of_mem_irreducibleComponents C hC_comp)
    let ξ : W := hC_val_irred.genericPoint
    have hξ_spec : IsGenericPoint ξ (Subtype.val '' C) :=
      hC_val_irred.isGenericPoint_genericPoint hC_val_closed
    have hξ_mem_C : ξ ∈ Subtype.val '' C := hξ_spec.mem
    have hξ_Z : ξ ∈ Z := by obtain ⟨⟨x, hx⟩, _, rfl⟩ := hξ_mem_C; exact hx
    have hcl_ξ : closure ({ξ} : Set W) = Subtype.val '' C := hξ_spec.def
    have hη_in_cl : η ∈ closure ({ξ} : Set W) := by
      rw [hcl_ξ]
      exact ⟨⟨η, hη_mem⟩, hC₀_le (subset_closure (Set.mem_singleton _)), rfl⟩
    have hsp : ξ ⤳ η := specializes_iff_mem_closure.mpr hη_in_cl
    have hξ_eq : ξ = η := by
      by_contra hne
      have hlt := coheight_lt_of_specializes_ne_dim3 H.dimW hsp hne
      rw [hη_co] at hlt
      have hge := PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus H hm hξ_Z
      exact absurd (hge.trans_lt hlt) (by decide)
    have hC_eq : C = closure ({(⟨η, hη_mem⟩ : Z)} : Set Z) :=
      Subtype.val_injective.image_injective (by rw [← hcl_ξ, hξ_eq, hC₀_img])
    rw [← hC_eq]; exact hC_comp
  let toIC : equimultipleCurves H m → irreducibleComponents Z :=
    fun η ↦ ⟨closure ({⟨η.1, η.2.1⟩} : Set Z), hC₀_mem η⟩
  have hinj : Function.Injective toIC := fun ⟨η₁, h₁, _⟩ ⟨η₂, h₂, _⟩ heq ↦ by
    have hcl_sub_eq : closure ({(⟨η₁, h₁⟩ : Z)} : Set Z) = closure ({(⟨η₂, h₂⟩ : Z)} : Set Z) :=
      congrArg Subtype.val heq
    have hsp12 : η₁ ⤳ η₂ :=
      (specializes_iff_mem_closure.mpr (hcl_sub_eq.symm ▸ subset_closure (Set.mem_singleton _))).map
        continuous_subtype_val
    have hsp21 : η₂ ⤳ η₁ :=
      (specializes_iff_mem_closure.mpr (hcl_sub_eq ▸ subset_closure (Set.mem_singleton _))).map
        continuous_subtype_val
    exact Subtype.ext (T0Space.t0 (inseparable_iff_specializes_and.mpr ⟨hsp12, hsp21⟩))
  have _ : Finite (irreducibleComponents Z) := hfin_ic.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective toIC hinj)

end DerivationAndCurves

/-! ### Section 2: Blowup Chart Overlap and Stalk-Map Compatibility -/

section PointBlowupCurves

/-- Chart-overlap membership criterion on a blowup: `affineBlowupι a Q` lies in the range of
`affineBlowupι b` iff `divBy b a ∉ Q.asIdeal`. -/
theorem mem_range_affineBlowupι_iff {R : Type u} [CommRing R] {I : Ideal R}
    {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    (Q : Spec (.of (I.affineBlowup a (Localization.Away a)))) :
    affineBlowupι (Localization.Away a) ha Q ∈
        Set.range (affineBlowupι (Localization.Away b) hb) ↔
      (⟨divBy b a, Ideal.divBy_mem_affineBlowup hb⟩ :
        I.affineBlowup a (Localization.Away a)) ∉ Q.asIdeal := by
  have h1 : Set.range (affineBlowupι (Localization.Away b) hb) =
      ((Proj.basicOpen (grade I) (monomialDegreeOne hb) : (Proj (grade I)).Opens) :
        Set (Proj (grade I))) := by
    rw [← opensRange_affineBlowupι (Localization.Away b) hb]; rfl
  rw [h1]
  have h2 := congrArg (fun U : (Spec (.of (I.affineBlowup a (Localization.Away a)))).Opens ↦
    Q ∈ (U : Set _)) (affineBlowupι_preimage_basicOpen (Localization.Away a) ha hb)
  exact (iff_of_eq h2).trans (PrimeSpectrum.mem_basicOpen _ Q)

private theorem germ_stalkMap_comp_stalkCongr' {W Y Z : Scheme.{u}} (f : Y ⟶ W) (ψ : Z ⟶ Y)
    {w' : Y} {q : Z} (hψq : ψ q = w') (U : W.Opens) (hwU : f w' ∈ U) :
    W.presheaf.germ U (f w') hwU ≫ f.stalkMap w' ≫
      (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫ ψ.stalkMap q =
    (ψ ≫ f).app U ≫ Z.presheaf.germ ((ψ ≫ f) ⁻¹ᵁ U) q (by change f (ψ q) ∈ U; rwa [hψq]) := by
  subst hψq
  have h : Y.presheaf.germ (f ⁻¹ᵁ U) (ψ q) hwU ≫ ψ.stalkMap q =
      ψ.app (f ⁻¹ᵁ U) ≫ Z.presheaf.germ (ψ ⁻¹ᵁ (f ⁻¹ᵁ U)) q hwU :=
    Scheme.Hom.germ_stalkMap ψ (f ⁻¹ᵁ U) q hwU
  have h1 : W.presheaf.germ U (f (ψ q)) hwU ≫ f.stalkMap (ψ q) ≫
        (Y.presheaf.stalkCongr Inseparable.rfl).hom ≫ ψ.stalkMap q =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) (ψ q) hwU ≫ ψ.stalkMap q := by
    rw [Scheme.Hom.germ_stalkMap_assoc]
    simp [TopCat.Presheaf.stalkCongr_hom]
  rw [h1, h, Scheme.Hom.comp_app]
  exact (Category.assoc (f.app U) (ψ.app (f ⁻¹ᵁ U))
    (Z.presheaf.germ (ψ ⁻¹ᵁ (f ⁻¹ᵁ U)) q hwU)).symm

private theorem app_comp_germ_of_eq' {W Z : Scheme.{u}} {g₁ g₂ : Z ⟶ W} (h : g₁ = g₂)
    (U : W.Opens) (q : Z) (hq : q ∈ g₁ ⁻¹ᵁ U) :
    g₁.app U ≫ Z.presheaf.germ (g₁ ⁻¹ᵁ U) q hq =
      g₂.app U ≫ Z.presheaf.germ (g₂ ⁻¹ᵁ U) q (h ▸ hq) := by
  subst h; rfl

private theorem comp_app_germ_eq' {W Y Z : Scheme.{u}} (g₁ : Z ⟶ Y) (g₂ : Y ⟶ W)
    (U : W.Opens) (q : Z) (hq : q ∈ (g₁ ≫ g₂) ⁻¹ᵁ U) :
    (g₁ ≫ g₂).app U ≫ Z.presheaf.germ ((g₁ ≫ g₂) ⁻¹ᵁ U) q hq =
      g₂.app U ≫ g₁.app (g₂ ⁻¹ᵁ U) ≫ Z.presheaf.germ (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) q hq :=
  Category.assoc _ _ _

private theorem spec_map_app_germ_eq' {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (V : (Spec A).Opens) (q : Spec B) (hq : q ∈ Spec.map φ ⁻¹ᵁ V) :
    (Spec A).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ (Spec.map φ).app V ≫
      (Spec B).presheaf.germ (Spec.map φ ⁻¹ᵁ V) q hq =
    (Spec.map φ).appTop ≫ (Spec B).presheaf.germ ⊤ q (Opens.mem_top q) := by
  rw [← Category.assoc, (Spec.map φ).naturality (homOfLE (le_top : V ≤ ⊤)).op, Category.assoc,
    TopCat.Presheaf.germ_res]
  rfl

private theorem stalkMap_comp_specStalkIso_eq_of_comp_fromSpecStalk'
    {W Y : Scheme.{u}} {B : Type u} [CommRing B] (f : Y ⟶ W) (w' : Y)
    (α : W.presheaf.stalk (f w') →+* B) (ψ : Spec (.of B) ⟶ Y)
    (hcomp : ψ ≫ f = Spec.map (CommRingCat.ofHom α) ≫ W.fromSpecStalk (f w'))
    (q : PrimeSpectrum B) (hψq : ψ q = w') :
    (f.stalkMap w' ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫
      ψ.stalkMap q ≫ (Spec.stalkIso (.of B) q).hom).hom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp α := by
  let w := f w'
  let A := W.presheaf.stalk w
  have hcat : f.stalkMap w' ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom ≫
        ψ.stalkMap q ≫ (Spec.stalkIso (.of B) q).hom =
      CommRingCat.ofHom ((algebraMap B (Localization.AtPrime q.asIdeal)).comp α) := by
    refine TopCat.Presheaf.stalk_hom_ext W.presheaf fun U hwU ↦ ?_
    have hq_pre : q ∈ (ψ ≫ f) ⁻¹ᵁ U := by change f (ψ q) ∈ U; rwa [hψq]
    let φ : A ⟶ .of B := CommRingCat.ofHom α
    have hcomp' : ψ ≫ f = Spec.map φ ≫ W.fromSpecStalk w := hcomp
    have hq_pre2 : q ∈ (Spec.map φ ≫ W.fromSpecStalk w) ⁻¹ᵁ U := hcomp' ▸ hq_pre
    have h1 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (germ_stalkMap_comp_stalkCongr' f ψ hψq U hwU)
    have h2 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (app_comp_germ_of_eq' hcomp' U q hq_pre)
    have h3 := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (comp_app_germ_eq' (Spec.map φ) (W.fromSpecStalk w) U q hq_pre2)
    have hnat := congrArg (· ≫ (Spec.stalkIso (.of B) q).hom)
      (spec_map_app_germ_eq' φ (W.fromSpecStalk w ⁻¹ᵁ U) q hq_pre2)
    simp only [Category.assoc] at h1 h2 h3 hnat ⊢
    rw [h1, h2, h3, Scheme.fromSpecStalk_app hwU, Category.assoc, Category.assoc, hnat,
      ← Category.assoc (Scheme.ΓSpecIso A).inv, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
    rfl
  exact congrArg CommRingCat.Hom.hom hcat

/-- Stalk-map compatibility on an affine blowup chart: composing `I.blowupToBase.stalkMap w'`
with `stalkCongr` and `blowupStalkChartAffineEquiv` gives `algebraMap A (AtPrime Q)`. -/
theorem blowupStalkChartAffineEquiv_comp_stalkMap_eq {W : Scheme.{u}} (I : W.IdealSheafData)
    {w' : I.blowup} {a : W.presheaf.stalk (I.blowupToBase w')}
    (ha : a ∈ I.stalkIdeal (I.blowupToBase w'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hψq : (affineBlowupι (Localization.Away a) ha ≫
      blowupStalkChart I (I.blowupToBase w')) q = w') :
    let w := I.blowupToBase w'
    let A := W.presheaf.stalk w
    let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
    let e :=
      (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv.trans
        (blowupStalkChartAffineEquiv I w ha q)
    e.toRingHom.comp (I.blowupToBase.stalkMap w').hom =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp (algebraMap A B) := by
  intro w A B e
  let ψ : Spec (.of B) ⟶ I.blowup := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
  have hcomp : ψ ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ W.fromSpecStalk w := by
    dsimp only [ψ]
    rw [Category.assoc, blowupStalkChart_comp_blowupToBase, toSpecCoeff_reesAlgebra,
      ← Category.assoc, affineBlowupι_toSpecZero]
  exact stalkMap_comp_specStalkIso_eq_of_comp_fromSpecStalk' I.blowupToBase w'
    (algebraMap A B) ψ hcomp q hψq

end PointBlowupCurves

end AlgebraicGeometry
