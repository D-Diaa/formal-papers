module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ExcellentNagata
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiniteProjective
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceComponents

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.Topology.KrullDimension.Basic

/-!
# Surface Log Resolution Assembly and N-1 Curve Stability

This module defines the `HasN1Curves` predicate on schemes, proves its stability under Nagata
schemes, blowups of closed-point centers with regular total space, and arbitrary point-blowup
towers on regular surfaces, and assembles Lipman's 15-conjunct projective log resolution theorem
for reduced separated Noetherian excellent schemes of dimension at most `2` from the three
modular surface oracles (local complete-normal-surface desingularization, regular-surface
principalization, and regular-surface RNC resolution).

## Main definitions and results

* `AlgebraicGeometry.HasN1Curves`: every 1-dimensional prime quotient of every stalk of `Y` is N-1.
* `AlgebraicGeometry.HasN1Curves.of_isNagataScheme`: every Nagata scheme satisfies `HasN1Curves`.
* `AlgebraicGeometry.HasN1Curves.of_blowup_finite_closed`: blowing up a center supported on closed
  points of a Noetherian scheme of dimension at most `2` with regular blowup preserves
  `HasN1Curves`.
* `AlgebraicGeometry.HasN1Curves.of_isPointBlowupTower`: every point-blowup tower over a regular
  Noetherian surface preserves `HasN1Curves`.
* `AlgebraicGeometry.lipman_surface_logResolution_of_oracles`: assembly of the 15-conjunct
  projective strong resolution and simultaneous log resolution for reduced separated Noetherian
  excellent schemes of Krull dimension at most `2`.
-/

public section

universe u v

open CategoryTheory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pointwise

namespace AlgebraicGeometry

open IsLocalRing

/-! ### 1. Pure Algebra Helpers for N-1 Curves -/

section CurveNagataAlgebra

/-- Being N-1 is invariant under ring isomorphisms between domains. -/
private theorem isN1_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [IsDomain R]
    [CommRing S] [TauCeti.Ring.IsN1 R] (e : R ≃+* S) : TauCeti.Ring.IsN1 S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) S :=
    { map_units := fun x ↦ by
        have hx : x.1 = 1 := x.2
        rw [hx, map_one]
        exact isUnit_one
      surj := fun y ↦ ⟨⟨e.symm y, 1⟩, by
        change y * algebraMap R S 1 = algebraMap R S (e.symm y)
        rw [map_one, mul_one]
        exact (e.apply_symm_apply y).symm⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa using e.injective h⟩ }
  exact TauCeti.Ring.isN1_of_isLocalization (⊥ : Submonoid R) S

/-- Any local domain of Krull dimension at most `0` is a field, hence N-1. -/
private theorem isN1_of_isLocalRing_dim_le_zero {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] (hdim : ringKrullDim A ≤ 0) : TauCeti.Ring.IsN1 A := by
  have hmax : maximalIdeal A = ⊥ := by
    by_contra hne
    have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) <
        ⟨maximalIdeal A, maximalIdeal.isMaximal A |>.isPrime⟩ :=
      lt_of_le_of_ne bot_le (fun h ↦ hne (congrArg PrimeSpectrum.asIdeal h).symm)
    let s : LTSeries (PrimeSpectrum A) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨maximalIdeal A, (maximalIdeal.isMaximal A).isPrime⟩]
        step := fun i ↦ by fin_cases i; exact hlt }
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun t : LTSeries (PrimeSpectrum A) ↦ (t.length : ℕ∞)) s)
    exact absurd (h1.trans hdim) (by decide)
  let _ : Field A := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax).toField
  infer_instance

/-- If `P₀ < P` are prime ideals of a ring `R` with `ringKrullDim R ≤ 2`, then
`ringKrullDim (R ⧸ P) ≤ 1`. -/
private theorem ringKrullDim_quotient_le_one_of_lt_of_dim_le_two {R : Type u} [CommRing R]
    {P₀ P : Ideal R} [P₀.IsPrime] [P.IsPrime] (hlt : P₀ < P) (hdim : ringKrullDim R ≤ 2) :
    ringKrullDim (R ⧸ P) ≤ 1 := by
  have : Nonempty (PrimeSpectrum.zeroLocus (P : Set R)) := ⟨⟨⟨P, inferInstance⟩, Set.Subset.rfl⟩⟩
  rw [ringKrullDim_quotient, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun s ↦ ?_)
  let q₀ : PrimeSpectrum R := ⟨P₀, inferInstance⟩
  have hq₀ : q₀ < (s 0).1 :=
    lt_of_lt_of_le (show q₀ < ⟨P, inferInstance⟩ from hlt)
      (show (⟨P, inferInstance⟩ : PrimeSpectrum R) ≤ (s 0).1 from (s 0).2)
  let t : LTSeries (PrimeSpectrum R) :=
    (s.map (Subtype.val : PrimeSpectrum.zeroLocus (P : Set R) → _) (fun _ _ h ↦ h)).cons q₀ hq₀
  have : Nonempty (PrimeSpectrum R) := ⟨q₀⟩
  have ht_le : (t.length : WithBot ℕ∞) ≤ 2 := by
    refine le_trans ?_ hdim
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun r : LTSeries (PrimeSpectrum R) ↦ (r.length : ℕ∞)) t)
  have hlen : t.length = s.length + 1 := by
    simp [t, RelSeries.cons, RelSeries.append, RelSeries.singleton]
    rfl
  rw [hlen] at ht_le
  have hs_le : s.length ≤ 1 := by
    have : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := ht_le
    have hnat : s.length + 1 ≤ 2 := by exact_mod_cast WithBot.coe_le_coe.mp this
    omega
  exact_mod_cast hs_le

/-- Every overring `B ⊆ C ⊆ K` of a Dedekind domain `B` inside its fraction field `K` is
integrally closed in `K`. -/
private theorem mem_overring_of_isIntegral_of_isDedekindDomain
    {B : Type u} {K : Type u} [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K]
    (C : Subalgebra B K) {x : K} (hx : _root_.IsIntegral C x) : x ∈ C := by
  classical
  by_contra hx_not
  let I : Ideal C :=
    { carrier := {c : C | (c : K) * x ∈ C}
      add_mem' := fun {a b} ha hb ↦ by
        change ((a : K) + (b : K)) * x ∈ C
        rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change (0 : K) * x ∈ C; rw [zero_mul]; exact zero_mem C
      smul_mem' := fun c {a} ha ↦ by
        change ((c : K) * (a : K)) * x ∈ C
        rw [mul_assoc]; exact mul_mem c.2 ha }
  have hI_ne : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : C) ∈ I := htop.symm ▸ Submodule.mem_top
    change (1 : K) * x ∈ C at h1
    rw [one_mul] at h1
    exact hx_not h1
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI_ne
  let p : Ideal B := m.comap (algebraMap B C)
  have hp_prime : p.IsPrime := m.comap_isPrime (algebraMap B C)
  let Cm := Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors
  let Bp := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hx_not_Cm : x ∉ Cm := by
    intro hxCm
    rw [Localization.subalgebra.mem_ofField_iff_exists_mul_mem_range] at hxCm
    obtain ⟨s, hs, r, hsr⟩ := hxCm
    have hsI : s ∈ I := by
      change (algebraMap C K s) * x ∈ C
      rw [← hsr]
      exact r.2
    exact hs (hIm hsI)
  have hBp_le_Cm : (Bp : Set K) ⊆ (Cm : Set K) := by
    intro y hy
    rw [SetLike.mem_coe, Localization.subalgebra.mem_ofField_iff_exists_mul_mem_range] at hy ⊢
    obtain ⟨s, hs, r, hsr⟩ := hy
    refine ⟨algebraMap B C s, hs, algebraMap B C r, ?_⟩
    change algebraMap C K (algebraMap B C r) = algebraMap C K (algebraMap B C s) * y
    rw [← IsScalarTower.algebraMap_apply B C K, ← IsScalarTower.algebraMap_apply B C K]
    exact hsr
  by_cases hp0 : p = ⊥
  · obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) x
    have hs0 : (s : B) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hsp : (s : B) ∈ p.primeCompl := by
      change (s : B) ∉ p; rwa [hp0, Ideal.mem_bot]
    have hxBp : x ∈ Bp := by
      rw [Localization.subalgebra.mem_ofField_iff_exists_mul_mem_range]
      refine ⟨s.1, hsp, a, ?_⟩
      dsimp only at hax
      rw [← hax, mul_comm, IsLocalization.mk'_spec]
    exact hx_not_Cm (hBp_le_Cm hxBp)
  · have : IsDiscreteValuationRing Bp :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp0 Bp
    by_cases hEq : (Cm : Set K) = (Bp : Set K)
    · have hx_int_Bp : _root_.IsIntegral Bp x := by
        obtain ⟨q, hq_monic, hq_eval⟩ := hx
        let φ : C →+* Bp :=
          { toFun := fun c ↦ ⟨c.1, hEq.subset (Cm.algebraMap_mem c)⟩
            map_one' := Subtype.ext rfl
            map_mul' := fun _ _ ↦ Subtype.ext rfl
            map_zero' := Subtype.ext rfl
            map_add' := fun _ _ ↦ Subtype.ext rfl }
        refine ⟨q.map φ, hq_monic.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hq_eval
      have hxBp : x ∈ Bp := by
        obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Bp) (K := K)).mp hx_int_Bp
        exact hb ▸ b.2
      exact hx_not_Cm (hBp_le_Cm hxBp)
    · have hssub : (Bp : Set K) ⊂ (Cm : Set K) :=
        Set.ssubset_iff_subset_ne.mpr ⟨hBp_le_Cm, fun h ↦ hEq h.symm⟩
      obtain ⟨y, hyCm, hy_not_Bp⟩ := Set.exists_of_ssubset hssub
      have hy0 : y ≠ 0 := fun h0 ↦ hy_not_Bp (h0 ▸ zero_mem Bp)
      have hyinv_Bp : y⁻¹ ∈ Bp := by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (S := K) (nonZeroDivisors B) y
        dsimp only at hab
        have hby : (algebraMap B K b) * y = algebraMap B K a := by
          rw [← hab]; exact IsLocalization.mk'_spec' K a b
        have hb0 : algebraMap B K b ≠ 0 := fun h0 ↦
          nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective B K (h0.trans (map_zero _).symm))
        let aBp : Bp := algebraMap B Bp a
        let bBp : Bp := algebraMap B Bp b
        have haBp_val : (aBp : K) = algebraMap B K a := rfl
        have hbBp_val : (bBp : K) = algebraMap B K b := rfl
        obtain ⟨c, hc | hc⟩ := ValuationRing.cond aBp bBp
        · have hcK : algebraMap B K a * (c : K) = algebraMap B K b := by
            rw [← haBp_val, ← hbBp_val]; exact_mod_cast hc
          have hyinv_eq : y⁻¹ = (c : K) := by
            apply mul_left_cancel₀ hy0
            rw [mul_inv_cancel₀ hy0]
            apply mul_left_cancel₀ hb0
            rw [mul_one]
            calc algebraMap B K b
                = algebraMap B K a * (c : K) := hcK.symm
              _ = (algebraMap B K b * y) * (c : K) := by rw [hby]
              _ = algebraMap B K b * (y * (c : K)) := by ring
          exact hyinv_eq ▸ c.2
        · have hcK : algebraMap B K b * (c : K) = algebraMap B K a := by
            rw [← haBp_val, ← hbBp_val]; exact_mod_cast hc
          have hy_eq : y = (c : K) := by
            apply mul_left_cancel₀ hb0
            rw [hby, hcK]
          exact absurd (hy_eq ▸ c.2) hy_not_Bp
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Bp
      have hyinv_ne0 : (⟨y⁻¹, hyinv_Bp⟩ : Bp) ≠ 0 :=
        fun h0 ↦ inv_ne_zero hy0 (congrArg Subtype.val h0)
      obtain ⟨k, u, hku⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hyinv_ne0 hϖ
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        rw [pow_zero, mul_one] at hku
        have hy_Bp : y ∈ Bp := by
          have hu_inv : ((u⁻¹ : Bpˣ) : K) = y := by
            have hmul : (u : K) * ((u⁻¹ : Bpˣ) : K) = 1 := by
              exact_mod_cast Units.mul_inv u
            have hu_eq : (u : K) = y⁻¹ := by
              simpa using (congrArg Subtype.val hku).symm
            rw [hu_eq] at hmul
            exact mul_left_cancel₀ (inv_ne_zero hy0) (hmul.trans (inv_mul_cancel₀ hy0).symm)
          exact hu_inv ▸ (u⁻¹ : Bpˣ).1.2
        exact hy_not_Bp hy_Bp
      have hϖ_ne0 : (ϖ : K) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
      have hϖ_inv_Cm : (ϖ : K)⁻¹ ∈ Cm := by
        have heq : (ϖ : K)⁻¹ = ((u : Bp) : K) * (ϖ : K) ^ (k - 1) * y := by
          have hyinv_val : y⁻¹ = ((u : Bp) : K) * (ϖ : K) ^ k := by
            simpa using (congrArg Subtype.val hku)
          have hpow : (ϖ : K) ^ k = (ϖ : K) ^ (k - 1) * (ϖ : K) := by
            rw [← pow_succ, Nat.sub_add_cancel hk_pos]
          apply mul_right_cancel₀ hϖ_ne0
          rw [inv_mul_cancel₀ hϖ_ne0]
          symm
          calc ((u : Bp) : K) * (ϖ : K) ^ (k - 1) * y * (ϖ : K)
              = (((u : Bp) : K) * ((ϖ : K) ^ (k - 1) * (ϖ : K))) * y := by ring
            _ = y⁻¹ * y := by rw [← hpow, ← hyinv_val]
            _ = 1 := inv_mul_cancel₀ hy0
        rw [heq]
        exact mul_mem (mul_mem (hBp_le_Cm (u : Bp).2) (pow_mem (hBp_le_Cm ϖ.2) _)) hyCm
      have hx_Cm : x ∈ Cm := by
        obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.mk'_surjective (S := K) (nonZeroDivisors B) x
        dsimp only at hax
        let aBp : Bp := algebraMap B Bp a
        let sBp : Bp := algebraMap B Bp s
        have hs0 : sBp ≠ 0 := fun h0 ↦
          nonZeroDivisors.ne_zero s.2 (IsFractionRing.injective B K (by
            simpa [sBp] using congrArg Subtype.val h0))
        obtain ⟨n, v, hnv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
        have hx_eq : x = (aBp : K) * ((v⁻¹ : Bpˣ) : K) * ((ϖ : K)⁻¹) ^ n := by
          have hs_val : (sBp : K) = ((v : Bp) : K) * (ϖ : K) ^ n := by
            simpa using congrArg Subtype.val hnv
          have hmul : x * (sBp : K) = (aBp : K) := by
            rw [← hax, mul_comm]; exact IsLocalization.mk'_spec' K a s
          have hv_ne0 : ((v : Bp) : K) ≠ 0 :=
            fun h0 ↦ v.ne_zero (Subtype.ext h0)
          have hv_inv : ((v : Bp) : K) * ((v⁻¹ : Bpˣ) : K) = 1 := by
            exact_mod_cast Units.mul_inv v
          apply mul_right_cancel₀ (mul_ne_zero hv_ne0 (pow_ne_zero n hϖ_ne0))
          rw [← hs_val, hmul, hs_val]
          symm
          calc (aBp : K) * ((v⁻¹ : Bpˣ) : K) * (ϖ : K)⁻¹ ^ n * (((v : Bp) : K) * (ϖ : K) ^ n)
              = (aBp : K) * (((v : Bp) : K) * ((v⁻¹ : Bpˣ) : K)) * ((ϖ : K)⁻¹ * (ϖ : K)) ^ n := by
                rw [mul_pow]; ring
            _ = (aBp : K) := by rw [hv_inv, inv_mul_cancel₀ hϖ_ne0, one_pow, mul_one, mul_one]
        rw [hx_eq]
        exact mul_mem (mul_mem (hBp_le_Cm aBp.2) (hBp_le_Cm (v⁻¹ : Bpˣ).1.2))
          (pow_mem hϖ_inv_Cm n)
      exact hx_not_Cm hx_Cm

/-- **Dedekind overring N-1 transfer**: if `B₀ ↪ A` is a subring of a Noetherian domain `A` having
the same fraction field `K`, with `B₀` Noetherian, `ringKrullDim B₀ ≤ 1`, and `IsN1 B₀`, then
`IsN1 A`. -/
private theorem isN1_of_subring_isN1_same_fractionField_dim_le_one
    {B₀ A K : Type u} [CommRing B₀] [IsDomain B₀] [IsNoetherianRing B₀] [TauCeti.Ring.IsN1 B₀]
    (hdimB₀ : ringKrullDim B₀ ≤ 1)
    [CommRing A] [Field K]
    [Algebra B₀ A] [Algebra B₀ K] [Algebra A K] [IsScalarTower B₀ A K]
    [IsFractionRing B₀ K] [IsFractionRing A K] : TauCeti.Ring.IsN1 A := by
  classical
  let B : Subalgebra B₀ K := integralClosure B₀ K
  have hB_fin : Module.Finite B₀ B := TauCeti.Ring.IsN1.finite_integralClosure K
  have hB_noeth : IsNoetherianRing B := IsNoetherianRing.of_finite B₀ B
  have hB_frac : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  have hB_int : Algebra.IsIntegral B₀ B := Algebra.IsIntegral.of_finite B₀ B
  have hB_faith : FaithfulSMul B₀ B :=
    (faithfulSMul_iff_algebraMap_injective B₀ B).mpr fun a₁ a₂ h ↦
      IsFractionRing.injective B₀ K (congrArg Subtype.val h)
  have hB_dim : ringKrullDim B ≤ 1 := by
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := B₀) (S := B)]
    exact hdimB₀
  have hB_dimLE : Ring.DimensionLEOne B := by
    refine ⟨fun {p} hp0 hp_prime ↦ ?_⟩
    by_contra hnot_max
    obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hp_prime.ne_top
    have hpm_lt : p < m := lt_of_le_of_ne hpm (fun heq ↦ hnot_max (heq ▸ hm_max))
    have hbot_lt : (⊥ : Ideal B) < p := bot_lt_iff_ne_bot.mpr hp0
    let s : LTSeries (PrimeSpectrum B) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, hp_prime⟩, ⟨m, hm_max.isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact hbot_lt
          · exact hpm_lt }
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun t : LTSeries (PrimeSpectrum B) ↦ (t.length : ℕ∞)) s)
    exact absurd (h2.trans hB_dim) (by decide)
  have hB_dedekind : IsDedekindDomain B :=
    (isDedekindDomain_iff B K).mpr ⟨inferInstance, hB_noeth, hB_dimLE,
      fun {x} hx ↦ IsIntegrallyClosedIn.isIntegral_iff.mp hx⟩
  let C : Subalgebra A K := Algebra.adjoin A (B : Set K)
  have hC_fin : Module.Finite A C := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B₀) (M := B)
    let t : Finset K := s.image Subtype.val
    let M : Submodule A K := Submodule.span A (t : Set K)
    have hB_sub_M : (B : Set K) ⊆ (M : Set K) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : B) ∈ Submodule.span B₀ (s : Set B) := by
        rw [hs]; exact Submodule.mem_top
      exact Submodule.span_induction (p := fun (y : B) _ ↦ (y : K) ∈ M)
        (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
        (zero_mem M)
        (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
        (fun b y _ hy ↦ by
          have hsm : (b • y : B).1 = algebraMap B₀ A b • (y : K) := by
            rw [SetLike.val_smul, Algebra.smul_def, Algebra.smul_def,
              ← IsScalarTower.algebraMap_apply B₀ A K]
          rw [hsm]
          exact M.smul_mem _ hy)
        hmem
    have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M) ?_ ?_ ?_ ?_ hx
      · intro x hx y hy
        obtain ⟨bx, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        refine Submodule.span_induction (p := fun y _ ↦ (bx : K) * y ∈ M) ?_ ?_ ?_ ?_ hy
        · intro y hy
          obtain ⟨by_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact hB_sub_M (mul_mem bx.2 by_.2)
        · rw [mul_zero]; exact zero_mem M
        · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact add_mem h₁ h₂
        · intro a y _ hy'
          rw [Algebra.smul_def, ← mul_assoc, mul_comm (bx : K), mul_assoc, ← Algebra.smul_def]
          exact M.smul_mem a hy'
      · intro y _; rw [zero_mul]; exact zero_mem M
      · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact add_mem (h₁ y hy) (h₂ y hy)
      · intro a x _ hx' y hy
        rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
        exact M.smul_mem a (hx' y hy)
    have hC_sub_M : (C : Set K) ⊆ (M : Set K) := by
      intro x hx
      refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ M) ?_ ?_ ?_ ?_ hx
      · intro y hy; exact hB_sub_M hy
      · intro a
        have h1 : (1 : K) ∈ M := hB_sub_M (one_mem B)
        simpa [Algebra.smul_def] using M.smul_mem a h1
      · intro y₁ y₂ _ _ h₁ h₂; exact add_mem h₁ h₂
      · intro y₁ y₂ _ _ h₁ h₂; exact hM_mul y₁ h₁ y₂ h₂
    have hM_sub_C : (M : Set K) ⊆ (C : Set K) := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ ↦ x ∈ C) ?_ ?_ ?_ ?_ hx
      · intro y hy
        obtain ⟨by_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact Algebra.subset_adjoin by_.2
      · exact zero_mem C
      · intro y₁ y₂ _ _ h₁ h₂; exact add_mem h₁ h₂
      · intro a y _ hy; exact C.smul_mem hy a
    have hfg : (Subalgebra.toSubmodule C).FG := by
      refine ⟨t, le_antisymm ?_ ?_⟩
      · intro x hx; exact hM_sub_C hx
      · intro x hx; exact hC_sub_M hx
    exact Module.Finite.iff_fg.mpr hfg
  have hC_le_ic : C ≤ integralClosure A K := fun x hx ↦
    ((Algebra.IsIntegral.of_finite A C).isIntegral (⟨x, hx⟩ : C)).map
      (IsScalarTower.toAlgHom A C K)
  have hic_le_C : integralClosure A K ≤ C := fun x hx ↦ by
    let CB : Subalgebra B K :=
      { carrier := C
        mul_mem' := fun ha hb ↦ mul_mem ha hb
        one_mem' := one_mem C
        add_mem' := fun ha hb ↦ add_mem ha hb
        zero_mem' := zero_mem C
        algebraMap_mem' := fun b ↦ Algebra.subset_adjoin b.2 }
    have hx_CB : _root_.IsIntegral CB x := by
      obtain ⟨q, hq_monic, hq_eval⟩ := hx
      let φ : A →+* CB :=
        { toFun := fun a ↦ ⟨algebraMap A K a, C.algebraMap_mem a⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      refine ⟨q.map φ, hq_monic.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hq_eval
    exact mem_overring_of_isIntegral_of_isDedekindDomain CB hx_CB
  have hEq : integralClosure A K = C := le_antisymm hic_le_C hC_le_ic
  have : Module.Finite A (integralClosure A K) := hEq ▸ hC_fin
  exact TauCeti.Ring.IsN1.of_finite_integralClosure K

/-- Abstract transfer of N-1 across a ring hom `f : R →+* S` whose localization at `P = Q.comap f`
to `Q` is a ring isomorphism, when `R ⧸ P` is Noetherian N-1 of dimension ≤ 1. -/
private theorem isN1_quotient_of_ringEquiv_localRingHom
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime] (hPQ : P = Q.comap f)
    [IsNoetherianRing (R ⧸ P)] [TauCeti.Ring.IsN1 (R ⧸ P)]
    (hdimP : ringKrullDim (R ⧸ P) ≤ 1)
    (eLoc : Localization.AtPrime P ≃+* Localization.AtPrime Q)
    (heLoc : ∀ r : R, eLoc (algebraMap R (Localization.AtPrime P) r) =
      algebraMap S (Localization.AtPrime Q) (f r)) :
    TauCeti.Ring.IsN1 (S ⧸ Q) := by
  let φ : R ⧸ P →+* S ⧸ Q := Ideal.quotientMap Q f hPQ.le
  let _ : Algebra (R ⧸ P) (S ⧸ Q) := φ.toAlgebra
  let _ : Algebra (R ⧸ P) Q.ResidueField := ((algebraMap (S ⧸ Q) Q.ResidueField).comp φ).toAlgebra
  have : IsScalarTower (R ⧸ P) (S ⧸ Q) Q.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  let eRes : P.ResidueField ≃+* Q.ResidueField := IsLocalRing.ResidueField.mapEquiv eLoc
  let eResAlg : P.ResidueField ≃ₐ[R ⧸ P] Q.ResidueField :=
    { eRes with
      commutes' := fun b ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        change IsLocalRing.ResidueField.map
            (eLoc : Localization.AtPrime P →+* Localization.AtPrime Q)
            (algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P r)) =
          algebraMap (S ⧸ Q) Q.ResidueField (φ (Ideal.Quotient.mk P r))
        have hφ : φ (Ideal.Quotient.mk P r) = Ideal.Quotient.mk Q (f r) := Ideal.quotientMap_mk
        rw [hφ, Ideal.algebraMap_quotient_residueField_mk,
          Ideal.algebraMap_quotient_residueField_mk,
          IsScalarTower.algebraMap_apply R (Localization.AtPrime P) P.ResidueField,
          IsScalarTower.algebraMap_apply S (Localization.AtPrime Q) Q.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.ResidueField.map_residue, RingEquiv.coe_toRingHom, heLoc r] }
  have : IsFractionRing (R ⧸ P) Q.ResidueField :=
    IsFractionRing.of_algEquiv (R := R ⧸ P) (K := P.ResidueField) eResAlg
  exact isN1_of_subring_isN1_same_fractionField_dim_le_one (B₀ := R ⧸ P) (A := S ⧸ Q)
    (K := Q.ResidueField) hdimP

end CurveNagataAlgebra

/-! ### 2. The `HasN1Curves` Predicate and Blowup Stability -/

section HasN1CurvesSection

/-- A scheme `Y` satisfies `HasN1Curves Y` if every prime quotient of every stalk of `Y` of Krull
dimension at most `1` is an N-1 ring. -/
@[expose] def HasN1Curves (Y : Scheme.{u}) : Prop :=
  ∀ (y : Y) (p : Ideal (Y.presheaf.stalk y)),
    p.IsPrime → ringKrullDim (Y.presheaf.stalk y ⧸ p) ≤ 1 →
      TauCeti.Ring.IsN1 (Y.presheaf.stalk y ⧸ p)

/-- Every Nagata scheme satisfies `HasN1Curves`. -/
theorem HasN1Curves.of_isNagataScheme (Y : Scheme.{u}) [IsNagataScheme Y] : HasN1Curves Y := by
  intro y p hp _
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have : TauCeti.Ring.IsNagata Γ(Y, U) := IsNagataScheme.isNagata_of_isAffineOpen hU
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hyU⟩
  have : TauCeti.Ring.IsNagata (Y.presheaf.stalk y) :=
    TauCeti.Ring.IsNagata.of_isLocalization (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl _
  have : TauCeti.Ring.IsJapanese (Y.presheaf.stalk y ⧸ p) :=
    TauCeti.Ring.IsNagata.isJapanese_quotient p
  infer_instance

/-- If `f : X ⟶ Y` restricts to an isomorphism over an open `U ⊆ Y`, then `f.stalkMap x` is an
isomorphism for every `x ∈ f ⁻¹' U`. -/
private theorem isIso_stalkMap_of_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) [IsIso (f ∣_ U)] (x : X) (hx : f x ∈ U) : IsIso (f.stalkMap x) := by
  have hm : MorphismProperty.isomorphisms Scheme (f ∣_ U) := inferInstance
  rw [isomorphisms_eq_stalkwise] at hm
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp
    ((ConcreteCategory.isIso_iff_bijective _).mpr (hm.2 ⟨x, hx⟩))

/-- `HasN1Curves` transfers backward along any scheme isomorphism. -/
private theorem HasN1Curves.of_iso {Z Y : Scheme.{u}} (e : Z ⟶ Y) [IsIso e]
    (hN1 : HasN1Curves Y) : HasN1Curves Z := by
  intro z p hp hdim
  have hiso : IsIso (e.stalkMap z) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := e)).mp inferInstance).2 z
  let eSt : Y.presheaf.stalk (e z) ≃+* Z.presheaf.stalk z :=
    (asIso (e.stalkMap z)).commRingCatIsoToRingEquiv
  let pY : Ideal (Y.presheaf.stalk (e z)) := p.comap eSt.toRingHom
  have hpY : pY.IsPrime := p.comap_isPrime eSt.toRingHom
  have hmap : p = pY.map eSt.toRingHom :=
    (Ideal.map_comap_of_surjective eSt.toRingHom eSt.surjective p).symm
  let eQ : Y.presheaf.stalk (e z) ⧸ pY ≃+* Z.presheaf.stalk z ⧸ p :=
    Ideal.quotientEquiv pY p eSt hmap
  have hdimY : ringKrullDim (Y.presheaf.stalk (e z) ⧸ pY) ≤ 1 := by
    rwa [ringKrullDim_eq_of_ringEquiv eQ]
  have : TauCeti.Ring.IsN1 (Y.presheaf.stalk (e z) ⧸ pY) := hN1 (e z) pY hpY hdimY
  exact isN1_of_ringEquiv eQ

private lemma primeIdealOf_isoSpec_inv {W : Scheme.{u}} {U : W.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(W, U)) : hU.primeIdealOf (hU.isoSpec.inv q) = q := by
  change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q
  rw [Iso.inv_hom_id]
  rfl

private lemma stalkMap_germ_apply {W Y : Scheme.{u}} (g : W ⟶ Y) {V : Y.Opens} {U : W.Opens}
    (hUV : U ≤ g ⁻¹ᵁ V) (w : W) (hwU : w ∈ U) (hyV : g w ∈ V) (a : Γ(Y, V)) :
    (g.stalkMap w).hom ((Y.presheaf.germ V (g w) hyV).hom a) =
      (W.presheaf.germ U w hwU).hom ((g.appLE V U hUV).hom a) := by
  have h := congrArg (fun φ : Γ(Y, V) ⟶ W.presheaf.stalk w ↦ φ.hom a)
    (by
      rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE hUV) w hwU,
        ← g.germ_stalkMap V w hyV] : g.appLE V U hUV ≫ W.presheaf.germ U w hwU =
      Y.presheaf.germ V (g w) hyV ≫ g.stalkMap w)
  exact h.symm

/-- If `g.stalkMap z` is an isomorphism at the point `z` corresponding to a prime `p` of
`W.presheaf.stalk w`, then `Localization.localRingHom` from `p.comap (g.stalkMap w)` to `p` is
bijective. -/
private theorem bijective_localRingHom_stalkMap_of_isIso_stalkMap {W Y : Scheme.{u}} {g : W ⟶ Y}
    {V : Y.Opens} (hV : IsAffineOpen V) {U : W.Opens} (hU : IsAffineOpen U) (hUV : U ≤ g ⁻¹ᵁ V)
    {w : W} (hwU : w ∈ U) {P : Ideal (W.presheaf.stalk w)} [P.IsPrime]
    (hiso_η : IsIso (g.stalkMap (hU.isoSpec.inv ⟨P.comap (W.presheaf.germ U w hwU).hom,
      P.comap_isPrime _⟩).1)) :
    Function.Bijective
      (Localization.localRingHom (Ideal.comap (g.stalkMap w).hom P) P (g.stalkMap w).hom rfl) := by
  let hyV : g w ∈ V := hUV hwU
  let pw := hU.primeIdealOf ⟨w, hwU⟩
  let py := hV.primeIdealOf ⟨g w, hyV⟩
  let _ : Algebra Γ(W, U) (W.presheaf.stalk w) := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk (g w)) := Y.presheaf.algebra_section_stalk ⟨g w, hyV⟩
  have : IsLocalization.AtPrime (W.presheaf.stalk w) pw.asIdeal := hU.isLocalization_stalk ⟨w, hwU⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (g w)) py.asIdeal :=
    hV.isLocalization_stalk ⟨g w, hyV⟩
  let qB : Ideal Γ(W, U) := P.comap (algebraMap Γ(W, U) (W.presheaf.stalk w))
  let u : U := hU.isoSpec.inv ⟨qB, P.comap_isPrime _⟩
  let η : W := u.1
  have hu_prime : hU.primeIdealOf u = ⟨qB, P.comap_isPrime _⟩ := primeIdealOf_isoSpec_inv hU _
  let _ : Algebra Γ(W, U) (W.presheaf.stalk η) := W.presheaf.algebra_section_stalk u
  have : IsLocalization.AtPrime (W.presheaf.stalk η) qB := by
    have h := hU.isLocalization_stalk u
    rwa [hu_prime] at h
  let ψ := (g.appLE V U hUV).hom
  let PR : Ideal (Y.presheaf.stalk (g w)) := Ideal.comap (g.stalkMap w).hom P
  have : PR.IsPrime := P.comap_isPrime (g.stalkMap w).hom
  let vη : V := ⟨g η, hUV u.2⟩
  let qA := hV.primeIdealOf vη
  have hqA_eq : qA.asIdeal = qB.comap ψ := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV u.2
    exact (congrArg PrimeSpectrum.asIdeal h).symm.trans
      (by change Ideal.comap ψ (hU.primeIdealOf u).asIdeal = Ideal.comap ψ qB; rw [hu_prime])
  have hPR_comap : PR.comap (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w))) = qA.asIdeal := by
    ext a
    simp only [PR, qB, hqA_eq, Ideal.mem_comap]
    exact stalkMap_germ_apply g hUV w hwU hyV a ▸ Iff.rfl
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk (g η)) := Y.presheaf.algebra_section_stalk vη
  have : IsLocalization.AtPrime (Y.presheaf.stalk (g η)) qA.asIdeal := hV.isLocalization_stalk vη
  have : IsLocalization.AtPrime (Localization.AtPrime PR) qA.asIdeal := by
    change IsLocalization qA.asIdeal.primeCompl (Localization.AtPrime PR)
    have hpc : (PR.comap (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)))).primeCompl =
        qA.asIdeal.primeCompl :=
      Submonoid.ext fun x ↦ by simp [Ideal.mem_primeCompl_iff, hPR_comap]
    exact hpc ▸ IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      py.asIdeal.primeCompl (Localization.AtPrime PR) PR
  have : IsLocalization.AtPrime (Localization.AtPrime P) qB :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      pw.asIdeal.primeCompl (Localization.AtPrime P) P
  let eY := IsLocalization.algEquiv qA.asIdeal.primeCompl
    (Localization.AtPrime PR) (Y.presheaf.stalk (g η))
  let eW := IsLocalization.algEquiv qB.primeCompl (W.presheaf.stalk η) (Localization.AtPrime P)
  have heq : Localization.localRingHom PR P (g.stalkMap w).hom rfl =
      eW.toRingEquiv.toRingHom.comp ((g.stalkMap η).hom.comp eY.toRingEquiv.toRingHom) := by
    apply IsLocalization.ringHom_ext qA.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have h1 : eY.toRingEquiv (algebraMap Γ(Y, V) (Localization.AtPrime PR) a) =
        algebraMap Γ(Y, V) (Y.presheaf.stalk (g η)) a := eY.commutes a
    have hη_germ : (g.stalkMap η).hom (algebraMap Γ(Y, V) (Y.presheaf.stalk (g η)) a) =
        algebraMap Γ(W, U) (W.presheaf.stalk η) (ψ a) :=
      stalkMap_germ_apply g hUV η u.2 vη.2 a
    have h2 : eW.toRingEquiv (algebraMap Γ(W, U) (W.presheaf.stalk η) (ψ a)) =
        algebraMap Γ(W, U) (Localization.AtPrime P) (ψ a) := eW.commutes (ψ a)
    have hw_germ : (g.stalkMap w).hom (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)) a) =
        algebraMap Γ(W, U) (W.presheaf.stalk w) (ψ a) :=
      stalkMap_germ_apply g hUV w hwU hyV a
    rw [h1, hη_germ, h2]
    change Localization.localRingHom PR P (g.stalkMap w).hom rfl
      (algebraMap (Y.presheaf.stalk (g w)) (Localization.AtPrime PR)
        (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)) a)) = _
    rw [Localization.localRingHom_to_map, hw_germ]
    rfl
  rw [heq]
  have hbij_η : Function.Bijective (g.stalkMap η).hom :=
    ConcreteCategory.bijective_of_isIso (g.stalkMap η)
  exact eW.toRingEquiv.bijective.comp (hbij_η.comp eY.toRingEquiv.bijective)

/-- Blowing up an ideal sheaf supported at closed points of a Noetherian scheme of dimension at
most `2` with regular blowup preserves `HasN1Curves`. -/
theorem HasN1Curves.of_blowup_finite_closed
    {Xtilde : Scheme.{u}} [IsNoetherian Xtilde]
    (hdimX : topologicalKrullDim Xtilde ≤ 2) (hN1 : HasN1Curves Xtilde)
    (K : Xtilde.IdealSheafData)
    (hK_closed : ∀ s ∈ (K.support : Set Xtilde), IsClosed ({s} : Set Xtilde))
    [IsRegular K.blowup] : HasN1Curves K.blowup := by
  classical
  let π := K.blowupToBase
  have hπ_proj : IsProjective π := by
    simpa [π, Category.comp_id] using isProjective_blowupToBase_comp_of_isFinite (𝟙 Xtilde) K
  have : LocallyOfFiniteType π := inferInstance
  let Ucompl : Xtilde.Opens := ⟨(K.support : Set Xtilde)ᶜ, K.support.isClosed.isOpen_compl⟩
  have hπ_iso : IsIso (π ∣_ Ucompl) :=
    K.isIso_blowupToBase_restrict_of_disjoint_support disjoint_compl_left
  intro y p hp hdimA
  have hreg_y : IsRegularLocalRing (K.blowup.presheaf.stalk y) :=
    ‹IsRegular K.blowup›.isRegularLocalRing_stalk y
  -- Case 1: `p = ⊥`. Then the quotient is isomorphic to the regular (hence integrally closed)
  -- stalk `𝒪_{K.blowup, y}`.
  by_cases hp0 : p = ⊥
  · subst hp0
    have : IsIntegrallyClosed (K.blowup.presheaf.stalk y) := inferInstance
    exact isN1_of_ringEquiv (RingEquiv.quotientBot (K.blowup.presheaf.stalk y)).symm
  -- Case 2: `ringKrullDim (stalk y ⧸ p) ≤ 0` (the quotient is a field).
  by_cases hdim0 : ringKrullDim (K.blowup.presheaf.stalk y ⧸ p) ≤ 0
  · have : IsLocalRing (K.blowup.presheaf.stalk y ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    exact isN1_of_isLocalRing_dim_le_zero hdim0
  -- Case 3: `π y ∉ K.support`. Then `π.stalkMap y` is an isomorphism, so `hN1 (π y)` applies.
  by_cases hyK : π y ∉ (K.support : Set Xtilde)
  · have hiso_y : IsIso (π.stalkMap y) :=
      isIso_stalkMap_of_morphismRestrict π Ucompl y hyK
    let eSt : Xtilde.presheaf.stalk (π y) ≃+* K.blowup.presheaf.stalk y :=
      (asIso (π.stalkMap y)).commRingCatIsoToRingEquiv
    let pX : Ideal (Xtilde.presheaf.stalk (π y)) := p.comap eSt.toRingHom
    have hpX : pX.IsPrime := p.comap_isPrime eSt.toRingHom
    have hmap : p = pX.map eSt.toRingHom :=
      (Ideal.map_comap_of_surjective eSt.toRingHom eSt.surjective p).symm
    let eQ : Xtilde.presheaf.stalk (π y) ⧸ pX ≃+* K.blowup.presheaf.stalk y ⧸ p :=
      Ideal.quotientEquiv pX p eSt hmap
    have hdimX' : ringKrullDim (Xtilde.presheaf.stalk (π y) ⧸ pX) ≤ 1 := by
      rwa [ringKrullDim_eq_of_ringEquiv eQ]
    have : TauCeti.Ring.IsN1 (Xtilde.presheaf.stalk (π y) ⧸ pX) := hN1 (π y) pX hpX hdimX'
    exact isN1_of_ringEquiv eQ
  -- Case 4: `p ≠ ⊥`, `dim(stalk y ⧸ p) = 1`, and `π y ∈ K.support`.
  push Not at hyK
  obtain ⟨V, hV, hπyV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π y))
  obtain ⟨U, hU, hyU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ π ⁻¹ᵁ V from hπyV)
  let R := Γ(Xtilde, V)
  let S := Γ(K.blowup, U)
  let _ : Algebra S (K.blowup.presheaf.stalk y) := K.blowup.presheaf.algebra_section_stalk ⟨y, hyU⟩
  let Q : Ideal S := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  have : IsLocalization.AtPrime (K.blowup.presheaf.stalk y) Q := hU.isLocalization_stalk ⟨y, hyU⟩
  let q : Ideal S := p.comap (K.blowup.presheaf.germ U y hyU).hom
  have hq_prime : q.IsPrime := p.comap_isPrime _
  let u : U := hU.isoSpec.inv ⟨q, hq_prime⟩
  let z : K.blowup := u.1
  have hu_prime : hU.primeIdealOf u = ⟨q, hq_prime⟩ := primeIdealOf_isoSpec_inv hU _
  have hπzV : π z ∈ V := hUV u.2
  let ψ : R →+* S := (π.appLE V U hUV).hom
  let P : Ideal R := (hV.primeIdealOf ⟨π z, hπzV⟩).asIdeal
  have hP_eq : P = q.comap ψ := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV u.2
    exact (congrArg PrimeSpectrum.asIdeal h).symm.trans
      (by change Ideal.comap ψ (hU.primeIdealOf u).asIdeal = Ideal.comap ψ q; rw [hu_prime])
  -- Subcase 4a: `π z ∈ K.support`. Then `{π z}` is closed, so `R ⧸ P` is a field and `S ⧸ q`
  -- is a finite-type `(R ⧸ P)`-algebra, hence Nagata.
  by_cases hzK : π z ∈ (K.support : Set Xtilde)
  · have hP_max : P.IsMaximal := by
      have hcl_V : IsClosed ({(⟨π z, hπzV⟩ : V)} : Set V) := by
        have heq : ({(⟨π z, hπzV⟩ : V)} : Set V) = Subtype.val ⁻¹' {π z} := by
          ext w; exact Subtype.ext_iff
        rw [heq]
        exact (hK_closed (π z) hzK).preimage continuous_subtype_val
      have hcl_spec : IsClosed ({hV.primeIdealOf ⟨π z, hπzV⟩} : Set (Spec Γ(Xtilde, V))) :=
        Set.image_singleton ▸ hV.isoSpec.hom.homeomorph.isClosedMap _ hcl_V
      exact (hV.primeIdealOf ⟨π z, hπzV⟩).isClosed_singleton_iff_isMaximal.mp hcl_spec
    let _ : Field (R ⧸ P) := Ideal.Quotient.field P
    have : TauCeti.Ring.IsUniversallyJapanese (R ⧸ P) := inferInstance
    let _ : Algebra R S := ψ.toAlgebra
    have hFT_RS : Algebra.FiniteType R S := π.finiteType_appLE hV hU hUV
    let φbar : R ⧸ P →+* S ⧸ q := Ideal.quotientMap q ψ hP_eq.le
    let _ : Algebra (R ⧸ P) (S ⧸ q) := φbar.toAlgebra
    have : IsScalarTower R (R ⧸ P) (S ⧸ q) := .of_algebraMap_eq fun r ↦ rfl
    have : Algebra.FiniteType R (S ⧸ q) :=
      Algebra.FiniteType.trans hFT_RS inferInstance
    have : Algebra.FiniteType (R ⧸ P) (S ⧸ q) :=
      Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ P) (S ⧸ q)
    have : TauCeti.Ring.IsNagata (S ⧸ q) :=
      TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType (R ⧸ P) (S ⧸ q)
    have : TauCeti.Ring.IsJapanese (S ⧸ q) := TauCeti.Ring.IsNagata.isJapanese (R := S ⧸ q)
    have hq_map : q.map (algebraMap S (K.blowup.presheaf.stalk y)) = p :=
      IsLocalization.map_under Q.primeCompl (K.blowup.presheaf.stalk y) p
    have : (q.map (algebraMap S (K.blowup.presheaf.stalk y))).IsPrime := by rwa [hq_map]
    have : TauCeti.Ring.IsJapanese
        (K.blowup.presheaf.stalk y ⧸ q.map (algebraMap S (K.blowup.presheaf.stalk y))) :=
      TauCeti.Ring.isJapanese_of_isLocalization
        (Algebra.algebraMapSubmonoid (S ⧸ q) Q.primeCompl) _
    have : TauCeti.Ring.IsJapanese (K.blowup.presheaf.stalk y ⧸ p) :=
      (Ideal.quotEquivOfEq hq_map).isJapanese
    infer_instance
  -- Subcase 4b: `π z ∉ K.support`. Then `π.stalkMap z` is an isomorphism, so the induced map
  -- `Localization.AtPrime P' → Localization.AtPrime p` is a ring isomorphism.
  · have hiso_z : IsIso (π.stalkMap z) :=
      isIso_stalkMap_of_morphismRestrict π Ucompl z hzK
    have hbij : Function.Bijective
        (Localization.localRingHom (p.comap (π.stalkMap y).hom) p (π.stalkMap y).hom rfl) :=
      bijective_localRingHom_stalkMap_of_isIso_stalkMap hV hU hUV hyU hiso_z
    let P' : Ideal (Xtilde.presheaf.stalk (π y)) := p.comap (π.stalkMap y).hom
    have hP'_prime : P'.IsPrime := p.comap_isPrime (π.stalkMap y).hom
    let eLoc : Localization.AtPrime P' ≃+* Localization.AtPrime p :=
      RingEquiv.ofBijective (Localization.localRingHom P' p (π.stalkMap y).hom rfl) hbij
    -- `Localization.AtPrime p` is a domain and not a field (since `⊥ < p` in the domain `stalk y`).
    have hLoc_p_dom : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime p)
        p.primeCompl_le_nonZeroDivisors
    have hLoc_p_not_field : ¬ IsField (Localization.AtPrime p) := by
      intro hf
      have hmax0 : maximalIdeal (Localization.AtPrime p) = ⊥ :=
        IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
      obtain ⟨t, htp, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
      have ht_mem : algebraMap (K.blowup.presheaf.stalk y) (Localization.AtPrime p) t ∈
          maximalIdeal (Localization.AtPrime p) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
        exact Ideal.mem_map_of_mem _ htp
      rw [hmax0, Ideal.mem_bot] at ht_mem
      exact ht0 (IsLocalization.injective (Localization.AtPrime p)
        p.primeCompl_le_nonZeroDivisors (by simpa using ht_mem))
    have hLoc_P'_dom : IsDomain (Localization.AtPrime P') := eLoc.injective.isDomain
    have hLoc_P'_not_field : ¬ IsField (Localization.AtPrime P') := fun hf ↦ by
      apply hLoc_p_not_field
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
      obtain ⟨w, hw⟩ := hf.mul_inv_cancel (show eLoc.symm x ≠ 0 from fun h0 ↦
        hx (by rw [← eLoc.apply_symm_apply x, h0, map_zero]))
      exact ⟨eLoc w, by
        rw [← eLoc.apply_symm_apply x, ← map_mul, hw, map_one]⟩
    -- Pull back `⊥ < maximalIdeal (Localization.AtPrime P')` to obtain `P₀' < P'`.
    let P₀' : Ideal (Xtilde.presheaf.stalk (π y)) :=
      (⊥ : Ideal (Localization.AtPrime P')).comap
        (algebraMap (Xtilde.presheaf.stalk (π y)) (Localization.AtPrime P'))
    have hP₀'_prime : P₀'.IsPrime := Ideal.comap_isPrime _ _
    have hP₀'_le : P₀' ≤ P' := by
      intro r hr
      have hmem : algebraMap (Xtilde.presheaf.stalk (π y)) (Localization.AtPrime P') r ∈
          maximalIdeal (Localization.AtPrime P') := by
        have h0 : algebraMap (Xtilde.presheaf.stalk (π y)) (Localization.AtPrime P') r = 0 := hr
        rw [h0]; exact zero_mem _
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P') P' r).mp hmem
    have hP₀'_lt : P₀' < P' := lt_of_le_of_ne hP₀'_le fun heq ↦ by
      apply hLoc_P'_not_field
      have hmap_bot : P'.map (algebraMap (Xtilde.presheaf.stalk (π y)) (Localization.AtPrime P')) =
          ⊥ := eq_bot_iff.mpr fun t ht ↦
        Ideal.map_comap_le (show t ∈ P₀'.map
          (algebraMap (Xtilde.presheaf.stalk (π y)) (Localization.AtPrime P')) from heq.symm ▸ ht)
      rw [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal P' (Localization.AtPrime P')]
      exact hmap_bot
    have hdim_stalkX : ringKrullDim (Xtilde.presheaf.stalk (π y)) ≤ 2 := by
      rw [ringKrullDim_stalk_eq_coheight]
      exact (TauCeti.coheight_le_topologicalKrullDim (π y)).trans hdimX
    have hdimB₀ : ringKrullDim (Xtilde.presheaf.stalk (π y) ⧸ P') ≤ 1 :=
      ringKrullDim_quotient_le_one_of_lt_of_dim_le_two hP₀'_lt hdim_stalkX
    have : TauCeti.Ring.IsN1 (Xtilde.presheaf.stalk (π y) ⧸ P') := hN1 (π y) P' hP'_prime hdimB₀
    exact isN1_quotient_of_ringEquiv_localRingHom (π.stalkMap y).hom P' p rfl hdimB₀ eLoc
      (fun r ↦ Localization.localRingHom_to_map P' p (π.stalkMap y).hom rfl r)

/-- Every point-blowup tower over a regular Noetherian surface preserves `HasN1Curves`. -/
theorem HasN1Curves.of_isPointBlowupTower {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y]
    [IsNoetherian Y] (hdim : topologicalKrullDim Y ≤ 2) (hN1 : HasN1Curves Y)
    {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) : HasN1Curves Z := by
  have aux : ∀ {m : ℕ} {A B : Scheme.{u}} {h : A ⟶ B},
      IsPointBlowupTower m h → IsRegular B → IsNoetherian B →
      topologicalKrullDim B ≤ 2 → HasN1Curves B → HasN1Curves A := by
    intro m A B h hh
    induction hh with
    | zero f =>
      intro _ _ _ hN1B
      exact HasN1Curves.of_iso f hN1B
    | @succ n A B _ hdim' y hy g _ ih =>
      intro _ hnoethB _ hN1B
      let hyc := isClosed_singleton_of_coheight_eq_two hdim' hy
      let I := pointIdeal B y hyc
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim' hy
      have hproj : IsProjective I.blowupToBase := by
        simpa [Category.comp_id] using isProjective_blowupToBase_comp_of_isFinite (𝟙 B) I
      have hnoeth_bl : IsNoetherian I.blowup := isNoetherian_of_finiteType I.blowupToBase
      have hK_closed : ∀ s ∈ (I.support : Set B), IsClosed ({s} : Set B) := by
        intro s hs
        rw [support_pointIdeal B y hyc] at hs
        rwa [Set.mem_singleton_iff.mp hs]
      have hN1_bl : HasN1Curves I.blowup :=
        HasN1Curves.of_blowup_finite_closed hdim' hN1B I hK_closed
      exact ih hreg_bl hnoeth_bl hdim_bl hN1_bl
  exact aux hf inferInstance inferInstance hdim hN1

end HasN1CurvesSection

/-! ### 3. Projectivity, Products, Supports, and Exceptional Loci of Blowup Towers -/

section AssemblyHelpers

/-- A point-blowup tower composed with a single blowup and a finite morphism is projective. -/
private theorem isProjective_pointBlowupTower_comp_blowup_comp_finite
    {X Xtilde W : Scheme.{u}} [IsNoetherian X] [IsNoetherian Xtilde]
    (ν : Xtilde ⟶ X) [IsFinite ν] (K : Xtilde.IdealSheafData)
    {n : ℕ} {t : W ⟶ K.blowup} (ht : IsPointBlowupTower n t) :
    IsProjective (t ≫ K.blowupToBase ≫ ν) := by
  have hK_proj : IsProjective K.blowupToBase := by
    simpa [Category.comp_id] using isProjective_blowupToBase_comp_of_isFinite (𝟙 Xtilde) K
  have : IsNoetherian K.blowup := isNoetherian_of_finiteType K.blowupToBase
  obtain ⟨C, e₁, he₁⟩ := ht.exists_single_blowup_iso
  obtain ⟨L, e₂, he₂, -⟩ := exists_blowup_collapse K C
  have hL_proj : IsProjective (L.blowupToBase ≫ ν) :=
    isProjective_blowupToBase_comp_of_isFinite ν L
  have hfac : (e₁ ≪≫ e₂).hom ≫ (L.blowupToBase ≫ ν) = t ≫ K.blowupToBase ≫ ν := by
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc e₂.hom, he₂, Category.assoc,
      ← Category.assoc e₁.hom, he₁]
  rw [← hfac]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProjective (e₁ ≪≫ e₂).hom
    (L.blowupToBase ≫ ν)).mpr hL_proj

/-- Pullback of a finite product of ideal sheaves equals the finite product of pullbacks. -/
private theorem comap_finset_prod {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.comap_mul, ih]

/-- Support of a finite product of ideal sheaves equals the union of their supports. -/
private theorem support_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) :
    ((∏ j ∈ s, I j).support : Set X) = ⋃ j ∈ s, (I j).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      ih, Finset.set_biUnion_insert]

/-- Complement of the support of a finite product of ideal sheaves equals the intersection of the
complements of their supports. -/
private theorem support_compl_finset_prod {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    (I : ι → X.IdealSheafData) :
    ((∏ j, I j).support.compl : Set X) = ⋂ j, ((I j).support.compl : Set X) := by
  ext x
  simp only [TopologicalSpace.Closeds.coe_compl, Set.mem_compl_iff, Set.mem_iInter,
    support_finset_prod, Set.mem_iUnion, Finset.mem_univ, not_exists, forall_const]

/-- An integral morphism does not increase topological Krull dimension. -/
private theorem topologicalKrullDim_le_of_isIntegralHom {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIntegralHom f] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hfyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let V : Y.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage f
  let _ : Algebra Γ(X, U) Γ(Y, V) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) Γ(Y, V) := ⟨f.isIntegral_app U hU'⟩
  let yV : (V : Scheme.{u}) := ⟨y, hfyU⟩
  have h1 : (Order.coheight y : WithBot ℕ∞) ≤ topologicalKrullDim (V : Scheme.{u}) := by
    have hc : Order.coheight (V.ι yV) = Order.coheight yV := coheight_eq_of_isOpenImmersion V.ι
    rw [Scheme.Opens.ι_apply] at hc
    exact hc ▸ TauCeti.coheight_le_topologicalKrullDim yV
  have h2 : topologicalKrullDim (V : Scheme.{u}) = ringKrullDim Γ(Y, V) :=
    hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have h3 : ringKrullDim Γ(X, U) = topologicalKrullDim (U : Scheme.{u}) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
      hU'.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  exact h1.trans (h2.le.trans (TauCeti.ringKrullDim_le_of_isIntegral.trans
    (h3.le.trans (Scheme.Opens.ι U).isOpenEmbedding.isInducing.topologicalKrullDim_le)))

/-- A finite product of ideal sheaves with dense open support complements has dense open support
complement. -/
private theorem dense_support_compl_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (hI : ∀ j ∈ s, Dense ((I j).support.compl : Set X)) :
    Dense ((∏ j ∈ s, I j).support.compl : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : Dense ((I a).support.compl : Set X) := hI a (Finset.mem_insert_self a s)
    have h2 : Dense ((∏ j ∈ s, I j).support.compl : Set X) :=
      ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj)
    have heq : (((I a * ∏ j ∈ s, I j).support.compl) : Set X) =
        ((I a).support.compl : Set X) ∩ ((∏ j ∈ s, I j).support.compl : Set X) := by
      ext x
      simp [Scheme.IdealSheafData.support_mul]
    rw [heq]
    exact h1.inter_of_isOpen_left h2 (I a).support.compl.isOpen

/-- Pulling back an ideal sheaf with dense support complement along a birational morphism preserves
density of the support complement. -/
private theorem dense_support_compl_comap_of_isBirational {Y X : Scheme.{u}} (f : Y ⟶ X)
    [hf : IsBirational f] {I : X.IdealSheafData} (hI : Dense (I.support.compl : Set X)) :
    Dense ((I.comap f).support.compl : Set Y) := by
  have heq : ((I.comap f).support.compl : Set Y) = f ⁻¹' (I.support.compl : Set X) := by
    ext y; simp [Scheme.IdealSheafData.support_comap]
  rw [heq]
  exact hf.dense_preimage hI

/-- Every factor of an effective Cartier finite product of ideal sheaves is effective Cartier. -/
private theorem isEffectiveCartier_of_finset_prod {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    {I : ι → X.IdealSheafData} (h : (∏ j, I j).IsEffectiveCartier) (j : ι) :
    (I j).IsEffectiveCartier := by
  classical
  have hfac : ∏ k, I k = I j * ∏ k ∈ Finset.univ.erase j, I k :=
    (Finset.mul_prod_erase Finset.univ I (Finset.mem_univ j)).symm
  exact Scheme.IdealSheafData.isEffectiveCartier_of_mul_left (hfac ▸ h)

/-- An effective Cartier divisor has dense open support complement. -/
private theorem dense_support_compl_of_isEffectiveCartier {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) : Dense (D.support.compl : Set X) := by
  refine dense_iff_inter_open.mpr fun W hW ⟨x, hxW⟩ ↦ ?_
  obtain ⟨U, hUW, hxU, a, ha, hUa⟩ := hD.exists_eq_span_singleton_le ⟨W, hW⟩ hxW
  have hU : IsAffineOpen U.1 := U.2
  have hnt : Nontrivial Γ(X, U) := RingHom.domain_nontrivial (X.presheaf.germ U.1 x hxU).hom
  have hnot_nil : a ∉ nilradical Γ(X, U) := fun ⟨n, hn⟩ ↦ by
    have hn0 : a ^ n = 0 := hn
    exact zero_ne_one ((ha.pow n) (by
      simp only [smul_eq_mul, hn0, zero_mul] : a ^ n • (0 : Γ(X, U)) = a ^ n • 1))
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot_nil
  push Not at hnot_nil
  obtain ⟨p, hp, hap⟩ := hnot_nil
  let q : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
  refine ⟨hU.fromSpec q, hUW (hU.range_fromSpec.le ⟨q, rfl⟩), fun hmem ↦ hap ?_⟩
  have hmem' : q ∈ PrimeSpectrum.zeroLocus (D.ideal U : Set Γ(X, U)) :=
    (Set.ext_iff.mp (D.fromSpec_preimage_support hU) q).mp hmem
  rwa [PrimeSpectrum.mem_zeroLocus, hUa, SetLike.coe_subset_coe,
    Ideal.span_singleton_le_iff_mem] at hmem'

/-- Pulling back an ideal sheaf to an open contained in the complement of its support yields `⊤`. -/
private theorem comap_eq_top_of_subset_support_compl {X : Scheme.{u}} {I : X.IdealSheafData}
    {U : X.Opens} (hU : (U : Set X) ⊆ (I.support.compl : Set X)) : I.comap U.ι = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext u
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    TopologicalSpace.Closeds.coe_bot, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact hU u.2

/-- If `f` is an isomorphism, then `(g ≫ f).exceptionalLocus = g.exceptionalLocus`. -/
private theorem exceptionalLocus_comp_of_isIso_right {Z Y X : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    [IsIso f] : (g ≫ f).exceptionalLocus = g.exceptionalLocus := by
  have hf_max : f.maxIsoOpen = ⊤ := f.maxIsoOpen_eq_top_iff.mpr inferInstance
  ext z
  simp only [Scheme.Hom.mem_exceptionalLocus_iff]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let W : X.Opens := (g ≫ f).maxIsoOpen
    have hcompW : IsIso ((g ≫ f) ∣_ W) := (g ≫ f).isIso_morphismRestrict_maxIsoOpen
    have : IsIso (f ∣_ W) := f.le_maxIsoOpen_iff.mp (hf_max ▸ le_top)
    have : IsIso (g ∣_ f ⁻¹ᵁ W ≫ f ∣_ W) := by rwa [morphismRestrict_comp] at hcompW
    have hgW : IsIso (g ∣_ f ⁻¹ᵁ W) := IsIso.of_isIso_comp_right (g ∣_ f ⁻¹ᵁ W) (f ∣_ W)
    exact (g.le_maxIsoOpen_iff.mpr hgW) h
  · let V : X.Opens := (inv f) ⁻¹ᵁ g.maxIsoOpen
    have hpreV : f ⁻¹ᵁ V = g.maxIsoOpen := by
      ext y
      change (inv f) (f y) ∈ g.maxIsoOpen ↔ y ∈ g.maxIsoOpen
      have hy : (inv f) (f y) = y := congrArg (fun k : Y ⟶ Y ↦ k y) (IsIso.hom_inv_id f)
      rw [hy]
    have hgV : IsIso (g ∣_ f ⁻¹ᵁ V) := hpreV ▸ g.isIso_morphismRestrict_maxIsoOpen
    have hfV : IsIso (f ∣_ V) := f.le_maxIsoOpen_iff.mp (hf_max ▸ le_top)
    have hcompV : IsIso ((g ≫ f) ∣_ V) := by
      rw [morphismRestrict_comp]; exact IsIso.comp_isIso' hgV hfV
    have hfz : f (g z) ∈ V := by
      change (inv f) (f (g z)) ∈ g.maxIsoOpen
      have hy : (inv f) (f (g z)) = g z :=
        congrArg (fun k : Y ⟶ Y ↦ k (g z)) (IsIso.hom_inv_id f)
      rw [hy]
      exact h
    exact (g ≫ f).le_maxIsoOpen_iff.mpr hcompV hfz

/-- Exceptional locus of `g ≫ π` where `π` is a point blowup on a regular surface and `g` is
surjective equals `g ⁻¹' π.exceptionalLocus ∪ g.exceptionalLocus`. -/
private theorem exceptionalLocus_comp_pointBlowup_surj {Y Z : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2)
    (g : Z ⟶ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowup)
    (hg : Function.Surjective g) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let π := (pointIdeal Y y hyc).blowupToBase
    (g ≫ π).exceptionalLocus = g ⁻¹' π.exceptionalLocus ∪ g.exceptionalLocus := by
  intro hyc π
  let I := pointIdeal Y y hyc
  let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
    rw [support_pointIdeal]; exact disjoint_compl_left
  have hiso_π : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hπ_exc : π.exceptionalLocus = π ⁻¹' {y} := by
    rw [exceptionalLocus_pointBlowupToBase hdim hy, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, support_pointIdeal]
  have hy_not_max : y ∉ (g ≫ π).maxIsoOpen := by
    intro hmem
    have hiso_max : IsIso ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) :=
      (g ≫ π).isIso_morphismRestrict_maxIsoOpen
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_ne_pointBlowupToBase_eq hdim hy
    obtain ⟨z₁, hz₁⟩ := hg w₁
    obtain ⟨z₂, hz₂⟩ := hg w₂
    have hne_z : z₁ ≠ z₂ := fun h ↦ hne (by rw [← hz₁, ← hz₂, h])
    have hinj : Function.Injective ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (@asIso _ _ _ _ _ hiso_max))).injective
    let u₁ : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme :=
      ⟨z₁, by change π (g z₁) ∈ (g ≫ π).maxIsoOpen; rw [hz₁, hw₁]; exact hmem⟩
    let u₂ : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme :=
      ⟨z₂, by change π (g z₂) ∈ (g ≫ π).maxIsoOpen; rw [hz₂, hw₂]; exact hmem⟩
    have hval (u : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme) :
        (((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u).1 = π (g u.1) :=
      congrArg (fun h : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme ⟶ Y ↦ h u)
        (morphismRestrict_ι (g ≫ π) (g ≫ π).maxIsoOpen)
    have heq : ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u₁ = ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u₂ :=
      Subtype.ext ((hval u₁).trans
        ((show π (g z₁) = π (g z₂) by rw [hz₁, hw₁, hz₂, hw₂]).trans (hval u₂).symm))
    exact hne_z (congrArg Subtype.val (hinj heq))
  let eπ := @asIso _ _ _ _ (π ∣_ Ucompl) hiso_π
  have heπ_inv : ∀ (w : (π ⁻¹ᵁ Ucompl).toScheme) (u : Ucompl.toScheme),
      u.1 = π w.1 → eπ.inv u = w := fun w u hwu ↦ by
    have hfac : ((π ∣_ Ucompl) w).1 = π w.1 :=
      congrArg (fun h : (π ⁻¹ᵁ Ucompl).toScheme ⟶ Y ↦ h w) (morphismRestrict_ι π Ucompl)
    have heq_u : (π ∣_ Ucompl) w = u := Subtype.ext (hfac.trans hwu.symm)
    rw [← heq_u]
    exact congrArg (fun h : (π ⁻¹ᵁ Ucompl).toScheme ⟶ (π ⁻¹ᵁ Ucompl).toScheme ↦ h w) eπ.hom_inv_id
  ext z
  simp only [Set.mem_union, Set.mem_preimage, hπ_exc, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hgy : π (g z) = y
    · exact Or.inl hgy
    · refine Or.inr ?_
      rw [Scheme.Hom.mem_exceptionalLocus_iff] at hz ⊢
      intro hgz
      let W₀ : Ucompl.toScheme.Opens := (eπ.inv ≫ (π ⁻¹ᵁ Ucompl).ι) ⁻¹ᵁ g.maxIsoOpen
      let W : Y.Opens := ⟨Ucompl.ι '' (W₀ : Set Ucompl.toScheme),
        Ucompl.ι.isOpenEmbedding.isOpenMap _ W₀.isOpen⟩
      have hWU : W ≤ Ucompl := by rintro _ ⟨u, -, rfl⟩; exact u.2
      have hπW : IsIso (π ∣_ W) :=
        IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) hiso_π hWU
      have hpreW : π ⁻¹ᵁ W ≤ g.maxIsoOpen := by
        intro w hw
        obtain ⟨u, huW₀, huw⟩ := hw
        have hwU : w ∈ π ⁻¹ᵁ Ucompl := hWU ⟨u, huW₀, huw⟩
        change (π ⁻¹ᵁ Ucompl).ι (eπ.inv u) ∈ g.maxIsoOpen at huW₀
        rwa [heπ_inv ⟨w, hwU⟩ u huw] at huW₀
      have hgW : IsIso (g ∣_ π ⁻¹ᵁ W) :=
        IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
          g.isIso_morphismRestrict_maxIsoOpen hpreW
      have hcompW : IsIso ((g ≫ π) ∣_ W) := by
        rw [morphismRestrict_comp]; exact IsIso.comp_isIso' hgW hπW
      have hmemW : π (g z) ∈ W := by
        refine ⟨⟨π (g z), hgy⟩, ?_, rfl⟩
        change (π ⁻¹ᵁ Ucompl).ι (eπ.inv ⟨π (g z), hgy⟩) ∈ g.maxIsoOpen
        rw [heπ_inv ⟨g z, hgy⟩ ⟨π (g z), hgy⟩ rfl]
        exact hgz
      exact hz (((g ≫ π).le_maxIsoOpen_iff.mpr hcompW) hmemW)
  · rintro (hgy | hgz)
    · rw [Scheme.Hom.mem_exceptionalLocus_iff]
      intro hmem
      change π (g z) ∈ (g ≫ π).maxIsoOpen at hmem
      rw [hgy] at hmem
      exact hy_not_max hmem
    · by_cases hgy : π (g z) = y
      · rw [Scheme.Hom.mem_exceptionalLocus_iff]
        intro hmem
        change π (g z) ∈ (g ≫ π).maxIsoOpen at hmem
        rw [hgy] at hmem
        exact hy_not_max hmem
      · rw [Scheme.Hom.mem_exceptionalLocus_iff] at hgz ⊢
        intro hmem
        let V : Y.Opens := (g ≫ π).maxIsoOpen ⊓ Ucompl
        have hV₁ : IsIso ((g ≫ π) ∣_ V) :=
          IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
            (g ≫ π).isIso_morphismRestrict_maxIsoOpen inf_le_left
        have hV₂ : IsIso (π ∣_ V) :=
          IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
            hiso_π inf_le_right
        rw [morphismRestrict_comp] at hV₁
        have : IsIso (g ∣_ π ⁻¹ᵁ V ≫ π ∣_ V) := hV₁
        have : IsIso (π ∣_ V) := hV₂
        have hgV : IsIso (g ∣_ π ⁻¹ᵁ V) := IsIso.of_isIso_comp_right (g ∣_ π ⁻¹ᵁ V) (π ∣_ V)
        exact hgz ((g.le_maxIsoOpen_iff.mpr hgV) ⟨hmem, hgy⟩)

/-- Exact composition law for exceptional loci when composing a surjective morphism on top of a
point-blowup tower on a regular surface. -/
private theorem exceptionalLocus_comp_of_isPointBlowupTower {n : ℕ} {Z₁ Y : Scheme.{u}}
    {h₁ : Z₁ ⟶ Y} (hh₁ : IsPointBlowupTower n h₁) {Z : Scheme.{u}} (h₂ : Z ⟶ Z₁)
    (hh₂_surj : Function.Surjective h₂) :
    (h₂ ≫ h₁).exceptionalLocus = h₂ ⁻¹' h₁.exceptionalLocus ∪ h₂.exceptionalLocus := by
  induction hh₁ generalizing Z with
  | zero f =>
    have hf_exc : f.exceptionalLocus = ∅ := by
      rw [f.exceptionalLocus_eq_preimage_compl, f.maxIsoOpen_eq_top_iff.mpr inferInstance]
      simp
    rw [exceptionalLocus_comp_of_isIso_right h₂ f, hf_exc, Set.preimage_empty, Set.empty_union]
  | succ hdim y hy g hg ih =>
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let π := (pointIdeal _ y hyc).blowupToBase
    rw [← Category.assoc,
      exceptionalLocus_comp_pointBlowup_surj hdim hy (h₂ ≫ g) (hg.surjective.comp hh₂_surj),
      ih h₂ hh₂_surj, exceptionalLocus_comp_pointBlowup_surj hdim hy g hg.surjective]
    ext z
    simp only [Set.mem_union, Set.mem_preimage, Scheme.Hom.comp_apply]
    tauto

end AssemblyHelpers

/-! ### 4. Main Assembly: Lipman's Surface Log Resolution Theorem -/

section MainAssembly

/-- **Lipman's Projective Strong Resolution and Simultaneous Log Resolution for Excellent
Surfaces (Oracle Assembly)**: given the local complete-normal-surface desingularization oracle,
the regular-surface principalization oracle, and the regular-surface RNC oracle, every reduced
separated Noetherian excellent scheme `X` of Krull dimension at most `2` and finite family of
ideal sheaves `I : Fin q → X.IdealSheafData` with dense open support complements admit a
projective strong resolution `f : Y ⟶ X` with RNC exceptional divisor `E_Y` and a further
projective morphism `h : Z ⟶ Y` such that `g = h ≫ f : Z ⟶ X` simultaneously principalizes every
`I j` with RNC total transform `((∏ j, (I j).comap g) * E_Z).radical`, RNC exceptional divisor
`E_Z`, and restricts to an isomorphism over every open contained in
`X.regularLocus ∩ ⋂ j, (I j).support.compl`. -/
theorem lipman_surface_logResolution_of_oracles
    (X : Scheme.{u}) [IsReduced X] [X.IsSeparated] [IsNoetherian X] [IsExcellentScheme X]
    (hdim : topologicalKrullDim X ≤ 2) {q : ℕ}
    (I : Fin q → X.IdealSheafData) (hI : ∀ j, Dense ((I j).support.compl : Set X))
    (hloc : LocalCompleteNormalSurfaceBlowupOracle.{u})
    (hprinc : ∀ (Y : Scheme.{u}) [IsRegular Y] [IsNoetherian Y],
      topologicalKrullDim Y ≤ 2 → ∀ (J : Y.IdealSheafData), Dense (J.support.compl : Set Y) →
        ∃ (n : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
          IsPointBlowupTower n h ∧ (J.comap h).IsEffectiveCartier ∧
          (∀ U : Y.Opens, (J.comap U.ι).IsEffectiveCartier → IsIso (h ∣_ U)))
    (hrnc : ∀ (Y : Scheme.{u}) [IsRegular Y] [IsNoetherian Y] [IsJ2Scheme Y],
      topologicalKrullDim Y ≤ 2 → HasN1Curves Y →
      ∀ (D : Y.IdealSheafData), Dense (D.support.compl : Set Y) →
        ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
          IsPointBlowupTower n f ∧
          (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
            (E.support : Set Z) = f ⁻¹' (D.support : Set Y) ∪ f.exceptionalLocus) ∧
          (∀ U : Y.Opens, (D.comap U.ι).IsRegularNormalCrossings → IsIso (f ∣_ U))) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (E_Y : Y.IdealSheafData)
      (Z : Scheme.{u}) (h : Z ⟶ Y) (g : Z ⟶ X) (E_Z : Z.IdealSheafData),
      IsStrongResolution f ∧ IsProjective f ∧ E_Y.IsRegularNormalCrossings ∧
        (E_Y.support : Set Y) = f.exceptionalLocus ∧
        IsProjective h ∧ h ≫ f = g ∧ IsProjective g ∧ IsDesingularization g ∧
        IsPrincipalization (∏ j, I j) g ∧
        (∀ j, ((I j).comap g).IsEffectiveCartier) ∧
        (∀ j, ((I j).comap g).radical.IsRegularNormalCrossings) ∧
        E_Z.IsRegularNormalCrossings ∧ (E_Z.support : Set Z) = g.exceptionalLocus ∧
        ((∏ j, (I j).comap g) * E_Z).radical.IsRegularNormalCrossings ∧
        (∀ U : X.Opens,
          (U : Set X) ⊆ X.regularLocus ∩ ⋂ j, ((I j).support.compl : Set X) → IsIso (g ∣_ U)) := by
  -- Step 1: `X` is Nagata by `ExcellentNagata`, so `SurfaceComponents` gives a strong resolution
  -- `f₀ = K.blowupToBase ≫ ν : Y₀ ⟶ X` via a finite morphism `ν` and a closed-point blowup `K`.
  have : IsNagataScheme X := isNagataScheme_of_isExcellentScheme_dim_le_two X hdim
  obtain ⟨Xtilde, ν, K, hν_fin, hXt_noeth, _, hXt_nag, _, _, hK_closed, hdimY₀, hf₀_sr, hf₀_proj⟩ :=
    exists_finite_modification_blowup_strongResolution X hdim hloc
  let Y₀ := K.blowup
  let f₀ : Y₀ ⟶ X := K.blowupToBase ≫ ν
  have hdimXt : topologicalKrullDim Xtilde ≤ 2 :=
    (topologicalKrullDim_le_of_isIntegralHom ν).trans hdim
  have hN1Xt : HasN1Curves Xtilde := HasN1Curves.of_isNagataScheme Xtilde
  have hregY₀ : IsRegular Y₀ := hf₀_sr.isRegular_source
  have hK_proj : IsProjective K.blowupToBase := by
    simpa [Category.comp_id] using isProjective_blowupToBase_comp_of_isFinite (𝟙 Xtilde) K
  have hnoethY₀ : IsNoetherian Y₀ := isNoetherian_of_finiteType K.blowupToBase
  have : IsJ2Scheme Y₀ := IsJ2Scheme.of_locallyOfFiniteType f₀
  have hN1Y₀ : HasN1Curves Y₀ := HasN1Curves.of_blowup_finite_closed hdimXt hN1Xt K hK_closed
  have hopen_reg : IsOpen X.regularLocus := IsExcellentScheme.isOpen_regularLocus X
  -- Step 2: Apply `hrnc` to the exceptional locus `D₀` of `f₀` to obtain `(Y, f, E_Y)`.
  let D₀ : Y₀.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨f₀.exceptionalLocus, f₀.isClosed_exceptionalLocus⟩
  have hD₀_supp : (D₀.support : Set Y₀) = f₀.exceptionalLocus := by
    simp [D₀, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hD₀_dense : Dense (D₀.support.compl : Set Y₀) := by
    have heq : (D₀.support.compl : Set Y₀) = f₀ ⁻¹' (f₀.maxIsoOpen : Set X) := by
      ext y
      simp only [TopologicalSpace.Closeds.coe_compl, Set.mem_compl_iff, hD₀_supp,
        f₀.exceptionalLocus_eq_preimage_compl, Set.mem_preimage, not_not]
    rw [heq]
    have hf₀_bir : IsBirational f₀ := inferInstance
    exact hf₀_bir.dense_preimage (IsBirational.dense_maxIsoOpen f₀)
  obtain ⟨n₀, Y, p, hp_tower, ⟨E_Y, hEY_rnc, hEY_supp⟩, hp_iso⟩ :=
    hrnc Y₀ hdimY₀ hN1Y₀ D₀ hD₀_dense
  let f : Y ⟶ X := p ≫ f₀
  have ⟨hregY, hdimY⟩ := hp_tower.isRegular_and_dim hdimY₀
  have hp_mod : IsModification p := hp_tower.isModification
  have hp_proj : IsProjective p := hp_tower.isProjective_of_isNoetherian
  have hnoethY : IsNoetherian Y := isNoetherian_of_finiteType p
  have : IsJ2Scheme Y := IsJ2Scheme.of_locallyOfFiniteType p
  have hp_desing : IsDesingularization p :=
    (isDesingularization_iff p).mpr ⟨hp_mod, hregY⟩
  have hf_proj : IsProjective f :=
    isProjective_pointBlowupTower_comp_blowup_comp_finite ν K hp_tower
  have hf_sr : IsStrongResolution f := by
    refine (isStrongResolution_iff f).mpr ⟨?_, fun U hU ↦ ?_⟩
    · have : IsModification f := IsModification.comp p f₀
      exact (isDesingularization_iff f).mpr ⟨inferInstance, hregY⟩
    · have hf₀U : IsIso (f₀ ∣_ U) := hf₀_sr.isIso_morphismRestrict_of_subset_regularLocus U hU
      let V : Y₀.Opens := f₀ ⁻¹ᵁ U
      have hV_sub : (V : Set Y₀) ⊆ (D₀.support.compl : Set Y₀) := by
        intro y hy
        change y ∉ (D₀.support : Set Y₀)
        rw [hD₀_supp, f₀.mem_exceptionalLocus_iff, not_not]
        exact (IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f₀ hU) hy
      have hD₀V : D₀.comap V.ι = ⊤ := comap_eq_top_of_subset_support_compl hV_sub
      have hpV : IsIso (p ∣_ V) := hp_iso V (hD₀V ▸
        Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular V.toScheme)
      change IsIso ((p ≫ f₀) ∣_ U)
      rw [morphismRestrict_comp]
      exact IsIso.comp_isIso' hpV hf₀U
  have hEY_exc : (E_Y.support : Set Y) = f.exceptionalLocus := by
    rw [hEY_supp, hD₀_supp, ← IsStrongResolution.exceptionalLocus_comp f₀ p hopen_reg]
  have hN1Y : HasN1Curves Y := HasN1Curves.of_isPointBlowupTower hdimY₀ hN1Y₀ hp_tower
  -- Step 3: Principalize `J_Y = ∏ j, (I j).comap f` on `Y` via `hprinc`.
  let J_Y : Y.IdealSheafData := ∏ j, (I j).comap f
  have hJY_eq : J_Y = (∏ j, I j).comap f := (comap_finset_prod f Finset.univ I).symm
  have hJY_dense : Dense (J_Y.support.compl : Set Y) :=
    dense_support_compl_finset_prod Finset.univ (fun j ↦ (I j).comap f)
      fun j _ ↦ dense_support_compl_comap_of_isBirational f (hI j)
  obtain ⟨n₁, Z₁, h₁, hh₁_tower, hJY_cart, hh₁_iso⟩ := hprinc Y hdimY J_Y hJY_dense
  have ⟨hregZ₁, hdimZ₁⟩ := hh₁_tower.isRegular_and_dim hdimY
  have hh₁_proj : IsProjective h₁ := hh₁_tower.isProjective_of_isNoetherian
  have hnoethZ₁ : IsNoetherian Z₁ := isNoetherian_of_finiteType h₁
  have : IsJ2Scheme Z₁ := IsJ2Scheme.of_locallyOfFiniteType h₁
  have hN1Z₁ : HasN1Curves Z₁ := HasN1Curves.of_isPointBlowupTower hdimY hN1Y hh₁_tower
  -- Step 4: Form `D₁ = (J_Y.comap h₁) * E₁` on `Z₁` and resolve to RNC via `hrnc`.
  obtain ⟨E₁, hE₁_rnc, hE₁_supp⟩ :=
    hh₁_tower.exists_isRegularNormalCrossings_preimage_union_exceptional hdimY hEY_rnc
  let D₁ : Z₁.IdealSheafData := (J_Y.comap h₁) * E₁
  have hD₁_dense : Dense (D₁.support.compl : Set Z₁) := by
    have h1 : Dense ((J_Y.comap h₁).support.compl : Set Z₁) :=
      dense_support_compl_of_isEffectiveCartier hJY_cart
    have h2 : Dense (E₁.support.compl : Set Z₁) :=
      dense_support_compl_of_isEffectiveCartier hE₁_rnc.isEffectiveCartier
    have heq : (D₁.support.compl : Set Z₁) =
        ((J_Y.comap h₁).support.compl : Set Z₁) ∩ (E₁.support.compl : Set Z₁) := by
      ext z; simp [D₁, Scheme.IdealSheafData.support_mul]
    rw [heq]
    exact h1.inter_of_isOpen_left h2 (J_Y.comap h₁).support.compl.isOpen
  obtain ⟨n₂, Z, h₂, hh₂_tower, ⟨B, hB_rnc, hB_supp⟩, hh₂_iso⟩ :=
    hrnc Z₁ hdimZ₁ hN1Z₁ D₁ hD₁_dense
  -- Step 5: Assemble `h = h₂ ≫ h₁`, `g = h ≫ f`, and `E_Z`, and verify all 15 conjuncts.
  let h : Z ⟶ Y := h₂ ≫ h₁
  let g : Z ⟶ X := h ≫ f
  have hh_tower : IsPointBlowupTower (n₂ + n₁) h := hh₂_tower.comp hh₁_tower
  have ⟨hregZ, _⟩ := hh_tower.isRegular_and_dim hdimY
  have hh_mod : IsModification h := hh_tower.isModification
  have hh_proj : IsProjective h := hh_tower.isProjective_of_isNoetherian
  have hh_desing : IsDesingularization h := (isDesingularization_iff h).mpr ⟨hh_mod, hregZ⟩
  have hg_proj : IsProjective g := by
    have hcomp : g = (h ≫ p) ≫ K.blowupToBase ≫ ν := by simp [g, f, f₀, Category.assoc]
    rw [hcomp]
    exact isProjective_pointBlowupTower_comp_blowup_comp_finite ν K (hh_tower.comp hp_tower)
  have hg_desing : IsDesingularization g := by
    have : IsModification g := IsModification.comp h f
    exact (isDesingularization_iff g).mpr ⟨inferInstance, hregZ⟩
  obtain ⟨E_Z, hEZ_rnc, hEZ_supp⟩ :=
    hh_tower.exists_isRegularNormalCrossings_preimage_union_exceptional hdimY hEY_rnc
  have hEZ_exc : (E_Z.support : Set Z) = g.exceptionalLocus := by
    rw [hEZ_supp, hEY_exc, ← IsStrongResolution.exceptionalLocus_comp f h hopen_reg]
  have hprod_cart : ((∏ j, I j).comap g).IsEffectiveCartier := by
    have heq : (∏ j, I j).comap g = (J_Y.comap h₁).comap h₂ := by
      rw [hJY_eq, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    rw [heq]
    have : IsModification h₂ := hh₂_tower.isModification
    exact Scheme.IdealSheafData.isEffectiveCartier_comap_of_isBirational hJY_cart h₂
  have hI_cart : ∀ j, ((I j).comap g).IsEffectiveCartier := fun j ↦
    isEffectiveCartier_of_finset_prod (comap_finset_prod g Finset.univ I ▸ hprod_cart) j
  -- Show `((∏ j, (I j).comap g) * E_Z).radical = B`, hence RNC.
  have hprod_EZ_supp : (((∏ j, (I j).comap g) * E_Z).support : Set Z) = (B.support : Set Z) := by
    have hprod_eq : (∏ j, (I j).comap g) = (J_Y.comap h₁).comap h₂ := by
      rw [← comap_finset_prod g Finset.univ I, hJY_eq,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    have hh_exc : h.exceptionalLocus = h₂ ⁻¹' h₁.exceptionalLocus ∪ h₂.exceptionalLocus :=
      exceptionalLocus_comp_of_isPointBlowupTower hh₁_tower h₂ hh₂_tower.surjective
    rw [hB_supp, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, hprod_eq,
      Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hEZ_supp, hh_exc]
    simp only [D₁, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      hE₁_supp, Set.preimage_union, Set.union_assoc]
    rfl
  have hprod_EZ_rad_eq : ((∏ j, (I j).comap g) * E_Z).radical = B := by
    have hBrad : B.radical = B :=
      B.isReduced_subscheme_iff_radical_eq.mp hB_rnc.isReduced_subscheme
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← hBrad,
      ← Scheme.IdealSheafData.vanishingIdeal_support]
    congr 1
    exact TopologicalSpace.Closeds.ext hprod_EZ_supp
  have hprod_EZ_rnc : ((∏ j, (I j).comap g) * E_Z).radical.IsRegularNormalCrossings :=
    hprod_EZ_rad_eq ▸ hB_rnc
  have hI_rad_rnc : ∀ j, ((I j).comap g).radical.IsRegularNormalCrossings := fun j ↦ by
    have hle_prod : ∏ k, (I k).comap g ≤ (I j).comap g := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (I k).comap g) (Finset.mem_univ j)]
      intro U
      exact Ideal.mul_le_left
    have hle_mul : (∏ k, (I k).comap g) * E_Z ≤ (I j).comap g :=
      fun U ↦ (Ideal.mul_le_left).trans (hle_prod U)
    have hle : ((∏ k, (I k).comap g) * E_Z).radical ≤ ((I j).comap g).radical :=
      fun U ↦ Ideal.radical_mono (hle_mul U)
    exact hprod_EZ_rnc.radical_of_isEffectiveCartier_of_le_radical (hI_cart j) hle
  -- Final conjunct: `g` is an isomorphism over every open in
  -- `X.regularLocus ∩ ⋂ j, (I j).supportᶜ`.
  have hg_iso : ∀ U : X.Opens,
      (U : Set X) ⊆ X.regularLocus ∩ ⋂ j, ((I j).support.compl : Set X) → IsIso (g ∣_ U) := by
    intro U hU
    have hU_reg : (U : Set X) ⊆ X.regularLocus := hU.trans Set.inter_subset_left
    have hU_I : (U : Set X) ⊆ ⋂ j, ((I j).support.compl : Set X) := hU.trans Set.inter_subset_right
    have hfU : IsIso (f ∣_ U) := hf_sr.isIso_morphismRestrict_of_subset_regularLocus U hU_reg
    let V : Y.Opens := f ⁻¹ᵁ U
    have hV_sub : (V : Set Y) ⊆ (J_Y.support.compl : Set Y) := by
      intro y hy
      change y ∉ (J_Y.support : Set Y)
      rw [hJY_eq, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        Set.mem_preimage]
      have hfy : f y ∈ ((∏ j, I j).support.compl : Set X) := by
        rw [support_compl_finset_prod]
        exact hU_I hy
      exact hfy
    have hJY_V : J_Y.comap V.ι = ⊤ := comap_eq_top_of_subset_support_compl hV_sub
    have hh₁V : IsIso (h₁ ∣_ V) :=
      hh₁_iso V (hJY_V ▸ Scheme.IdealSheafData.isEffectiveCartier_top _)
    let W : Z₁.Opens := h₁ ⁻¹ᵁ V
    have hW_sub : (W : Set Z₁) ⊆ (D₁.support.compl : Set Z₁) := by
      intro z₁ hz₁
      change z₁ ∉ (D₁.support : Set Z₁)
      simp only [D₁, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
        Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        hE₁_supp, hEY_exc, Set.mem_union, Set.mem_preimage, not_or]
      refine ⟨hV_sub hz₁, ?_, ?_⟩
      · rw [f.mem_exceptionalLocus_iff, not_not]
        exact (IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f hU_reg) hz₁
      · rw [h₁.mem_exceptionalLocus_iff, not_not]
        exact (h₁.le_maxIsoOpen_iff.mpr hh₁V) hz₁
    have hD₁_W : D₁.comap W.ι = ⊤ := comap_eq_top_of_subset_support_compl hW_sub
    have hh₂W : IsIso (h₂ ∣_ W) := hh₂_iso W (hD₁_W ▸
      Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular W.toScheme)
    change IsIso (((h₂ ≫ h₁) ≫ f) ∣_ U)
    rw [morphismRestrict_comp, morphismRestrict_comp]
    exact IsIso.comp_isIso' (IsIso.comp_isIso' hh₂W hh₁V) hfU
  have hg_princ : IsPrincipalization (∏ j, I j) g :=
    (isPrincipalization_iff (∏ j, I j) g).mpr ⟨hg_desing, hprod_cart, fun U hU ↦
      hg_iso U (by rwa [← support_compl_finset_prod, TopologicalSpace.Closeds.coe_compl])⟩
  exact ⟨Y, f, E_Y, Z, h, g, E_Z, hf_sr, hf_proj, hEY_rnc, hEY_exc, hh_proj, rfl, hg_proj,
    hg_desing, hg_princ, hI_cart, hI_rad_rnc, hEZ_rnc, hEZ_exc, hprod_EZ_rnc, hg_iso⟩

end MainAssembly

end AlgebraicGeometry
