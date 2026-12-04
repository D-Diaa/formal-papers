module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.Depth.Basic

import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.FinitisticDimension.NilpotentLift
import PaperLib.RingTheory.FinitisticDimension.RegularShift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Flat Finitistic Dimension and Local Depth Supremum of Commutative Noetherian Rings

This module develops the local depth supremum dichotomy and the Auslander–Buchsbaum /
Chouinard–Foxby flat finitistic dimension theorems for commutative Noetherian rings:

1. **Local depth supremum dichotomy**: for a Noetherian local ring `T` of Krull dimension `e ≥ 1`,
   there exists a non-maximal prime `q < maximalIdeal T` with `depth T_q ≥ e - 1`. Consequently,
   `⨆ p : PrimeSpectrum T, depth T_p` equals `dim T` if `T` is Cohen–Macaulay and `dim T - 1`
   otherwise.
2. **Auslander–Buchsbaum / Chouinard–Foxby flat finitistic dimension theorem**: for any `M`
   of finite flat dimension over a Noetherian ring `T`,
   `flatDimension T M ≤ ⨆ p : PrimeSpectrum T, depth T_p`. Combined with localization and
   regular sequence quotients, this yields exact formulas for the big flat finitistic dimension of
   both local and general Noetherian rings.
3. **Non-vacuity witnesses**: explicit evaluations for `ℚ` and `ZMod 4`.

(The projective finitistic dimension equality `FPD(T) = ringKrullDim T`, combining Bass's lower
bound and Gruson–Raynaud's upper bound, is established in
`PaperLib.RingTheory.FinitisticDimension.RaynaudGruson`.)

## Main declarations

* `IsLocalRing.exists_prime_lt_maximalIdeal_depth_ge`: existence of a non-maximal prime with local
  depth at least `dim T - 1`.
* `IsLocalRing.iSup_depth_localization_eq`: exact local depth supremum dichotomy.
* `Module.flatDimension_le_iSup_depth_localization`: Auslander–Buchsbaum / Chouinard–Foxby upper
  bound for modules of finite flat dimension over a Noetherian ring.
* `Module.exists_flatDimension_eq_depth_localization`: realization of `depth T_p` as a finite flat
  dimension over a Noetherian ring.
* `Ring.finitisticFlatDimension_eq_iSup_depth`, `Ring.finitisticFlatDimension_eq_of_isLocalRing`:
  exact formulas for the big flat finitistic dimension of Noetherian rings (`\eqref{classical}`
  flat part and `\eqref{local-classical}`).
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Abelian IsLocalRing RingTheory.Sequence Pointwise

/-! ### 1. Local depth supremum dichotomy -/

section LocalDepthDichotomy

/-- A Noetherian local ring has finite nonnegative Krull dimension `e : ℕ`. -/
private lemma exists_ringKrullDim_eq_natCast (T : Type u) [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] : ∃ e : ℕ, ringKrullDim T = e := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton T))
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp fun htop ↦
    ringKrullDim_ne_top (R := T) (hd.symm.trans (congrArg WithBot.some htop))
  exact ⟨e, hd.symm.trans (congrArg WithBot.some he.symm)⟩

/-- Over a Noetherian local ring `T` of Krull dimension `e ≥ 1`, there exists an element
`x ∈ maximalIdeal T` avoiding every non-maximal associated prime and minimal prime of `T`. -/
private lemma exists_mem_maximalIdeal_notMem_associated_and_minimal (T : Type u) [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] (hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim T) :
    ∃ x ∈ maximalIdeal T,
      (∀ p ∈ associatedPrimes T T, p ≠ maximalIdeal T → x ∉ p) ∧
      (∀ p ∈ minimalPrimes T, x ∉ p) := by
  let S : Set (Ideal T) :=
    (associatedPrimes T T \ {maximalIdeal T}) ∪ (minimalPrimes T \ {maximalIdeal T})
  have hSfin : S.Finite :=
    ((associatedPrimes.finite T T).sdiff).union ((minimalPrimes.finite_of_isNoetherianRing T).sdiff)
  have hSprime : ∀ p ∈ S, p.IsPrime := fun p hp ↦
    hp.elim (fun h ↦ h.1.isPrime) (fun h ↦ h.1.1.1)
  have hnot_sub : ¬ (maximalIdeal T : Set T) ⊆ ⋃ p ∈ S, (p : Set T) := fun hsub ↦ by
    obtain ⟨p, hp, hle⟩ :=
      (Ideal.subset_union_prime_finite hSfin (f := id) 0 0 fun p hp _ _ ↦ hSprime p hp).mp hsub
    exact (hp.elim (fun h ↦ h.2) (fun h ↦ h.2))
      ((maximalIdeal.isMaximal T).eq_of_le (hSprime p hp).ne_top hle).symm
  obtain ⟨x, hxm, hxS⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hxS
  refine ⟨x, hxm, fun p hp hne ↦ hxS p (Or.inl ⟨hp, hne⟩), fun p hp hxp ↦ ?_⟩
  by_cases hne : p = maximalIdeal T
  · subst hne
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      Ideal.height_eq_zero_iff.mpr hp] at hdim
    exact absurd hdim (by decide)
  · exact hxS p (Or.inr ⟨hp, hne⟩) hxp

/-- Over a Noetherian local ring `T` of Krull dimension `e ≥ 1`, there exists a **non-maximal**
prime `q < maximalIdeal T` whose localization `Localization.AtPrime q` has depth at least
`e - 1`. -/
theorem IsLocalRing.exists_prime_lt_maximalIdeal_depth_ge (T : Type u) [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] {e : ℕ} (he : 1 ≤ e) (hdim : ringKrullDim T = e) :
    ∃ (q : Ideal T) (_ : q.IsPrime), q < maximalIdeal T ∧
      ((e - 1 : ℕ) : ℕ∞) ≤
        IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) := by
  induction e generalizing T with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ maximalIdeal T)
      have hqp : q.IsPrime := hq.1.1
      refine ⟨q, hqp, lt_of_le_of_ne hqm fun heq ↦ ?_, by simp⟩
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← heq,
        Ideal.height_eq_zero_iff.mpr hq] at hdim
      exact absurd hdim (by decide)
    | succ m =>
      obtain ⟨x, hxm, hass, hmin⟩ := exists_mem_maximalIdeal_notMem_associated_and_minimal T
        (by rw [hdim]; exact_mod_cast (by omega : 1 ≤ m + 2))
      let I : Ideal T := Ideal.span {x}
      let T' := T ⧸ I
      have hI_le : I ≤ maximalIdeal T := (Ideal.span_singleton_le_iff_mem _).mpr hxm
      have : Nontrivial T' := Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hI_le)
      have : IsLocalRing T' :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      have hdimT' : ringKrullDim T' = ((m + 1 : ℕ) : WithBot ℕ∞) := by
        have hjac : x ∈ (⊥ : Ideal T).jacobson :=
          IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal T) hxm
        open TauCeti in
        have hstep :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
            hmin (by rwa [Ideal.jacobson_bot] at hjac)
        rw [hdim] at hstep
        exact ENat.WithBot.add_one_cancel.mp (by simpa [Nat.cast_succ] using hstep)
      obtain ⟨q', hq'p, hq'lt, hq'depth⟩ := ih T' (by omega) hdimT'
      let q : Ideal T := q'.comap (Ideal.Quotient.mk I)
      have hqp : q.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) q'
      have hxq : x ∈ q := by
        change Ideal.Quotient.mk I x ∈ q'
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self x)]
        exact q'.zero_mem
      have hqlt : q < maximalIdeal T := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hqp.ne_top)
        fun hqm ↦ hq'lt.ne <| by
          have : IsLocalHom (Ideal.Quotient.mk I) :=
            IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
          refine (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q').symm.trans ?_
          change Ideal.map (Ideal.Quotient.mk I) q = maximalIdeal T'
          rw [hqm]; refine le_antisymm
            (Ideal.map_le_iff_le_comap.mpr (by rw [IsLocalRing.maximalIdeal_comap])) fun y hy ↦ ?_
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact Ideal.mem_map_of_mem _ (IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk I) ▸ hy)
      let Tq := Localization.AtPrime q
      have hxreg : IsSMulRegular Tq (algebraMap T Tq x) :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors <| by_contra fun hzd ↦ by
          have hmem : algebraMap T Tq x ∈ (nonZeroDivisors Tq : Set Tq)ᶜ := hzd
          rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors Tq] at hmem
          obtain ⟨P, hPass, hxP⟩ := Set.mem_iUnion₂.mp hmem
          open Module.associatedPrimes in
          have hP' :=
            comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
              q.primeCompl (Algebra.linearMap T Tq) P hPass (IsNoetherian.noetherian _)
          have hPle : P.comap (algebraMap T Tq) ≤ q := fun r hr ↦ by_contra fun hrq ↦
            hPass.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hr
              (IsLocalization.map_units Tq (⟨r, hrq⟩ : q.primeCompl)))
          exact hass _ hP' (fun heq ↦ hqlt.not_ge (heq ▸ hPle)) hxP
      let Tq' := Localization.AtPrime q'
      let φ : Tq →+* Tq' := IsLocalization.lift (M := q.primeCompl)
        (g := (algebraMap T' Tq').comp (Ideal.Quotient.mk I)) fun ⟨s, hs⟩ ↦
          IsLocalization.map_units Tq' (⟨Ideal.Quotient.mk I s, hs⟩ : q'.primeCompl)
      have hφ_eq (t : T) : φ (algebraMap T Tq t) = algebraMap T' Tq' (Ideal.Quotient.mk I t) :=
        IsLocalization.lift_eq _ t
      have hφ_surj : Function.Surjective φ := fun z ↦ by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q'.primeCompl z
        obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
        refine ⟨IsLocalization.mk' Tq a₀ (⟨b₀, hb⟩ : q.primeCompl),
          (IsLocalization.map_units Tq' (⟨_, hb⟩ : q'.primeCompl)).mul_left_cancel ?_⟩
        rw [← hφ_eq b₀, ← map_mul,
          IsLocalization.mk'_spec' Tq a₀ (⟨b₀, hb⟩ : q.primeCompl), hφ_eq a₀, hφ_eq b₀]
        exact (IsLocalization.mk'_spec' Tq' _ (⟨_, hb⟩ : q'.primeCompl)).symm
      have hφ_ker : RingHom.ker φ = Ideal.span {algebraMap T Tq x} := le_antisymm (fun z hz ↦ by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
        have h0 : φ (algebraMap T Tq a) = 0 := by
          rw [← IsLocalization.mk'_spec' Tq a ⟨b, hb⟩, map_mul, hz, mul_zero]
        obtain ⟨⟨c, hc⟩, hc0⟩ :=
          (IsLocalization.map_eq_zero_iff q'.primeCompl Tq' _).mp (hφ_eq a ▸ h0)
        obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hc0' : Ideal.Quotient.mk I (c₀ * a) = 0 := by rw [map_mul]; exact hc0
        obtain ⟨d, hd⟩ :=
          Ideal.mem_span_singleton'.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hc0')
        have hbc : b * c₀ ∈ q.primeCompl := q.primeCompl.mul_mem hb hc
        refine Ideal.mem_span_singleton'.mpr ⟨IsLocalization.mk' Tq d ⟨b * c₀, hbc⟩,
          (IsLocalization.map_units Tq ⟨b * c₀, hbc⟩).mul_left_cancel ?_⟩
        calc algebraMap T Tq (b * c₀) *
                (IsLocalization.mk' Tq d ⟨b * c₀, hbc⟩ * algebraMap T Tq x)
            = (algebraMap T Tq (b * c₀) * IsLocalization.mk' Tq d ⟨b * c₀, hbc⟩) *
                algebraMap T Tq x := by ring
          _ = algebraMap T Tq (c₀ * a) := by
                rw [IsLocalization.mk'_spec' Tq d ⟨b * c₀, hbc⟩, ← map_mul, hd]
          _ = algebraMap T Tq c₀ * (algebraMap T Tq b * IsLocalization.mk' Tq a ⟨b, hb⟩) := by
                rw [IsLocalization.mk'_spec' Tq a ⟨b, hb⟩, map_mul]
          _ = algebraMap T Tq (b * c₀) * IsLocalization.mk' Tq a ⟨b, hb⟩ := by
                rw [map_mul]; ring)
        (by rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hφ_eq x,
              (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self x), map_zero])
      let eRing : (Tq ⧸ Ideal.span {algebraMap T Tq x}) ≃+* Tq' :=
        (Ideal.quotientEquivAlgOfEq Tq hφ_ker.symm).toRingEquiv.trans
          (RingHom.quotientKerEquivOfSurjective hφ_surj)
      have : Nontrivial (Tq ⧸ Ideal.span {algebraMap T Tq x}) := eRing.symm.injective.nontrivial
      have : IsLocalRing (Tq ⧸ Ideal.span {algebraMap T Tq x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      have hdepth_quot :
          IsLocalRing.depth (ModuleCat.of Tq (QuotSMulTop (algebraMap T Tq x) Tq)) =
            IsLocalRing.depth (ModuleCat.of Tq' Tq') := by
        let eMod : QuotSMulTop (algebraMap T Tq x) Tq ≃ₗ[Tq]
            (Tq ⧸ Ideal.span {algebraMap T Tq x}) :=
          Submodule.quotEquivOfEq _ _ (by simp [← Submodule.ideal_span_singleton_smul])
        rw [IsLocalRing.depth_eq_of_linearEquiv eMod,
          IsLocalRing.depth_eq_depth_of_surjective
            (T := Tq ⧸ Ideal.span {algebraMap T Tq x}) Ideal.Quotient.mk_surjective]
        exact eRing.depth_self_eq
      refine ⟨q, hqp, hqlt, ?_⟩
      rw [← IsLocalRing.depth_quotSMulTop_succ_eq_depth hxreg
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff Tq q x).mpr hxq), hdepth_quot]
      simpa [show m + 2 - 1 = m + 1 by omega] using add_le_add_left hq'depth 1

/-- **Local depth supremum dichotomy**: for any Noetherian local ring `T`,
`⨆ p : PrimeSpectrum T, depth T_p` equals `ringKrullDim T` if `T` is Cohen–Macaulay, and
equals `dim T - 1` (i.e., `((ringKrullDim T).unbotD 0 - 1 : ℕ∞)`) otherwise. -/
theorem IsLocalRing.iSup_depth_localization_eq (T : Type u) [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] :
    (⨆ (p : PrimeSpectrum T),
      (IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
          WithBot ℕ∞)) =
      @ite _ (Module.IsCohenMacaulay T T) (Classical.dec _) (ringKrullDim T)
        (((ringKrullDim T).unbotD 0 - 1 : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast T
  have hle_ht (p : Ideal T) [p.IsPrime] :
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :
        WithBot ℕ∞) ≤ p.height := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
      ← Module.supportDim_self_eq_ringKrullDim]
    exact IsLocalRing.depth_le_supportDim
  have hmax_depth : IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime (maximalIdeal T))
        (Localization.AtPrime (maximalIdeal T))) = IsLocalRing.depth (ModuleCat.of T T) := by
    refine (IsLocalization.atUnits T (maximalIdeal T).primeCompl
      fun x hx ↦ ?_).toRingEquiv.depth_self_eq.symm
    rw [IsUnit.mem_submonoid_iff]
    simpa only [Ideal.mem_primeCompl_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      not_not] using hx
  split_ifs with hCM
  · refine le_antisymm (iSup_le fun p ↦ (hle_ht p.asIdeal).trans
      p.asIdeal.height_le_ringKrullDim_of_isPrime) ?_
    have h1 := le_iSup (fun p : PrimeSpectrum T ↦ (IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
        WithBot ℕ∞)) ⟨maximalIdeal T, (maximalIdeal.isMaximal T).isPrime⟩
    rwa [hmax_depth, hCM.depth_eq, Module.supportDim_self_eq_ringKrullDim] at h1
  · have he1 : 1 ≤ e := by_contra fun h0 ↦ by
      have he0 : e = 0 := by omega
      subst he0
      have : Ring.KrullDimLE 0 T := Ring.krullDimLE_iff.mpr (by simpa using he.le)
      exact hCM (Module.isCohenMacaulay_of_krullDimLE_zero (R := T) (M := T))
    have hsub1 :
        (((ringKrullDim T).unbotD 0 - 1 : ℕ∞) : WithBot ℕ∞) = ((e - 1 : ℕ) : WithBot ℕ∞) := by
      rw [he]
      change (((((e : ℕ∞) : WithBot ℕ∞).unbotD 0 - 1 : ℕ∞) : WithBot ℕ∞)) = _
      rw [WithBot.unbotD_coe]; norm_cast
    rw [hsub1]
    refine le_antisymm (iSup_le fun ⟨p, hp⟩ ↦ ?_) ?_
    · by_cases hpm : p = maximalIdeal T
      · subst hpm; rw [hmax_depth]
        have hle :
            (IsLocalRing.depth (ModuleCat.of T T) : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) := by
          rw [← he, ← Module.supportDim_self_eq_ringKrullDim]; exact depth_le_supportDim
        have hlt : IsLocalRing.depth (ModuleCat.of T T) < e := WithBot.coe_lt_coe.mp <|
          lt_of_le_of_ne hle fun heq ↦ hCM ((Module.isCohenMacaulay_iff_depth_eq).mpr
            (by rw [Module.supportDim_self_eq_ringKrullDim, he]; exact heq))
        obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        rw [← hd] at hlt ⊢
        have hdlt : d < e := by exact_mod_cast hlt
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : d ≤ e - 1))
      · have hht_lt : p.height < e := by
          have := Ideal.height_strict_mono_of_isPrime
            (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hpm)
          rwa [WithBot.coe_injective
            ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := T)).trans he)] at this
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hht_lt)
        have h1 := hle_ht p; rw [← hk] at hht_lt h1
        have hklt : k < e := by exact_mod_cast hht_lt
        exact h1.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : k ≤ e - 1)))
    · obtain ⟨q, hqp, _, hqdepth⟩ := IsLocalRing.exists_prime_lt_maximalIdeal_depth_ge T he1 he
      exact (WithBot.coe_le_coe.mpr hqdepth).trans (le_iSup (fun p : PrimeSpectrum T ↦
        (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal)) : WithBot ℕ∞)) ⟨q, hqp⟩)

end LocalDepthDichotomy


/-! ### 2. Auslander–Buchsbaum / Chouinard–Foxby flat finitistic dimension theorem -/

section FlatFinitistic

open Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings

/-- Prepending a free cover `0 → K → F → M → 0` to a projective resolution of `K` shifts
`Tor` in the second variable: `Tor_{k+2}(X, M) = 0 ↔ Tor_{k+1}(X, K) = 0`. -/
private lemma isZero_Tor_succ_succ_iff_ker {A : Type u} [CommRing A]
    (X M : ModuleCat.{u} A) (k : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (k + 2)).obj X).obj M) ↔
      IsZero (((Tor (ModuleCat.{u} A) (k + 1)).obj X).obj
        (ModuleCat.of A (LinearMap.ker (Finsupp.linearCombination A (_root_.id : M → M))))) := by
  let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
  let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
  let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker p.hom)
  have hp : Function.Surjective p.hom :=
    Finsupp.linearCombination_surjective A Function.surjective_id
  let i : K ⟶ F := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
  have hi : Function.Injective i.hom := Submodule.injective_subtype _
  have hip : Function.Exact i.hom p.hom := LinearMap.exact_subtype_ker_map p.hom
  let Q := CategoryTheory.projectiveResolution K
  let q : Q.complex.X 0 ⟶ K :=
    Q.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
  have hq : Q.complex.d 1 0 ≫ q = 0 := by
    simp only [q, ← Category.assoc, Q.complex_d_comp_π_f_zero, Limits.zero_comp]
  let f := q ≫ i
  have hf : Q.complex.d 1 0 ≫ f = 0 := by
    dsimp only [f]; rw [← Category.assoc, hq, Limits.zero_comp]
  let C := Q.complex.augment f hf
  let p' : C.X 0 ⟶ M := p
  have hp_zero : C.d 1 0 ≫ p' = 0 := by
    apply ModuleCat.hom_ext; ext x; exact hip.apply_apply_eq_zero (q.hom x)
  let R : ProjectiveResolution M :=
    { complex := C
      projective := fun n ↦ by
        cases n with
        | zero => exact inferInstanceAs (Projective F)
        | succ n => exact Q.projective n
      π := (ChainComplex.toSingle₀Equiv C M).symm ⟨p', hp_zero⟩
      quasiIso := ⟨fun n ↦ by
        cases n with
        | zero =>
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · dsimp; simp only [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
            refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr hp⟩
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            obtain ⟨k, rfl⟩ := (hip x).mp hx
            obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance k
            exact ⟨y, congrArg i.hom hy⟩
          all_goals rfl
        | succ n =>
          rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' C (n + 2) (n + 1) n (by simp) (by simp)]
          cases n with
          | zero =>
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            have hqx0 : q.hom x = 0 := hi (by
              simpa only [map_zero] using show i.hom (q.hom x) = 0 from hx)
            have hx' : Q.π.f 0 x = 0 :=
              (ModuleCat.mono_iff_injective (HomologicalComplex.singleObjXSelf _ 0 _).hom).mp
                inferInstance hqx0
            exact (ShortComplex.moduleCat_exact_iff _).mp Q.exact₀ x hx'
          | succ n => exact Q.exact_succ n⟩ }
  have hQ_iff : IsZero (((Tor (ModuleCat.{u} A) (k + 1)).obj X).obj K) ↔
      ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj Q.complex).ExactAt (k + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ⟨fun h ↦ h.of_iso (Q.isoLeftDerivedObj _ (k + 1)).symm,
      fun h ↦ h.of_iso (Q.isoLeftDerivedObj _ (k + 1))⟩
  have hR_iff : IsZero (((Tor (ModuleCat.{u} A) (k + 2)).obj X).obj M) ↔
      ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj R.complex).ExactAt (k + 2) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ⟨fun h ↦ h.of_iso (R.isoLeftDerivedObj _ (k + 2)).symm,
      fun h ↦ h.of_iso (R.isoLeftDerivedObj _ (k + 2))⟩
  change IsZero (((Tor (ModuleCat.{u} A) (k + 2)).obj X).obj M) ↔
    IsZero (((Tor (ModuleCat.{u} A) (k + 1)).obj X).obj K)
  rw [hR_iff, hQ_iff]
  rw [HomologicalComplex.exactAt_iff' _ (k + 3) (k + 2) (k + 1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

/-- An `A`-module `M : ModuleCat.{u} A` has `Module.HasFlatDimensionLE A M n` if
`Tor_{n+1}^A(A ⧸ I, M) = 0` for every ideal `I` of `A`. -/
private lemma hasFlatDimensionLE_of_forall_ideal_isZero_Tor {A : Type u} [CommRing A] :
    ∀ (n : ℕ) (M : ModuleCat.{u} A),
      (∀ I : Ideal A, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
        (ModuleCat.of A (A ⧸ I))).obj M)) →
      Module.HasFlatDimensionLE A M n := by
  intro n
  induction n with
  | zero =>
    intro M h
    rw [Module.hasFlatDimensionLE_zero_iff, Module.Flat.iff_rTensor_injective']
    intro I
    let S := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
      (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
    have hSE : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (LinearMap.exact_subtype_mkQ I) (Submodule.injective_subtype I) (Submodule.mkQ_surjective I)
    exact ModuleCat.rTensor_injective_of_shortExact_of_isZero_Tor_one hSE M (h I)
  | succ n ih =>
    intro M h
    let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
    let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
    have hp : Function.Surjective p.hom :=
      Finsupp.linearCombination_surjective A Function.surjective_id
    let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker p.hom)
    rw [Module.hasFlatDimensionLE_succ_iff_ker p.hom hp n]
    exact ih K fun I ↦ (isZero_Tor_succ_succ_iff_ker (ModuleCat.of A (A ⧸ I)) M n).mp (h I)

/-- Prime filtration vanishing for `Tor`: over a Noetherian ring `A`, if `N` is a finite `A`-module
annihilated by `I₀` and `Tor_k^A(A ⧸ p, M) = 0` for all primes `p ≥ I₀`, then
`Tor_k^A(N, M) = 0`. -/
private lemma isZero_Tor_of_forall_prime_ge {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I₀ : Ideal A) (N M : ModuleCat.{u} A) [Module.Finite A N]
    (hann : I₀ ≤ Module.annihilator A N) (k : ℕ)
    (hprime : ∀ (p : Ideal A), p.IsPrime → I₀ ≤ p →
      IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A (A ⧸ p))).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) k).obj N).obj M) := by
  by_contra hnot
  let S : Set (Submodule A N) :=
    {K : Submodule A N |
      ¬ IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A (N ⧸ K))).obj M)}
  have hbot : (⊥ : Submodule A N) ∈ S := fun hz ↦ hnot <|
    hz.of_iso (((Tor (ModuleCat.{u} A) k).mapIso
      (Submodule.quotEquivOfEqBot (⊥ : Submodule A N) rfl).toModuleIso.symm).app M)
  obtain ⟨K, hKS, hmax⟩ := wellFounded_gt.has_min S ⟨⊥, hbot⟩
  have hNK_ntr : Nontrivial (N ⧸ K) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hzero : IsZero (ModuleCat.of A (N ⧸ K)) := ModuleCat.isZero_iff_subsingleton.mpr hsub
    have hTor0 : IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A (N ⧸ K))).obj M) := by
      let P := CategoryTheory.projectiveResolution M
      have hC0 : IsZero (((((tensoringLeft _).obj (ModuleCat.of A (N ⧸ K))).mapHomologicalComplex
          _).obj P.complex).homology k) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology]
        refine HomologicalComplex.ExactAt.of_isZero ?_
        exact ((tensoringLeft _).map_isZero hzero).obj (P.complex.X k)
      exact hC0.of_iso (P.isoLeftDerivedObj _ k)
    exact hKS hTor0
  obtain ⟨p, hp_ass⟩ := associatedPrimes.nonempty A (N ⧸ K)
  have hI₀p : I₀ ≤ p := by
    obtain ⟨_, z, rfl⟩ := isAssociatedPrime_iff.mp hp_ass
    intro a ha
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    induction z using Submodule.Quotient.induction_on with | H y => ?_
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp (hann ha) y,
      Submodule.Quotient.mk_zero]
  obtain ⟨hp_prime, f, hf_inj⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap p (N ⧸ K)).mp hp_ass
  let L : Submodule A (N ⧸ K) := LinearMap.range f
  let K' : Submodule A N := L.comap K.mkQ
  have hKK' : K ≤ K' := fun x hx ↦ by
    change K.mkQ x ∈ L
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact L.zero_mem
  have hlt : K < K' := lt_of_le_of_ne hKK' fun heq ↦ by
    have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    obtain ⟨y, hy⟩ := K.mkQ_surjective (f 1)
    have hyK : y ∈ K := heq ▸ show K.mkQ y ∈ L by rw [hy]; exact ⟨1, rfl⟩
    have hf1 : f 1 = 0 := by
      rw [← hy, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hyK]
    exact one_ne_zero (hf_inj (hf1.trans f.map_zero.symm))
  have hK'_zero : IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A (N ⧸ K'))).obj M) :=
    by_contra fun hK'_nz ↦ hmax K' hK'_nz hlt
  have hmap_eq : Submodule.map K.mkQ K' = L :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
  let eQuot : ((N ⧸ K) ⧸ L) ≃ₗ[A] (N ⧸ K') :=
    (Submodule.quotEquivOfEq L (Submodule.map K.mkQ K') hmap_eq.symm).trans
      (Submodule.quotientQuotientEquivQuotient K K' hKK')
  have hQuotL_zero :
      IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A ((N ⧸ K) ⧸ L))).obj M) :=
    hK'_zero.of_iso (((Tor (ModuleCat.{u} A) k).mapIso eQuot.toModuleIso).app M)
  let eL : (A ⧸ p) ≃ₗ[A] L := LinearEquiv.ofInjective f hf_inj
  have hL_zero : IsZero (((Tor (ModuleCat.{u} A) k).obj (ModuleCat.of A L)).obj M) :=
    (hprime p hp_prime hI₀p).of_iso (((Tor (ModuleCat.{u} A) k).mapIso eL.symm.toModuleIso).app M)
  let SC := ModuleCat.shortComplexOfCompEqZero L.subtype L.mkQ
    (LinearMap.exact_subtype_mkQ L).linearMap_comp_eq_zero
  have hSC : SC.ShortExact := ModuleCat.shortComplex_shortExact SC
    (LinearMap.exact_subtype_mkQ L) (Submodule.injective_subtype L) (Submodule.mkQ_surjective L)
  exact hKS (hSC.isZero_Tor_X₂ M hL_zero hQuotL_zero)

/-- Change of rings for `Tor` modulo a regular element `x`: if `x` is regular on both `R` and `K`
and `L` is an `R ⧸ (x)`-module, then `Tor_k^{R/(x)}(L, K/xK) = 0 → Tor_k^R(L, K) = 0`. -/
private lemma isZero_Tor_of_isZero_Tor_quotient_smul_top {R : Type u} [CommRing R]
    {x : R} (hx : x ∈ nonZeroDivisors R) (L : ModuleCat.{u} (R ⧸ Ideal.span {x}))
    (K : ModuleCat.{u} R) (hKreg : IsSMulRegular K x) (k : ℕ)
    (h : IsZero (((Tor (ModuleCat.{u} (R ⧸ Ideal.span {x})) k).obj L).obj
      (ModuleCat.of (R ⧸ Ideal.span {x}) (K ⧸ Ideal.span {x} • (⊤ : Submodule R K))))) :
    IsZero (((Tor (ModuleCat.{u} R) k).obj
      ((ModuleCat.restrictScalars (algebraMap R (R ⧸ Ideal.span {x}))).obj L)).obj K) := by
  let I : Ideal R := Ideal.span {x}
  let Rbar := R ⧸ I
  let π : R →+* Rbar := algebraMap R Rbar
  let Q := CategoryTheory.projectiveResolution K
  let extF := ModuleCat.extendScalars.{u, u, u} π
  let resF := ModuleCat.restrictScalars.{u} π
  have h0 : PreservesColimitsOfSize.{0, 0} extF :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).leftAdjoint_preservesColimits
  have hpres : PreservesFiniteColimits extF :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hpresProj : extF.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} π)
  have hP_proj : ∀ n, Projective (extF.obj (Q.complex.X n)) := fun n ↦
    Functor.PreservesProjectiveObjects.projective_obj (Q.projective n)
  have hx_regR : IsSMulRegular R x := fun a b hab ↦ by
    have h1 : x * (a - b) = 0 := by
      change x * a = x * b at hab; rw [mul_sub, hab, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hx) (a - b) h1)
  let fX : R →ₗ[R] R := DistribSMul.toLinearMap R R x
  have hfX_inj : Function.Injective fX := hx_regR
  have hexX : Function.Exact fX I.mkQ := by
    intro r
    rw [Set.mem_range, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, by change x * a = r; rw [ha]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by change r = x * a; exact ha.symm⟩⟩
  let SX := ModuleCat.shortComplexOfCompEqZero fX I.mkQ hexX.linearMap_comp_eq_zero
  have hSEX : SX.ShortExact :=
    ModuleCat.shortComplex_shortExact SX hexX hfX_inj (Submodule.mkQ_surjective I)
  have hTor_Rbar : ∀ m : ℕ, IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj
      (ModuleCat.of R Rbar)).obj K) := by
    intro m
    cases m with
    | zero =>
      refine hSEX.isZero_Tor_one_X₃ K
        (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R R) K 0) ?_
      intro a b hab
      let eR : R ⊗[R] K ≃ₗ[R] K := TensorProduct.lid R K
      apply eR.injective
      apply hKreg
      have heR_fX : ∀ z : R ⊗[R] K, eR (fX.rTensor K z) = x • eR z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul r w => change (x * r) • w = x • r • w; exact mul_smul x r w
        | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
      have hab' : fX.rTensor K a = fX.rTensor K b := hab
      change x • eR a = x • eR b
      rw [← heR_fX a, ← heR_fX b, hab']
    | succ m =>
      exact hSEX.isZero_Tor_succ_X₃ K
        (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R R) K (m + 1))
        (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R R) K m)
  let eAlg (X : ModuleCat.{u} R) :
      extF.obj X ≅ ModuleCat.of Rbar (Rbar ⊗[R] X) :=
    ModuleCat.extendScalarsAlgebraMapIso (S := Rbar) X
  have hsq {A B : ModuleCat.{u} R} (g : A ⟶ B) :
      extF.map g ≫ (eAlg B).hom =
        (eAlg A).hom ≫ ModuleCat.ofHom (LinearMap.baseChange Rbar g.hom) := by
    rw [← Iso.inv_comp_eq]; apply ModuleCat.hom_ext
    refine LinearMap.restrictScalars_injective R (TensorProduct.ext' fun r a ↦ ?_)
    exact (congrArg (eAlg B).hom <|
      (congrArg (extF.map g) (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul A r a)).trans
        (ModuleCat.ExtendScalars.map_tmul π g r a)).trans
      ((ModuleCat.extendScalarsAlgebraMapIso_hom_tmul B r (g a)).trans
        (LinearMap.baseChange_tmul g.hom r a).symm)
  let Cbar : ChainComplex (ModuleCat.{u} Rbar) ℕ := (extF.mapHomologicalComplex _).obj Q.complex
  let πbar : Cbar ⟶ (ChainComplex.single₀ (ModuleCat.{u} Rbar)).obj (extF.obj K) :=
    (extF.mapHomologicalComplex _).map Q.π ≫
      (HomologicalComplex.singleMapHomologicalComplex extF _ 0).hom.app K
  have hQbar_ex : ∀ n : ℕ, Cbar.ExactAt (n + 1) := fun n ↦ by
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    have hex_rhs : (((((tensoringLeft _).obj (ModuleCat.of R Rbar)).mapHomologicalComplex _).obj
        Q.complex).ExactAt (n + 1)) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      ((hTor_Rbar n).of_iso (Q.isoLeftDerivedObj _ (n + 1)).symm)
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex_rhs
    intro y hy
    have hy' :
        (Q.complex.d (n + 1) n).hom.lTensor Rbar ((eAlg (Q.complex.X (n + 1))).hom y) = 0 := by
      change (ModuleCat.ofHom (LinearMap.baseChange Rbar (Q.complex.d (n + 1) n).hom))
        ((eAlg (Q.complex.X (n + 1))).hom y) = 0
      rw [← ModuleCat.comp_apply, ← hsq (Q.complex.d (n + 1) n), ModuleCat.comp_apply,
        show extF.map (Q.complex.d (n + 1) n) y = 0 from hy, map_zero]
    obtain ⟨w, hw⟩ := hex_rhs ((eAlg (Q.complex.X (n + 1))).hom y) hy'
    refine ⟨(eAlg (Q.complex.X (n + 2))).inv w,
      (ModuleCat.mono_iff_injective (eAlg (Q.complex.X (n + 1))).hom).mp inferInstance ?_⟩
    change ((extF.map (Q.complex.d (n + 2) (n + 1)) ≫ (eAlg (Q.complex.X (n + 1))).hom))
      ((eAlg (Q.complex.X (n + 2))).inv w) = (eAlg (Q.complex.X (n + 1))).hom y
    rw [hsq (Q.complex.d (n + 2) (n + 1)), ← ModuleCat.comp_apply, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
    exact hw
  have hπbar_qiso : QuasiIso πbar := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      let pQ : Q.complex.X 0 ⟶ K :=
        Q.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 K).hom
      have hpQ_surj : Function.Surjective pQ.hom :=
        (ModuleCat.epi_iff_surjective pQ).mp inferInstance
      have hexQ : Function.Exact (Q.complex.d 1 0).hom pQ.hom := fun y ↦ by
        refine ⟨fun hy ↦ (ShortComplex.moduleCat_exact_iff _).mp Q.exact₀ y <|
          (ModuleCat.mono_iff_injective
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 K).hom).mp inferInstance
            (by rw [map_zero, ← ModuleCat.comp_apply]; exact hy), fun ⟨w, hw⟩ ↦ ?_⟩
        rw [← hw]
        have h0' : Q.complex.d 1 0 ≫ pQ = 0 := by
          simp only [pQ, ← Category.assoc, Q.complex_d_comp_π_f_zero, Limits.zero_comp]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0') w
      have hπ0 : πbar.f 0 = extF.map pQ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (extF.obj K)).inv := by
        change extF.map (Q.π.f 0) ≫ ((HomologicalComplex.singleMapHomologicalComplex extF
            (ComplexShape.down ℕ) 0).hom.app K).f 0 = _
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, extF.map_comp,
          Category.assoc]
      refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        have hz1 : extF.map pQ z = 0 :=
          (ModuleCat.mono_iff_injective
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (extF.obj K)).inv).mp
            inferInstance (by rw [map_zero, ← ModuleCat.comp_apply, ← hπ0]; exact hz)
        have hz2 : pQ.hom.lTensor Rbar ((eAlg (Q.complex.X 0)).hom z) = 0 := by
          change (ModuleCat.ofHom (LinearMap.baseChange Rbar pQ.hom))
            ((eAlg (Q.complex.X 0)).hom z) = 0
          rw [← ModuleCat.comp_apply, ← hsq pQ, ModuleCat.comp_apply, hz1, map_zero]
        obtain ⟨w, hw⟩ :=
          (lTensor_exact Rbar hexQ hpQ_surj ((eAlg (Q.complex.X 0)).hom z)).mp hz2
        refine ⟨(eAlg (Q.complex.X 1)).inv w,
          (ModuleCat.mono_iff_injective (eAlg (Q.complex.X 0)).hom).mp inferInstance ?_⟩
        change ((extF.map (Q.complex.d 1 0) ≫ (eAlg (Q.complex.X 0)).hom))
          ((eAlg (Q.complex.X 1)).inv w) = (eAlg (Q.complex.X 0)).hom z
        rw [hsq (Q.complex.d 1 0), ← ModuleCat.comp_apply, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
        exact hw
      · change Epi (πbar.f 0)
        rw [ModuleCat.epi_iff_surjective, hπ0]
        refine ((ModuleCat.epi_iff_surjective
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (extF.obj K)).inv).mp
          inferInstance).comp fun y ↦ ?_
        obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective Rbar hpQ_surj ((eAlg K).hom y)
        refine ⟨(eAlg (Q.complex.X 0)).inv w,
          (ModuleCat.mono_iff_injective (eAlg K).hom).mp inferInstance ?_⟩
        change ((extF.map pQ ≫ (eAlg K).hom)) ((eAlg (Q.complex.X 0)).inv w) = (eAlg K).hom y
        rw [hsq pQ, ← ModuleCat.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact hw
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).mpr
        (hQbar_ex n)⟩
  let Qbar : ProjectiveResolution (extF.obj K) :=
    { complex := Cbar, π := πbar, projective := hP_proj, quasiIso := hπbar_qiso }
  let eK_full : extF.obj K ≅
      ModuleCat.of Rbar (K ⧸ Ideal.span {x} • (⊤ : Submodule R K)) :=
    eAlg K ≪≫
      ((TensorProduct.quotTensorEquivQuotSMul K (Ideal.span {x})).extendScalarsOfSurjective
      (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))).toModuleIso
  have hExBar : ((((tensoringLeft _).obj L).mapHomologicalComplex _).obj Qbar.complex).ExactAt k :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      ((h.of_iso (((Tor (ModuleCat.{u} Rbar) k).obj L).mapIso eK_full)).of_iso
        (Qbar.isoLeftDerivedObj _ k).symm)
  let eProj : (resF.mapHomologicalComplex _).obj
      ((((tensoringLeft _).obj L).mapHomologicalComplex _).obj Qbar.complex) ≅
      (((tensoringLeft _).obj (resF.obj L)).mapHomologicalComplex _).obj Q.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ (ModuleCat.extendScalarsCompTensorLeftIso π L).app (Q.complex.X j))
      fun i j _ ↦ ((ModuleCat.extendScalarsCompTensorLeftIso π L).hom.naturality
        (Q.complex.d i j)).symm
  have hExLHS : (((resF.mapHomologicalComplex _).obj
      ((((tensoringLeft _).obj L).mapHomologicalComplex _).obj Qbar.complex)).ExactAt k) := by
    cases k with
    | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff] at hExBar ⊢; exact hExBar
    | succ k' =>
      rw [HomologicalComplex.exactAt_iff' _ (k' + 2) (k' + 1) k' (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff] at hExBar ⊢; exact hExBar
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hExLHS.of_iso eProj)).of_iso
    (Q.isoLeftDerivedObj _ k)

/-- Local Auslander–Buchsbaum / Chouinard–Foxby `Tor` vanishing: over a Noetherian local ring
`R` of depth `d : ℕ`, if `M : ModuleCat.{u} R` satisfies `Module.HasFlatDimensionLE R M (q + 1)`
with `d ≤ q`, then `Tor_{q+1}^R(R ⧸ maximalIdeal R, M) = 0`. -/
private lemma isZero_Tor_residue_of_depth_le {d : ℕ} :
    ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (_ : IsLocalRing.depth (ModuleCat.of R R) = d)
      {M : ModuleCat.{u} R} {q : ℕ}
      (_ : Module.HasFlatDimensionLE R M (q + 1)) (_ : d ≤ q),
      IsZero (((Tor (ModuleCat.{u} R) (q + 1)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))).obj M) := by
  induction d with
  | zero =>
    intro R _ _ _ hd M q hMq _
    have hmem : maximalIdeal R ∈ associatedPrimes R R :=
      IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mp (by simpa using hd)
    obtain ⟨_, φ, hφ_inj⟩ :=
      (isAssociatedPrime_iff_exists_injective_linearMap (maximalIdeal R) R).mp hmem
    let S := ModuleCat.shortComplexOfCompEqZero φ φ.range.mkQ
      φ.exact_map_mkQ_range.linearMap_comp_eq_zero
    have hSE : S.ShortExact := ModuleCat.shortComplex_shortExact S φ.exact_map_mkQ_range hφ_inj
      (Submodule.mkQ_surjective _)
    exact ModuleCat.isZero_Tor_X₁_of_shortExact_of_flat_X₂ hSE M (Nat.succ_pos q)
      (ModuleCat.isZero_Tor_of_hasFlatDimensionLE S.X₃ M hMq (q + 2) (Nat.lt_succ_self _))
  | succ d ih =>
    intro R _ _ _ hd M q hMq hdq
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨x, hx_max, hx_reg⟩ := IsLocalRing.exists_isSMulRegular_of_depth_ne_zero (M := R)
      (by rw [hd]; exact_mod_cast Nat.succ_ne_zero d)
    have hx_nzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_left.mpr fun z hz ↦
      hx_reg (by change x * z = x * 0; rw [hz, mul_zero])
    let F : ModuleCat.{u} R := ModuleCat.of R (M →₀ R)
    let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination R _root_.id)
    have hp : Function.Surjective p.hom :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    let K : ModuleCat.{u} R := ModuleCat.of R (LinearMap.ker p.hom)
    refine (isZero_Tor_succ_succ_iff_ker _ M q').mpr ?_
    have hK_fd : Module.HasFlatDimensionLE R K (q' + 1) :=
      (Module.hasFlatDimensionLE_succ_iff_ker p.hom hp (q' + 1)).mp hMq
    have hKreg : IsSMulRegular K x :=
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := F) hx_nzd).submodule (LinearMap.ker p.hom)
    let I : Ideal R := Ideal.span {x}
    let Rbar := R ⧸ I
    have hI_le : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hx_max
    have : Nontrivial Rbar := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI_le)
    have : IsLocalRing Rbar :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hd_bar : IsLocalRing.depth (ModuleCat.of Rbar Rbar) = d := by
      have hshift : IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x R)) + 1 =
          IsLocalRing.depth (ModuleCat.of R R) :=
        IsLocalRing.depth_quotSMulTop_succ_eq_depth hx_reg hx_max
      let eMod : QuotSMulTop x R ≃ₗ[R] Rbar :=
        Submodule.quotEquivOfEq _ _ (by simp [I, ← Submodule.ideal_span_singleton_smul])
      rw [IsLocalRing.depth_eq_of_linearEquiv eMod,
        IsLocalRing.depth_eq_depth_of_surjective (T := Rbar) Ideal.Quotient.mk_surjective,
        hd, Nat.cast_add, Nat.cast_one] at hshift
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hshift.le)
        ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hshift.ge)
    have ih_bar := ih hd_bar
      (M := ModuleCat.of Rbar ((K : Type u) ⧸ Ideal.span {x} • (⊤ : Submodule R K)))
      (Module.hasFlatDimensionLE_quotient_smul_top hx_nzd (q' + 1) K hKreg hK_fd)
      (Nat.le_of_succ_le_succ hdq)
    have hR_vanish := isZero_Tor_of_isZero_Tor_quotient_smul_top hx_nzd
      (ModuleCat.of Rbar (Rbar ⧸ maximalIdeal Rbar)) K hKreg (q' + 1) ih_bar
    have hmmap : maximalIdeal Rbar = Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) := by
      have : IsLocalHom (Ideal.Quotient.mk I) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      refine le_antisymm (fun y hy ↦ ?_)
        (Ideal.map_le_iff_le_comap.mpr (by rw [IsLocalRing.maximalIdeal_comap]))
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.mem_map_of_mem _ (IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk I) ▸ hy)
    let eQuotRing : (Rbar ⧸ maximalIdeal Rbar) ≃+* (R ⧸ maximalIdeal R) :=
      (Ideal.quotEquivOfEq hmmap).trans (DoubleQuot.quotQuotEquivQuotOfLE hI_le)
    let eQuotR : ((ModuleCat.restrictScalars (algebraMap R Rbar)).obj
        (ModuleCat.of Rbar (Rbar ⧸ maximalIdeal Rbar)) : Type u) ≃ₗ[R]
        (R ⧸ maximalIdeal R) :=
      { eQuotRing with
        map_smul' := fun r q ↦ by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change eQuotRing (Ideal.Quotient.mk _ (Ideal.Quotient.mk I r) *
              Ideal.Quotient.mk _ (Ideal.Quotient.mk I a)) =
            Ideal.Quotient.mk _ r * eQuotRing (Ideal.Quotient.mk _ (Ideal.Quotient.mk I a))
          rw [map_mul]; congr 1 }
    exact hR_vanish.of_iso (((Tor (ModuleCat.{u} R) (q' + 1)).mapIso
      eQuotR.symm.toModuleIso).app K)

/-- Same-universe Chouinard–Foxby upper bound: for `M : ModuleCat.{u} T` of finite flat dimension
over a commutative Noetherian ring `T : Type u`,
`Module.flatDimension T M ≤ ⨆ p : PrimeSpectrum T, depth T_p`. -/
private lemma flatDimension_le_iSup_depth_same_univ {T : Type u} [CommRing T] [IsNoetherianRing T]
    (M : ModuleCat.{u} T) (hfin : Module.flatDimension T M ≠ ⊤) :
    Module.flatDimension T M ≤
      ⨆ (p : PrimeSpectrum T),
        (IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
            WithBot ℕ∞) := by
  by_cases hsubT : Subsingleton T
  · have : Subsingleton M := Module.subsingleton T M
    rw [Module.flatDimension_eq_bot_iff.mpr this]; exact bot_le
  have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hsubT
  obtain ⟨m, hm_max⟩ := Ideal.exists_maximal T
  have hsup_ne_bot : (⨆ (p : PrimeSpectrum T), (IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
        WithBot ℕ∞)) ≠ ⊥ := fun hbot ↦
    WithBot.coe_ne_bot (iSup_eq_bot.mp hbot ⟨m, hm_max.isPrime⟩)
  obtain ⟨S, hS⟩ := WithBot.ne_bot_iff_exists.mp hsup_ne_bot
  rw [← hS]
  cases S with
  | top => simp
  | coe n =>
    change Module.flatDimension T M ≤ (n : WithBot ℕ∞)
    rw [Module.flatDimension_le_iff]
    obtain ⟨q₀, hMq₀⟩ := Module.flatDimension_ne_top_iff.mp hfin
    have hMnt : Module.HasFlatDimensionLE T M (n + q₀) :=
      Module.hasFlatDimensionLE_of_le (by omega) hMq₀
    clear hMq₀
    induction q₀ with
    | zero => simpa using hMnt
    | succ t iht =>
      refine iht (hasFlatDimensionLE_of_forall_ideal_isZero_Tor (n + t) M fun I ↦ ?_)
      refine isZero_Tor_of_forall_prime_ge ⊥ (ModuleCat.of T (T ⧸ I)) M bot_le (n + t + 1)
        fun J hJ _ ↦ ?_
      let TJ := Localization.AtPrime J
      let fJ : T →+* TJ := algebraMap T TJ
      have hTJ_depth_le : IsLocalRing.depth (ModuleCat.of TJ TJ) ≤ (n : ℕ∞) := by
        have hle := le_iSup (fun p : PrimeSpectrum T ↦ (IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
            WithBot ℕ∞)) ⟨J, hJ⟩
        rw [← hS] at hle; exact WithBot.coe_le_coe.mp hle
      obtain ⟨dJ, hdJ⟩ :=
        ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hTJ_depth_le)
      have hdJ_le : dJ ≤ n + t := by
        rw [← hdJ] at hTJ_depth_le
        have hdJn : dJ ≤ n := by exact_mod_cast hTJ_depth_le
        omega
      have hTor_loc : IsZero (((Tor (ModuleCat.{u} TJ) (n + t + 1)).obj
          (ModuleCat.of TJ (TJ ⧸ maximalIdeal TJ))).obj
          ((ModuleCat.extendScalars fJ).obj M)) :=
        (isZero_Tor_residue_of_depth_le hdJ.symm (hMnt.localizedModule J.primeCompl) hdJ_le).of_iso
          (((Tor (ModuleCat.{u} TJ) (n + t + 1)).obj _).mapIso
            (M.extendScalarsLocalizationIso J.primeCompl))
      have hfJ_flat : fJ.Flat := by
        have halg : fJ.toAlgebra = (inferInstance : Algebra T TJ) :=
          Algebra.algebra_ext _ _ fun _ ↦ rfl
        have hmod : fJ.toModule = (inferInstance : Module T TJ) := by
          change fJ.toAlgebra.toModule = (inferInstance : Algebra T TJ).toModule; rw [halg]
        change @Module.Flat T TJ _ _ fJ.toModule; rw [hmod]
        exact IsLocalization.flat TJ J.primeCompl
      let κJ : ModuleCat.{u} T :=
        (ModuleCat.restrictScalars fJ).obj (ModuleCat.of TJ (TJ ⧸ maximalIdeal TJ))
      have hTor_κJ : IsZero (((Tor (ModuleCat.{u} T) (n + t + 1)).obj κJ).obj M) :=
        (ModuleCat.isZero_Tor_restrictScalars_iff fJ hfJ_flat
          (ModuleCat.of TJ (TJ ⧸ maximalIdeal TJ)) M (n + t + 1)).mpr hTor_loc
      let φ_ring : T ⧸ J →+* TJ ⧸ maximalIdeal TJ :=
        Ideal.Quotient.lift J ((Ideal.Quotient.mk (maximalIdeal TJ)).comp fJ) fun a ha ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          change a ∈ (maximalIdeal TJ).under T; rwa [Localization.AtPrime.under_maximalIdeal]
      let φ : (T ⧸ J) →ₗ[T] κJ :=
        { toFun := φ_ring, map_add' := φ_ring.map_add,
          map_smul' := fun r x ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change φ_ring (Ideal.Quotient.mk J (r * a)) =
              Ideal.Quotient.mk (maximalIdeal TJ) (fJ r) * φ_ring (Ideal.Quotient.mk J a)
            simp [φ_ring, map_mul] }
      have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hx' : Ideal.Quotient.mk (maximalIdeal TJ) (fJ a) = 0 := hx
        have : a ∈ (maximalIdeal TJ).under T :=
          (Ideal.Quotient.eq_zero_iff_mem (I := maximalIdeal TJ)).mp hx'
        rwa [Localization.AtPrime.under_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at this
      let SC := ModuleCat.shortComplexOfCompEqZero φ φ.range.mkQ
        φ.exact_map_mkQ_range.linearMap_comp_eq_zero
      have hSC : SC.ShortExact := ModuleCat.shortComplex_shortExact SC φ.exact_map_mkQ_range
        hφ_inj (Submodule.mkQ_surjective _)
      have hX3 := ModuleCat.isZero_Tor_of_hasFlatDimensionLE SC.X₃ M hMnt (n + t + 2)
        (Nat.lt_succ_self _)
      let P := CategoryTheory.projectiveResolution M
      let hT := HomologicalComplex.shortExact_of_degreewise_shortExact
        (ShortComplex.mk
          ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map SC.f) _).app P.complex)
          ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map SC.g) _).app P.complex)
          (by ext k : 2; simp [← comp_whiskerRight])) fun k ↦ by
        have : Module.Flat T (P.complex.X k) := Module.Flat.of_projective
        exact .mk' (Module.Flat.rTensor_shortComplex_exact _ SC hSC.exact)
          ((ModuleCat.mono_iff_injective _).2 (Module.Flat.rTensor_preserves_injective_linearMap _
            ((ModuleCat.mono_iff_injective _).1 hSC.mono_f)))
          ((ModuleCat.epi_iff_surjective _).2
            (LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hSC.epi_g)))
      exact ((hT.homology_exact₁ (n + t + 2) (n + t + 1) rfl).isZero_X₂
        ((hX3.of_iso (P.isoLeftDerivedObj _ (n + t + 2)).symm).eq_of_src _ _)
        ((hTor_κJ.of_iso (P.isoLeftDerivedObj _ (n + t + 1)).symm).eq_of_tgt _ _)).of_iso
        (P.isoLeftDerivedObj _ (n + t + 1))

/-- **Auslander–Buchsbaum / Chouinard–Foxby upper bound**: over a `v`-small commutative
Noetherian ring `T`, every module `M : Type v` of finite flat dimension satisfies
`Module.flatDimension T M ≤ ⨆ p : PrimeSpectrum T, depth T_p`. -/
theorem Module.flatDimension_le_iSup_depth_localization {T : Type u} [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] (M : Type v) [AddCommGroup M] [Module T M]
    (hfin : Module.flatDimension T M ≠ ⊤) :
    Module.flatDimension T M ≤
      ⨆ (p : PrimeSpectrum T),
        (IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
            WithBot ℕ∞) := by
  let T' : Type (max u v) := ULift.{v} T
  let eR : T' ≃+* T := ULift.ringEquiv
  have : IsNoetherianRing T' := isNoetherianRing_of_ringEquiv T eR.symm
  let M' : Type (max u v) := ULift.{u} M
  let instModM' : Module T' M' := Module.compHom M' eR.toRingHom
  let eM : M' ≃+ M := (ULift.moduleEquiv (R := T) (M := M)).toAddEquiv
  have heM : ∀ (r : T') (m : M'), eM (r • m) = eR r • eM m := fun _ _ ↦ rfl
  have hfd_eq : Module.flatDimension T' M' = Module.flatDimension T M :=
    Module.flatDimension_eq_of_ringEquiv.{max u v, v, max u v, u} eR eM heM
  rw [← hfd_eq] at hfin ⊢
  refine (flatDimension_le_iSup_depth_same_univ (ModuleCat.of T' M') hfin).trans ?_
  refine iSup_le fun p' ↦ ?_
  let p : PrimeSpectrum T := PrimeSpectrum.comap eR.symm.toRingHom p'
  have hmap_sub : Submonoid.map eR.toMonoidHom p'.asIdeal.primeCompl = p.asIdeal.primeCompl := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨eR.symm y, hy, eR.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    intro hmem
    exact hx (by simpa [p] using hmem)
  have hdepth_eq :
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p'.asIdeal)
        (Localization.AtPrime p'.asIdeal)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)) := by
    let eLoc : Localization.AtPrime p'.asIdeal ≃+* Localization.AtPrime p.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := p'.asIdeal.primeCompl) (T := p.asIdeal.primeCompl)
        (Localization.AtPrime p'.asIdeal) (Localization.AtPrime p.asIdeal) eR hmap_sub
    exact eLoc.depth_self_eq
  rw [hdepth_eq]
  exact le_iSup
    (fun q : PrimeSpectrum T ↦
      (IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal)) :
          WithBot ℕ∞)) p

/-- A quotient by a weakly regular sequence of length `n` in a commutative ring `R` with
`Nontrivial (R ⧸ Ideal.ofList rs)` has flat dimension equal to `n`. -/
private lemma flatDimension_quotient_ofList_eq_length :
    ∀ (n : ℕ) {R : Type u} [CommRing R] (rs : List R), rs.length = n →
      RingTheory.Sequence.IsWeaklyRegular R rs →
      Nontrivial (R ⧸ Ideal.ofList rs) →
      Module.flatDimension R (R ⧸ Ideal.ofList rs) = (n : WithBot ℕ∞) := by
  intro n
  induction n with
  | zero =>
    intro R _ rs hlen _ hntr
    rw [List.length_eq_zero_iff.mp hlen] at hntr ⊢
    simp only [Nat.cast_zero]
    have hbot : Ideal.ofList ([] : List R) = ⊥ := by simp [Ideal.ofList]
    have hflat : Module.Flat R (R ⧸ Ideal.ofList ([] : List R)) :=
      Module.Flat.of_linearEquiv
        ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
    exact le_antisymm ((Module.flatDimension_le_iff 0).mpr hflat)
      (Module.zero_le_flatDimension_iff.mpr hntr)
  | succ n ih =>
    intro R _ rs hlen hreg hntr
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : rs.length = n := by simpa using hlen
      have hcons := (RingTheory.Sequence.isWeaklyRegular_cons_iff R r rs).mp hreg
      have hr_nzd : r ∈ nonZeroDivisors R :=
        mem_nonZeroDivisors_iff_left.mpr fun a ha ↦
          hcons.1 (by change r * a = r * 0; rw [ha, mul_zero])
      let I : Ideal R := Ideal.span {r}
      let Rbar := R ⧸ I
      let rsBar : List Rbar := rs.map (Ideal.Quotient.mk I)
      have hreg_bar : RingTheory.Sequence.IsWeaklyRegular Rbar rsBar := by
        have h1 : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop r R) rs := hcons.2
        let eRbar : QuotSMulTop r R ≃ₗ[R] Rbar :=
          Submodule.quotEquivOfEq _ _ (by simp [I, ← Submodule.ideal_span_singleton_smul])
        exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff Rbar Rbar rs).mpr
          ((eRbar.isWeaklyRegular_congr rs).mp h1)
      let Jbar : Ideal Rbar := Ideal.ofList rsBar
      let π : R →ₐ[R] Rbar ⧸ Jbar :=
        (Ideal.Quotient.mkₐ R Jbar).comp (Ideal.Quotient.mkₐ R I)
      have hπ_ker : RingHom.ker π.toRingHom = Ideal.ofList (r :: rs) := by
        change RingHom.ker ((Ideal.Quotient.mk Jbar).comp (Ideal.Quotient.mk I)) = _
        rw [← RingHom.comap_ker, Ideal.mk_ker, show Jbar = _ from (Ideal.map_ofList _ rs).symm,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.ofList_cons, sup_comm]
      let eR : (R ⧸ Ideal.ofList (r :: rs)) ≃ₗ[R] (Rbar ⧸ Jbar) :=
        ((Ideal.quotientEquivAlgOfEq R hπ_ker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).toLinearEquiv
      have hntr_bar : Nontrivial (Rbar ⧸ Jbar) := eR.symm.toEquiv.nontrivial
      have hih := ih rsBar (by simp [rsBar, hlen']) hreg_bar hntr_bar
      have hfin : Module.flatDimension Rbar (Rbar ⧸ Jbar) ≠ ⊤ := by
        rw [hih]; exact fun htop ↦ ENat.natCast_ne_top n (WithBot.coe_injective htop)
      rw [Module.flatDimension_eq_of_linearEquiv eR,
        Module.flatDimension_of_isScalarTower_quotient hr_nzd (Rbar ⧸ Jbar) hfin, hih]
      simp

/-- Realization of `depth T_p` as the flat dimension of a `T`-module: over a `v`-small commutative
Noetherian ring `T`, for every prime `p : PrimeSpectrum T`, there exists `M : Type v` with
`Module.flatDimension T M = depth T_p`. -/
theorem Module.exists_flatDimension_eq_depth_localization {T : Type u} [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] (p : PrimeSpectrum T) :
    ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module T M),
      Module.flatDimension T M =
        (IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
            WithBot ℕ∞) := by
  let Tp := Localization.AtPrime p.asIdeal
  have : Small.{v} Tp := small_of_surjective Localization.mkHom_surjective
  have hne_top : IsLocalRing.depth (ModuleCat.of Tp Tp) ≠ ⊤ := by
    intro htop
    exact not_subsingleton Tp ((IsLocalRing.depth_eq_top_iff (ModuleCat.of Tp Tp)).mp htop)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of Tp Tp) (n := k) (by rw [← hk])
  have hle_max : Ideal.ofList rs ≤ maximalIdeal Tp := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr; exact hmem r hr
  have hntr : Nontrivial (Tp ⧸ Ideal.ofList rs) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal Tp).ne_top hle_max)
  have hfd_loc : Module.flatDimension Tp (Tp ⧸ Ideal.ofList rs) = (k : WithBot ℕ∞) :=
    flatDimension_quotient_ofList_eq_length k rs hlen hreg hntr
  have : Small.{v} (Tp ⧸ Ideal.ofList rs) := small_of_surjective Ideal.Quotient.mk_surjective
  let M : Type v := Shrink.{v} (Tp ⧸ Ideal.ofList rs)
  have : IsScalarTower T Tp M :=
    (equivShrink.{v} (Tp ⧸ Ideal.ofList rs)).symm.isScalarTower T Tp
  refine ⟨M, inferInstance, inferInstance, ?_⟩
  have h1 : Module.flatDimension Tp M = (k : WithBot ℕ∞) := by
    rw [Module.flatDimension_eq_of_linearEquiv (Shrink.linearEquiv.{v} Tp (Tp ⧸ Ideal.ofList rs)),
      hfd_loc]
  have h2 : Module.flatDimension T M = Module.flatDimension Tp M :=
    Module.flatDimension_restrictScalars_localization p.asIdeal.primeCompl M
  rw [h2, h1, ← hk]
  rfl

/-- **Auslander–Buchsbaum / Chouinard–Foxby formula (`\eqref{classical}`, flat part)**: for any
`v`-small commutative Noetherian ring `T`, the big flat finitistic dimension equals
`⨆ p : PrimeSpectrum T, depth T_p`. -/
theorem Ring.finitisticFlatDimension_eq_iSup_depth {T : Type u} [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] :
    Ring.finitisticFlatDimension.{v} T =
      ⨆ (p : PrimeSpectrum T),
        (IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
            WithBot ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun M hfin ↦ Module.flatDimension_le_iSup_depth_localization M hfin
  · refine iSup_le fun p ↦ ?_
    obtain ⟨M, _, _, hM⟩ := Module.exists_flatDimension_eq_depth_localization.{u, v} p
    have hfin : Module.flatDimension T M ≠ ⊤ := by
      rw [hM]
      let Tp := Localization.AtPrime p.asIdeal
      have hne_top : IsLocalRing.depth (ModuleCat.of Tp Tp) ≠ ⊤ :=
        fun htop ↦ not_subsingleton Tp ((IsLocalRing.depth_eq_top_iff _).mp htop)
      intro htop
      exact hne_top (WithBot.coe_injective htop)
    rw [← hM]
    exact Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of T M) hfin

/-- **Local Cohen–Macaulay dichotomy (`\eqref{local-classical}`)**: for any `v`-small Noetherian
local ring `T` of Krull dimension `e : ℕ`, `FFD(T) = e` if `T` is Cohen–Macaulay and `e - 1`
otherwise. -/
theorem Ring.finitisticFlatDimension_eq_of_isLocalRing (T : Type u) [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] [Small.{v} T] {e : ℕ}
    (he : ringKrullDim T = (e : WithBot ℕ∞)) :
    Ring.finitisticFlatDimension.{v} T =
      @ite _ (Module.IsCohenMacaulay T T) (Classical.dec _) (e : WithBot ℕ∞)
        ((e - 1 : ℕ) : WithBot ℕ∞) := by
  rw [Ring.finitisticFlatDimension_eq_iSup_depth, IsLocalRing.iSup_depth_localization_eq T]
  split_ifs with hCM
  · exact he
  · rw [he]
    change (((((e : ℕ∞) : WithBot ℕ∞).unbotD 0 - 1 : ℕ∞) : WithBot ℕ∞)) = _
    rw [WithBot.unbotD_coe]
    norm_cast

end FlatFinitistic


/-! ### 4. Non-vacuity witnesses -/

section NonVacuity

/-- Over `ℚ`, the big flat finitistic dimension computed via
`finitisticFlatDimension_eq_iSup_depth`
equals `0`. -/
theorem Ring.finitisticFlatDimension_rat_eq_zero :
    Ring.finitisticFlatDimension.{0} ℚ = 0 := by
  have h0 : ringKrullDim ℚ = (0 : ℕ) := by simp [ringKrullDim_eq_zero_of_field]
  rw [Ring.finitisticFlatDimension_eq_of_isLocalRing ℚ h0]
  split_ifs <;> rfl

/-- Over `ZMod 4`, a non-reduced Artinian local ring, the big flat finitistic dimension is `0`. -/
theorem Ring.finitisticFlatDimension_zmod_four_eq_zero :
    Ring.finitisticFlatDimension.{0} (ZMod 4) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod (2 ^ 2)) := inferInstance
  have h0 : ringKrullDim (ZMod 4) = (0 : ℕ) := by
    simpa using ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 _)
  rw [Ring.finitisticFlatDimension_eq_of_isLocalRing (ZMod 4) h0]
  split_ifs <;> rfl


end NonVacuity
