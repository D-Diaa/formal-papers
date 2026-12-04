module

public import PaperLib.NumberTheory.ArithmeticInterpretability.DomainInterp
public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
import PaperLib.NumberTheory.ArithmeticInterpretability.IdealFormula
import Mathlib.Algebra.CharP.Defs
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.NoetherNormalization

/-!
# Structural Reductions for Infinite Finitely Generated Integral Domains

This module implements the algebraic reduction step of the
Aschenbrenner–Khélif–Naziazeno–Scanlon interpretability theorem:

- In characteristic `0` (`exists_numberField_localization_interpretable`), any finitely generated
  integral domain `R` interprets `Localization.Away b` for some nonzero `b : 𝓞 K` in the ring of
  integers of a number field `K`.
- In positive characteristic `p` (`exists_finite_over_poly_interpretable`), any infinite finitely
  generated integral domain `R` interprets an integral domain `S` that is a finite injective
  `(ZMod p)[X]`-algebra.

## Main declarations

- `FirstOrder.Ring.exists_numberField_localization_interpretable`
- `FirstOrder.Ring.exists_finite_over_poly_interpretable`
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language IsDedekindDomain NumberField
open scoped BigOperators nonZeroDivisors

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Characteristic-zero reduction to `Localization.Away b` of a number field -/

section CharZeroReduction

private lemma exists_pow_valuation_mul_le_one {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {b : R}
    (hb0 : b ≠ 0) (hbv : b ∈ v.asIdeal) (z : K) :
    ∃ k : ℕ, v.valuation K ((algebraMap R K b) ^ k * z) ≤ 1 := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hbv_ne : v.valuation K (algebraMap R K b) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact fun h ↦ hb0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hbv_lt : v.valuation K (algebraMap R K b) < 1 :=
    (v.valuation_lt_one_iff_mem (K := K) b).mpr hbv
  have hzv_ne : v.valuation K z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  obtain ⟨gb, hgb⟩ := WithZero.ne_zero_iff_exists.mp hbv_ne
  obtain ⟨gz, hgz⟩ := WithZero.ne_zero_iff_exists.mp hzv_ne
  have hgb_neg : Multiplicative.toAdd gb < 0 := by
    rw [← hgb] at hbv_lt
    exact (WithZero.coe_lt_one.mp hbv_lt)
  refine ⟨(Multiplicative.toAdd gz).toNat, ?_⟩
  rw [map_mul, map_pow, ← hgb, ← hgz, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_one]
  change ((Multiplicative.toAdd gz).toNat : ℤ) * Multiplicative.toAdd gb +
    Multiplicative.toAdd gz ≤ 0
  have hle : Multiplicative.toAdd gz ≤ ((Multiplicative.toAdd gz).toNat : ℤ) :=
    Int.self_le_toNat (Multiplicative.toAdd gz)
  nlinarith

private lemma exists_mul_subset_of_finite_int {S K : Type*} [CommRing S] [IsDomain S] [Field K]
    [Algebra S K] [IsFractionRing S K] (O : Subring K) [Module.Finite ℤ O] :
    ∃ c : S, c ≠ 0 ∧ ∀ d : ((algebraMap S K).range ⊔ O : Subring K),
      ∃ s : S, algebraMap S K s = algebraMap S K c * (d : K) := by
  classical
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := ℤ) (M := O)
  let L : Submodule S K := Submodule.span S ((fun o : O ↦ (o : K)) '' (B : Set O))
  have hO_le : ∀ o : O, (o : K) ∈ L := fun o ↦ by
    have ho : o ∈ Submodule.span ℤ (B : Set O) := hB.symm ▸ Submodule.mem_top
    induction ho using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => exact L.zero_mem
    | add x y _ _ hx hy => exact L.add_mem hx hy
    | smul a x _ hx =>
      have hsm : ((a • x : O) : K) = (a : S) • (x : K) := by
        simp [Algebra.smul_def]
      rw [hsm]
      exact L.smul_mem (a : S) hx
  have hL_mul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨ou, _, rfl⟩
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨ov, _, rfl⟩
        exact hO_le (ou * ov)
      | zero => simp
      | add v₁ v₂ _ _ hv₁ hv₂ => simpa [mul_add] using L.add_mem hv₁ hv₂
      | smul a v _ hv =>
        have hsm : (ou : K) * (a • v) = a • ((ou : K) * v) := by
          simp [Algebra.smul_def, mul_left_comm]
        rw [hsm]
        exact L.smul_mem a hv
    | zero => simp
    | add u₁ u₂ _ _ hu₁ hu₂ => simpa [add_mul] using L.add_mem hu₁ hu₂
    | smul a u _ hu =>
      have hsm : (a • u) * y = a • (u * y) := by simp [Algebra.smul_def, mul_assoc]
      rw [hsm]
      exact L.smul_mem a hu
  let Lring : Subring K :=
    { carrier := (L : Set K)
      mul_mem' := fun hx hy ↦ hL_mul _ hx _ hy
      one_mem' := hO_le 1
      add_mem' := fun hx hy ↦ L.add_mem hx hy
      zero_mem' := L.zero_mem
      neg_mem' := fun hx ↦ L.neg_mem hx }
  have hD_le : ((algebraMap S K).range ⊔ O : Subring K) ≤ Lring := by
    refine sup_le ?_ (fun x hx ↦ hO_le ⟨x, hx⟩)
    rintro _ ⟨s, rfl⟩
    change algebraMap S K s ∈ L
    have h1 : algebraMap S K s = s • (1 : K) := by simp [Algebra.smul_def]
    rw [h1]
    exact L.smul_mem s (hO_le 1)
  let denFn : O → S := fun o ↦ (Classical.choose (IsLocalization.surj S⁰ (o : K))).2.1
  let numFn : O → S := fun o ↦ (Classical.choose (IsLocalization.surj S⁰ (o : K))).1
  have hden_mem : ∀ o : O, denFn o ∈ S⁰ := fun o ↦
    (Classical.choose (IsLocalization.surj S⁰ (o : K))).2.2
  have hden_eq : ∀ o : O, (o : K) * algebraMap S K (denFn o) = algebraMap S K (numFn o) :=
    fun o ↦ Classical.choose_spec (IsLocalization.surj S⁰ (o : K))
  let c : S := ∏ o ∈ B, denFn o
  have hc0 : c ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun o _ ↦ nonZeroDivisors.ne_zero (hden_mem o)
  refine ⟨c, hc0, ?_⟩
  have hclearL : ∀ x ∈ L, ∃ s : S, algebraMap S K s = algebraMap S K c * x := by
    intro x hxL
    induction hxL using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨o, hoB, rfl⟩
      let c' : S := ∏ o' ∈ B.erase o, denFn o'
      have hc_eq : c = c' * denFn o := (Finset.prod_erase_mul B denFn hoB).symm
      refine ⟨c' * numFn o, ?_⟩
      rw [hc_eq, map_mul, map_mul, mul_assoc, mul_comm (algebraMap S K (denFn o)), hden_eq o]
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨sy, hsy⟩
      rcases hz with ⟨sz, hsz⟩
      exact ⟨sy + sz, by rw [map_add, hsy, hsz, mul_add]⟩
    | smul a y _ hy =>
      rcases hy with ⟨sy, hsy⟩
      exact ⟨a * sy, by
        rw [map_mul, hsy, Algebra.smul_def]
        ring⟩
  exact fun d ↦ hclearL d.1 (hD_le d.2)

private lemma exists_localization_away_of_overring {S K : Type*} [CommRing S]
    [Field K] [NumberField K] [Algebra S K]
    (hS_fg : IsFinitelyGeneratedRing S) :
    ∃ b : 𝓞 K, b ≠ 0 ∧
      Nonempty (Localization.Away b ≃+*
        ((algebraMap S K).range ⊔ (algebraMap (𝓞 K) K).range : Subring K)) := by
  classical
  let D : Subring K := (algebraMap S K).range ⊔ (algebraMap (𝓞 K) K).range
  let Tset : Set (HeightOneSpectrum (𝓞 K)) :=
    {v : HeightOneSpectrum (𝓞 K) | ∃ x : D, 1 < v.valuation K (x : K)}
  obtain ⟨TS, hTS⟩ := hS_fg
  have hT_sub : Tset ⊆ ⋃ s ∈ (TS : Set S),
      HeightOneSpectrum.Support (𝓞 K) (algebraMap S K s) := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and,
      HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_lt] at hnot
    have hD_le : D ≤ (v.valuation K).valuationSubring.toSubring := by
      refine sup_le ?_ ?_
      · rintro _ ⟨s, rfl⟩
        have hs : s ∈ Subring.closure (TS : Set S) := hTS.symm ▸ Subring.mem_top s
        have hcle : Subring.closure (TS : Set S) ≤
            ((v.valuation K).valuationSubring.toSubring).comap (algebraMap S K) :=
          Subring.closure_le.mpr (fun t ht ↦ hnot t ht)
        exact hcle hs
      · rintro _ ⟨o, rfl⟩
        exact v.valuation_le_one o
    rcases hv with ⟨x, hx⟩
    exact not_le.mpr hx (hD_le x.2)
  have hT_fin : Tset.Finite :=
    (TS.finite_toSet.biUnion fun s _ ↦ HeightOneSpectrum.Support.finite (𝓞 K) _).subset hT_sub
  let Tfin : Finset (HeightOneSpectrum (𝓞 K)) := hT_fin.toFinset
  let h : ℕ := Fintype.card (ClassGroup (𝓞 K))
  have hh_pos : 0 < h := Fintype.card_pos
  let I : Ideal (𝓞 K) := ∏ v ∈ Tfin, v.asIdeal
  have hI0 : I ≠ ⊥ := prod_heightOneSpectrum_ne_bot Tfin
  have hIh0 : I ^ h ≠ ⊥ := pow_ne_zero h hI0
  have hmk_one :
      ClassGroup.mk0 (⟨I ^ h, mem_nonZeroDivisors_of_ne_zero hIh0⟩ : (Ideal (𝓞 K))⁰) = 1 := by
    have hpow : (⟨I ^ h, mem_nonZeroDivisors_of_ne_zero hIh0⟩ : (Ideal (𝓞 K))⁰) =
        (⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩ : (Ideal (𝓞 K))⁰) ^ h := by
      ext
      simp
    rw [hpow, map_pow]
    exact pow_card_eq_one
  have hprinc : (I ^ h).IsPrincipal := (ClassGroup.mk0_eq_one_iff _).mp hmk_one
  obtain ⟨b, hb⟩ := hprinc.principal
  change I ^ h = Ideal.span {b} at hb
  have hb0 : b ≠ 0 := by
    intro h0
    apply hIh0
    rw [hb, h0, Ideal.span_singleton_eq_bot]
  have hb_mem_iff : ∀ v : HeightOneSpectrum (𝓞 K), b ∈ v.asIdeal ↔ v ∈ Tfin := by
    intro v
    rw [← Ideal.span_singleton_le_iff_mem, ← hb]
    constructor
    · intro hle
      have hIle : I ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
      exact prod_heightOneSpectrum_le_iff.mp hIle
    · intro hv
      have hIle : I ≤ v.asIdeal := prod_heightOneSpectrum_le_iff.mpr hv
      exact (Ideal.pow_le_self hh_pos.ne').trans hIle
  let fO : 𝓞 K →+* D :=
    (algebraMap (𝓞 K) K).codRestrict D (fun o ↦
      le_sup_right (a := (algebraMap S K).range) (b := (algebraMap (𝓞 K) K).range) ⟨o, rfl⟩)
  have hfO_inj : Function.Injective fO := fun x y hxy ↦
    IsFractionRing.injective (𝓞 K) K (congrArg (fun z : D ↦ (z : K)) hxy)
  algebraize [fO]
  have hmap_v_top : ∀ v ∈ Tfin, Ideal.map fO v.asIdeal = ⊤ := by
    intro v hv
    have hv' : v ∈ Tset := hT_fin.mem_toFinset.mp hv
    rcases hv' with ⟨x, hx⟩
    obtain ⟨n, d, hnd | hnd⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (x : K)
    · exfalso
      have hvd : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 :=
        (v.valuation_eq_one_iff_notMem (K := K)).mpr d.2
      have hvn : v.valuation K (algebraMap (𝓞 K) K n) ≤ 1 := v.valuation_le_one n
      have hmul : v.valuation K (x : K) = v.valuation K (algebraMap (𝓞 K) K n) := by
        have := congrArg (v.valuation K) hnd
        rw [map_mul, hvd, mul_one] at this
        exact this
      exact not_le.mpr hx (hmul ▸ hvn)
    · have hvd : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 :=
        (v.valuation_eq_one_iff_notMem (K := K)).mpr d.2
      have hvn_lt : v.valuation K (algebraMap (𝓞 K) K n) < 1 := by
        have hmul : v.valuation K (x : K) * v.valuation K (algebraMap (𝓞 K) K n) = 1 := by
          have := congrArg (v.valuation K) hnd
          rw [map_mul, hvd] at this
          exact this
        by_contra hge
        have h1le : (1 : WithZero (Multiplicative ℤ)) ≤
            v.valuation K (algebraMap (𝓞 K) K n) := not_lt.mp hge
        have h1lt : (1 : WithZero (Multiplicative ℤ)) <
            v.valuation K (x : K) * v.valuation K (algebraMap (𝓞 K) K n) :=
          lt_of_lt_of_le (by simpa using hx)
            (mul_le_mul_of_nonneg_left h1le zero_le)
        exact h1lt.ne' hmul
      have hn_mem : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := K) n).mp hvn_lt
      have hfd_eq : fO d.1 = x * fO n := Subtype.ext hnd.symm
      have hfd_mem : fO d.1 ∈ Ideal.map fO v.asIdeal := by
        rw [hfd_eq]
        exact Ideal.mul_mem_left _ x (Ideal.mem_map_of_mem fO hn_mem)
      have hsup : Ideal.span {d.1} ⊔ v.asIdeal = ⊤ := by
        by_contra hne
        have heq : v.asIdeal = Ideal.span {d.1} ⊔ v.asIdeal :=
          v.isMaximal.eq_of_le hne le_sup_right
        have hle : Ideal.span {d.1} ≤ v.asIdeal := le_sup_left.trans heq.symm.le
        exact d.2 (hle (Ideal.subset_span (Set.mem_singleton d.1)))
      have hmap_sup : Ideal.map fO (Ideal.span {d.1}) ⊔ Ideal.map fO v.asIdeal = ⊤ := by
        rw [← Ideal.map_sup, hsup, Ideal.map_top]
      have hspan_le : Ideal.map fO (Ideal.span {d.1}) ≤ Ideal.map fO v.asIdeal := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        exact hfd_mem
      rwa [sup_eq_right.mpr hspan_le] at hmap_sup
  have hmap_prod_top : ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ s, Ideal.map fO v.asIdeal = ⊤) → Ideal.map fO (∏ v ∈ s, v.asIdeal) = ⊤ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Ideal.map_mul, hs v (Finset.mem_insert_self v s),
        ih (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)), Ideal.top_mul]
  have hunit_b : IsUnit (fO b) := by
    have hmap_b : Ideal.span {fO b} = ⊤ := by
      have h1 : Ideal.span {fO b} = Ideal.map fO (Ideal.span {b}) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [h1, ← hb, Ideal.map_pow, hmap_prod_top Tfin hmap_v_top, ← Ideal.one_eq_top, one_pow]
    exact Ideal.span_singleton_eq_top.mp hmap_b
  have hloc : IsLocalization (Submonoid.powers b) D :=
    { map_units := by
        rintro ⟨_, k, rfl⟩
        change IsUnit (fO (b ^ k))
        rw [map_pow]
        exact hunit_b.pow k
      surj := fun z ↦ by
        let kFn : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦
          if hv : v ∈ Tfin then
            Classical.choose
              (exists_pow_valuation_mul_le_one v hb0 ((hb_mem_iff v).mpr hv) (z : K))
          else 0
        let N : ℕ := Tfin.sup kFn
        have hval_le : ∀ v : HeightOneSpectrum (𝓞 K),
            v.valuation K ((algebraMap (𝓞 K) K b) ^ N * (z : K)) ≤ 1 := by
          intro v
          by_cases hv : v ∈ Tfin
          · have hk_le : kFn v ≤ N := Finset.le_sup (f := kFn) hv
            have hk_spec :
                v.valuation K ((algebraMap (𝓞 K) K b) ^ kFn v * (z : K)) ≤ 1 := by
              simp only [kFn, hv, ↓reduceDIte]
              exact Classical.choose_spec
                (exists_pow_valuation_mul_le_one v hb0 ((hb_mem_iff v).mpr hv) (z : K))
            have hsplit : (algebraMap (𝓞 K) K b) ^ N * (z : K) =
                (algebraMap (𝓞 K) K b) ^ (N - kFn v) *
                  ((algebraMap (𝓞 K) K b) ^ kFn v * (z : K)) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le]
            rw [hsplit, map_mul, map_pow]
            exact mul_le_one' (pow_le_one' (v.valuation_le_one b) _) hk_spec
          · have hz_le : v.valuation K (z : K) ≤ 1 := by
              by_contra hgt
              exact hv (hT_fin.mem_toFinset.mpr ⟨z, not_le.mp hgt⟩)
            rw [map_mul, map_pow]
            exact mul_le_one' (pow_le_one' (v.valuation_le_one b) _) hz_le
        obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hval_le
        refine ⟨(a, ⟨b ^ N, N, rfl⟩), Subtype.ext ?_⟩
        change (z : K) * algebraMap (𝓞 K) K (b ^ N) = algebraMap (𝓞 K) K a
        rw [map_pow, mul_comm, ha]
      exists_of_eq := fun {x y} hxy ↦ ⟨1, by simp [hfO_inj hxy]⟩ }
  exact ⟨b, hb0,
    ⟨(IsLocalization.algEquiv (Submonoid.powers b) (Localization.Away b) D).toRingEquiv⟩⟩

/-- **Characteristic-zero reduction**: any finitely generated integral domain `R` of characteristic
`0` interprets `Localization.Away b` for some nonzero `b` in the ring of integers of a number
field `K`. -/
theorem exists_numberField_localization_interpretable (R : Type) [CommRing R] [CharZero R]
    (hfg : IsFinitelyGeneratedRing R) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (b : 𝓞 K),
      b ≠ 0 ∧ Interpretable Language.ring (Localization.Away b) Language.ring R := by
  classical
  have : Algebra.FiniteType ℤ R := (isFinitelyGeneratedRing_iff_finiteType_int R).mp hfg
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let S₀ : Submonoid R := Algebra.algebraMapSubmonoid R (ℤ⁰)
  have h0_notMem : (0 : R) ∉ S₀ := by
    rintro ⟨n, hn, hn0⟩
    exact nonZeroDivisors.ne_zero hn (Int.cast_eq_zero.mp hn0)
  let RQ := Localization S₀
  have hRQ_nontriv : Nontrivial RQ := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h01' : algebraMap R RQ 0 = algebraMap R RQ 1 := by simpa using h01
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := S₀) h01'
    have hc0 : (c : R) = 0 := by simpa using hc.symm
    exact h0_notMem (hc0 ▸ c.2)
  have hunits : ∀ y : ℤ⁰, IsUnit ((Int.castRingHom RQ) y) := fun y ↦ by
    have hmem : (y : R) ∈ S₀ := ⟨y.1, y.2, rfl⟩
    have heq : (Int.castRingHom RQ) y = algebraMap R RQ (y : R) := by simp
    rw [heq]
    exact IsLocalization.map_units RQ ⟨(y : R), hmem⟩
  let φ : ℚ →+* RQ := IsLocalization.lift (M := ℤ⁰) (g := Int.castRingHom RQ) hunits
  algebraize [φ]
  have hRQ_ft : Algebra.FiniteType ℚ RQ := by
    obtain ⟨T, hT⟩ := hfg
    refine ⟨⟨T.image (algebraMap R RQ), top_unique fun x _ ↦ ?_⟩⟩
    let A := Algebra.adjoin ℚ ((T.image (algebraMap R RQ) : Finset RQ) : Set RQ)
    have hR_mem : ∀ r : R, algebraMap R RQ r ∈ A := fun r ↦ by
      have hr : r ∈ Subring.closure (T : Set R) := hT.symm ▸ Subring.mem_top r
      have hle : Subring.closure (T : Set R) ≤ A.toSubring.comap (algebraMap R RQ) :=
        Subring.closure_le.mpr (fun t ht ↦ Algebra.subset_adjoin (by
          simp only [Finset.coe_image]
          exact ⟨t, ht, rfl⟩))
      exact hle hr
    obtain ⟨⟨r, ⟨_, n, hn, rfl⟩⟩, hx⟩ := IsLocalization.surj S₀ x
    have hn0 : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
    have hφn : algebraMap ℚ RQ (n : ℚ) = algebraMap R RQ (algebraMap ℤ R n) := by
      change φ (algebraMap ℤ ℚ n) = _
      rw [IsLocalization.lift_eq]
      simp
    have hx_eq : x = (n : ℚ)⁻¹ • algebraMap R RQ r := by
      rw [Algebra.smul_def, ← hx, ← hφn]
      calc
        x = 1 * x := (one_mul x).symm
        _ = algebraMap ℚ RQ ((n : ℚ)⁻¹ * (n : ℚ)) * x := by
            rw [inv_mul_cancel₀ hn0, map_one]
        _ = algebraMap ℚ RQ (n : ℚ)⁻¹ * (x * algebraMap ℚ RQ (n : ℚ)) := by
            rw [map_mul]; ring
    rw [hx_eq]
    exact A.smul_mem (hR_mem r) (n : ℚ)⁻¹
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal RQ
  let K₀ := RQ ⧸ 𝔪
  let : Field K₀ := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℚ K₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪) Ideal.Quotient.mk_surjective
  have hK₀_fin : Module.Finite ℚ K₀ := finite_of_finite_type_of_isJacobsonRing ℚ K₀
  have hK₀_cz : CharZero K₀ := by
    have hinj : Function.Injective (algebraMap ℚ K₀) := RingHom.injective (algebraMap ℚ K₀)
    refine ⟨fun a b hab ↦ Nat.cast_injective (R := ℚ) (hinj ?_)⟩
    simpa only [map_natCast] using hab
  let ψ : R →+* K₀ := (Ideal.Quotient.mk 𝔪).comp (algebraMap R RQ)
  let P : Ideal R := RingHom.ker ψ
  have : P.IsPrime := RingHom.ker_isPrime ψ
  let S := R ⧸ P
  have hS_interp : Interpretable Language.ring S Language.ring R :=
    interpretable_quotient_of_isNoetherianRing P
  have hS_fg : IsFinitelyGeneratedRing S :=
    hfg.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℤ S := (isFinitelyGeneratedRing_iff_finiteType_int S).mp hS_fg
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let ι : S →+* K₀ := Ideal.Quotient.lift P ψ (fun _ h ↦ h)
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let K := FractionRing S
  let j : K →+* K₀ := IsFractionRing.lift hι_inj
  have hj_inj : Function.Injective j := RingHom.injective j
  have hK_cz : CharZero K := ⟨fun a b hab ↦
    Nat.cast_injective (R := K₀) (by simpa only [map_natCast] using congrArg j hab)⟩
  have hK_fin : FiniteDimensional ℚ K := by
    let jLin : K →ₗ[ℚ] K₀ :=
      { toFun := j
        map_add' := map_add j
        map_smul' := fun q x ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          have h1 : j (algebraMap ℚ K q) = (q : K₀) := by
            have hqK : algebraMap ℚ K q = (q : K) := by simp
            rw [hqK, map_ratCast]
          rw [h1]
          have hden0 : ((q.den : ℕ) : K₀) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
          apply mul_left_cancel₀ hden0
          have hL : ((q.den : ℕ) : K₀) * ((q : K₀) * j x) = (q.num : K₀) * j x := by
            rw [← mul_assoc, ← Rat.cast_natCast, ← Rat.cast_mul, mul_comm (q.den : ℚ),
              Rat.mul_den_eq_num, Rat.cast_intCast]
          have hR : ((q.den : ℕ) : K₀) * (q • j x) = (q.num : K₀) * j x := by
            rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (q.den : ℚ),
              Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
          rw [hL, hR] }
    exact Module.Finite.of_injective jLin hj_inj
  have : NumberField K := ⟨⟩
  let O : Subring K := (algebraMap (𝓞 K) K).range
  let D : Subring K := (algebraMap S K).range ⊔ O
  have hO_fin : Module.Finite ℤ O := by
    have hfgO : Module.Finite ℤ (𝓞 K) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    let fOlin : 𝓞 K →ₗ[ℤ] O :=
      { toFun := fun o ↦ ⟨algebraMap (𝓞 K) K o, ⟨o, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
        map_smul' := fun z x ↦ Subtype.ext (by simp) }
    have hsurj : Function.Surjective fOlin := by
      rintro ⟨_, o, rfl⟩
      exact ⟨o, rfl⟩
    exact Module.Finite.of_surjective fOlin hsurj
  obtain ⟨c, hc0, hclear⟩ := exists_mul_subset_of_finite_int (S := S) (K := K) O
  let fS : S →+* D :=
    (algebraMap S K).codRestrict D (fun s ↦
      le_sup_left (a := (algebraMap S K).range) (b := O) ⟨s, rfl⟩)
  algebraize [fS]
  have hD_interp : Interpretable Language.ring D Language.ring S :=
    interpretable_overring_of_mul_subset
      (fun x y hxy ↦ IsFractionRing.injective S K (congrArg Subtype.val hxy)) hc0
      (fun d ↦ by
        obtain ⟨s, hs⟩ := hclear d
        exact ⟨s, Subtype.ext hs⟩)
  obtain ⟨b, hb0, ⟨e⟩⟩ := exists_localization_away_of_overring (S := S) (K := K) hS_fg
  have hloc_interp : Interpretable Language.ring (Localization.Away b) Language.ring D :=
    (interpretable_congr e.symm (RingEquiv.refl D)).mp (Interpretable.refl Language.ring D)
  exact ⟨K, inferInstance, inferInstance, b, hb0, (hloc_interp.trans hD_interp).trans hS_interp⟩

end CharZeroReduction

/-! ### Positive-characteristic reduction to a finite domain over `(ZMod p)[X]` -/

section PosCharReduction

/-- **Positive-characteristic reduction**: any infinite finitely generated integral domain `R` of
prime characteristic `p` interprets an integral domain `S` that is a finite injective
`(ZMod p)[X]`-algebra. -/
theorem exists_finite_over_poly_interpretable (R : Type) [CommRing R] [IsDomain R] [Infinite R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hfg : IsFinitelyGeneratedRing R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial (ZMod p)) S),
      Function.Injective (algebraMap (Polynomial (ZMod p)) S) ∧
      Module.Finite (Polynomial (ZMod p)) S ∧
      Interpretable Language.ring S Language.ring R := by
  classical
  algebraize [ZMod.castHom (dvd_refl p) R]
  have hR_ft : Algebra.FiniteType (ZMod p) R := by
    obtain ⟨T, hT⟩ := hfg
    refine ⟨⟨T, top_unique fun r _ ↦ ?_⟩⟩
    have hr : r ∈ Subring.closure (T : Set R) := hT.symm ▸ Subring.mem_top r
    have hle : Subring.closure (T : Set R) ≤ (Algebra.adjoin (ZMod p) (T : Set R)).toSubring :=
      Subring.closure_le.mpr Algebra.subset_adjoin
    exact hle hr
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (ZMod p) R
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg (ZMod p) R
  have hs_pos : 0 < s := by
    by_contra hs0
    have hsz : s = 0 := Nat.eq_zero_of_not_pos hs0
    subst hsz
    algebraize [g.toRingHom]
    have : Module.Finite (MvPolynomial (Fin 0) (ZMod p)) R :=
      RingHom.finite_algebraMap.mp hg_fin
    have hfinM : Finite (MvPolynomial (Fin 0) (ZMod p)) :=
      Finite.of_equiv (ZMod p) (MvPolynomial.isEmptyAlgEquiv (ZMod p) (Fin 0)).symm.toEquiv
    have hfinR : Finite R := Module.finite_of_finite (MvPolynomial (Fin 0) (ZMod p))
    exact not_finite R
  let i0 : Fin s := ⟨0, hs_pos⟩
  let π : MvPolynomial (Fin s) (ZMod p) →ₐ[ZMod p] Polynomial (ZMod p) :=
    MvPolynomial.aeval (fun i : Fin s ↦ if i = i0 then Polynomial.X else 0)
  have hπ_surj : Function.Surjective π := by
    intro f
    refine ⟨Polynomial.aeval (MvPolynomial.X i0) f, ?_⟩
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
    | monomial n a =>
      simp [π, Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  let 𝔭 : Ideal (MvPolynomial (Fin s) (ZMod p)) := RingHom.ker π.toRingHom
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime π.toRingHom
  let e_quot : (MvPolynomial (Fin s) (ZMod p) ⧸ 𝔭) ≃+* Polynomial (ZMod p) :=
    (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).toRingEquiv
  algebraize [g.toRingHom]
  have hR_fin_mv : Module.Finite (MvPolynomial (Fin s) (ZMod p)) R :=
    RingHom.finite_algebraMap.mp hg_fin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) (ZMod p)) R := Algebra.IsIntegral.of_finite _ _
  have hker_le : RingHom.ker (algebraMap (MvPolynomial (Fin s) (ZMod p)) R) ≤ 𝔭 := by
    intro x hx
    have hx0 : x = 0 := hg_inj (hx.trans (map_zero g).symm)
    simp [hx0]
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭 (S := R) hker_le
  let S := R ⧸ Q
  have hS_interp : Interpretable Language.ring S Language.ring R :=
    interpretable_quotient_of_isNoetherianRing Q
  let h_map : (MvPolynomial (Fin s) (ZMod p) ⧸ 𝔭) →+* S :=
    Ideal.quotientMap Q g.toRingHom (le_of_eq hQ_under.symm)
  have hh_inj : Function.Injective h_map := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrQ : g r ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hr𝔭 : r ∈ 𝔭 := hQ_under ▸ hrQ
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr𝔭
  let algMapPoly : Polynomial (ZMod p) →+* S := h_map.comp e_quot.symm.toRingHom
  have halg_inj : Function.Injective algMapPoly := hh_inj.comp e_quot.symm.injective
  algebraize [algMapPoly]
  have hS_fin : Module.Finite (Polynomial (ZMod p)) S := by
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin s) (ZMod p)) (M := R)
    have hspan_mem : ∀ r : R, r ∈ Submodule.span (MvPolynomial (Fin s) (ZMod p)) (B : Set R) →
        Ideal.Quotient.mk Q r ∈
          Submodule.span (Polynomial (ZMod p)) ((B.image (Ideal.Quotient.mk Q)) : Set S) := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (by
          simp only [Finset.coe_image]
          exact ⟨x, hx, rfl⟩)
      | zero => simp
      | add x₁ x₂ _ _ hx₁ hx₂ => simpa [map_add] using Submodule.add_mem _ hx₁ hx₂
      | smul a x _ hx =>
        have hsm : Ideal.Quotient.mk Q (a • x) = (π a) • Ideal.Quotient.mk Q x := by
          change Ideal.Quotient.mk Q (g a * x) =
            h_map (e_quot.symm (π a)) * Ideal.Quotient.mk Q x
          have heq : e_quot.symm (π a) = Ideal.Quotient.mk 𝔭 a :=
            e_quot.symm_apply_eq.mpr rfl
          rw [heq, map_mul]
          rfl
        rw [hsm]
        exact Submodule.smul_mem _ (π a) hx
    refine Module.Finite.of_fg_top ⟨B.image (Ideal.Quotient.mk Q), top_unique fun y _ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hspan_mem r (hB.symm ▸ Submodule.mem_top)
  exact ⟨S, inferInstance, inferInstance, inferInstance, halg_inj, hS_fin, hS_interp⟩

end PosCharReduction

end FirstOrder.Ring
