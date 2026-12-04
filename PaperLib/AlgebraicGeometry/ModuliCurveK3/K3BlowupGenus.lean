module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3BlowupChart
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Blowup Genus-Zero Criterion for Two-Dimensional Regular Local Rings

This module proves `blowup_genus_eq_zero_of_notMem_and_inv`: if `R` is a two-dimensional regular
local `ℂ`-algebra with fraction field `K` and residue field `ℂ`, `F` is a `ℂ`-sub-function-field
of `K`, and `x ∈ F` is transcendental over `ℂ` with `x ∉ R` and `x⁻¹ ∉ R`, then
`TauCeti.genus ℂ F = 0`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace AlgebraicGeometry.K3Projective

noncomputable section

section BlowupGenus

/-- **Resolving blowup case**: if in `Su = R[v/u]` we have `x = a₁ / b₁` with `ψ b₁ ≠ 0` and
`ψ a₁` not a `ℂ`-scalar multiple of `ψ b₁`, then `F` embeds into `RatFunc ℂ` and has genus `0`. -/
private lemma blowup_resolving_genus_zero
    {K F : Type} [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F]
    [Algebra F K] [IsScalarTower ℂ F K]
    (hF : TauCeti.IsFunctionField ℂ F)
    {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Algebra R K] [IsFractionRing R K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hnoeth_Su : IsNoetherianRing
      (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)))
    {x : F} (hx : Transcendental ℂ x)
    {a₁ b₁ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)}
    (hb₁_ne : ψ b₁ ≠ 0)
    (hx_eq : algebraMap F K x = (a₁ : K) / (b₁ : K))
    (hnot_const : ¬ ∃ c : ℂ, ψ a₁ = Polynomial.C c * ψ b₁) :
    TauCeti.genus ℂ F = 0 := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let w : K := algebraMap R K v / algebraMap R K u
  let Su := Algebra.adjoin R ({w} : Set K)
  let uS : Su := algebraMap R Su u
  let pE : Ideal Su := Ideal.span {uS}
  have hpE_prime : pE.IsPrime := by
    change (Ideal.span {uS}).IsPrime
    rw [← hψ_ker]
    exact RingHom.ker_isPrime ψ.toRingHom
  let _ : pE.IsPrime := hpE_prime
  let A := Localization.AtPrime pE
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing pE.primeCompl A hnoeth_Su
  have hmaxA : IsLocalRing.maximalIdeal A = Ideal.span {algebraMap Su A uS} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pE A, Ideal.map_span]
    simp
  have hspanA : (IsLocalRing.maximalIdeal A).spanFinrank ≤ 1 := by
    rw [hmaxA]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (by simp)
  have hmaxA_ne_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    have huA : algebraMap Su A uS ∈ IsLocalRing.maximalIdeal A := by
      rw [hmaxA]; exact Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at huA
    have hinj : Function.Injective (algebraMap Su A) :=
      IsLocalization.injective A pE.primeCompl_le_nonZeroDivisors
    exact huK (congrArg Subtype.val (hinj (huA.trans (map_zero _).symm)))
  have hone_le : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
    let c : LTSeries (PrimeSpectrum A) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩,
          ⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          exact bot_lt_iff_ne_bot.mpr hmaxA_ne_bot }
    have hle := Order.LTSeries.length_le_krullDim c
    simpa [ringKrullDim, c] using hle
  have hdimA : ringKrullDim A = 1 :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal A).trans (by exact_mod_cast hspanA))
      hone_le
  have _ : IsRegularLocalRing A :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A (by rw [hdimA]; exact_mod_cast hspanA)
  have _ : IsDiscreteValuationRing A :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdimA
  obtain ⟨algAK, hst_C, hst_Su, hfracAK⟩ := blowup_localization_fractionRing pE
  let _ : Algebra A K := algAK
  let _ : IsScalarTower ℂ A K := hst_C
  let _ : IsScalarTower Su A K := hst_Su
  let _ : IsFractionRing A K := hfracAK
  have hAK_inj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hmem_or_inv : ∀ z : K, z ∈ (algebraMap A K).range ∨ z⁻¹ ∈ (algebraMap A K).range := by
    intro z
    rcases ValuationRing.isInteger_or_isInteger A z with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩
  let VF : ValuationSubring F :=
    { toSubring := (algebraMap A K).range.comap (algebraMap F K)
      mem_or_inv_mem' := fun y ↦ by
        rcases hmem_or_inv (algebraMap F K y) with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [map_inv₀] using h) }
  have hC_VF : ∀ c : ℂ, algebraMap ℂ F c ∈ VF := fun c ↦
    ⟨algebraMap ℂ A c, by rw [← IsScalarTower.algebraMap_apply ℂ A K,
      ← IsScalarTower.algebraMap_apply ℂ F K]⟩
  have hb₁_not_pE : b₁ ∉ pE := fun h ↦ by
    have hker : b₁ ∈ RingHom.ker ψ.toRingHom := by rw [hψ_ker]; exact h
    exact hb₁_ne hker
  let b₁p : pE.primeCompl := ⟨b₁, hb₁_not_pE⟩
  have hx_A : algebraMap F K x = algebraMap A K (IsLocalization.mk' A a₁ b₁p) := by
    have hb₁K : (b₁ : K) ≠ 0 := fun h0 ↦ hb₁_not_pE (by
      have : b₁ = 0 := Subtype.ext h0
      rw [this]
      exact Ideal.zero_mem pE)
    have hmul : algebraMap A K (IsLocalization.mk' A a₁ b₁p) * (b₁ : K) = (a₁ : K) := by
      have h1 : (b₁ : K) = algebraMap A K (algebraMap Su A b₁) :=
        IsScalarTower.algebraMap_apply Su A K b₁
      rw [h1, ← map_mul, IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply Su A K a₁]
      rfl
    rw [hx_eq, div_eq_iff hb₁K]
    exact hmul.symm
  have hx_VF : x ∈ VF := ⟨IsLocalization.mk' A a₁ b₁p, hx_A.symm⟩
  have hVF_top : VF = ⊤ := by
    by_contra hne
    let P := TauCeti.Place.ofValuationSubring hF hC_VF hne
    have hP_int : P.integers = VF := TauCeti.Place.integers_ofValuationSubring hF hC_VF hne
    have hP_deg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    obtain ⟨c, hc_val⟩ := (TauCeti.Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).mp
      hP_deg x (hP_int.symm ▸ hx_VF)
    let y : F := x - algebraMap ℂ F c
    let num : Su := a₁ - algebraMap ℂ Su c * b₁
    have hy_A : algebraMap F K y = algebraMap A K (IsLocalization.mk' A num b₁p) := by
      have hmk : IsLocalization.mk' A num b₁p =
          IsLocalization.mk' A a₁ b₁p - algebraMap ℂ A c := by
        apply (IsLocalization.map_units A b₁p).mul_right_cancel
        rw [IsLocalization.mk'_spec, sub_mul, IsLocalization.mk'_spec,
          IsScalarTower.algebraMap_apply ℂ Su A c, ← map_mul, ← map_sub]
      rw [hmk, map_sub, map_sub, hx_A, ← IsScalarTower.algebraMap_apply ℂ A K,
        ← IsScalarTower.algebraMap_apply ℂ F K]
    have hnum_pE : num ∈ pE := by
      have hmk_max : IsLocalization.mk' A num b₁p ∈ IsLocalRing.maximalIdeal A := by
        by_cases hy0 : y = 0
        · have h0 : IsLocalization.mk' A num b₁p = 0 :=
            hAK_inj (by rw [← hy_A, hy0, map_zero, map_zero])
          rw [h0]
          exact Ideal.zero_mem _
        · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨uA, huA⟩ := hu
          have hinv_VF : y⁻¹ ∈ VF := by
            refine ⟨(uA⁻¹ : Aˣ), ?_⟩
            have hmul : algebraMap A K (uA⁻¹ : Aˣ) * algebraMap F K y = 1 := by
              rw [hy_A, ← huA, ← map_mul, Units.inv_mul, map_one]
            rw [map_inv₀]
            exact eq_inv_of_mul_eq_one_left hmul
          have hinv_int : y⁻¹ ∈ P.integers := hP_int.symm ▸ hinv_VF
          rw [TauCeti.Place.mem_integers_iff, map_inv₀] at hinv_int
          have hvy_pos : 0 < P.valuation y :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff P.valuation).mpr hy0)
          have h1lt : (1 : WithZero (Multiplicative ℤ)) < (P.valuation y)⁻¹ :=
            one_lt_inv₀ hvy_pos |>.mpr hc_val
          exact not_lt_of_ge hinv_int h1lt
      have hnum_map : algebraMap Su A num ∈ pE.map (algebraMap Su A) := by
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal pE A]
        have := Ideal.mul_mem_right (algebraMap Su A b₁) _ hmk_max
        rwa [IsLocalization.mk'_spec] at this
      have hunder := IsLocalization.under_map_of_isPrime_disjoint pE.primeCompl A hpE_prime
        disjoint_compl_left
      rw [← hunder]
      exact hnum_map
    have hψ_num : ψ num = 0 := by
      have hker : num ∈ RingHom.ker ψ.toRingHom := by rw [hψ_ker]; exact hnum_pE
      exact hker
    apply hnot_const
    refine ⟨c, ?_⟩
    have hψc : ψ (algebraMap ℂ Su c) = Polynomial.C c := ψ.commutes c
    have : ψ a₁ - Polynomial.C c * ψ b₁ = 0 := by
      simpa [num, map_sub, map_mul, hψc] using hψ_num
    exact sub_eq_zero.mp this
  have hall_A : ∀ y : F, ∃ a : A, algebraMap A K a = algebraMap F K y := fun y ↦ by
    have : y ∈ VF := hVF_top.symm ▸ ValuationSubring.mem_top y
    exact this
  let ιF_fun : F → A := fun y ↦ Classical.choose (hall_A y)
  have hιF_spec : ∀ y : F, algebraMap A K (ιF_fun y) = algebraMap F K y :=
    fun y ↦ Classical.choose_spec (hall_A y)
  let ιF : F →ₐ[ℂ] A :=
    { toFun := ιF_fun
      map_one' := hAK_inj (by rw [hιF_spec, map_one, map_one])
      map_mul' := fun y₁ y₂ ↦ hAK_inj (by rw [hιF_spec, map_mul, map_mul, hιF_spec, hιF_spec])
      map_zero' := hAK_inj (by rw [hιF_spec, map_zero, map_zero])
      map_add' := fun y₁ y₂ ↦ hAK_inj (by rw [hιF_spec, map_add, map_add, hιF_spec, hιF_spec])
      commutes' := fun c ↦ hAK_inj (by
        rw [hιF_spec, ← IsScalarTower.algebraMap_apply ℂ A K,
          ← IsScalarTower.algebraMap_apply ℂ F K]) }
  let ψRat_base : Su →ₐ[ℂ] RatFunc ℂ :=
    (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).comp ψ
  have hψRat_unit : ∀ s : pE.primeCompl, IsUnit (ψRat_base s) := fun ⟨s, hs⟩ ↦ by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hs ?_
    have hψs : ψ s = 0 := by
      have hinj : Function.Injective (algebraMap ℂ[X] (RatFunc ℂ)) :=
        IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      exact hinj (h0.trans (map_zero _).symm)
    have hker : s ∈ RingHom.ker ψ.toRingHom := hψs
    rw [hψ_ker] at hker
    exact hker
  let ψRat : A →ₐ[ℂ] RatFunc ℂ :=
    { toRingHom := IsLocalization.lift (M := pE.primeCompl) (g := ψRat_base.toRingHom) hψRat_unit
      commutes' := fun c ↦ by
        change IsLocalization.lift hψRat_unit (algebraMap Su A (algebraMap ℂ Su c)) = _
        rw [IsLocalization.lift_eq]
        exact ψRat_base.commutes c }
  have _ : Algebra.Transcendental ℂ F := ⟨⟨x, hx⟩⟩
  exact TauCeti.genus_eq_zero_of_algHom_ratFunc (ψRat.comp ιF)

/-- Coprimality of strict transforms `(a*, b*)` in `R₁` and membership of `u` in the radical of
`Ideal.span {a*, b₁}` in `Su = R[v/u]`. -/
private lemma blowup_strict_coprime_and_rad
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hψ_w : ψ ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩ = Polynomial.X)
    (hnoeth_Su : IsNoetherianRing
      (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)))
    (h𝔪₁_max : (Ideal.span
      {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u,
       ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩}).IsMaximal)
    {a b : R} {k l : ℕ} (hlk : l < k) (hb0 : b ≠ 0)
    (hcop : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R → ¬ (a ∈ p ∧ b ∈ p))
    {a₁ b₁ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)}
    (ha₁_eq : algebraMap R _ a = algebraMap R _ u ^ k * a₁)
    (hb₁_eq : algebraMap R _ b = algebraMap R _ u ^ l * b₁)
    (hb₁_ne : ψ b₁ ≠ 0) :
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let uS : Su := algebraMap R Su u
    let wS : Su := ⟨w, Algebra.subset_adjoin rfl⟩
    let 𝔪₁ : Ideal Su := Ideal.span ({uS, wS} : Set Su)
    let _ : 𝔪₁.IsPrime := h𝔪₁_max.isPrime
    let R₁ := Localization.AtPrime 𝔪₁
    let aS : Su := uS ^ (k - l) * a₁
    let a' : R₁ := algebraMap Su R₁ aS
    let b' : R₁ := algebraMap Su R₁ b₁
    (∀ p : Ideal R₁, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R₁ → ¬ (a' ∈ p ∧ b' ∈ p)) ∧
      uS ∈ (Ideal.span ({aS, b₁} : Set Su)).radical := by
  intro w Su uS wS 𝔪₁ _ R₁ aS a' b'
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have ha_aS : algebraMap R Su a = uS ^ l * aS := by
    rw [ha₁_eq]
    change uS ^ k * a₁ = uS ^ l * (uS ^ (k - l) * a₁)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlk.le]
  have hSu_inj : Function.Injective (algebraMap Su R₁) :=
    IsLocalization.injective R₁ 𝔪₁.primeCompl_le_nonZeroDivisors
  obtain ⟨_, hdim₁, _⟩ :=
    blowup_localization_regular hdim huv hψ_ker hψ_w hnoeth_Su h𝔪₁_max
  have huS_prime : (Ideal.span {uS}).IsPrime := by
    rw [← hψ_ker]
    exact RingHom.ker_isPrime ψ.toRingHom
  have huS_le : Ideal.span {uS} ≤ 𝔪₁ :=
    (Ideal.span_singleton_le_iff_mem 𝔪₁).mpr (Ideal.subset_span (by simp))
  have huS_disj : Disjoint (𝔪₁.primeCompl : Set Su) (Ideal.span {uS} : Set Su) :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1 (huS_le hs2)
  have hcop₁ : ∀ p : Ideal R₁, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R₁ →
      ¬ (a' ∈ p ∧ b' ∈ p) := by
    intro p hp hp_bot hp_max ⟨ha'p, hb'p⟩
    let Q : Ideal Su := Ideal.under Su p
    have hQ_prime : Q.IsPrime := Ideal.IsPrime.under Su p
    have hQ_le : Q ≤ 𝔪₁ := fun s hs ↦ by
      by_contra hnot
      have hu : IsUnit (algebraMap Su R₁ s) :=
        IsLocalization.map_units R₁ (⟨s, hnot⟩ : 𝔪₁.primeCompl)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hs hu)
    by_cases huQ : uS ∈ Q
    · let p₁ : Ideal R₁ := Ideal.map (algebraMap Su R₁) (Ideal.span {uS})
      have hp₁_prime : p₁.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint 𝔪₁.primeCompl R₁ _ huS_prime huS_disj
      have hp₁_ne_bot : p₁ ≠ ⊥ := by
        intro hbot
        have hu_in : algebraMap Su R₁ uS ∈ p₁ :=
          Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
        rw [hbot, Ideal.mem_bot] at hu_in
        exact huK (congrArg Subtype.val (hSu_inj (hu_in.trans (map_zero _).symm)))
      have hp₁_le : p₁ ≤ p := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
        exact huQ
      have hp₁_eq : p₁ = p := by
        by_contra hne
        have hp₁_lt : p₁ < p := lt_of_le_of_ne hp₁_le hne
        have hp_lt_max : p < IsLocalRing.maximalIdeal R₁ :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hp_max
        let c : LTSeries (PrimeSpectrum R₁) :=
          { length := 3
            toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p₁, hp₁_prime⟩, ⟨p, hp⟩,
              ⟨IsLocalRing.maximalIdeal R₁, (IsLocalRing.maximalIdeal.isMaximal R₁).isPrime⟩]
            step := fun i ↦ by
              fin_cases i
              · exact bot_lt_iff_ne_bot.mpr hp₁_ne_bot
              · exact hp₁_lt
              · exact hp_lt_max }
        have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R₁ := by
          have hle := Order.LTSeries.length_le_krullDim c
          simpa [ringKrullDim, c] using hle
        rw [hdim₁] at h3
        exact absurd h3 (by decide)
      have hb₁_uS : b₁ ∈ Ideal.span {uS} := by
        have hunder := IsLocalization.under_map_of_isPrime_disjoint 𝔪₁.primeCompl R₁ huS_prime
          huS_disj
        rw [← hunder]
        change algebraMap Su R₁ b₁ ∈ p₁
        rw [hp₁_eq]
        exact hb'p
      have hker : b₁ ∈ RingHom.ker ψ.toRingHom := by rw [hψ_ker]; exact hb₁_uS
      exact hb₁_ne hker
    · let P : Ideal R := Ideal.under R Q
      have hP_prime : P.IsPrime := Ideal.IsPrime.under R Q
      have hP_ne_max : P ≠ IsLocalRing.maximalIdeal R := fun heq ↦ by
        have hum : u ∈ P := by rw [heq, ← huv]; exact Ideal.subset_span (by simp)
        exact huQ hum
      have haP : a ∈ P := by
        change algebraMap R Su a ∈ Q
        rw [ha_aS]
        exact Ideal.mul_mem_left Q _ ha'p
      have hbP : b ∈ P := by
        change algebraMap R Su b ∈ Q
        rw [hb₁_eq]
        exact Ideal.mul_mem_left Q _ hb'p
      have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hb0 (Ideal.mem_bot.mp (hbot ▸ hbP))
      exact hcop P hP_prime hP_ne_bot hP_ne_max ⟨haP, hbP⟩
  let J : Ideal Su := Ideal.span ({aS, b₁} : Set Su)
  have huS_rad : uS ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hJQ, hQ_prime⟩
    by_contra huQ
    let P : Ideal R := Ideal.under R Q
    have hP_prime : P.IsPrime := Ideal.IsPrime.under R Q
    have hP_ne_max : P ≠ IsLocalRing.maximalIdeal R := fun heq ↦ by
      have hum : u ∈ P := by rw [heq, ← huv]; exact Ideal.subset_span (by simp)
      exact huQ hum
    have haP : a ∈ P := by
      change algebraMap R Su a ∈ Q
      rw [ha_aS]
      exact Ideal.mul_mem_left Q _ (hJQ (Ideal.subset_span (by simp)))
    have hbP : b ∈ P := by
      change algebraMap R Su b ∈ Q
      rw [hb₁_eq]
      exact Ideal.mul_mem_left Q _ (hJQ (Ideal.subset_span (by simp)))
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hb0 (Ideal.mem_bot.mp (hbot ▸ hbP))
    exact hcop P hP_prime hP_ne_bot hP_ne_max ⟨haP, hbP⟩
  exact ⟨hcop₁, huS_rad⟩

/-- **Strict length drop to the affine blowup chart**: if `a, b ∈ 𝔪^l` (`l ≥ 1`) with strict
transforms `aS, b₁ ∈ Su = R[v/u]` satisfying `u^N ∈ (aS, b₁)` and `ψ b₁ ≠ 0` of degree `≤ l`,
then `Su ⧸ (aS, b₁)` is finite-dimensional over `ℂ` of strictly smaller dimension than
`R ⧸ (a, b)`. -/
private lemma blowup_quotient_finrank_lt
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_surj : Function.Surjective ψ)
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hψ_w : ψ ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩ = Polynomial.X)
    {a b : R} {l N : ℕ} (hl1 : 1 ≤ l)
    (hI_le : Ideal.span {a, b} ≤ IsLocalRing.maximalIdeal R ^ l)
    (hfdR : FiniteDimensional ℂ (R ⧸ Ideal.span {a, b}))
    {aS b₁ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)}
    (ha_aS : algebraMap R _ a = algebraMap R _ u ^ l * aS)
    (hb₁_eq : algebraMap R _ b = algebraMap R _ u ^ l * b₁)
    (hb₁_ne : ψ b₁ ≠ 0) (hb₁_deg : (ψ b₁).natDegree ≤ l)
    (huSN : algebraMap R _ u ^ N ∈ Ideal.span ({aS, b₁} : Set _)) :
    let Su := Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)
    FiniteDimensional ℂ (Su ⧸ Ideal.span ({aS, b₁} : Set Su)) ∧
      Module.finrank ℂ (Su ⧸ Ideal.span ({aS, b₁} : Set Su)) <
        Module.finrank ℂ (R ⧸ Ideal.span {a, b}) := by
  intro Su
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let uS : Su := algebraMap R Su u
  let wS : Su := ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩
  let J : Ideal Su := Ideal.span ({aS, b₁} : Set Su)
  have huw : uS * wS = algebraMap R Su v := by
    apply Subtype.ext
    change algebraMap R K u * (algebraMap R K v / algebraMap R K u) = algebraMap R K v
    exact mul_div_cancel₀ _ huK
  let ml : Ideal R := IsLocalRing.maximalIdeal R ^ l
  let mlC : Submodule ℂ R := ml.restrictScalars ℂ
  have hml_div : ∀ r ∈ ml, ∃ q : Su, algebraMap R Su r = uS ^ l * q := by
    intro r hr
    have hmap_le : Ideal.map (algebraMap R Su) (IsLocalRing.maximalIdeal R) ≤ Ideal.span {uS} := by
      rw [← huv, Ideal.map_span, Ideal.span_le]
      rintro y ⟨x, hx, rfl⟩
      rcases hx with hx | hx
      · rw [hx]; exact Ideal.mem_span_singleton_self uS
      · rw [hx, ← huw]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self uS)
    have hpow_le : Ideal.map (algebraMap R Su) ml ≤ Ideal.span {uS ^ l} := by
      rw [show ml = IsLocalRing.maximalIdeal R ^ l from rfl, Ideal.map_pow,
        ← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono hmap_le l
    exact Ideal.mem_span_singleton.mp (hpow_le (Ideal.mem_map_of_mem _ hr))
  have huS_ne0 : uS ≠ 0 := fun h ↦ huK (congrArg Subtype.val h)
  let φ₀_fun : mlC → Su := fun r ↦ Classical.choose (hml_div r.1 r.2)
  have hφ₀_spec : ∀ r : mlC, algebraMap R Su r.1 = uS ^ l * φ₀_fun r :=
    fun r ↦ Classical.choose_spec (hml_div r.1 r.2)
  have hφ₀_uniq : ∀ (r : mlC) (q : Su), algebraMap R Su r.1 = uS ^ l * q → φ₀_fun r = q :=
    fun r q hq ↦ mul_left_cancel₀ (pow_ne_zero l huS_ne0) ((hφ₀_spec r).symm.trans hq)
  let φ₀ : mlC →ₗ[ℂ] Su :=
    { toFun := φ₀_fun
      map_add' := fun r₁ r₂ ↦ hφ₀_uniq (r₁ + r₂) (φ₀_fun r₁ + φ₀_fun r₂) <| by
        rw [mul_add, ← hφ₀_spec r₁, ← hφ₀_spec r₂, ← map_add]; rfl
      map_smul' := fun c r ↦ hφ₀_uniq (c • r) (c • φ₀_fun r) <| by
        change algebraMap R Su (c • r.1) = uS ^ l * (c • φ₀_fun r)
        have hc : algebraMap R Su (c • r.1) = algebraMap ℂ Su c * algebraMap R Su r.1 := by
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ R Su]
        rw [hc, hφ₀_spec r, Algebra.smul_def]
        ring }
  have hφ₀_lift : ∀ P : ℂ[X], P.natDegree ≤ l → ∃ r : mlC, ψ (φ₀ r) = P := by
    intro P hPdeg
    have hum : u ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
    have hvm : v ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
    let rval : R := ∑ j ∈ Finset.range (l + 1),
      algebraMap ℂ R (P.coeff j) * v ^ j * u ^ (l - j)
    have hr_mem : rval ∈ ml := by
      refine Ideal.sum_mem _ fun j hj ↦ ?_
      have hjle : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hvu : v ^ j * u ^ (l - j) ∈ IsLocalRing.maximalIdeal R ^ (j + (l - j)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hvm j) (Ideal.pow_mem_pow hum (l - j))
      rw [Nat.add_sub_of_le hjle] at hvu
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ hvu
    let q : Su := ∑ j ∈ Finset.range (l + 1), algebraMap ℂ Su (P.coeff j) * wS ^ j
    have hq_eq : algebraMap R Su rval = uS ^ l * q := by
      simp only [rval, q, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_mul, map_pow, map_pow, ← IsScalarTower.algebraMap_apply ℂ R Su, ← huw,
        mul_pow]
      have hpow : uS ^ j * uS ^ (l - j) = uS ^ l := by rw [← pow_add, Nat.add_sub_of_le hjle]
      calc algebraMap ℂ Su (P.coeff j) * (uS ^ j * wS ^ j) * uS ^ (l - j)
          = (uS ^ j * uS ^ (l - j)) * (algebraMap ℂ Su (P.coeff j) * wS ^ j) := by ring
        _ = uS ^ l * (algebraMap ℂ Su (P.coeff j) * wS ^ j) := by rw [hpow]
    refine ⟨⟨rval, hr_mem⟩, ?_⟩
    rw [show φ₀ ⟨rval, hr_mem⟩ = q from hφ₀_uniq ⟨rval, hr_mem⟩ q hq_eq]
    have hw0' : ψ wS = Polynomial.X := hψ_w
    have hψc : ∀ c : ℂ, ψ (algebraMap ℂ Su c) = Polynomial.C c := fun c ↦ ψ.commutes c
    simp only [q, map_sum, map_mul, map_pow, hψc, hw0']
    exact (Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hPdeg)).symm
  have hstep : ∀ q : Su, ∃ (r : mlC) (j : Su) (q' : Su),
      j ∈ J ∧ q = φ₀ r + j + uS * q' := by
    intro q
    let Qp : ℂ[X] := ψ q / ψ b₁
    let rp : ℂ[X] := ψ q % ψ b₁
    have hdiv' : ψ q = ψ b₁ * Qp + rp := (EuclideanDomain.div_add_mod (ψ q) (ψ b₁)).symm
    have hrp_deg : rp.natDegree ≤ l := by
      by_cases hr0 : rp = 0
      · rw [hr0, Polynomial.natDegree_zero]; omega
      · have hlt : rp.degree < (ψ b₁).degree := Polynomial.degree_mod_lt (ψ q) hb₁_ne
        have hnat : rp.natDegree < (ψ b₁).natDegree :=
          (Polynomial.natDegree_lt_natDegree_iff hr0).mpr hlt
        omega
    obtain ⟨q₁, hq₁⟩ := hψ_surj Qp
    obtain ⟨r, hr⟩ := hφ₀_lift rp hrp_deg
    have hker : q - φ₀ r - q₁ * b₁ ∈ RingHom.ker ψ.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub, map_mul,
        hr, hq₁, hdiv']
      ring
    rw [hψ_ker, Ideal.mem_span_singleton] at hker
    obtain ⟨q', hq'⟩ := hker
    refine ⟨r, q₁ * b₁, q', Ideal.mul_mem_left J q₁ (Ideal.subset_span (by simp)), ?_⟩
    linear_combination hq'
  have hind : ∀ m : ℕ, ∀ q : Su, ∃ (r : mlC) (j : Su) (q' : Su),
      j ∈ J ∧ q = φ₀ r + j + uS ^ m * q' := by
    intro m
    induction m with
    | zero =>
      intro q
      exact ⟨0, 0, q, J.zero_mem, by simp⟩
    | succ m ih =>
      intro q
      obtain ⟨r₁, j₁, q₁, hj₁, hq₁⟩ := hstep q
      obtain ⟨r₂, j₂, q₂, hj₂, hq₂⟩ := ih q₁
      let ur₂ : mlC := ⟨u * r₂.1, Ideal.mul_mem_left _ u r₂.2⟩
      have hur₂ : φ₀ ur₂ = uS * φ₀ r₂ := hφ₀_uniq ur₂ (uS * φ₀ r₂) <| by
        change algebraMap R Su (u * r₂.1) = uS ^ l * (uS * φ₀_fun r₂)
        rw [map_mul, hφ₀_spec r₂]
        change uS * (uS ^ l * φ₀_fun r₂) = uS ^ l * (uS * φ₀_fun r₂)
        ring
      refine ⟨r₁ + ur₂, j₁ + uS * j₂, q₂,
        J.add_mem hj₁ (J.mul_mem_left uS hj₂), ?_⟩
      rw [map_add, hur₂, hq₁, hq₂, pow_succ']
      ring
  let I : Ideal R := Ideal.span {a, b}
  let Φ : mlC →ₗ[ℂ] (Su ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap.comp φ₀
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, j, q', hj, hq⟩ := hind N q
    refine ⟨r, ?_⟩
    change Ideal.Quotient.mk J (φ₀ r) = Ideal.Quotient.mk J q
    rw [hq, map_add, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hj,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (J.mul_mem_right q' huSN), add_zero, add_zero]
  let f : mlC →ₗ[ℂ] (R ⧸ I) := (Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict mlC
  have hker_le : LinearMap.ker f ≤ LinearMap.ker Φ := by
    intro r hr
    rw [LinearMap.mem_ker] at hr ⊢
    have hrI : r.1 ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hr
    rw [Ideal.mem_span_pair] at hrI
    obtain ⟨c, d, hcd⟩ := hrI
    have hφr : φ₀ r = algebraMap R Su c * aS + algebraMap R Su d * b₁ :=
      hφ₀_uniq r _ <| by
        rw [← hcd, map_add, map_mul, map_mul, ha_aS, hb₁_eq]
        ring
    change Ideal.Quotient.mk J (φ₀ r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hφr]
    exact J.add_mem (J.mul_mem_left _ (Ideal.subset_span (by simp)))
      (J.mul_mem_left _ (Ideal.subset_span (by simp)))
  have hrange_lt : LinearMap.range f < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h1 : (Ideal.Quotient.mk I 1 : R ⧸ I) ∈ LinearMap.range f := htop.symm ▸ trivial
    obtain ⟨r, hr1⟩ := h1
    have hr1' : Ideal.Quotient.mk I r.1 = Ideal.Quotient.mk I 1 := hr1
    have hsub : 1 - r.1 ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp <| by
      rw [map_sub, hr1', sub_self]
    have h1_ml : (1 : R) ∈ IsLocalRing.maximalIdeal R ^ l := by
      have := Ideal.add_mem _ (hI_le hsub) r.2
      simpa using this
    have h1_m : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_le_self (by omega) h1_ml
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  have hrange_lt_fin : Module.finrank ℂ (LinearMap.range f) < Module.finrank ℂ (R ⧸ I) := by
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hrange_lt
  let descQ : (mlC ⧸ LinearMap.ker f) →ₗ[ℂ] (Su ⧸ J) :=
    Submodule.liftQ (LinearMap.ker f) Φ hker_le
  have hdescQ_surj : Function.Surjective descQ := fun z ↦ by
    obtain ⟨r, rfl⟩ := hΦ_surj z
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  let desc : LinearMap.range f →ₗ[ℂ] (Su ⧸ J) :=
    descQ.comp f.quotKerEquivRange.symm.toLinearMap
  have hdesc_surj : Function.Surjective desc :=
    hdescQ_surj.comp f.quotKerEquivRange.symm.surjective
  have _ : FiniteDimensional ℂ (Su ⧸ J) := Module.Finite.of_surjective desc hdesc_surj
  exact ⟨‹FiniteDimensional ℂ (Su ⧸ J)›,
    (LinearMap.finrank_le_finrank_of_surjective hdesc_surj).trans_lt hrange_lt_fin⟩

/-- Passing from `A ⧸ J` to the localized quotient `A_p ⧸ J₁` (where `J₁ = J A_p`) preserves
finite `ℂ`-dimension and cannot increase `ℂ`-finrank. -/
private lemma finrank_quotient_localization_le
    {A : Type} [CommRing A] [Algebra ℂ A]
    (J p : Ideal A) [p.IsPrime] [FiniteDimensional ℂ (A ⧸ J)]
    (J₁ : Ideal (Localization.AtPrime p))
    (hJ₁ : J.map (algebraMap A (Localization.AtPrime p)) = J₁) :
    FiniteDimensional ℂ (Localization.AtPrime p ⧸ J₁) ∧
      Module.finrank ℂ (Localization.AtPrime p ⧸ J₁) ≤ Module.finrank ℂ (A ⧸ J) := by
  subst hJ₁
  let R₁ := Localization.AtPrime p
  let J₁ : Ideal R₁ := J.map (algebraMap A R₁)
  let gRing : (A ⧸ J) →+* (R₁ ⧸ J₁) :=
    Ideal.quotientMap J₁ (algebraMap A R₁) Ideal.le_comap_map
  have hg_surj : Function.Surjective gRing :=
    surjective_quotient_to_localization J p inferInstance
  let gLin : (A ⧸ J) →ₗ[ℂ] (R₁ ⧸ J₁) :=
    { toFun := gRing
      map_add' := gRing.map_add
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        have h1 : gRing (algebraMap ℂ (A ⧸ J) c) = algebraMap ℂ (R₁ ⧸ J₁) c := by
          change Ideal.Quotient.mk J₁ (algebraMap A R₁ (algebraMap ℂ A c)) =
            Ideal.Quotient.mk J₁ (algebraMap ℂ R₁ c)
          rw [← IsScalarTower.algebraMap_apply ℂ A R₁]
        rw [h1] }
  have hgLin_surj : Function.Surjective gLin := hg_surj
  have _ : FiniteDimensional ℂ (R₁ ⧸ J₁) := Module.Finite.of_surjective gLin hgLin_surj
  exact ⟨‹FiniteDimensional ℂ (R₁ ⧸ J₁)›, LinearMap.finrank_le_finrank_of_surjective hgLin_surj⟩

/-- **Strict length drop under blowup**: for coprime `a ∈ 𝔪^k \ 𝔪^(k+1)` and
`b ∈ 𝔪^l \ 𝔪^(l+1)` with `k > l ≥ 1` and strict transform `b₁ ∈ 𝔪₁ = (u, v/u)`, the strict
transforms `(a*, b*) = (a/u^l, b/u^l)` in `R₁ = R[v/u]_{𝔪₁}` are coprime in `maximalIdeal R₁`
with strictly smaller `ℂ`-dimension `dim_ℂ (R₁ ⧸ (a*, b*)) < dim_ℂ (R ⧸ (a, b))`. -/
private lemma blowup_strict_finrank_drop
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_surj : Function.Surjective ψ)
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hψ_w : ψ ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩ = Polynomial.X)
    (hnoeth_Su : IsNoetherianRing
      (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)))
    (h𝔪₁_max : (Ideal.span
      {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u,
       ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩}).IsMaximal)
    {a b : R} {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (ha_in : a ∈ IsLocalRing.maximalIdeal R ^ k)
    (hb_in : b ∈ IsLocalRing.maximalIdeal R ^ l) (hb0 : b ≠ 0)
    (hcop : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R → ¬ (a ∈ p ∧ b ∈ p))
    (hfdR : FiniteDimensional ℂ (R ⧸ Ideal.span {a, b}))
    {a₁ b₁ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)}
    (ha₁_eq : algebraMap R _ a = algebraMap R _ u ^ k * a₁)
    (hb₁_eq : algebraMap R _ b = algebraMap R _ u ^ l * b₁)
    (hb₁_ne : ψ b₁ ≠ 0) (hb₁_deg : (ψ b₁).natDegree ≤ l)
    (hb₁_mem : b₁ ∈ Ideal.span
      {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u,
       ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩}) :
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let uS : Su := algebraMap R Su u
    let wS : Su := ⟨w, Algebra.subset_adjoin rfl⟩
    let 𝔪₁ : Ideal Su := Ideal.span {uS, wS}
    let _ : 𝔪₁.IsPrime := h𝔪₁_max.isPrime
    let R₁ := Localization.AtPrime 𝔪₁
    let aS : Su := uS ^ (k - l) * a₁
    let a' : R₁ := algebraMap Su R₁ aS
    let b' : R₁ := algebraMap Su R₁ b₁
    a' ∈ IsLocalRing.maximalIdeal R₁ ∧ b' ∈ IsLocalRing.maximalIdeal R₁ ∧ b' ≠ 0 ∧
      (∀ p : Ideal R₁, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R₁ → ¬ (a' ∈ p ∧ b' ∈ p)) ∧
      FiniteDimensional ℂ (R₁ ⧸ Ideal.span {a', b'}) ∧
      Module.finrank ℂ (R₁ ⧸ Ideal.span {a', b'}) <
        Module.finrank ℂ (R ⧸ Ideal.span {a, b}) := by
  intro w Su uS wS 𝔪₁ _ R₁ aS a' b'
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have ha_aS : algebraMap R Su a = uS ^ l * aS := by
    rw [ha₁_eq]
    change uS ^ k * a₁ = uS ^ l * (uS ^ (k - l) * a₁)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlk.le]
  have haS_mem : aS ∈ 𝔪₁ := by
    obtain ⟨d, hd⟩ : ∃ d, k - l = d + 1 := ⟨k - l - 1, by omega⟩
    change uS ^ (k - l) * a₁ ∈ 𝔪₁
    rw [hd, pow_succ', mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have ha'_mem : a' ∈ IsLocalRing.maximalIdeal R₁ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₁ R₁]
    exact Ideal.mem_map_of_mem _ haS_mem
  have hb'_mem : b' ∈ IsLocalRing.maximalIdeal R₁ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₁ R₁]
    exact Ideal.mem_map_of_mem _ hb₁_mem
  have hSu_inj : Function.Injective (algebraMap Su R₁) :=
    IsLocalization.injective R₁ 𝔪₁.primeCompl_le_nonZeroDivisors
  have hb'_ne : b' ≠ 0 := fun h0 ↦ by
    have hb₁0 : b₁ = 0 := hSu_inj (h0.trans (map_zero _).symm)
    have hbK0 : algebraMap R K b = 0 := by
      have := congrArg Subtype.val hb₁_eq
      simpa [hb₁0] using this
    exact hb0 (IsFractionRing.injective R K (hbK0.trans (map_zero _).symm))
  obtain ⟨hcop₁, N, huSN⟩ := blowup_strict_coprime_and_rad hdim huv hψ_ker hψ_w hnoeth_Su h𝔪₁_max
    hlk hb0 hcop ha₁_eq hb₁_eq hb₁_ne
  have hI_le : Ideal.span {a, b} ≤ IsLocalRing.maximalIdeal R ^ l := by
    rw [Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact Ideal.pow_le_pow_right hlk.le ha_in
    · rw [hx]; exact hb_in
  obtain ⟨hfdSu, hfin_Su⟩ := blowup_quotient_finrank_lt hdim huv hψ_surj hψ_ker hψ_w hl1 hI_le hfdR
    ha_aS hb₁_eq hb₁_ne hb₁_deg huSN
  let J : Ideal Su := Ideal.span ({aS, b₁} : Set Su)
  have hJ₁_eq : J.map (algebraMap Su R₁) = Ideal.span {a', b'} := by
    simp [J, Ideal.map_span, a', b']
  obtain ⟨hfdR₁, hfin_R₁⟩ := finrank_quotient_localization_le J 𝔪₁ (Ideal.span {a', b'}) hJ₁_eq
  exact ⟨ha'_mem, hb'_mem, hb'_ne, hcop₁, hfdR₁, hfin_R₁.trans_lt hfin_Su⟩

/-- **Chart selection for blowup**: given `b ∈ 𝔪^l \ 𝔪^(l+1)` (`l ≥ 1`), there exist regular
parameters `(u', v')` spanning `𝔪` such that the strict transform `b₁'` of `b` in `R[v'/u']`
lies in the maximal ideal `(u', v'/u')`. -/
private lemma blowup_choose_chart
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap ℂ R)))
    {b : R} {l : ℕ} (hl1 : 1 ≤ l)
    (hb_in : b ∈ IsLocalRing.maximalIdeal R ^ l)
    (hb_not : b ∉ IsLocalRing.maximalIdeal R ^ (l + 1)) :
    ∃ (u' v' : R), Ideal.span {u', v'} = IsLocalRing.maximalIdeal R ∧
      let w' : K := algebraMap R K v' / algebraMap R K u'
      let Su' := Algebra.adjoin R ({w'} : Set K)
      let uS' : Su' := algebraMap R Su' u'
      let wS' : Su' := ⟨w', Algebra.subset_adjoin rfl⟩
      ∃ (ψ : Su' →ₐ[ℂ] ℂ[X]),
        Function.Surjective ψ ∧
        RingHom.ker ψ.toRingHom = Ideal.span {uS'} ∧
        ψ wS' = Polynomial.X ∧
        IsNoetherianRing Su' ∧
        (Ideal.span ({uS', wS'} : Set Su')).IsMaximal ∧
        (∀ r : R, ∃ c : ℂ, ψ (algebraMap R Su' r) = Polynomial.C c ∧
          r - algebraMap ℂ R c ∈ IsLocalRing.maximalIdeal R) ∧
        ∃ b₁ : Su',
          algebraMap R Su' b = uS' ^ l * b₁ ∧
          ψ b₁ ≠ 0 ∧ (ψ b₁).natDegree ≤ l ∧
          b₁ ∈ Ideal.span ({uS', wS'} : Set Su') := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨u, v, huv⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  obtain ⟨ψ, hψ_surj, hψ_ker, hψ_w, hnoeth_Su, h𝔪₁_max, hψ_const⟩ :=
    blowup_quotient_algHom (K := K) hdim hres huv
  obtain ⟨b₁, hb₁_eq, hb₁_ne, hb₁_deg⟩ :=
    exists_strict_transform_in_blowup hdim huv hψ_ker hψ_w hψ_const hb_in hb_not
  by_cases hdeg0 : (ψ b₁).natDegree = 0
  · -- `ψ b₁ = C c` (`c ≠ 0`): switch to the opposite chart `(v, u)`
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let c : ℂ := (ψ b₁).coeff 0
    have hψb₁ : ψ b₁ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c ≠ 0 := fun h ↦ hb₁_ne (by rw [hψb₁, h, map_zero])
    have hdiff_ker : b₁ - algebraMap ℂ Su c ∈ RingHom.ker ψ.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ψ.commutes,
        Polynomial.algebraMap_eq, hψb₁, sub_self]
    rw [hψ_ker, Ideal.mem_span_singleton] at hdiff_ker
    obtain ⟨t, ht⟩ := hdiff_ker
    have hdiff_u : algebraMap R Su (b - algebraMap ℂ R c * u ^ l) ∈
        Ideal.span {algebraMap R Su (u ^ (l + 1))} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨t, ?_⟩
      rw [map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℂ R Su, hb₁_eq, map_pow,
        pow_succ]
      have h1 : b₁ - algebraMap ℂ Su c = algebraMap R Su u * t := ht
      calc algebraMap R Su u ^ l * b₁ - algebraMap ℂ Su c * algebraMap R Su u ^ l
          = algebraMap R Su u ^ l * (b₁ - algebraMap ℂ Su c) := by ring
        _ = algebraMap R Su u ^ l * (algebraMap R Su u * t) := by rw [h1]
        _ = algebraMap R Su u ^ l * algebraMap R Su u * t := by ring
    have hdiff_ml : b - algebraMap ℂ R c * u ^ l ∈ IsLocalRing.maximalIdeal R ^ (l + 1) :=
      mem_pow_maximalIdeal_of_mem_span_pow_param hdim huv hdiff_u
    have hvu : Ideal.span {v, u} = IsLocalRing.maximalIdeal R := by
      rw [Set.pair_comm]; exact huv
    obtain ⟨ψ', hψ'_surj, hψ'_ker, hψ'_w, hnoeth', h𝔪₁'_max, hψ'_const⟩ :=
      blowup_quotient_algHom (K := K) hdim hres hvu
    obtain ⟨b₁', hb₁'_eq, hb₁'_ne, hb₁'_deg⟩ :=
      exists_strict_transform_in_blowup hdim hvu hψ'_ker hψ'_w hψ'_const hb_in hb_not
    obtain ⟨_, _, hv0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim hvu
    have hvK : algebraMap R K v ≠ 0 :=
      fun h ↦ hv0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    let w' : K := algebraMap R K u / algebraMap R K v
    let Su' := Algebra.adjoin R ({w'} : Set K)
    let vS' : Su' := algebraMap R Su' v
    let wS' : Su' := ⟨w', Algebra.subset_adjoin rfl⟩
    have hvw' : vS' * wS' = algebraMap R Su' u := by
      apply Subtype.ext
      change algebraMap R K v * (algebraMap R K u / algebraMap R K v) = algebraMap R K u
      exact mul_div_cancel₀ _ hvK
    have hmap_diff : algebraMap R Su' (b - algebraMap ℂ R c * u ^ l) ∈
        Ideal.span {vS' ^ (l + 1)} := by
      have hmap_le : Ideal.map (algebraMap R Su') (IsLocalRing.maximalIdeal R) ≤
          Ideal.span {vS'} := by
        rw [← hvu, Ideal.map_span, Ideal.span_le]
        rintro y ⟨x, hx, rfl⟩
        rcases hx with hx | hx
        · rw [hx]; exact Ideal.mem_span_singleton_self vS'
        · rw [hx, ← hvw']; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self vS')
      have hpow_le : Ideal.map (algebraMap R Su') (IsLocalRing.maximalIdeal R ^ (l + 1)) ≤
          Ideal.span {vS' ^ (l + 1)} := by
        rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
        exact Ideal.pow_right_mono hmap_le (l + 1)
      exact hpow_le (Ideal.mem_map_of_mem _ hdiff_ml)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmap_diff
    have hvS'_ne0 : vS' ≠ 0 := fun h ↦ hvK (congrArg Subtype.val h)
    have hb₁'_eq_expr : b₁' = algebraMap ℂ Su' c * wS' ^ l + vS' * d := by
      apply mul_left_cancel₀ (pow_ne_zero l hvS'_ne0)
      have h1 : algebraMap R Su' b =
          algebraMap ℂ Su' c * (vS' * wS') ^ l + vS' ^ (l + 1) * d := by
        have hd' : algebraMap R Su' b - algebraMap ℂ Su' c * algebraMap R Su' u ^ l =
            vS' ^ (l + 1) * d := by
          simpa [map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℂ R Su'] using hd
        rw [hvw']
        linear_combination hd'
      rw [← hb₁'_eq, h1, mul_pow, pow_succ]
      ring
    have hb₁'_mem : b₁' ∈ Ideal.span ({vS', wS'} : Set Su') := by
      rw [hb₁'_eq_expr]
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [pow_succ']
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      rw [← mul_assoc, mul_comm (algebraMap ℂ Su' c), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact ⟨v, u, hvu, ψ', hψ'_surj, hψ'_ker, hψ'_w, hnoeth', h𝔪₁'_max, hψ'_const,
      b₁', hb₁'_eq, hb₁'_ne, hb₁'_deg, hb₁'_mem⟩
  · -- `(ψ b₁).natDegree ≥ 1`: pick a root `α : ℂ` of `ψ b₁` and shift `v' = v - α * u`
    have hdeg_pos : 0 < (ψ b₁).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg0)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (ψ b₁) (ne_of_gt hdeg_pos)
    let v' : R := v - algebraMap ℂ R α * u
    have huv' : Ideal.span {u, v'} = IsLocalRing.maximalIdeal R := by
      rw [← huv]
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro y (hy | hy)
        · rw [hy]; exact Ideal.subset_span (by simp)
        · rw [hy]
          exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        rintro y (hy | hy)
        · rw [hy]; exact Ideal.subset_span (by simp)
        · rw [hy]
          have hv_eq : v = v' + algebraMap ℂ R α * u := by simp [v']
          rw [hv_eq]
          exact Ideal.add_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    obtain ⟨ψ', hψ'_surj, hψ'_ker, hψ'_w, hnoeth', h𝔪₁'_max, hψ'_const⟩ :=
      blowup_quotient_algHom (K := K) hdim hres huv'
    obtain ⟨b₁', hb₁'_eq, hb₁'_ne, hb₁'_deg⟩ :=
      exists_strict_transform_in_blowup hdim huv' hψ'_ker hψ'_w hψ'_const hb_in hb_not
    obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
    have huK : algebraMap R K u ≠ 0 :=
      fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    let w : K := algebraMap R K v / algebraMap R K u
    let w' : K := algebraMap R K v' / algebraMap R K u
    have hw'_eq : w' = w - algebraMap ℂ K α := by
      simp only [w', w, v', map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ R K]
      field_simp [huK]
    have hSu_eq : Algebra.adjoin R ({w'} : Set K) = Algebra.adjoin R ({w} : Set K) := by
      refine le_antisymm ?_ ?_
      · rw [Algebra.adjoin_le_iff]
        rintro y rfl
        rw [hw'_eq, IsScalarTower.algebraMap_apply ℂ R K α]
        exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl)
          (Subalgebra.algebraMap_mem _ (algebraMap ℂ R α))
      · rw [Algebra.adjoin_le_iff]
        rintro y rfl
        have hw_eq : w = w' + algebraMap ℂ K α := by linear_combination -hw'_eq
        rw [hw_eq, IsScalarTower.algebraMap_apply ℂ R K α]
        exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl)
          (Subalgebra.algebraMap_mem _ (algebraMap ℂ R α))
    -- Compare `ev0' = eval 0 ∘ ψ'` and `evα = eval α ∘ ψ` on the same subalgebra `Su' = Su`
    let eSub : Algebra.adjoin R ({w'} : Set K) ≃ₐ[ℂ] Algebra.adjoin R ({w} : Set K) :=
      { toFun := fun y ↦ ⟨y.1, hSu_eq ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hSu_eq.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hb₁'_val : eSub b₁' = b₁ := by
      apply Subtype.ext
      have h1 : algebraMap R K b = algebraMap R K u ^ l * (b₁ : K) := by
        have := congrArg Subtype.val hb₁_eq
        simpa using this
      have h2 : algebraMap R K b = algebraMap R K u ^ l * (b₁' : K) := by
        have := congrArg Subtype.val hb₁'_eq
        simpa using this
      exact mul_left_cancel₀ (pow_ne_zero l huK) (h2.symm.trans h1)
    let ev0' : Algebra.adjoin R ({w'} : Set K) →ₐ[ℂ] ℂ :=
      (Polynomial.aeval (R := ℂ) (0 : ℂ)).comp ψ'
    let evα : Algebra.adjoin R ({w'} : Set K) →ₐ[ℂ] ℂ :=
      ((Polynomial.aeval (R := ℂ) α).comp ψ).comp eSub.toAlgHom
    have hev_eq : ∀ y : Algebra.adjoin R ({w'} : Set K), ev0' y = evα y := by
      intro y
      have hy : y.1 ∈ Algebra.adjoin R ({w'} : Set K) := y.2
      induction y using Subtype.rec with
      | mk val hval =>
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hval
        · rintro z rfl
          have hw'S : ψ' ⟨w', Algebra.subset_adjoin rfl⟩ = Polynomial.X := hψ'_w
          have heSub_w' : eSub ⟨w', Algebra.subset_adjoin rfl⟩ =
              ⟨w, Algebra.subset_adjoin rfl⟩ - algebraMap ℂ _ α := by
            apply Subtype.ext
            exact hw'_eq
          have hwS : ψ ⟨w, Algebra.subset_adjoin rfl⟩ = Polynomial.X := hψ_w
          change Polynomial.aeval (0 : ℂ) (ψ' ⟨w', Algebra.subset_adjoin rfl⟩) =
            Polynomial.aeval α (ψ (eSub ⟨w', Algebra.subset_adjoin rfl⟩))
          rw [hw'S, heSub_w', map_sub, hwS, ψ.commutes, Polynomial.algebraMap_eq]
          simp
        · intro r
          obtain ⟨c, hc, hrm⟩ := hψ_const r
          obtain ⟨c', hc', hrm'⟩ := hψ'_const r
          have hcc' : c' = c := by
            have hdiff : algebraMap ℂ R (c - c') ∈ IsLocalRing.maximalIdeal R := by
              have h1 : algebraMap ℂ R (c - c') =
                  (r - algebraMap ℂ R c') - (r - algebraMap ℂ R c) := by
                rw [map_sub]; ring
              rw [h1]
              exact Ideal.sub_mem _ hrm' hrm
            by_contra hne
            have hunit : IsUnit (algebraMap ℂ R (c - c')) :=
              (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map _
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              (Ideal.eq_top_of_isUnit_mem _ hdiff hunit)
          change Polynomial.aeval (0 : ℂ) (ψ' (algebraMap R _ r)) =
            Polynomial.aeval α (ψ (algebraMap R _ r))
          rw [hc', hc, hcc']
          simp
        · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
          change ev0' (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = evα (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)
          rw [map_add, map_add, ih₁, ih₂]
        · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
          change ev0' (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = evα (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)
          rw [map_mul, map_mul, ih₁, ih₂]
    have hb₁'_ev0 : ev0' b₁' = 0 := by
      rw [hev_eq b₁']
      change Polynomial.aeval α (ψ (eSub b₁')) = 0
      rw [hb₁'_val, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id]
      exact hα
    let Su' := Algebra.adjoin R ({w'} : Set K)
    let uS' : Su' := algebraMap R Su' u
    let wS' : Su' := ⟨w', Algebra.subset_adjoin rfl⟩
    have hb₁'_mem : b₁' ∈ Ideal.span ({uS', wS'} : Set Su') := by
      have hX_dvd : Polynomial.X ∣ ψ' b₁' := Polynomial.X_dvd_iff.mpr <| by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa [ev0'] using hb₁'_ev0
      obtain ⟨q, hq⟩ := hX_dvd
      obtain ⟨z, hz⟩ := hψ'_surj q
      have hw'S : ψ' wS' = Polynomial.X := hψ'_w
      have hdiff : b₁' - wS' * z ∈ RingHom.ker ψ'.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, hw'S,
          hz, hq, sub_self]
      rw [hψ'_ker, Ideal.mem_span_singleton] at hdiff
      obtain ⟨t, ht⟩ := hdiff
      have heq : b₁' = uS' * t + wS' * z := by linear_combination ht
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    exact ⟨u, v', huv', ψ', hψ'_surj, hψ'_ker, hψ'_w, hnoeth', h𝔪₁'_max, hψ'_const,
      b₁', hb₁'_eq, hb₁'_ne, hb₁'_deg, hb₁'_mem⟩

/-- Strong induction on `n = dim_ℂ (R ⧸ (a, b))` for the blowup genus-zero theorem. -/
private lemma blowup_genus_eq_zero_aux
    {K F : Type} [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F]
    [Algebra F K] [IsScalarTower ℂ F K]
    (hF : TauCeti.IsFunctionField ℂ F)
    (n : ℕ) :
    ∀ {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
      [Algebra R K] [IsFractionRing R K] [IsScalarTower ℂ R K],
      ringKrullDim R = 2 →
      Function.Surjective ((IsLocalRing.residue R).comp (algebraMap ℂ R)) →
      ∀ {x : F}, Transcendental ℂ x →
      ∀ {a b : R}, a ∈ IsLocalRing.maximalIdeal R → b ∈ IsLocalRing.maximalIdeal R → b ≠ 0 →
      algebraMap F K x = algebraMap R K a / algebraMap R K b →
      (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R → ¬ (a ∈ p ∧ b ∈ p)) →
      FiniteDimensional ℂ (R ⧸ Ideal.span {a, b}) →
      Module.finrank ℂ (R ⧸ Ideal.span {a, b}) = n →
      TauCeti.genus ℂ F = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R _ _ _ _ _ _ hdim hres x hx a b ha_m hb_m hb0 hx_eq hcop hfdR hfin
    have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
    have hx0 : x ≠ 0 := hx.ne_zero
    have ha0 : a ≠ 0 := fun h ↦ by
      have hxK0 : algebraMap F K x = 0 := by rw [hx_eq, h, map_zero, zero_div]
      exact hx0 ((algebraMap F K).injective (hxK0.trans (map_zero _).symm))
    -- Handle the `k > l` descent step once as a local helper
    have hdescend : ∀ {x' : F} (_ : Transcendental ℂ x') {a' b' : R} {k l : ℕ},
        1 ≤ l → l < k →
        a' ∈ IsLocalRing.maximalIdeal R ^ k → b' ∈ IsLocalRing.maximalIdeal R ^ l →
        b' ∉ IsLocalRing.maximalIdeal R ^ (l + 1) → b' ≠ 0 →
        algebraMap F K x' = algebraMap R K a' / algebraMap R K b' →
        (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R → ¬ (a' ∈ p ∧ b' ∈ p)) →
        FiniteDimensional ℂ (R ⧸ Ideal.span {a', b'}) →
        Module.finrank ℂ (R ⧸ Ideal.span {a', b'}) = n →
        TauCeti.genus ℂ F = 0 := by
      intro x' hx' a' b' k l hl1 hlk ha'_k hb'_l hb'_not hb'0 hx'_eq hcop' hfd' hfin'
      obtain ⟨u', v', huv', ψ, hψ_surj, hψ_ker, hψ_w, hnoeth_Su, h𝔪₁_max, hψ_const,
        b₁, hb₁_eq, hb₁_ne, hb₁_deg, hb₁_mem⟩ :=
        blowup_choose_chart (K := K) hdim hres hl1 hb'_l hb'_not
      have ha'0 : a' ≠ 0 := fun h ↦ by
        have : algebraMap F K x' = 0 := by rw [hx'_eq, h, map_zero, zero_div]
        exact hx'.ne_zero ((algebraMap F K).injective (this.trans (map_zero _).symm))
      obtain ⟨k', hk'1, ha'_k', ha'_not'⟩ :=
        exists_ord_maximalIdeal (Ideal.pow_le_self (by omega) ha'_k) ha'0
      have hkk' : k ≤ k' := by
        by_contra hlt
        exact ha'_not' (Ideal.pow_le_pow_right (by omega) ha'_k)
      obtain ⟨a₁, ha₁_eq, _, _⟩ :=
        exists_strict_transform_in_blowup hdim huv' hψ_ker hψ_w hψ_const ha'_k' ha'_not'
      obtain ⟨ha1_m, hb1_m, hb1_ne, hcop₁, hfd₁, hlt₁⟩ :=
        blowup_strict_finrank_drop hdim huv' hψ_surj hψ_ker hψ_w hnoeth_Su h𝔪₁_max
          hl1 (lt_of_lt_of_le hlk hkk') ha'_k' hb'_l hb'0 hcop' hfd' ha₁_eq hb₁_eq hb₁_ne hb₁_deg
          hb₁_mem
      obtain ⟨hreg₁, hdim₁, hres₁⟩ :=
        blowup_localization_regular hdim huv' hψ_ker hψ_w hnoeth_Su h𝔪₁_max
      let w' : K := algebraMap R K v' / algebraMap R K u'
      let Su' := Algebra.adjoin R ({w'} : Set K)
      let uS' : Su' := algebraMap R Su' u'
      let wS' : Su' := ⟨w', Algebra.subset_adjoin rfl⟩
      let 𝔪₁ : Ideal Su' := Ideal.span ({uS', wS'} : Set Su')
      let _ : 𝔪₁.IsPrime := h𝔪₁_max.isPrime
      let R₁ := Localization.AtPrime 𝔪₁
      obtain ⟨alg₁, hst_C₁, hst_Su₁, hfrac₁⟩ := blowup_localization_fractionRing 𝔪₁
      let _ : Algebra R₁ K := alg₁
      let _ : IsScalarTower ℂ R₁ K := hst_C₁
      let _ : IsScalarTower Su' R₁ K := hst_Su₁
      let _ : IsFractionRing R₁ K := hfrac₁
      let _ : IsRegularLocalRing R₁ := hreg₁
      have hx'_eq₁ : algebraMap F K x' =
          algebraMap R₁ K (algebraMap Su' R₁ (uS' ^ (k' - l) * a₁)) /
          algebraMap R₁ K (algebraMap Su' R₁ b₁) := by
        obtain ⟨_, _, hu'0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv'
        have hu'K : algebraMap R K u' ≠ 0 :=
          fun h ↦ hu'0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
        rw [← IsScalarTower.algebraMap_apply Su' R₁ K, ← IsScalarTower.algebraMap_apply Su' R₁ K]
        have haK : algebraMap R K a' = algebraMap R K u' ^ l *
            (algebraMap R K u' ^ (k' - l) * (a₁ : K)) := by
          have := congrArg Subtype.val ha₁_eq
          have hkl : l + (k' - l) = k' := Nat.add_sub_of_le (lt_of_lt_of_le hlk hkk').le
          simpa [← mul_assoc, ← pow_add, hkl] using this
        have hbK : algebraMap R K b' = algebraMap R K u' ^ l * (b₁ : K) := by
          have := congrArg Subtype.val hb₁_eq
          simpa using this
        rw [hx'_eq, haK, hbK, mul_div_mul_left _ _ (pow_ne_zero l hu'K)]
        rfl
      exact ih _ (hfin' ▸ hlt₁) hdim₁ hres₁ hx' ha1_m hb1_m hb1_ne hx'_eq₁ hcop₁ hfd₁ rfl
    obtain ⟨k, hk1, ha_k, ha_not⟩ := exists_ord_maximalIdeal ha_m ha0
    obtain ⟨l, hl1, hb_l, hb_not⟩ := exists_ord_maximalIdeal hb_m hb0
    rcases lt_trichotomy l k with hlk | rfl | hkl
    · exact hdescend hx hl1 hlk ha_k hb_l hb_not hb0 hx_eq hcop hfdR hfin
    · -- `k = l`: check if `ψ a₁` is a `ℂ`-scalar multiple of `ψ b₁`
      obtain ⟨u, v, huv⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
      obtain ⟨ψ, _, hψ_ker, hψ_w, hnoeth_Su, _, hψ_const⟩ :=
        blowup_quotient_algHom (K := K) hdim hres huv
      obtain ⟨a₁, ha₁_eq, _, _⟩ :=
        exists_strict_transform_in_blowup hdim huv hψ_ker hψ_w hψ_const ha_k ha_not
      obtain ⟨b₁, hb₁_eq, hb₁_ne, _⟩ :=
        exists_strict_transform_in_blowup hdim huv hψ_ker hψ_w hψ_const hb_l hb_not
      by_cases hconst : ∃ c : ℂ, ψ a₁ = Polynomial.C c * ψ b₁
      · obtain ⟨c, hc⟩ := hconst
        let w : K := algebraMap R K v / algebraMap R K u
        let Su := Algebra.adjoin R ({w} : Set K)
        let x' : F := x - algebraMap ℂ F c
        have hx' : Transcendental ℂ x' := fun halg ↦ hx <| by
          have : x = x' + algebraMap ℂ F c := by simp [x']
          rw [this]
          exact halg.add (isAlgebraic_algebraMap c)
        let a' : R := a - algebraMap ℂ R c * b
        have hspan_eq : Ideal.span {a', b} = Ideal.span {a, b} := by
          refine le_antisymm ?_ ?_
          · rw [Ideal.span_le]
            rintro y (hy | hy)
            · rw [hy]
              exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
                (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            · rw [hy]; exact Ideal.subset_span (by simp)
          · rw [Ideal.span_le]
            rintro y (hy | hy)
            · rw [hy]
              have ha_eq : a = a' + algebraMap ℂ R c * b := by simp [a']
              rw [ha_eq]
              exact Ideal.add_mem _ (Ideal.subset_span (by simp))
                (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            · rw [hy]; exact Ideal.subset_span (by simp)
        have hcop' : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R →
            ¬ (a' ∈ p ∧ b ∈ p) := fun p hp hp0 hpm ⟨ha'p, hbp⟩ ↦
          hcop p hp hp0 hpm ⟨by
            have ha_eq : a = a' + algebraMap ℂ R c * b := by simp [a']
            rw [ha_eq]; exact p.add_mem ha'p (p.mul_mem_left _ hbp), hbp⟩
        have hx'_eq : algebraMap F K x' = algebraMap R K a' / algebraMap R K b := by
          have hbK : algebraMap R K b ≠ 0 :=
            fun h ↦ hb0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
          simp only [x', a', map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ R K,
            ← IsScalarTower.algebraMap_apply ℂ F K, hx_eq]
          field_simp [hbK]
        have hdiff_ker : a₁ - algebraMap ℂ Su c * b₁ ∈ RingHom.ker ψ.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
            ψ.commutes, Polynomial.algebraMap_eq, hc, sub_self]
        rw [hψ_ker, Ideal.mem_span_singleton] at hdiff_ker
        obtain ⟨t, ht⟩ := hdiff_ker
        have ha'_u : algebraMap R Su a' ∈ Ideal.span {algebraMap R Su (u ^ (l + 1))} := by
          rw [Ideal.mem_span_singleton]
          refine ⟨t, ?_⟩
          rw [show a' = a - algebraMap ℂ R c * b from rfl, map_sub, map_mul,
            ← IsScalarTower.algebraMap_apply ℂ R Su, ha₁_eq, hb₁_eq, map_pow, pow_succ]
          have h1 : a₁ - algebraMap ℂ Su c * b₁ = algebraMap R Su u * t := ht
          calc algebraMap R Su u ^ l * a₁ - algebraMap ℂ Su c * (algebraMap R Su u ^ l * b₁)
              = algebraMap R Su u ^ l * (a₁ - algebraMap ℂ Su c * b₁) := by ring
            _ = algebraMap R Su u ^ l * (algebraMap R Su u * t) := by rw [h1]
            _ = algebraMap R Su u ^ l * algebraMap R Su u * t := by ring
        have ha'_k : a' ∈ IsLocalRing.maximalIdeal R ^ (l + 1) :=
          mem_pow_maximalIdeal_of_mem_span_pow_param hdim huv ha'_u
        exact hdescend hx' hl1 (Nat.lt_succ_self l) ha'_k hb_l hb_not hb0 hx'_eq hcop'
          (hspan_eq.symm ▸ hfdR) (by rw [hspan_eq]; exact hfin)
      · -- Resolving case!
        obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
        have huK : algebraMap R K u ≠ 0 :=
          fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
        have hx_ab : algebraMap F K x = (a₁ : K) / (b₁ : K) := by
          have haK : algebraMap R K a = algebraMap R K u ^ l * (a₁ : K) := by
            simpa using congrArg Subtype.val ha₁_eq
          have hbK : algebraMap R K b = algebraMap R K u ^ l * (b₁ : K) := by
            simpa using congrArg Subtype.val hb₁_eq
          rw [hx_eq, haK, hbK, mul_div_mul_left _ _ (pow_ne_zero l huK)]
        exact blowup_resolving_genus_zero hF hdim huv hψ_ker hnoeth_Su hx hb₁_ne hx_ab hconst
    · -- `k < l`: invert `x` and swap `(a, b)`
      have hx_inv : Transcendental ℂ x⁻¹ := fun halg ↦ hx <| by
        simpa [inv_inv] using halg.inv
      have hspan_swap : Ideal.span {b, a} = Ideal.span {a, b} := by rw [Set.pair_comm]
      have hx_inv_eq : algebraMap F K x⁻¹ = algebraMap R K b / algebraMap R K a := by
        rw [map_inv₀, hx_eq, inv_div]
      have hcop_swap : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R →
          ¬ (b ∈ p ∧ a ∈ p) := fun p hp hp0 hpm ⟨hbp, hap⟩ ↦ hcop p hp hp0 hpm ⟨hap, hbp⟩
      exact hdescend hx_inv hk1 hkl hb_l ha_k ha_not ha0 hx_inv_eq hcop_swap
        (hspan_swap.symm ▸ hfdR) (by rw [hspan_swap]; exact hfin)

/-- **Blowup genus-zero criterion**: if `R` is a two-dimensional regular local `ℂ`-algebra with
fraction field `K` and residue field `ℂ`, `F` is a `ℂ`-sub-function-field of `K`, and `x ∈ F`
is transcendental over `ℂ` with `x ∉ R` and `x⁻¹ ∉ R`, then `TauCeti.genus ℂ F = 0`. -/
theorem blowup_genus_eq_zero_of_notMem_and_inv
    {K F : Type} [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F]
    [Algebra F K] [IsScalarTower ℂ F K]
    (hF : TauCeti.IsFunctionField ℂ F)
    {R : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Algebra R K] [IsFractionRing R K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap ℂ R)))
    {x : F} (hx : Transcendental ℂ x)
    (hx_not : algebraMap F K x ∉ (algebraMap R K).range)
    (hx_inv_not : (algebraMap F K x)⁻¹ ∉ (algebraMap R K).range) :
    TauCeti.genus ℂ F = 0 := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have _ : UniqueFactorizationMonoid R :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two hdim.le
  -- Write `x = a₀ / b₀` and cancel all common height-1 prime divisors by induction on factor count
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := IsLocalization.surj (nonZeroDivisors R) (algebraMap F K x)
  have hb₀0 : b₀.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₀.2
  have hx_eq₀ : algebraMap F K x = algebraMap R K a₀ / algebraMap R K b₀.1 := by
    have hbK : algebraMap R K b₀.1 ≠ 0 :=
      fun h ↦ hb₀0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    exact (eq_div_iff hbK).mpr hab₀
  have hcancel : ∀ m : ℕ, ∀ a b : R, b ≠ 0 →
      (UniqueFactorizationMonoid.factors b).card = m →
      algebraMap F K x = algebraMap R K a / algebraMap R K b →
      ∃ a' b' : R, b' ≠ 0 ∧ algebraMap F K x = algebraMap R K a' / algebraMap R K b' ∧
        ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R →
          ¬ (a' ∈ p ∧ b' ∈ p) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro a b hb0 hcard hxab
      by_cases hcop : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≠ IsLocalRing.maximalIdeal R →
          ¬ (a ∈ p ∧ b ∈ p)
      · exact ⟨a, b, hb0, hxab, hcop⟩
      · push Not at hcop
        obtain ⟨p, hp, hp0, hpm, hap, hbp⟩ := hcop
        let _ : p.IsPrime := hp
        obtain ⟨π, hπ⟩ := (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal
          hdim.le hpm).principal
        rw [Ideal.submodule_span_eq] at hπ
        have hπ0 : π ≠ 0 := fun h ↦ hp0 (by rw [hπ, h, Ideal.span_singleton_eq_bot])
        have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ hp)
        obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp (hπ ▸ hap)
        obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp (hπ ▸ hbp)
        have hb₁0 : b₁ ≠ 0 := fun h ↦ hb0 (by rw [hb₁, h, mul_zero])
        have hπK : algebraMap R K π ≠ 0 :=
          fun h ↦ hπ0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
        have hxab₁ : algebraMap F K x = algebraMap R K a₁ / algebraMap R K b₁ := by
          rw [hxab, ha₁, hb₁, map_mul, map_mul, mul_div_mul_left _ _ hπK]
        have hlt_card : (UniqueFactorizationMonoid.factors b₁).card < m := by
          rw [← hcard, hb₁]
          have hmul_fac := UniqueFactorizationMonoid.factors_mul hπ0 hb₁0
          have hcard_eq : (UniqueFactorizationMonoid.factors (π * b₁)).card =
              (UniqueFactorizationMonoid.factors π).card +
                (UniqueFactorizationMonoid.factors b₁).card := by
            rw [← Multiset.card_add]
            exact Multiset.card_eq_card_of_rel hmul_fac
          have hπ_card : 1 ≤ (UniqueFactorizationMonoid.factors π).card := by
            have hne_zero : UniqueFactorizationMonoid.factors π ≠ 0 := fun h0 ↦ by
              have hu := UniqueFactorizationMonoid.factors_prod hπ0
              rw [h0, Multiset.prod_zero] at hu
              exact hπ_prime.not_isUnit ((Associated.isUnit_iff hu).mp isUnit_one)
            exact Nat.pos_of_ne_zero (Multiset.card_eq_zero.not.mpr hne_zero)
          omega
        exact ihm _ hlt_card a₁ b₁ hb₁0 rfl hxab₁
  obtain ⟨a, b, hb0, hx_eq, hcop⟩ := hcancel _ a₀ b₀.1 hb₀0 rfl hx_eq₀
  have hb_m : b ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, rfl⟩ := hu
    apply hx_not
    refine ⟨a * (u⁻¹ : Rˣ), ?_⟩
    rw [hx_eq, map_mul, eq_div_iff (fun h ↦ hb0 (IsFractionRing.injective R K
      (h.trans (map_zero _).symm))), mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  have ha_m : a ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, rfl⟩ := hu
    apply hx_inv_not
    refine ⟨b * (u⁻¹ : Rˣ), ?_⟩
    have ha0 : (u : R) ≠ 0 := u.ne_zero
    rw [hx_eq, inv_div, map_mul, eq_div_iff (fun h ↦ ha0 (IsFractionRing.injective R K
      (h.trans (map_zero _).symm))), mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  let I : Ideal R := Ideal.span {a, b}
  have hI_rad : IsLocalRing.maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro p ⟨hIp, hp⟩
    by_cases hpm : p = IsLocalRing.maximalIdeal R
    · exact hpm.symm.le
    · have hp0 : p ≠ ⊥ := fun hbot ↦
        hb0 (Ideal.mem_bot.mp (hbot ▸ hIp (Ideal.subset_span (by simp))))
      exact absurd ⟨hIp (Ideal.subset_span (by simp)), hIp (Ideal.subset_span (by simp))⟩
        (hcop p hp hp0 hpm)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI_rad
    ((IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing)
  have hpow_bot : (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (R ⧸ I)) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr y _
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Submodule.mem_bot]
    change Ideal.Quotient.mk I (r * t) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right t I (hN hr))
  have hfdR : FiniteDimensional ℂ (R ⧸ I) :=
    finiteDimensional_of_pow_maximalIdeal_smul_eq_bot hres hpow_bot
  exact blowup_genus_eq_zero_aux hF _ hdim hres hx ha_m hb_m hb0 hx_eq hcop hfdR rfl

end BlowupGenus

end

end AlgebraicGeometry.K3Projective
