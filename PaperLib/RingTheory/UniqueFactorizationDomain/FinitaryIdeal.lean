/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import TauCeti.RingTheory.HahnSeries.Valuation

import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Divisorial and Finitary Ideal Characterizations of GCD and Unique Factorization Domains

Let $R$ be an integral domain with fraction field $K$. Without Noetherian or Krull altitude
hypotheses, divisorial closure $I \mapsto I_v = (I^{-1})^{-1}$ alone does not detect ascending
chains of principal ideals; replacing $I_v$ by its finitary companion $I_t$ yields both the
Jaffard–Gilmer characterization of GCD domains and the Kang–Zafrullah characterization of unique
factorization domains. All results are proved under standard Lean axioms.

1. **Principal scaling, integral reduction, and chain stability**: scaling equivariance of $I_t$,
   invariance of `IsDivisorial` and `IsTClosed` under nonzero principal scaling, equivalence of
   fractional and integral principality criteria, and chain stability of $t$-closed integral ideals.
2. **Jaffard–Gilmer divisorial characterization of GCD domains**: explicit GCD formulas
   $(a_1, \dots, a_n)_v = (\mathrm{gcd}(a_1, \dots, a_n))$ and $(a, b)_v = (\mathrm{gcd}(a, b))$,
   and the 4-way equivalence between `IsGCDMonoid R` and principality of $I_v$ on finitely
   generated fractional, finitely generated integral, or two-generated ideals.
3. **Primality of maximal disjoint finitary ideals**: for any submonoid $S \subseteq R$ with
   $0 \notin S$, the poset `PaperLib.Ideal.disjointTClosedSet K S` of $t$-closed integral ideals
   disjoint from $S$ satisfies Zorn's lemma and every maximal element is prime.
4. **Kang–Zafrullah finitary ideal characterization of UFDs**: the 5-way equivalence between
   `UniqueFactorizationMonoid R`, `IsGCDMonoid R ∧ WfDvdMonoid R`, and principality of all
   $t$-closed fractional ideals, all $t$-closed integral ideals, or all nonzero prime $t$-ideals,
   together with the divisorial equivalence under `[WfDvdMonoid R]`.
5. **Real-exponent Hahn-series separation witness**: over `(HahnSeries.valuation ℝ ℚ).integer`,
   every divisorial fractional or integral ideal is principal ($I_v = t^{\inf E(I)} V$ for
   $I \ne 0$), while the maximal ideal $\mathfrak{m}$ is a nonzero prime $t$-ideal with
   $\mathfrak{m}_v = V$ that is neither divisorial nor principal, and $V$ fails `WfDvdMonoid` and
   `UniqueFactorizationMonoid`.

## Main definitions

- `PaperLib.Ideal.disjointTClosedSet`: the poset of $t$-closed integral ideals disjoint from a
  multiplicative submonoid $S \subseteq R$.
- `PaperLib.HahnSeries.supportOrderSet`: the set of finite support orders of nonzero elements of a
  fractional ideal over `(HahnSeries.valuation ℝ ℚ).integer`.
- `PaperLib.HahnSeries.dyadicMonomial`: the dyadic monomial $t^{1/2^n}$ in
  `(HahnSeries.valuation ℝ ℚ).integer`.

## Main results

- `PaperLib.FractionalIdeal.tStarOperation_spanSingleton_mul`,
  `PaperLib.FractionalIdeal.coeIdeal_isPrincipal_iff`,
  `PaperLib.FractionalIdeal.isDivisorial_spanSingleton_mul_iff`,
  `PaperLib.FractionalIdeal.isTClosed_coeIdeal_sSup`,
  `PaperLib.FractionalIdeal.isTClosed_spanSingleton_mul_iff`,
  `PaperLib.FractionalIdeal.forall_isDivisorial_isPrincipal_iff`,
  `PaperLib.FractionalIdeal.forall_isTClosed_isPrincipal_iff`.
- `PaperLib.FractionalIdeal.vClosure_coeIdeal_span_finset_eq_span_gcd`,
  `PaperLib.FractionalIdeal.vClosure_coeIdeal_span_pair_eq_span_gcd`,
  `PaperLib.IsGCDMonoid.tfae_vClosure_isPrincipal`: Jaffard–Gilmer divisorial GCD
  characterization.
- `PaperLib.Ideal.exists_le_maximal_disjointTClosedSet`,
  `PaperLib.Ideal.isPrime_of_maximal_disjointTClosedSet`: maximal disjoint $t$-ideals are prime.
- `PaperLib.UniqueFactorizationMonoid.tfae_isTClosed_isPrincipal`,
  `PaperLib.UniqueFactorizationMonoid.iff_forall_isPrime_isTClosed_isPrincipal`,
  `PaperLib.UniqueFactorizationMonoid.iff_forall_ideal_isDivisorial_isPrincipal`: Kang–Zafrullah
  finitary and divisorial UFD characterizations.
- `PaperLib.HahnSeries.vClosure_eq_spanSingleton_single_sInf`,
  `PaperLib.HahnSeries.isPrincipal_of_isDivisorial_valuation_integer_real`,
  `PaperLib.HahnSeries.isTClosed_maximalIdeal_valuation_integer_real`,
  `PaperLib.HahnSeries.vClosure_maximalIdeal_valuation_integer_real`,
  `PaperLib.HahnSeries.not_wfDvdMonoid_valuation_integer_real`,
  `PaperLib.HahnSeries.not_uniqueFactorizationMonoid_valuation_integer_real`: real-exponent
  Hahn-series separation witness.

## References

* R. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in Pure and Applied Mathematics **12**,
  Queen's University, Kingston, ON, 1968.
* N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Springer-Verlag, Berlin, 1989,
  ISBN 3-540-19371-5.
* S. Malik, J. L. Mott, and M. Zafrullah, *On $t$-invertibility*, Comm. Algebra **16** (1988),
  no. 1, 149–170, `doi:10.1080/00927878808823566`.
-/

public section

open scoped nonZeroDivisors

namespace PaperLib

/-! ### Principal scaling, integral reduction, and chain stability of finitary closure -/

namespace FractionalIdeal

open _root_.FractionalIdeal

section IntegralPrincipal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

private lemma spanSingleton_inv_mul_cancel {c : K} (hc : c ≠ 0) (I : FractionalIdeal R⁰ K) :
    spanSingleton R⁰ c⁻¹ * (spanSingleton R⁰ c * I) = I := by
  rw [← mul_assoc, ← _root_.map_mul, inv_mul_cancel₀ hc, _root_.map_one, one_mul]

private lemma spanSingleton_mul_right_inj {c : K} (hc : c ≠ 0) {I J : FractionalIdeal R⁰ K} :
    spanSingleton R⁰ c * I = spanSingleton R⁰ c * J ↔ I = J :=
  ⟨fun h ↦ by
    have h' := congrArg (spanSingleton R⁰ c⁻¹ * ·) h
    rwa [spanSingleton_inv_mul_cancel hc, spanSingleton_inv_mul_cancel hc] at h',
    fun h ↦ by rw [h]⟩

private lemma coeIdeal_le_coeIdeal_iff {I J : Ideal R} :
    (I : FractionalIdeal R⁰ K) ≤ (J : FractionalIdeal R⁰ K) ↔ I ≤ J :=
  coeIdeal_le_coeIdeal' R⁰ le_rfl

/-- An integral ideal $J \subseteq R$ is principal iff its fractional image in $K$ is principal. -/
theorem coeIdeal_isPrincipal_iff {J : Ideal R} :
    ((J : FractionalIdeal R⁰ K) : Submodule R K).IsPrincipal ↔ J.IsPrincipal := by
  rw [isPrincipal_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨a, ha⟩⟩ ↦
    ⟨algebraMap R K a, by rw [ha, coeIdeal_span_singleton]⟩⟩
  obtain ⟨a, -, rfl⟩ := (mem_coeIdeal R⁰).mp (hx ▸ mem_spanSingleton_self R⁰ x)
  exact ⟨⟨a, (coeIdeal_inj (K := K)).mp (by rw [hx, coeIdeal_span_singleton])⟩⟩

/-- An ideal $J \subseteq R$ has fractional image $(a)$ ($a \in R$) iff $J$ is principal. -/
theorem exists_coeIdeal_eq_spanSingleton_iff_isPrincipal {J : Ideal R} :
    (∃ a : R, (J : FractionalIdeal R⁰ K) = spanSingleton R⁰ (algebraMap R K a)) ↔ J.IsPrincipal :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, (coeIdeal_inj (K := K)).mp (by rwa [coeIdeal_span_singleton])⟩⟩,
    fun ⟨⟨a, ha⟩⟩ ↦ ⟨a, by rw [ha, coeIdeal_span_singleton]⟩⟩

/-- A fractional ideal $I \le 1$ is principal iff $I$ is the image of $(d)$ for some $d \in R$. -/
theorem isPrincipal_iff_exists_coeIdeal_span_singleton {I : FractionalIdeal R⁰ K} (hI : I ≤ 1) :
    (I : Submodule R K).IsPrincipal ↔
      ∃ d : R, I = ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K) := by
  rw [isPrincipal_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨d, hd⟩ ↦
    ⟨algebraMap R K d, by rwa [coeIdeal_span_singleton] at hd⟩⟩
  obtain ⟨d, rfl⟩ := (mem_one_iff R⁰).mp (hI (hx ▸ mem_spanSingleton_self R⁰ x))
  exact ⟨d, by rw [hx, coeIdeal_span_singleton]⟩

end IntegralPrincipal

section ScalingAndReduction

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private lemma eq_spanSingleton_of_num_eq (I : FractionalIdeal R⁰ K) {a : R}
    (ha : (I.num : FractionalIdeal R⁰ K) = spanSingleton R⁰ (algebraMap R K a)) :
    I = spanSingleton R⁰ ((algebraMap R K (I.den : R))⁻¹ * algebraMap R K a) := by
  have hdK : algebraMap R K (I.den : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors I.den.2
  rw [← den_mul_self_eq_num' R⁰ K I] at ha
  have hmul := congrArg (spanSingleton R⁰ (algebraMap R K (I.den : R))⁻¹ * ·) ha
  rwa [spanSingleton_inv_mul_cancel hdK, ← _root_.map_mul] at hmul

private lemma forall_closed_isPrincipal_iff (P : FractionalIdeal R⁰ K → Prop)
    (hscale : ∀ {c : K}, c ≠ 0 → ∀ {I : FractionalIdeal R⁰ K},
      P (spanSingleton R⁰ c * I) ↔ P I) :
    (∀ I : FractionalIdeal R⁰ K, P I → (I : Submodule R K).IsPrincipal) ↔
      (∀ J : Ideal R, P (J : FractionalIdeal R⁰ K) → J.IsPrincipal) := by
  refine ⟨fun h J hJ ↦ coeIdeal_isPrincipal_iff.mp (h (J : FractionalIdeal R⁰ K) hJ),
    fun h I hI ↦ ?_⟩
  have hdK : algebraMap R K (I.den : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors I.den.2
  have hnum : P (I.num : FractionalIdeal R⁰ K) := by
    rwa [← den_mul_self_eq_num' R⁰ K I, hscale hdK]
  obtain ⟨a, ha⟩ := (exists_coeIdeal_eq_spanSingleton_iff_isPrincipal (K := K)).mpr (h I.num hnum)
  exact (isPrincipal_iff I).mpr ⟨_, eq_spanSingleton_of_num_eq I ha⟩

/-- Principal scaling commutes with the $t$-operation: $((c) I)_t = (c) I_t$. -/
theorem tStarOperation_spanSingleton_mul (c : K) (I : FractionalIdeal R⁰ K) :
    tStarOperation R K (spanSingleton R⁰ c * I) = spanSingleton R⁰ c * tStarOperation R K I :=
  (tStarOperation R K).map_spanSingleton_mul c I

/-- For $c \in K^\times$, $(c) I$ is divisorial if and only if $I$ is divisorial. -/
theorem isDivisorial_spanSingleton_mul_iff {c : K} (hc : c ≠ 0) {I : FractionalIdeal R⁰ K} :
    IsDivisorial (spanSingleton R⁰ c * I) ↔ IsDivisorial I := by
  rw [isDivisorial_iff_vClosure_eq, isDivisorial_iff_vClosure_eq, vClosure_spanSingleton_mul,
    spanSingleton_mul_right_inj hc]

/-- For $c \in K^\times$, $(c) I$ is $t$-closed if and only if $I$ is $t$-closed. -/
theorem isTClosed_spanSingleton_mul_iff {c : K} (hc : c ≠ 0) {I : FractionalIdeal R⁰ K} :
    IsTClosed (spanSingleton R⁰ c * I) ↔ IsTClosed I := by
  rw [isTClosed_iff, isTClosed_iff, tStarOperation_spanSingleton_mul,
    spanSingleton_mul_right_inj hc]

/-- The zero fractional ideal is $t$-closed. -/
theorem isTClosed_zero : IsTClosed (0 : FractionalIdeal R⁰ K) := isDivisorial_zero.isTClosed

/-- Every principal fractional ideal $(x)$ is $t$-closed. -/
theorem isTClosed_spanSingleton (x : K) : IsTClosed (spanSingleton R⁰ x) :=
  (isDivisorial_spanSingleton x).isTClosed

/-- For every integral ideal $J \subseteq R$, its divisorial closure satisfies $J_v \le 1$. -/
theorem vClosure_coeIdeal_le_one (J : Ideal R) :
    vClosure R K (J : FractionalIdeal R⁰ K) ≤ 1 :=
  ((vClosure R K).monotone coeIdeal_le_one).trans_eq vClosure_one

/-- For every integral ideal $J \subseteq R$, $J_v$ is principal iff $J_v = (d)$ ($d \in R$). -/
theorem isPrincipal_vClosure_coeIdeal_iff {J : Ideal R} :
    (vClosure R K (J : FractionalIdeal R⁰ K) : Submodule R K).IsPrincipal ↔
      ∃ d : R, vClosure R K (J : FractionalIdeal R⁰ K) =
        ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K) :=
  isPrincipal_iff_exists_coeIdeal_span_singleton (vClosure_coeIdeal_le_one J)

/-- Every divisorial fractional ideal is principal iff every divisorial integral ideal is. -/
theorem forall_isDivisorial_isPrincipal_iff :
    (∀ I : FractionalIdeal R⁰ K, IsDivisorial I → (I : Submodule R K).IsPrincipal) ↔
      (∀ J : Ideal R, IsDivisorial (J : FractionalIdeal R⁰ K) → J.IsPrincipal) :=
  forall_closed_isPrincipal_iff IsDivisorial fun hc ↦ isDivisorial_spanSingleton_mul_iff hc

/-- Every $t$-closed fractional ideal is principal iff every $t$-closed integral ideal is. -/
theorem forall_isTClosed_isPrincipal_iff :
    (∀ I : FractionalIdeal R⁰ K, IsTClosed I → (I : Submodule R K).IsPrincipal) ↔
      (∀ J : Ideal R, IsTClosed (J : FractionalIdeal R⁰ K) → J.IsPrincipal) :=
  forall_closed_isPrincipal_iff IsTClosed fun hc ↦ isTClosed_spanSingleton_mul_iff hc

private lemma exists_mem_chain_finset_le {α : Type*} [Preorder α] {C : Set α} (hC_ne : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) {ι : Type*} (T : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ T, f i ∈ C) : ∃ u ∈ C, ∀ i ∈ T, f i ≤ u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨u₀, hu₀⟩ := hC_ne
    exact ⟨u₀, hu₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a s _ ih =>
    obtain ⟨u, huC, hus⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have haC : f a ∈ C := hf a (Finset.mem_insert_self a s)
    rcases hchain.total haC huC with hau | hua
    · exact ⟨u, huC, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hau) (hus i)⟩
    · exact ⟨f a, haC, fun i hi ↦
        (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ le_rfl) fun hs ↦ (hus i hs).trans hua⟩

/-- The supremum `sSup C` of any nonempty chain `C` of $t$-closed integral ideals is $t$-closed. -/
theorem isTClosed_coeIdeal_sSup {C : Set (Ideal R)} (hC_ne : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) (hclosed : ∀ J ∈ C, IsTClosed (J : FractionalIdeal R⁰ K)) :
    IsTClosed ((sSup C : Ideal R) : FractionalIdeal R⁰ K) := by
  rw [isTClosed_iff]
  refine le_antisymm ?_ ((tStarOperation R K).le_self _)
  intro x hx
  rw [tStarOperation_def, StarOperation.mem_finitary_iff] at hx
  obtain ⟨F, hF_le, ⟨T, hT⟩, hxF⟩ := hx
  have hmem : ∀ t : T, ∃ J ∈ C, (t : K) ∈ (J : FractionalIdeal R⁰ K) := fun t ↦ by
    have ht_sup : (t : K) ∈ ((sSup C : Ideal R) : FractionalIdeal R⁰ K) :=
      hF_le (by rw [← mem_coeToSubmodule, ← hT]; exact Submodule.subset_span t.2)
    obtain ⟨r, hr_sup, hrt⟩ := (mem_coeIdeal R⁰).mp ht_sup
    obtain ⟨J, hJC, hrJ⟩ := (Submodule.mem_sSup_of_directed hC_ne hchain.directedOn).mp hr_sup
    exact ⟨J, hJC, hrt ▸ mem_coeIdeal_of_mem R⁰ hrJ⟩
  choose J hJC htJ using hmem
  obtain ⟨J₀, hJ₀C, hJ_le⟩ :=
    exists_mem_chain_finset_le hC_ne hchain T.attach J fun t _ ↦ hJC t
  have hF_J₀ : F ≤ (J₀ : FractionalIdeal R⁰ K) := by
    rw [← coeToSubmodule_le_coeToSubmodule, ← hT, Submodule.span_le]
    exact fun y hy ↦ coeIdeal_le_coeIdeal_iff.mpr
      (hJ_le ⟨y, hy⟩ (Finset.mem_attach T ⟨y, hy⟩)) (htJ ⟨y, hy⟩)
  have hx_tJ₀ : x ∈ tStarOperation R K (J₀ : FractionalIdeal R⁰ K) :=
    (tStarOperation_def R K ▸ StarOperation.mem_finitary_iff).mpr ⟨F, hF_J₀, ⟨T, hT⟩, hxF⟩
  rw [isTClosed_iff.mp (hclosed J₀ hJ₀C)] at hx_tJ₀
  exact coeIdeal_le_coeIdeal_iff.mpr (le_sSup hJ₀C) hx_tJ₀

/-- Over a Bézout domain $R$, every fractional ideal $I$ in $K$ is $t$-closed. -/
theorem isTClosed_of_isBezout [IsBezout R] (I : FractionalIdeal R⁰ K) : IsTClosed I := by
  rw [isTClosed_iff]
  refine le_antisymm ?_ ((tStarOperation R K).le_self I)
  intro x hx
  rw [tStarOperation_def, StarOperation.mem_finitary_iff] at hx
  obtain ⟨F, hFI, hFFG, hxF⟩ := hx
  have hnum_fg : F.num.FG := by
    rw [← coeIdeal_fg R⁰ (IsFractionRing.injective R K), ← den_mul_self_eq_num' R⁰ K F,
      coeToSubmodule_mul, coeToSubmodule_spanSingleton]
    exact (Submodule.fg_span_singleton _).mul hFFG
  obtain ⟨a, ha⟩ := (exists_coeIdeal_eq_spanSingleton_iff_isPrincipal (K := K)).mpr
    (IsBezout.isPrincipal_of_FG F.num hnum_fg)
  have hF_eq := eq_spanSingleton_of_num_eq F ha
  rw [hF_eq, StarOperation.map_spanSingleton] at hxF
  exact hFI (hF_eq ▸ hxF)

private lemma vClosure_coeIdeal_eq_span_of_dvd {J : Ideal R} {d : R} (hJ_le : J ≤ Ideal.span {d})
    (hdvd : ∀ u v : R, v ≠ 0 → (∀ x ∈ J, u ∣ v * x) → u ∣ v * d) :
    vClosure R K (J : FractionalIdeal R⁰ K) =
      ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K) := by
  by_cases hJ : J = ⊥
  · have h0 : (0 : R) ∣ 1 * d := hdvd 0 1 one_ne_zero fun x hx ↦ by
      have hx0 : x = 0 := Ideal.mem_bot.mp (hJ ▸ hx); rw [hx0, mul_zero]
    rw [one_mul, zero_dvd_iff] at h0
    rw [hJ, h0, Ideal.span_singleton_eq_bot.mpr rfl, coeIdeal_bot, vClosure_zero]
  · have hJ0 : (J : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hJ
    refine le_antisymm (((vClosure R K).monotone (coeIdeal_le_coeIdeal_iff.mpr hJ_le)).trans_eq
      (by rw [coeIdeal_span_singleton, vClosure_spanSingleton])) ?_
    rw [coeIdeal_span_singleton, spanSingleton_le_iff_mem,
      mem_vClosure_iff_forall_le_spanSingleton hJ0]
    intro c hc
    obtain ⟨u, ⟨v, hv_mem, hcv⟩⟩ := IsFractionRing.div_surjective R c
    have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv_mem
    have hvK : algebraMap R K v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv_mem
    obtain ⟨q, hq⟩ := hdvd u v hv0 fun x hx ↦ by
      obtain ⟨q, hq⟩ := (mem_spanSingleton R⁰).mp (hc (mem_coeIdeal_of_mem R⁰ hx))
      rw [Algebra.smul_def, ← hcv] at hq
      have hmap : algebraMap R K (u * q) = algebraMap R K (v * x) := by
        rw [map_mul, map_mul, mul_comm (algebraMap R K u), ← hq,
          mul_comm (algebraMap R K v), mul_assoc, div_mul_cancel₀ _ hvK]
      exact ⟨q, (IsFractionRing.injective R K hmap).symm⟩
    refine (mem_spanSingleton R⁰).mpr ⟨q, ?_⟩
    rw [Algebra.smul_def, ← hcv, ← mul_div_assoc, ← map_mul, mul_comm q u, ← hq, map_mul,
      mul_div_cancel_left₀ _ hvK]

end ScalingAndReduction

/-! ### Jaffard–Gilmer divisorial characterization of GCD domains -/

section FinsetGCDFormula

variable {R K : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over a normalized GCD domain, $((S))_v = (S.\mathrm{gcd}\,\mathrm{id})$ for `S : Finset R`. -/
theorem vClosure_coeIdeal_span_finset_eq_span_gcd (S : Finset R) :
    vClosure R K ((Ideal.span (S : Set R) : Ideal R) : FractionalIdeal R⁰ K) =
      ((Ideal.span {S.gcd id} : Ideal R) : FractionalIdeal R⁰ K) :=
  vClosure_coeIdeal_eq_span_of_dvd
    (Ideal.span_le.mpr fun _ hs ↦ Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hs))
    fun _ v _ hall ↦ (Finset.dvd_gcd fun s hs ↦ hall s (Ideal.subset_span hs)).trans
      (Finset.gcd_mul_left' S id v).dvd

end FinsetGCDFormula

section PairGCDFormula

variable {R K : Type*} [CommRing R] [IsDomain R] [GCDMonoid R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over a GCD domain $R$, the divisorial closure of $(a, b)$ equals $(\mathrm{gcd}(a, b))$. -/
theorem vClosure_coeIdeal_span_pair_eq_span_gcd (a b : R) :
    vClosure R K ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K) =
      ((Ideal.span {gcd a b} : Ideal R) : FractionalIdeal R⁰ K) :=
  vClosure_coeIdeal_eq_span_of_dvd
    (Ideal.span_le.mpr fun _ hx ↦ Ideal.mem_span_singleton.mpr <|
      (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ gcd_dvd_left a b) fun h ↦
        Set.mem_singleton_iff.mp h ▸ gcd_dvd_right a b)
    fun _ v _ hall ↦ (dvd_gcd (hall a (Ideal.subset_span (by simp)))
      (hall b (Ideal.subset_span (by simp)))).trans (gcd_mul_left' v a b).dvd

end PairGCDFormula

end FractionalIdeal

section JaffardGilmer

open _root_.FractionalIdeal PaperLib.FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Jaffard–Gilmer Divisorial Characterization of GCD Domains**: for an integral domain $R$ with
fraction field $K$, the following are equivalent: (1) `IsGCDMonoid R`; (2) $I_v$ is principal for
every finitely generated fractional ideal $I$; (3) $J_v = (d)$ for every finitely generated
integral ideal $J$; (4) $(a, b)_v = (d)$ for all $a, b \in R$. -/
theorem IsGCDMonoid.tfae_vClosure_isPrincipal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    List.TFAE
      [IsGCDMonoid R,
       ∀ I : FractionalIdeal R⁰ K,
         (I : Submodule R K).FG → (vClosure R K I : Submodule R K).IsPrincipal,
       ∀ J : Ideal R, J.FG → ∃ d : R,
         vClosure R K (J : FractionalIdeal R⁰ K) =
           ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K),
       ∀ a b : R, ∃ d : R,
         vClosure R K ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K) =
           ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K)] := by
  tfae_have 1 → 2 := fun h I hIFG ↦ by
    obtain ⟨_⟩ := nonempty_normalizedGCDMonoid_iff_isGCDMonoid.mpr h
    have hdK : algebraMap R K (I.den : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors I.den.2
    have hnum_fg : I.num.FG := by
      rw [← coeIdeal_fg R⁰ (IsFractionRing.injective R K), ← den_mul_self_eq_num' R⁰ K I,
        coeToSubmodule_mul, coeToSubmodule_spanSingleton]
      exact (Submodule.fg_span_singleton _).mul hIFG
    obtain ⟨S, hS⟩ := hnum_fg
    have hv_num : vClosure R K (I.num : FractionalIdeal R⁰ K) =
        spanSingleton R⁰ (algebraMap R K (S.gcd id)) := by
      rw [← hS, vClosure_coeIdeal_span_finset_eq_span_gcd, coeIdeal_span_singleton]
    rw [← den_mul_self_eq_num' R⁰ K I, vClosure_spanSingleton_mul] at hv_num
    refine (isPrincipal_iff _).mpr ⟨(algebraMap R K (I.den : R))⁻¹ * algebraMap R K (S.gcd id), ?_⟩
    have hmul := congrArg (spanSingleton R⁰ (algebraMap R K (I.den : R))⁻¹ * ·) hv_num
    rwa [← mul_assoc, ← _root_.map_mul, inv_mul_cancel₀ hdK, _root_.map_one, one_mul,
      ← _root_.map_mul] at hmul
  tfae_have 2 → 3 := fun h J hJFG ↦ isPrincipal_vClosure_coeIdeal_iff.mp
    (h (J : FractionalIdeal R⁰ K) ((coeIdeal_fg R⁰ (IsFractionRing.injective R K) J).mpr hJFG))
  tfae_have 3 → 4 := fun h a b ↦ by classical exact h (Ideal.span {a, b}) ⟨{a, b}, by simp⟩
  tfae_have 4 → 1 := fun h ↦ by
    rw [isGCDMonoid_iff_exists_gcd]; refine ⟨inferInstance, fun a b ↦ ?_⟩
    obtain ⟨d, hd⟩ := h a b
    have h_ab_le_d : Ideal.span {a, b} ≤ Ideal.span {d} :=
      (coeIdeal_le_coeIdeal' (P := K) R⁰ le_rfl).mp (hd ▸ (vClosure R K).le_closure _)
    refine ⟨d, fun e ↦ ⟨fun ⟨hea, heb⟩ ↦ ?_, fun hed ↦ ?_⟩⟩
    · have h_ab_le_e : Ideal.span {a, b} ≤ Ideal.span {e} :=
        Ideal.span_le.mpr fun _ hx ↦ Ideal.mem_span_singleton.mpr <|
          (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hea) fun h ↦
            Set.mem_singleton_iff.mp h ▸ heb
      have hd_le_e : Ideal.span {d} ≤ Ideal.span {e} :=
        (coeIdeal_le_coeIdeal' (P := K) R⁰ le_rfl).mp <| by
          rw [← hd]
          exact ((vClosure R K).monotone
            ((coeIdeal_le_coeIdeal' R⁰ le_rfl).mpr h_ab_le_e)).trans_eq
            (by rw [coeIdeal_span_singleton, vClosure_spanSingleton])
      exact Ideal.span_singleton_le_span_singleton.mp hd_le_e
    · have hab_e := h_ab_le_d.trans (Ideal.span_singleton_le_span_singleton.mpr hed)
      exact ⟨Ideal.mem_span_singleton.mp (hab_e (Ideal.subset_span (by simp))),
        Ideal.mem_span_singleton.mp (hab_e (Ideal.subset_span (by simp)))⟩
  tfae_finish

/-- $R$ is a GCD domain iff $I_v$ is principal for every finitely generated fractional ideal $I$. -/
theorem isGCDMonoid_iff_forall_fg_vClosure_isPrincipal {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] :
    IsGCDMonoid R ↔ ∀ I : FractionalIdeal R⁰ K,
      (I : Submodule R K).FG → (vClosure R K I : Submodule R K).IsPrincipal :=
  (IsGCDMonoid.tfae_vClosure_isPrincipal (R := R) K).out 1 2

/-- $R$ is a GCD domain iff $J_v = (d)$ ($d \in R$) for every finitely generated ideal $J$. -/
theorem isGCDMonoid_iff_forall_fg_ideal_vClosure_eq_span_singleton {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsGCDMonoid R ↔ ∀ J : Ideal R, J.FG →
      ∃ d : R, vClosure R K (J : FractionalIdeal R⁰ K) =
        ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K) :=
  (IsGCDMonoid.tfae_vClosure_isPrincipal (R := R) K).out 1 3

/-- $R$ is a GCD domain iff $J_v$ is principal for every finitely generated integral ideal $J$. -/
theorem isGCDMonoid_iff_forall_fg_ideal_vClosure_isPrincipal {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] :
    IsGCDMonoid R ↔ ∀ J : Ideal R, J.FG →
      (vClosure R K (J : FractionalIdeal R⁰ K) : Submodule R K).IsPrincipal := by
  rw [isGCDMonoid_iff_forall_fg_ideal_vClosure_eq_span_singleton (K := K)]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ isPrincipal_vClosure_coeIdeal_iff.symm

/-- $R$ is a GCD domain iff $(a, b)_v = (d)$ for some $d \in R$ for every pair $a, b \in R$. -/
theorem isGCDMonoid_iff_forall_span_pair_vClosure_eq_span_singleton {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsGCDMonoid R ↔ ∀ a b : R, ∃ d : R,
      vClosure R K ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K) =
        ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ K) :=
  (IsGCDMonoid.tfae_vClosure_isPrincipal (R := R) K).out 1 4

end JaffardGilmer

/-! ### Primality of maximal disjoint finitary ideals -/

namespace Ideal

section DisjointTClosed

open _root_.FractionalIdeal PaperLib.FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The poset $\mathcal{F}_S$ of $t$-closed integral ideals of $R$ disjoint from $S$. -/
def disjointTClosedSet (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Submonoid R) : Set (Ideal R) :=
  {I : Ideal R | IsTClosed (I : FractionalIdeal R⁰ K) ∧ Disjoint (I : Set R) (S : Set R)}

/-- Set-builder unfolding of `PaperLib.Ideal.disjointTClosedSet`. -/
theorem disjointTClosedSet_def (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Submonoid R) :
    disjointTClosedSet K S =
      {I : Ideal R | IsTClosed (I : FractionalIdeal R⁰ K) ∧ Disjoint (I : Set R) (S : Set R)} := by
  rfl

/-- Membership characterization for `PaperLib.Ideal.disjointTClosedSet`. -/
@[grind =] theorem mem_disjointTClosedSet_iff {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {S : Submonoid R} {I : Ideal R} :
    I ∈ disjointTClosedSet K S ↔
      IsTClosed (I : FractionalIdeal R⁰ K) ∧ Disjoint (I : Set R) (S : Set R) := by
  rfl

/-- If $0 \notin S$, then $\bot$ belongs to `PaperLib.Ideal.disjointTClosedSet K S`. -/
theorem bot_mem_disjointTClosedSet {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Submonoid R} (hS : (0 : R) ∉ S) : (⊥ : Ideal R) ∈ disjointTClosedSet K S := by
  rw [mem_disjointTClosedSet_iff, coeIdeal_bot]
  refine ⟨isTClosed_zero, Set.disjoint_left.mpr fun x hxI hxS ↦ ?_⟩
  rw [SetLike.mem_coe, Ideal.mem_bot] at hxI; exact hS (hxI ▸ hxS)

/-- The unit ideal $\top$ never belongs to `PaperLib.Ideal.disjointTClosedSet K S`. -/
theorem top_notMem_disjointTClosedSet (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Submonoid R) : (⊤ : Ideal R) ∉ disjointTClosedSet K S := fun h ↦
  Set.disjoint_left.mp h.2 (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)) S.one_mem

omit [IsDomain R] in
private lemma coeIdeal_comap_eq_of_le_one {K : Type*} [CommRing K] [Algebra R K]
    {I : FractionalIdeal R⁰ K} (hI : I ≤ 1) :
    (((I : Submodule R K).comap (Algebra.linearMap R K) : Ideal R) : FractionalIdeal R⁰ K) = I := by
  ext x; rw [mem_coeIdeal]
  refine ⟨fun ⟨_r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (mem_one_iff R⁰).mp (hI hx); exact ⟨r, hx, rfl⟩

/-- Every ideal $I \in \mathcal{F}_S$ is contained in a maximal element $P$ of $\mathcal{F}_S$. -/
theorem exists_le_maximal_disjointTClosedSet {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {S : Submonoid R} {I : Ideal R} (hI : I ∈ disjointTClosedSet K S) :
    ∃ P, I ≤ P ∧ Maximal (· ∈ disjointTClosedSet K S) P := by
  refine zorn_le_nonempty₀ (disjointTClosedSet K S) ?_ I hI
  intro c hcs hchain y hy
  refine ⟨sSup c, ?_, fun _ hz ↦ le_sSup hz⟩
  rw [mem_disjointTClosedSet_iff]
  refine ⟨isTClosed_coeIdeal_sSup ⟨y, hy⟩ hchain fun J hJ ↦ (hcs hJ).1,
    Set.disjoint_left.mpr fun x hx_sup hxS ↦ ?_⟩
  obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hx_sup
  exact Set.disjoint_left.mp (hcs hJc).2 hxJ hxS

/-- Whenever $0 \notin S$, `Ideal.disjointTClosedSet K S` contains a maximal element. -/
theorem exists_maximal_disjointTClosedSet {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Submonoid R} (hS : (0 : R) ∉ S) : ∃ P, Maximal (· ∈ disjointTClosedSet K S) P := by
  obtain ⟨P, -, hP⟩ := exists_le_maximal_disjointTClosedSet (bot_mem_disjointTClosedSet (K := K) hS)
  exact ⟨P, hP⟩

private lemma exists_mem_fg_vStarOperation_of_notMem_maximal {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {S : Submonoid R} {P : Ideal R}
    (hP : Maximal (· ∈ disjointTClosedSet K S) P) {a : R} (ha : a ∉ P) :
    ∃ s ∈ S, ∃ F : FractionalIdeal R⁰ K,
      F ≤ (((P ⊔ Ideal.span {a} : Ideal R) : FractionalIdeal R⁰ K)) ∧
      (F : Submodule R K).FG ∧ algebraMap R K s ∈ vStarOperation R K F := by
  let A : FractionalIdeal R⁰ K :=
    tStarOperation R K (((P ⊔ Ideal.span {a} : Ideal R) : FractionalIdeal R⁰ K))
  have hA_le_one : A ≤ 1 :=
    ((tStarOperation R K).mono coeIdeal_le_one).trans_eq (tStarOperation R K).map_one
  let Q : Ideal R := (A : Submodule R K).comap (Algebra.linearMap R K)
  have hQ_coe : (Q : FractionalIdeal R⁰ K) = A := coeIdeal_comap_eq_of_le_one hA_le_one
  have hQ_tclosed : IsTClosed (Q : FractionalIdeal R⁰ K) := by
    rw [isTClosed_iff, hQ_coe, StarOperation.idempotent]
  have hPQ : P ≤ Q := fun _ hx ↦
    (tStarOperation R K).le_self _ (mem_coeIdeal_of_mem R⁰ (Ideal.mem_sup_left hx))
  have haQ : a ∈ Q := (tStarOperation R K).le_self _
    (mem_coeIdeal_of_mem R⁰ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
  have hQ_notMem : Q ∉ disjointTClosedSet K S := fun hQ_mem ↦ ha (hP.le_of_ge hQ_mem hPQ haQ)
  rw [mem_disjointTClosedSet_iff, not_and] at hQ_notMem
  obtain ⟨s, hsQ, hsS⟩ := Set.not_disjoint_iff.mp (hQ_notMem hQ_tclosed)
  have hsA : algebraMap R K s ∈ A := hQ_coe ▸ mem_coeIdeal_of_mem R⁰ hsQ
  rw [show A = tStarOperation R K _ from rfl, tStarOperation_def,
    StarOperation.mem_finitary_iff] at hsA
  obtain ⟨F, hF_le, hF_fg, hsF⟩ := hsA
  exact ⟨s, hsS, F, hF_le, hF_fg, hsF⟩

/-- Every maximal element $P$ of `Ideal.disjointTClosedSet K S` is a prime ideal of $R$. -/
theorem isPrime_of_maximal_disjointTClosedSet {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {S : Submonoid R} {P : Ideal R}
    (hP : Maximal (· ∈ disjointTClosedSet K S) P) : P.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ top_notMem_disjointTClosedSet K S (htop ▸ hP.prop), fun {a b} hab ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨ha, hb⟩
  obtain ⟨s₁, hs₁S, F₁, hF₁_le, hF₁_fg, hs₁F₁⟩ :=
    exists_mem_fg_vStarOperation_of_notMem_maximal hP ha
  obtain ⟨s₂, hs₂S, F₂, hF₂_le, hF₂_fg, hs₂F₂⟩ :=
    exists_mem_fg_vStarOperation_of_notMem_maximal hP hb
  have hprod_ideal_le : (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {b}) ≤ P := by
    rw [Ideal.mul_le]; intro x hx y hy
    obtain ⟨p₁, hp₁, r₁, hr₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p₂, hp₂, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨u₁, rfl⟩ := Ideal.mem_span_singleton.mp hr₁
    obtain ⟨u₂, rfl⟩ := Ideal.mem_span_singleton.mp hr₂
    have h_eq : (p₁ + a * u₁) * (p₂ + b * u₂) =
        p₁ * (p₂ + b * u₂) + a * u₁ * p₂ + (u₁ * u₂) * (a * b) := by ring
    rw [h_eq]
    exact P.add_mem (P.add_mem (P.mul_mem_right _ hp₁) (P.mul_mem_left _ hp₂))
      (P.mul_mem_left _ hab)
  have hF_prod_le : F₁ * F₂ ≤ (P : FractionalIdeal R⁰ K) :=
    (mul_le_mul' hF₁_le hF₂_le).trans <| by
      rw [← coeIdeal_mul]; exact (coeIdeal_le_coeIdeal' R⁰ le_rfl).mpr hprod_ideal_le
  have hmul_mem : algebraMap R K (s₁ * s₂) ∈ vStarOperation R K F₁ * vStarOperation R K F₂ := by
    rw [_root_.map_mul]; exact FractionalIdeal.mul_mem_mul hs₁F₁ hs₂F₂
  have hs_prod_v : algebraMap R K (s₁ * s₂) ∈ vStarOperation R K (F₁ * F₂) :=
    ((vStarOperation R K).le_self _ |>.trans_eq ((vStarOperation R K).map_mul F₁ F₂)) hmul_mem
  have hs_prod_t : algebraMap R K (s₁ * s₂) ∈ tStarOperation R K (P : FractionalIdeal R⁰ K) :=
    (tStarOperation_def R K ▸ StarOperation.mem_finitary_iff).mpr
      ⟨F₁ * F₂, hF_prod_le, by rw [coeToSubmodule_mul]; exact hF₁_fg.mul hF₂_fg, hs_prod_v⟩
  rw [isTClosed_iff.mp hP.prop.1] at hs_prod_t
  obtain ⟨r, hrP, hreq⟩ := (mem_coeIdeal R⁰).mp hs_prod_t
  exact Set.disjoint_left.mp hP.prop.2
    (IsFractionRing.injective R K hreq ▸ hrP) (S.mul_mem hs₁S hs₂S)

/-- Non-vacuity witness: $(2) \subset \mathbb{Z}$ lies in `disjointTClosedSet ℚ (powers 3)`. -/
theorem span_two_mem_disjointTClosedSet_int :
    Ideal.span {(2 : ℤ)} ∈ disjointTClosedSet ℚ (Submonoid.powers (3 : ℤ)) := by
  rw [mem_disjointTClosedSet_iff, coeIdeal_span_singleton]
  refine ⟨isTClosed_spanSingleton _, Set.disjoint_left.mpr fun x hx2 hx3 ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff x (3 : ℤ)).mp hx3
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx2
  clear hx2 hx3
  induction n generalizing k with
  | zero => rw [pow_zero] at hn; omega
  | succ n ih => exact ih (k - 3 ^ n) (by rw [pow_succ'] at hn; linarith)

/-- Negative witness: $\top \subseteq \mathbb{Z}$ is not in `disjointTClosedSet ℚ (powers 3)`. -/
theorem top_notMem_disjointTClosedSet_int :
    (⊤ : Ideal ℤ) ∉ disjointTClosedSet ℚ (Submonoid.powers (3 : ℤ)) :=
  top_notMem_disjointTClosedSet ℚ (Submonoid.powers (3 : ℤ))

end DisjointTClosed

end Ideal

/-! ### Kang–Zafrullah finitary ideal characterization of unique factorization domains -/

namespace UniqueFactorizationMonoid

section TFAE

open _root_.FractionalIdeal PaperLib.FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Kang–Zafrullah Finitary Ideal Characterization of Unique Factorization Domains**: for an
integral domain $R$ with fraction field $K$, the following five conditions are equivalent:
(1) `UniqueFactorizationMonoid R`; (2) `IsGCDMonoid R ∧ WfDvdMonoid R`; (3) every $t$-closed
fractional ideal is principal; (4) every $t$-closed integral ideal is principal; (5) every nonzero
prime $t$-ideal is principal. -/
theorem tfae_isTClosed_isPrincipal (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    List.TFAE
      [UniqueFactorizationMonoid R,
       IsGCDMonoid R ∧ WfDvdMonoid R,
       ∀ I : FractionalIdeal R⁰ K, IsTClosed I → (I : Submodule R K).IsPrincipal,
       ∀ J : Ideal R, IsTClosed (J : FractionalIdeal R⁰ K) → J.IsPrincipal,
       ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime →
         IsTClosed (P : FractionalIdeal R⁰ K) → P.IsPrincipal] := by
  tfae_have 1 → 2 := fun h ↦ ⟨inferInstance, h.toWellFounded⟩
  tfae_have 2 → 4 := fun ⟨hgcd, hwf⟩ J hJt ↦ by
    classical
    by_cases hJ0 : J = ⊥
    · exact ⟨⟨0, by simp [hJ0]⟩⟩
    obtain ⟨a₀, ha₀J, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨d, ⟨hdJ, hd0⟩, hmin⟩ := hwf.has_min {a : R | a ∈ J ∧ a ≠ 0} ⟨a₀, ha₀J, ha₀0⟩
    refine ⟨⟨d, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem d J).mpr hdJ)⟩⟩
    intro x hxJ
    let F : Ideal R := Ideal.span {d, x}
    have hF_fg : F.FG := ⟨{d, x}, by simp [F]⟩
    have hF_le : F ≤ J := Ideal.span_le.mpr fun _ hy ↦
      (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ hdJ) fun h ↦ Set.mem_singleton_iff.mp h ▸ hxJ
    obtain ⟨c, hc⟩ :=
      (isGCDMonoid_iff_forall_fg_ideal_vClosure_eq_span_singleton (K := K)).mp hgcd F hF_fg
    have hF_fg_frac : (((F : FractionalIdeal R⁰ K) : Submodule R K)).FG :=
      (coeIdeal_fg R⁰ (IsFractionRing.injective R K) F).mpr hF_fg
    have hc_le_J : Ideal.span {c} ≤ J :=
      (coeIdeal_le_coeIdeal' (P := K) R⁰ le_rfl).mp <| by
        rw [← hc, ← isTClosed_iff.mp hJt]
        calc
          vClosure R K (F : FractionalIdeal R⁰ K) =
              tStarOperation R K (F : FractionalIdeal R⁰ K) := by
            rw [tStarOperation_def, StarOperation.finitary_apply_of_fg _ hF_fg_frac]; rfl
          _ ≤ tStarOperation R K (J : FractionalIdeal R⁰ K) :=
            (tStarOperation R K).mono ((coeIdeal_le_coeIdeal' R⁰ le_rfl).mpr hF_le)
    have hF_le_c : F ≤ Ideal.span {c} :=
      (coeIdeal_le_coeIdeal' (P := K) R⁰ le_rfl).mp (hc ▸ (vClosure R K).le_closure _)
    obtain ⟨u, hdu⟩ :=
      Ideal.mem_span_singleton.mp (hF_le_c (Ideal.subset_span (Set.mem_insert d {x})))
    have hc0 : c ≠ 0 := left_ne_zero_of_mul (hdu ▸ hd0)
    have hu : IsUnit u := by_contra fun hnu ↦
      hmin c ⟨hc_le_J (Ideal.mem_span_singleton_self c), hc0⟩ ⟨hc0, u, hnu, hdu⟩
    have hc_le_d : Ideal.span {c} ≤ Ideal.span {d} :=
      Ideal.span_singleton_le_span_singleton.mpr (Associated.symm ⟨hu.unit, hdu.symm⟩).dvd
    exact hc_le_d (hF_le_c (Ideal.subset_span (by simp : x ∈ ({d, x} : Set R))))
  tfae_have 4 ↔ 3 := forall_isTClosed_isPrincipal_iff.symm
  tfae_have 4 → 5 := fun h P _ _ hPt ↦ h P hPt
  tfae_have 5 → 1 := fun h5 ↦ by
    let S : Submonoid R := Submonoid.closure {r : R | IsUnit r ∨ Prime r}
    refine _root_.UniqueFactorizationMonoid.of_exists_prime_factors fun x hx0 ↦ ?_
    have hxS : x ∈ S := by
      by_contra hx_notS
      have hspan_mem : Ideal.span {x} ∈ PaperLib.Ideal.disjointTClosedSet K S := by
        rw [PaperLib.Ideal.mem_disjointTClosedSet_iff, coeIdeal_span_singleton]
        refine ⟨isTClosed_spanSingleton _, Set.disjoint_left.mpr fun z hzI hzS ↦ ?_⟩
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hzI
        exact hx_notS (divisor_closure_eq_closure x y hzS)
      obtain ⟨P, hxP, hPmax⟩ := PaperLib.Ideal.exists_le_maximal_disjointTClosedSet hspan_mem
      have hP_ne_bot : P ≠ ⊥ := fun hbot ↦
        hx0 (Ideal.mem_bot.mp (hbot ▸ hxP (Ideal.mem_span_singleton_self x)))
      have hP_prime : P.IsPrime := PaperLib.Ideal.isPrime_of_maximal_disjointTClosedSet hPmax
      obtain ⟨⟨p, hp_eq⟩⟩ := h5 P hP_ne_bot hP_prime hPmax.prop.1
      rw [Ideal.submodule_span_eq] at hp_eq
      have hp0 : p ≠ 0 := fun hp ↦ hP_ne_bot (by rw [hp_eq, hp, Ideal.span_singleton_eq_bot])
      have hp_prime : Prime p := (Ideal.span_singleton_prime hp0).mp (hp_eq ▸ hP_prime)
      exact Set.disjoint_left.mp hPmax.prop.2
        (hp_eq ▸ Ideal.mem_span_singleton_self p) (Submonoid.subset_closure (Or.inr hp_prime))
    clear hx0
    induction hxS using Submonoid.closure_induction with
    | mem z hz =>
      rcases hz with hu | hp
      · exact ⟨∅, by simp, (associated_one_iff_isUnit.mpr hu).symm⟩
      · exact ⟨{z}, by simpa using hp, by simp⟩
    | one => exact ⟨∅, by simp, Associated.refl 1⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨f₁, hf₁p, hf₁a⟩ := ih₁; obtain ⟨f₂, hf₂p, hf₂a⟩ := ih₂
      refine ⟨f₁ + f₂, fun q hq ↦ (Multiset.mem_add.mp hq).elim (hf₁p q) (hf₂p q), ?_⟩
      rw [Multiset.prod_add]; exact hf₁a.mul_mul hf₂a
  tfae_finish

/-- An integral domain $R$ is a UFD iff `IsGCDMonoid R ∧ WfDvdMonoid R`. -/
theorem iff_isGCDMonoid_and_wfDvdMonoid :
    UniqueFactorizationMonoid R ↔ IsGCDMonoid R ∧ WfDvdMonoid R :=
  ⟨fun h ↦ ⟨inferInstance, h.toWellFounded⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- $R$ is a UFD iff every $t$-closed fractional ideal of $R$ in $K$ is principal. -/
theorem iff_forall_isTClosed_isPrincipal (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    UniqueFactorizationMonoid R ↔
      ∀ I : FractionalIdeal R⁰ K, IsTClosed I → (I : Submodule R K).IsPrincipal :=
  (tfae_isTClosed_isPrincipal (R := R) K).out 1 3

/-- $R$ is a UFD iff every $t$-closed integral ideal of $R$ is principal. -/
theorem iff_forall_ideal_isTClosed_isPrincipal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    UniqueFactorizationMonoid R ↔
      ∀ J : Ideal R, IsTClosed (J : FractionalIdeal R⁰ K) → J.IsPrincipal :=
  (tfae_isTClosed_isPrincipal (R := R) K).out 1 4

/-- $R$ is a UFD iff every nonzero prime $t$-ideal of $R$ is principal. -/
theorem iff_forall_isPrime_isTClosed_isPrincipal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    UniqueFactorizationMonoid R ↔ ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime →
      IsTClosed (P : FractionalIdeal R⁰ K) → P.IsPrincipal :=
  (tfae_isTClosed_isPrincipal (R := R) K).out 1 5

end TFAE

section WfDvdDivisorial

open _root_.FractionalIdeal PaperLib.FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]

/-- Under `[WfDvdMonoid R]`, $R$ is a UFD iff every divisorial fractional ideal is principal. -/
theorem iff_forall_isDivisorial_isPrincipal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    UniqueFactorizationMonoid R ↔
      ∀ I : FractionalIdeal R⁰ K, IsDivisorial I → (I : Submodule R K).IsPrincipal := by
  refine ⟨fun hufd I hI ↦
    (iff_forall_isTClosed_isPrincipal (R := R) K).mp hufd I hI.isTClosed, fun hdiv ↦ ?_⟩
  have hgcd : IsGCDMonoid R :=
    (isGCDMonoid_iff_forall_fg_vClosure_isPrincipal (K := K)).mpr fun I _ ↦
      hdiv (vClosure R K I) (isDivisorial_iff_vClosure_eq.mpr ((vClosure R K).idempotent I))
  exact iff_isGCDMonoid_and_wfDvdMonoid.mpr ⟨hgcd, inferInstance⟩

/-- Under `[WfDvdMonoid R]`, $R$ is a UFD iff every divisorial integral ideal is principal. -/
theorem iff_forall_ideal_isDivisorial_isPrincipal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    UniqueFactorizationMonoid R ↔
      ∀ J : Ideal R, IsDivisorial (J : FractionalIdeal R⁰ K) → J.IsPrincipal :=
  (iff_forall_isDivisorial_isPrincipal (R := R) K).trans forall_isDivisorial_isPrincipal_iff

end WfDvdDivisorial

end UniqueFactorizationMonoid

/-! ### Separation of divisorial and finitary ideal criteria over real-exponent Hahn series -/

namespace HahnSeries

section RealDivisorialCounterexample

open _root_.FractionalIdeal PaperLib.FractionalIdeal _root_.HahnSeries

/-- The set $E(I) = \{ \nu(f) \in \mathbb{R} \mid f \in I \setminus \{0\} \}$ of finite support
orders of nonzero elements of a fractional ideal $I$ over `(HahnSeries.valuation ℝ ℚ).integer`,
guarded via `f ≠ 0` and `f.orderTop = (r : WithTop ℝ)`. -/
def supportOrderSet (I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)) : Set ℝ :=
  {r : ℝ | ∃ f ∈ I, f ≠ 0 ∧ f.orderTop = (r : WithTop ℝ)}

/-- Set-builder unfolding of `PaperLib.HahnSeries.supportOrderSet`. -/
theorem supportOrderSet_def (I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)) :
    supportOrderSet I = {r : ℝ | ∃ f ∈ I, f ≠ 0 ∧ f.orderTop = (r : WithTop ℝ)} := by
  rfl

/-- Membership characterization for `PaperLib.HahnSeries.supportOrderSet`. -/
@[grind =] theorem mem_supportOrderSet_iff
    {I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)} {r : ℝ} :
    r ∈ supportOrderSet I ↔ ∃ f ∈ I, f ≠ 0 ∧ f.orderTop = (r : WithTop ℝ) := by
  rfl

private lemma mem_valuation_integer_real_iff {f : HahnSeries ℝ ℚ} :
    f ∈ (valuation ℝ ℚ).integer ↔ ((0 : ℝ) : WithTop ℝ) ≤ f.orderTop := by
  have h1 : (1 : WithZero (Multiplicative ℝ)) = WithZero.exp (-(0 : ℝ)) := by simp
  rw [Valuation.mem_integer_iff, h1, valuation_le_exp_neg_iff (0 : ℝ)]

private lemma mem_maximalIdeal_valuation_integer_real_iff {x : (valuation ℝ ℚ).integer} :
    x ∈ IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer ↔
      ((0 : ℝ) : WithTop ℝ) < (x : HahnSeries ℝ ℚ).orderTop := by
  have h1 : (1 : WithZero (Multiplicative ℝ)) = WithZero.exp (-(0 : ℝ)) := by simp
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one, h1, valuation_lt_exp_neg_iff (0 : ℝ)]

private lemma mem_spanSingleton_single_one_iff (α : ℝ) (g : HahnSeries ℝ ℚ) :
    g ∈ spanSingleton (valuation ℝ ℚ).integer⁰ (single α (1 : ℚ)) ↔
      (α : WithTop ℝ) ≤ g.orderTop := by
  rw [mem_spanSingleton, ← valuation_le_exp_neg_iff α]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hg ↦ ?_⟩
  · rw [← hu]; change valuation ℝ ℚ ((u : HahnSeries ℝ ℚ) * _) ≤ _
    rw [map_mul, valuation_single α one_ne_zero]; exact mul_le_of_le_one_left' u.2
  · have hu_mem : g * single (-α) (1 : ℚ) ∈ (valuation ℝ ℚ).integer := by
      rw [Valuation.mem_integer_iff, map_mul, valuation_single (-α) one_ne_zero, neg_neg]
      exact (by gcongr : _ ≤ WithZero.exp (-α) * _).trans_eq
        (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    refine ⟨⟨g * single (-α) (1 : ℚ), hu_mem⟩, ?_⟩
    change (g * single (-α) (1 : ℚ)) * single α (1 : ℚ) = g
    rw [mul_assoc, single_mul_single, neg_add_cancel, one_mul, single_zero_one, mul_one]

private lemma spanSingleton_eq_spanSingleton_single_of_orderTop {c : HahnSeries ℝ ℚ} (hc : c ≠ 0)
    {β : ℝ} (hβ : c.orderTop = (β : WithTop ℝ)) :
    spanSingleton (valuation ℝ ℚ).integer⁰ c =
      spanSingleton (valuation ℝ ℚ).integer⁰ (single β (1 : ℚ)) := by
  have hc_in : c ∈ spanSingleton (valuation ℝ ℚ).integer⁰ (single β (1 : ℚ)) := by
    rw [mem_spanSingleton_single_one_iff, hβ]
  have hs_in : single β (1 : ℚ) ∈ spanSingleton (valuation ℝ ℚ).integer⁰ c := by
    have hvc0 : valuation ℝ ℚ c ≠ 0 := mt valuation_eq_zero_iff.mp hc
    have h_le : valuation ℝ ℚ (single β (1 : ℚ)) ≤ valuation ℝ ℚ c := by
      rw [valuation_le_valuation_iff, hβ, orderTop_single one_ne_zero]
    have hv_le : valuation ℝ ℚ (single β (1 : ℚ) * c⁻¹) ≤ 1 := by
      rw [map_mul, map_inv₀]
      exact (by gcongr : _ ≤ valuation ℝ ℚ c * _).trans_eq (mul_inv_cancel₀ hvc0)
    refine (mem_spanSingleton _).mpr ⟨⟨single β (1 : ℚ) * c⁻¹, hv_le⟩, ?_⟩
    change (single β (1 : ℚ) * c⁻¹) * c = single β (1 : ℚ); rw [inv_mul_cancel_right₀ hc]
  exact le_antisymm (spanSingleton_le_iff_mem.mpr hc_in) (spanSingleton_le_iff_mem.mpr hs_in)

/-- For $I \ne 0$ over `(HahnSeries.valuation ℝ ℚ).integer`, `supportOrderSet I` is nonempty. -/
theorem supportOrderSet_nonempty
    {I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)} (hI : I ≠ 0) :
    (supportOrderSet I).Nonempty := by
  obtain ⟨a, ha0, haI⟩ := exists_ne_zero_mem_isInteger hI
  have haK : algebraMap (valuation ℝ ℚ).integer (HahnSeries ℝ ℚ) a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr ha0)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (mt orderTop_eq_top.mp haK)
  exact ⟨r, algebraMap _ _ a, haI, haK, hr.symm⟩

/-- For every fractional ideal $I$, `supportOrderSet I` is bounded below in $\mathbb{R}$. -/
theorem bddBelow_supportOrderSet
    (I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)) :
    BddBelow (supportOrderSet I) := by
  let V := (valuation ℝ ℚ).integer
  let d : V := I.den
  have hdK : (d : HahnSeries ℝ ℚ) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors I.den.2
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (mt orderTop_eq_top.mp hdK)
  refine ⟨-δ, fun r hr ↦ ?_⟩
  obtain ⟨f, hfI, -, hfr⟩ := mem_supportOrderSet_iff.mp hr
  have hprod_one : (d : HahnSeries ℝ ℚ) * f ∈ (1 : FractionalIdeal V⁰ (HahnSeries ℝ ℚ)) :=
    coeIdeal_le_one (I := I.num) <| by
      rw [← den_mul_self_eq_num' V⁰ (HahnSeries ℝ ℚ) I]
      exact mul_mem_mul (mem_spanSingleton_self _ _) hfI
  obtain ⟨b, hb⟩ := (mem_one_iff V⁰).mp hprod_one
  have hprod_mem : (d : HahnSeries ℝ ℚ) * f ∈ V := hb ▸ b.2
  rw [mem_valuation_integer_real_iff] at hprod_mem
  have hord_mul : ((d : HahnSeries ℝ ℚ) * f).orderTop = ((δ + r : ℝ) : WithTop ℝ) := by
    rw [← addVal_apply, (addVal ℝ ℚ).map_mul, addVal_apply, addVal_apply, ← hδ, hfr,
      WithTop.coe_add]
  rw [hord_mul, WithTop.coe_le_coe] at hprod_mem; linarith

/-- For every nonzero fractional ideal $I$ over `(HahnSeries.valuation ℝ ℚ).integer` in
`HahnSeries ℝ ℚ`, $I_v$ is generated by `HahnSeries.single (sInf (supportOrderSet I)) 1`. -/
theorem vClosure_eq_spanSingleton_single_sInf
    {I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)} (hI : I ≠ 0) :
    vClosure (valuation ℝ ℚ).integer (HahnSeries ℝ ℚ) I =
      spanSingleton (valuation ℝ ℚ).integer⁰ (single (sInf (supportOrderSet I)) (1 : ℚ)) := by
  let α : ℝ := sInf (supportOrderSet I)
  have hI_le : I ≤ spanSingleton (valuation ℝ ℚ).integer⁰ (single α (1 : ℚ)) := fun f hfI ↦ by
    rw [mem_spanSingleton_single_one_iff]
    by_cases hf0 : f = 0
    · rw [hf0, orderTop_zero]; exact le_top
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (mt orderTop_eq_top.mp hf0)
      rw [← hr, WithTop.coe_le_coe]
      exact csInf_le (bddBelow_supportOrderSet I) ⟨f, hfI, hf0, hr.symm⟩
  refine le_antisymm (((vClosure _ _).monotone hI_le).trans_eq (vClosure_spanSingleton _)) ?_
  rw [spanSingleton_le_iff_mem, mem_vClosure_iff_forall_le_spanSingleton hI]
  intro c hcI
  have hc0 : c ≠ 0 := fun h0 ↦ hI <| FractionalIdeal.le_zero_iff.mp <|
    by simpa [h0] using hcI
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (mt orderTop_eq_top.mp hc0)
  have hc_eq := spanSingleton_eq_spanSingleton_single_of_orderTop hc0 hβ.symm
  rw [hc_eq, mem_spanSingleton_single_one_iff, orderTop_single one_ne_zero, WithTop.coe_le_coe]
  refine le_csInf (supportOrderSet_nonempty hI) fun r hr ↦ ?_
  obtain ⟨f, hfI, -, hfr⟩ := mem_supportOrderSet_iff.mp hr
  have hf_mem := hc_eq ▸ hcI hfI
  rwa [mem_spanSingleton_single_one_iff, hfr, WithTop.coe_le_coe] at hf_mem

/-- Every divisorial fractional ideal of `(HahnSeries.valuation ℝ ℚ).integer` is principal. -/
theorem isPrincipal_of_isDivisorial_valuation_integer_real
    {I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ)} (hI : IsDivisorial I) :
    (I : Submodule (valuation ℝ ℚ).integer (HahnSeries ℝ ℚ)).IsPrincipal := by
  by_cases hI0 : I = 0
  · rw [hI0, coeToSubmodule_zero]; exact ⟨⟨0, by simp⟩⟩
  · exact (isPrincipal_iff I).mpr ⟨single (sInf (supportOrderSet I)) (1 : ℚ),
      (isDivisorial_iff_vClosure_eq.mp hI).symm.trans (vClosure_eq_spanSingleton_single_sInf hI0)⟩

/-- Every divisorial integral ideal of `(HahnSeries.valuation ℝ ℚ).integer` is principal. -/
theorem isPrincipal_ideal_of_isDivisorial_valuation_integer_real
    {J : Ideal (valuation ℝ ℚ).integer}
    (hJ : IsDivisorial (J : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ))) :
    J.IsPrincipal :=
  (forall_isDivisorial_isPrincipal_iff (K := HahnSeries ℝ ℚ)).mp
    (fun _ ↦ isPrincipal_of_isDivisorial_valuation_integer_real) J hJ

/-- The Hahn-series valuation ring `(HahnSeries.valuation ℝ ℚ).integer` is nontrivial. -/
theorem nontrivial_valuation_integer_real : Nontrivial (valuation ℝ ℚ).integer := inferInstance

private lemma single_mem_valuation_integer_real_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    single r (1 : ℚ) ∈ (valuation ℝ ℚ).integer := by
  rwa [mem_valuation_integer_real_iff, orderTop_single one_ne_zero, WithTop.coe_le_coe]

private lemma single_mem_maximalIdeal_valuation_integer_real_of_pos {r : ℝ} (hr : 0 < r) :
    (⟨single r (1 : ℚ), single_mem_valuation_integer_real_of_nonneg hr.le⟩ :
      (valuation ℝ ℚ).integer) ∈ IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer := by
  rwa [mem_maximalIdeal_valuation_integer_real_iff, orderTop_single one_ne_zero, WithTop.coe_lt_coe]

/-- The maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is nonzero. -/
theorem maximalIdeal_valuation_integer_real_ne_bot :
    IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer ≠ ⊥ := fun hbot ↦ by
  have hmem := single_mem_maximalIdeal_valuation_integer_real_of_pos zero_lt_one
  rw [hbot, Ideal.mem_bot, Subtype.ext_iff] at hmem; exact single_ne_zero one_ne_zero hmem

/-- The maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is prime. -/
theorem isPrime_maximalIdeal_valuation_integer_real :
    (IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer).IsPrime :=
  (IsLocalRing.maximalIdeal.isMaximal (valuation ℝ ℚ).integer).isPrime

/-- The maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is $t$-closed. -/
theorem isTClosed_maximalIdeal_valuation_integer_real :
    IsTClosed ((IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer :
      FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ))) :=
  isTClosed_of_isBezout _

/-- The divisorial closure of the maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is $1$. -/
theorem vClosure_maximalIdeal_valuation_integer_real :
    vClosure (valuation ℝ ℚ).integer (HahnSeries ℝ ℚ)
      ((IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer :
        FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ))) = 1 := by
  let I : FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ) :=
    IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer
  have hI0 : I ≠ 0 := coeIdeal_ne_zero.mpr maximalIdeal_valuation_integer_real_ne_bot
  have hsInf : sInf (supportOrderSet I) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (supportOrderSet_nonempty hI0) fun r hr ↦ ?_)
    · rw [zero_add]
      exact csInf_le (bddBelow_supportOrderSet I)
        ⟨single ε (1 : ℚ), mem_coeIdeal_of_mem _
          (single_mem_maximalIdeal_valuation_integer_real_of_pos hε),
          single_ne_zero one_ne_zero, orderTop_single one_ne_zero⟩
    · obtain ⟨f, hfI, -, hfr⟩ := mem_supportOrderSet_iff.mp hr
      obtain ⟨x, hx𝔪, rfl⟩ := (mem_coeIdeal _).mp hfI
      have hpos : ((0 : ℝ) : WithTop ℝ) <
          (algebraMap (valuation ℝ ℚ).integer (HahnSeries ℝ ℚ) x).orderTop :=
        mem_maximalIdeal_valuation_integer_real_iff.mp hx𝔪
      rw [hfr, WithTop.coe_lt_coe] at hpos; exact hpos.le
  change vClosure _ _ I = 1
  rw [vClosure_eq_spanSingleton_single_sInf hI0, hsInf, single_zero_one, _root_.map_one]

/-- The maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is not divisorial. -/
theorem not_isDivisorial_maximalIdeal_valuation_integer_real :
    ¬ IsDivisorial ((IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer :
      FractionalIdeal (valuation ℝ ℚ).integer⁰ (HahnSeries ℝ ℚ))) := by
  rw [isDivisorial_iff_vClosure_eq, vClosure_maximalIdeal_valuation_integer_real]; intro h1
  have htop : IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer = 1 :=
    (coeIdeal_eq_one (K := HahnSeries ℝ ℚ)).mp h1.symm
  rw [Ideal.one_eq_top] at htop
  exact (IsLocalRing.maximalIdeal.isMaximal (valuation ℝ ℚ).integer).ne_top htop

/-- The maximal ideal of `(HahnSeries.valuation ℝ ℚ).integer` is not principal. -/
theorem not_isPrincipal_maximalIdeal_valuation_integer_real :
    ¬ (IsLocalRing.maximalIdeal (valuation ℝ ℚ).integer).IsPrincipal := fun hprinc ↦ by
  obtain ⟨a, ha⟩ :=
    (exists_coeIdeal_eq_spanSingleton_iff_isPrincipal (K := HahnSeries ℝ ℚ)).mpr hprinc
  exact not_isDivisorial_maximalIdeal_valuation_integer_real (ha ▸ isDivisorial_spanSingleton _)

/-- Every dyadic monomial `single (1 / 2 ^ n : ℝ) 1` lies in `(valuation ℝ ℚ).integer`. -/
theorem single_inv_two_pow_mem_valuation_integer_real (n : ℕ) :
    single (1 / 2 ^ n : ℝ) (1 : ℚ) ∈ (valuation ℝ ℚ).integer :=
  single_mem_valuation_integer_real_of_nonneg (by positivity)

/-- The dyadic monomial $t^{1/2^n}$ in `(HahnSeries.valuation ℝ ℚ).integer` ($n \in \mathbb{N}$). -/
noncomputable def dyadicMonomial (n : ℕ) : (valuation ℝ ℚ).integer :=
  ⟨single (1 / 2 ^ n : ℝ) (1 : ℚ), single_inv_two_pow_mem_valuation_integer_real n⟩

/-- Definitional unfolding of `PaperLib.HahnSeries.dyadicMonomial`. -/
theorem dyadicMonomial_def (n : ℕ) :
    dyadicMonomial n = ⟨single (1 / 2 ^ n : ℝ) (1 : ℚ),
      single_inv_two_pow_mem_valuation_integer_real n⟩ := by
  rfl

/-- Coercing `PaperLib.HahnSeries.dyadicMonomial n` to `HahnSeries ℝ ℚ` yields
`single (1 / 2 ^ n) 1`. -/
@[simp, grind =] theorem coe_dyadicMonomial (n : ℕ) :
    (dyadicMonomial n : HahnSeries ℝ ℚ) = single (1 / 2 ^ n : ℝ) (1 : ℚ) := by
  rfl

/-- Infinite strict-divisibility chain: $t^{1/2^{n+1}}$ strictly divides $t^{1/2^n}$ for all $n$. -/
theorem dvdNotUnit_dyadicMonomial_succ (n : ℕ) :
    DvdNotUnit (dyadicMonomial (n + 1)) (dyadicMonomial n) := by
  have hpos : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  have hne0 : dyadicMonomial (n + 1) ≠ 0 := fun h0 ↦
    single_ne_zero one_ne_zero (congrArg Subtype.val h0)
  have hnot_unit : ¬ IsUnit (dyadicMonomial (n + 1)) := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    exact single_mem_maximalIdeal_valuation_integer_real_of_pos hpos
  refine ⟨hne0, dyadicMonomial (n + 1), hnot_unit, Subtype.ext ?_⟩
  change single (1 / 2 ^ n : ℝ) (1 : ℚ) =
    single (1 / 2 ^ (n + 1) : ℝ) (1 : ℚ) * single (1 / 2 ^ (n + 1) : ℝ) (1 : ℚ)
  have hhalf : (1 : ℝ) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by
    rw [pow_succ]; field_simp; ring
  rw [single_mul_single, hhalf, mul_one]

/-- `(HahnSeries.valuation ℝ ℚ).integer` fails `WfDvdMonoid`. -/
theorem not_wfDvdMonoid_valuation_integer_real :
    ¬ WfDvdMonoid (valuation ℝ ℚ).integer := fun hwf ↦ by
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    hwf.has_min (Set.range dyadicMonomial) ⟨dyadicMonomial 0, 0, rfl⟩
  exact hmin (dyadicMonomial (n + 1)) ⟨n + 1, rfl⟩ (dvdNotUnit_dyadicMonomial_succ n)

/-- `(HahnSeries.valuation ℝ ℚ).integer` is not a `UniqueFactorizationMonoid`, even though every
divisorial fractional and integral ideal is principal. -/
theorem not_uniqueFactorizationMonoid_valuation_integer_real :
    ¬ UniqueFactorizationMonoid (valuation ℝ ℚ).integer := fun hufd ↦
  not_wfDvdMonoid_valuation_integer_real hufd.toWellFounded

end RealDivisorialCounterexample

end HahnSeries

end PaperLib
