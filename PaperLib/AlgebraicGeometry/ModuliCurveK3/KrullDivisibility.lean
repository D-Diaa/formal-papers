/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedChain

/-!
# Krull-Intersection Divisibility in Bivariate and Node Power-Series Rings

This module develops the commutative-algebraic engine used to descend local divisibility from
formal completions (`PowerSeries (PowerSeries K)` at smooth points and `nodeSubring K e` at nodes)
to localizations of Noetherian affine coordinate rings.

## Main declarations

* `AlgebraicGeometry.krull_div_of_local_div`: generic Krull-intersection divisibility lemma for a
  Noetherian domain `A`, a residue map `ev : A →+* K`, and a local homomorphism `Φ : A →+* Rhat`
  whose kernel filtration agrees with powers of `ker ev` in `Localization.AtPrime (ker ev)` and
  whose image is dense in the filtration.
* `AlgebraicGeometry.bivarIdeal` and `AlgebraicGeometry.bivar_krull_div`: instantiation for smooth
  points (`PowerSeries (PowerSeries K)`).
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

section GenericKrull

/-- **Generic Krull-intersection divisibility**: if `A` is a Noetherian domain, `ev : A →+* K`
maps into a field `K`, `Φ : A →+* Rhat` is a ring homomorphism, and `Ihat : ℕ → Ideal Rhat` is a
family of ideals such that:
1. (`hΦ_inj`) `Φ x ∈ Ihat n` implies the image of `x` in `Localization.AtPrime (RingHom.ker ev)`
   lies in `(Ideal.map _ (RingHom.ker ev)) ^ n`, and
2. (`hΦ_dense`) every `r : Rhat` is congruent mod `Ihat n` to some `Φ q` (`q : A`),
then `Φ a = qhat * Φ s` in `Rhat` implies `∃ b c : A, ev c ≠ 0 ∧ c * a = b * s`. -/
theorem krull_div_of_local_div {K A Rhat : Type u} [Field K] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing Rhat]
    (ev : A →+* K) (𝔪 : Ideal A) [𝔪.IsPrime] (h𝔪 : 𝔪 = RingHom.ker ev)
    (Φ : A →+* Rhat) (Ihat : ℕ → Ideal Rhat)
    (hΦ_inj : ∀ (n : ℕ) (x : A), Φ x ∈ Ihat n →
      algebraMap A (Localization.AtPrime 𝔪) x ∈
        (Ideal.map (algebraMap A (Localization.AtPrime 𝔪)) 𝔪) ^ n)
    (hΦ_dense : ∀ (n : ℕ) (r : Rhat), ∃ q : A, r - Φ q ∈ Ihat n)
    {a s : A} {qhat : Rhat} (hdiv : Φ a = qhat * Φ s) :
    ∃ b c : A, ev c ≠ 0 ∧ c * a = b * s := by
  let Loc := Localization.AtPrime 𝔪
  have : IsNoetherianRing Loc :=
    IsLocalization.isNoetherianRing 𝔪.primeCompl Loc inferInstance
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  have h𝔪L_eq : 𝔪L = IsLocalRing.maximalIdeal Loc :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Loc
  have h𝔪L_ne_top : 𝔪L ≠ ⊤ := h𝔪L_eq ▸ (IsLocalRing.maximalIdeal.isMaximal Loc).ne_top
  let J : Ideal Loc := Ideal.span {algebraMap A Loc s}
  let M := Loc ⧸ J
  have : Module.Finite Loc M :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ Loc J).toLinearMap Ideal.Quotient.mk_surjective
  have hmem_inf : Ideal.Quotient.mk J (algebraMap A Loc a) ∈
      (⨅ n : ℕ, 𝔪L ^ n • (⊤ : Submodule Loc M)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨q, hq⟩ := hΦ_dense n qhat
    have hdiff_hat : Φ (a - q * s) ∈ Ihat n := by
      have heq : Φ (a - q * s) = (qhat - Φ q) * Φ s := by
        rw [map_sub, map_mul, hdiv]; ring
      rw [heq]; exact (Ihat n).mul_mem_right (Φ s) hq
    have hdiff_L : algebraMap A Loc (a - q * s) ∈ 𝔪L ^ n := hΦ_inj n (a - q * s) hdiff_hat
    have hmk_eq : Ideal.Quotient.mk J (algebraMap A Loc a) =
        Ideal.Quotient.mk J (algebraMap A Loc (a - q * s)) := by
      rw [Ideal.Quotient.eq, ← map_sub]
      have hsub : a - (a - q * s) = q * s := by ring
      rw [hsub, map_mul]
      exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
    rw [hmk_eq]
    have hsmul : Ideal.Quotient.mk J (algebraMap A Loc (a - q * s)) =
        algebraMap A Loc (a - q * s) • Ideal.Quotient.mk J (1 : Loc) := by
      change Ideal.Quotient.mkₐ Loc J (algebraMap A Loc (a - q * s)) =
        algebraMap A Loc (a - q * s) • Ideal.Quotient.mkₐ Loc J 1
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem_smul hdiff_L Submodule.mem_top
  have hbot : (⨅ n : ℕ, 𝔪L ^ n • (⊤ : Submodule Loc M)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := 𝔪L) (M := M) h𝔪L_ne_top
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem_inf
  obtain ⟨r, hr⟩ := hmem_inf
  obtain ⟨⟨b, ⟨c, hc⟩⟩, hrc⟩ := IsLocalization.surj 𝔪.primeCompl r
  have hc_ev : ev c ≠ 0 := by
    change c ∉ RingHom.ker ev; rw [← h𝔪]; exact hc
  have hmul_L : algebraMap A Loc (c * a) = algebraMap A Loc (b * s) := by
    rw [map_mul, map_mul, hr]
    calc algebraMap A Loc c * (algebraMap A Loc s * r)
        = algebraMap A Loc s * (r * algebraMap A Loc c) := by ring
      _ = algebraMap A Loc s * algebraMap A Loc b := by rw [hrc]
      _ = algebraMap A Loc b * algebraMap A Loc s := mul_comm _ _
  have hinj : Function.Injective (algebraMap A Loc) :=
    IsLocalization.injective Loc (𝔪.primeCompl_le_nonZeroDivisors)
  exact ⟨b, c, hc_ev, hinj hmul_L⟩

end GenericKrull

section BivarKrull

/-- The total-degree filtration ideal `bivarIdeal K n ⊆ PowerSeries (PowerSeries K)` of formal
power series all of whose coefficients `coeff j (coeff i f)` with `i + j < n` vanish. -/
noncomputable def bivarIdeal (K : Type u) [Field K] (n : ℕ) :
    Ideal (PowerSeries (PowerSeries K)) where
  carrier := { f | ∀ i j : ℕ, i + j < n → PowerSeries.coeff j (PowerSeries.coeff i f) = 0 }
  add_mem' ha hb i j hij := by rw [map_add, map_add, ha i j hij, hb i j hij, add_zero]
  zero_mem' i j _ := by simp
  smul_mem' c f hf i j hij := by
    change PowerSeries.coeff j (PowerSeries.coeff i (c * f)) = 0
    rw [PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
    rw [hf pq.2 rs.2 (by omega), mul_zero]

variable {K : Type u} [Field K]

@[simp]
theorem mem_bivarIdeal_iff {n : ℕ} {f : PowerSeries (PowerSeries K)} :
    f ∈ bivarIdeal K n ↔
      ∀ i j : ℕ, i + j < n → PowerSeries.coeff j (PowerSeries.coeff i f) = 0 :=
  Iff.rfl

/-- Multiplication adds `bivarIdeal` degrees. -/
theorem mul_mem_bivarIdeal {m n : ℕ} {f g : PowerSeries (PowerSeries K)}
    (hf : f ∈ bivarIdeal K m) (hg : g ∈ bivarIdeal K n) :
    f * g ∈ bivarIdeal K (m + n) := by
  intro i j hij
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun rs hrs ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
  by_cases h1 : pq.1 + rs.1 < m
  · rw [hf pq.1 rs.1 h1, zero_mul]
  · rw [hg pq.2 rs.2 (by omega), mul_zero]

/-- If `d` has nonzero constant term in `PowerSeries (PowerSeries K)` and `d * f ∈ bivarIdeal n`,
then `f ∈ bivarIdeal n`. -/
theorem mem_bivarIdeal_of_mul_unit {n : ℕ} {d f : PowerSeries (PowerSeries K)}
    (hd : PowerSeries.constantCoeff (PowerSeries.constantCoeff d) ≠ 0)
    (hdf : d * f ∈ bivarIdeal K n) : f ∈ bivarIdeal K n := by
  intro i j hij
  have hstrong : ∀ k : ℕ, k < n → ∀ i j : ℕ, i + j = k →
      PowerSeries.coeff j (PowerSeries.coeff i f) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn i j hij'
      have h0 := hdf i j (by omega)
      rw [PowerSeries.coeff_mul, map_sum] at h0
      have hterm : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff j (PowerSeries.coeff pq.1 d * PowerSeries.coeff pq.2 f) =
            if pq = (0, i) then
              PowerSeries.constantCoeff (PowerSeries.constantCoeff d) *
                PowerSeries.coeff j (PowerSeries.coeff i f)
            else 0 := fun pq hpq ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
        rw [PowerSeries.coeff_mul]
        split_ifs with h0i
        · rcases pq with ⟨p, q⟩
          simp only [Prod.mk.injEq] at h0i
          rcases h0i with ⟨rfl, hqi⟩
          rw [Finset.sum_eq_single ((0 : ℕ), j)]
          · simp [PowerSeries.constantCoeff, hqi]
          · intro rs hrs hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
            have hrs2 : rs.2 < j := by
              by_contra hge
              have hr0 : rs.1 = 0 := by omega
              have hsj : rs.2 = j := by omega
              exact hne (Prod.ext hr0 hsj)
            rw [show (0, q).2 = i from hqi, ih (i + rs.2) (by omega) (by omega) i rs.2 rfl,
              mul_zero]
          · intro hnot; exfalso
            exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))
        · refine Finset.sum_eq_zero fun rs hrs ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
          have hlt : pq.2 + rs.2 < k := by
            by_contra hge
            have hp0 : pq.1 = 0 := by omega
            have hqi : pq.2 = i := by omega
            exact h0i (Prod.ext hp0 hqi)
          rw [ih (pq.2 + rs.2) hlt (by omega) pq.2 rs.2 rfl, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, zero_add, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_left hd
  exact hstrong (i + j) hij i j rfl

/-- Leading triangular coefficients of `X^a * u^b` when `u` has constant term `0` and
`(0, 1)`-coefficient `α`. -/
private theorem coeff_X_pow_mul_u_pow {u : PowerSeries (PowerSeries K)} {α : K}
    (hu0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff u) = 0)
    (hu1 : PowerSeries.coeff 1 (PowerSeries.constantCoeff u) = α) (a b : ℕ) :
    (PowerSeries.X ^ a * u ^ b ∈ bivarIdeal K (a + b)) ∧
    (∀ i : ℕ, i < a →
      PowerSeries.coeff (a + b - i) (PowerSeries.coeff i (PowerSeries.X ^ a * u ^ b)) = 0) ∧
    (PowerSeries.coeff b (PowerSeries.coeff a (PowerSeries.X ^ a * u ^ b)) = α ^ b) := by
  have hX : (PowerSeries.X : PowerSeries (PowerSeries K)) ∈ bivarIdeal K 1 := by
    intro i j hij
    have hi : i = 0 := by omega
    subst hi; simp
  have hu : u ∈ bivarIdeal K 1 := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj; simpa [PowerSeries.constantCoeff] using hu0
  have hpow_mem : ∀ {n : ℕ} {f : PowerSeries (PowerSeries K)},
      f ∈ bivarIdeal K 1 → f ^ n ∈ bivarIdeal K n := by
    intro n f hf
    induction n with
    | zero => intro i j hij; omega
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_bivarIdeal ih hf
  refine ⟨mul_mem_bivarIdeal (hpow_mem hX) (hpow_mem hu), fun i hi ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), map_zero]
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    let sh : PowerSeries K :=
      PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (PowerSeries.constantCoeff u)
    have hcu : ∀ m : ℕ, (PowerSeries.constantCoeff u) ^ m =
        (PowerSeries.X : PowerSeries K) ^ m * sh ^ m := by
      have h1 : PowerSeries.constantCoeff u = PowerSeries.X * sh := by
        ext k; cases k with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hu0]
        | succ k => simp [sh, PowerSeries.coeff_succ_X_mul]
      intro m; rw [h1, mul_pow]
    rw [hcu b, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    have hsh0 : PowerSeries.constantCoeff sh = α := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; exact hu1
    rw [hsh0]

/-- **Bivariate smooth Krull divisibility**: for any Noetherian domain `A` with residue map
`ev : A →+* K`, local homomorphism `Φ : A →+* PowerSeries (PowerSeries K)` compatible with `ev`,
constant lifts `K → A`, and local coordinates `tA, uA : A` generating `ker ev` in the localization
with `Φ tA = PowerSeries.X` and `Φ uA = α * z + O(z^2, T)` (`α ≠ 0`), divisibility in
`PowerSeries (PowerSeries K)` descends to `Localization.AtPrime (RingHom.ker ev)`. -/
theorem bivar_krull_div {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (ev : A →+* K) (Φ : A →+* PowerSeries (PowerSeries K))
    (hev : ∀ x : A, PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ x)) = ev x)
    (hconst : ∀ c : K, ∃ a : A, Φ a = PowerSeries.C (PowerSeries.C c))
    {tA uA : A} {α : K} (hα : α ≠ 0)
    (htA : Φ tA = PowerSeries.X)
    (huA0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ uA)) = 0)
    (huA1 : PowerSeries.coeff 1 (PowerSeries.constantCoeff (Φ uA)) = α)
    (hgen : ∀ x : A, ev x = 0 → ∃ c b1 b2 : A, ev c ≠ 0 ∧ c * x = b1 * tA + b2 * uA)
    {a s : A} {qhat : PowerSeries (PowerSeries K)} (hdiv : Φ a = qhat * Φ s) :
    ∃ b c : A, ev c ≠ 0 ∧ c * a = b * s := by
  classical
  let liftC : K → A := fun c ↦ if c = 0 then 0 else Classical.choose (hconst c)
  have hliftC : ∀ c : K, Φ (liftC c) = PowerSeries.C (PowerSeries.C c) := fun c ↦ by
    dsimp only [liftC]
    split_ifs with hc
    · subst hc; simp
    · exact Classical.choose_spec (hconst c)
  have hliftC0 : liftC 0 = 0 := by simp [liftC]
  have hev_liftC : ∀ c : K, ev (liftC c) = c := fun c ↦ by
    rw [← hev, hliftC]; simp
  have hΦ_dense : ∀ (n : ℕ) (r : PowerSeries (PowerSeries K)),
      ∃ q : A, r - Φ q ∈ bivarIdeal K n := by
    intro n
    induction n with
    | zero => intro r; exact ⟨0, fun i j hij ↦ by omega⟩
    | succ n ih =>
      intro r
      obtain ⟨q0, hq0⟩ := ih r
      have hkill : ∀ k : ℕ, k ≤ n + 1 →
          ∃ q : A, (r - Φ q ∈ bivarIdeal K n) ∧
            ∀ i : ℕ, i < k →
              PowerSeries.coeff (n - i) (PowerSeries.coeff i (r - Φ q)) = 0 := by
        intro k
        induction k with
        | zero => intro _; exact ⟨q0, hq0, fun i hi ↦ by omega⟩
        | succ k ihk =>
          intro hkn
          obtain ⟨qk, hqk_mem, hqk_zero⟩ := ihk (by omega)
          let cVal : K := PowerSeries.coeff (n - k) (PowerSeries.coeff k (r - Φ qk))
          let coeffK : K := cVal * (α ^ (n - k))⁻¹
          let corr : A := liftC coeffK * (tA ^ k * uA ^ (n - k))
          refine ⟨qk + corr, ?_, fun i hi ↦ ?_⟩
          · have hcorr_Φ : Φ corr = PowerSeries.C (PowerSeries.C coeffK) *
                (PowerSeries.X ^ k * (Φ uA) ^ (n - k)) := by
              simp [corr, map_mul, map_pow, hliftC, htA]
            have hcorr_mem : Φ corr ∈ bivarIdeal K n := by
              rw [hcorr_Φ]
              have hmem := (coeff_X_pow_mul_u_pow huA0 huA1 k (n - k)).1
              rw [Nat.add_sub_of_le (by omega : k ≤ n)] at hmem
              exact (bivarIdeal K n).mul_mem_left _ hmem
            have hsub : r - Φ (qk + corr) = (r - Φ qk) - Φ corr := by rw [map_add]; ring
            rw [hsub]
            exact (bivarIdeal K n).sub_mem hqk_mem hcorr_mem
          · have hsub : r - Φ (qk + corr) = (r - Φ qk) - Φ corr := by rw [map_add]; ring
            rw [hsub, map_sub, map_sub]
            have hcorr_Φ : Φ corr = PowerSeries.C (PowerSeries.C coeffK) *
                (PowerSeries.X ^ k * (Φ uA) ^ (n - k)) := by
              simp [corr, map_mul, map_pow, hliftC, htA]
            have hcoeff_corr : PowerSeries.coeff (n - i) (PowerSeries.coeff i (Φ corr)) =
                coeffK * PowerSeries.coeff (n - i)
                  (PowerSeries.coeff i (PowerSeries.X ^ k * (Φ uA) ^ (n - k))) := by
              rw [hcorr_Φ, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            rw [hcoeff_corr]
            by_cases hik : i < k
            · have h1 := (coeff_X_pow_mul_u_pow huA0 huA1 k (n - k)).2.1 i hik
              rw [Nat.add_sub_of_le (by omega : k ≤ n)] at h1
              rw [hqk_zero i hik, h1, mul_zero, sub_zero]
            · have heq : i = k := by omega
              subst heq
              have h2 := (coeff_X_pow_mul_u_pow huA0 huA1 i (n - i)).2.2
              rw [h2]
              have hpow_ne : α ^ (n - i) ≠ 0 := pow_ne_zero _ hα
              change cVal - cVal * (α ^ (n - i))⁻¹ * α ^ (n - i) = 0
              rw [mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one, sub_self]
      obtain ⟨q, hq_mem, hq_slice⟩ := hkill (n + 1) le_rfl
      refine ⟨q, fun i j hij ↦ ?_⟩
      by_cases hlt : i + j < n
      · exact hq_mem i j hlt
      · have heq : j = n - i := by omega
        subst heq
        exact hq_slice i (by omega)
  let 𝔪 : Ideal A := RingHom.ker ev
  have : 𝔪.IsPrime := RingHom.ker_isPrime ev
  let Loc := Localization.AtPrime 𝔪
  let 𝔪L : Ideal Loc := Ideal.map (algebraMap A Loc) 𝔪
  have htA_mem : tA ∈ 𝔪 := by
    rw [RingHom.mem_ker, ← hev, htA]; simp
  have huA_mem : uA ∈ 𝔪 := by
    rw [RingHom.mem_ker, ← hev]; exact huA0
  have h𝔪L_span : 𝔪L = Ideal.span {algebraMap A Loc tA, algebraMap A Loc uA} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨c, b1, b2, hc, hceq⟩ := hgen x hx
      have hc_mem : c ∈ 𝔪.primeCompl := hc
      let cinv : Loc := IsLocalization.mk' Loc 1 ⟨c, hc_mem⟩
      have hcx : algebraMap A Loc x =
          (cinv * algebraMap A Loc b1) * algebraMap A Loc tA +
          (cinv * algebraMap A Loc b2) * algebraMap A Loc uA := by
        have h1 : algebraMap A Loc c * algebraMap A Loc x =
            algebraMap A Loc b1 * algebraMap A Loc tA +
            algebraMap A Loc b2 * algebraMap A Loc uA := by
          rw [← map_mul, hceq, map_add, map_mul, map_mul]
        have hcinv : cinv * algebraMap A Loc c = 1 := by
          rw [mul_comm]; exact (IsLocalization.mk'_spec' Loc (1 : A) ⟨c, hc_mem⟩).trans (map_one _)
        calc algebraMap A Loc x = (cinv * algebraMap A Loc c) * algebraMap A Loc x := by
              rw [hcinv, one_mul]
          _ = cinv * (algebraMap A Loc c * algebraMap A Loc x) := by ring
          _ = _ := by rw [h1]; ring
      change algebraMap A Loc x ∈ Ideal.span {algebraMap A Loc tA, algebraMap A Loc uA}
      rw [hcx]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro y (rfl | rfl)
      · exact Ideal.mem_map_of_mem _ htA_mem
      · exact Ideal.mem_map_of_mem _ huA_mem
  have hpow_span : ∀ n : ℕ, ∀ z ∈ 𝔪L ^ n,
      ∃ r : Fin (n + 1) → Loc,
        z = ∑ i : Fin (n + 1),
          r i * (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1)) := by
    intro n
    induction n with
    | zero =>
      intro z _
      refine ⟨fun _ ↦ z, ?_⟩
      simp
    | succ n ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨r, rfl⟩ := ih x hx
        rw [h𝔪L_span, Ideal.mem_span_pair] at hy
        obtain ⟨a1, a2, rfl⟩ := hy
        let r' : Fin (n + 2) → Loc := fun j ↦
          (if hj : j.1 = 0 then 0 else a1 * r ⟨j.1 - 1, by omega⟩) +
          (if hj : j.1 ≤ n then a2 * r ⟨j.1, by omega⟩ else 0)
        refine ⟨r', ?_⟩
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
        simp only [r', add_mul, Finset.sum_add_distrib]
        congr 1
        · have hsplit : ∑ j : Fin (n + 2),
              (if hj : j.1 = 0 then (0 : Loc) else a1 * r ⟨j.1 - 1, by omega⟩) *
                (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n + 1 - j.1)) =
              ∑ i : Fin (n + 1), a1 * r i *
                (algebraMap A Loc tA ^ (i.1 + 1) * algebraMap A Loc uA ^ (n - i.1)) := by
            rw [Fin.sum_univ_succ]; simp
          rw [hsplit]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ]; ring
        · have hsplit : ∑ j : Fin (n + 2),
              (if hj : j.1 ≤ n then a2 * r ⟨j.1, by omega⟩ else (0 : Loc)) *
                (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n + 1 - j.1)) =
              ∑ i : Fin (n + 1), a2 * r i *
                (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n + 1 - i.1)) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : ¬ ((Fin.last (n + 1)).1 ≤ n) := by simp
            simp only [Fin.val_castSucc, hlast, ↓reduceDIte, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dite_eq_left_of_eq_true (eq_true (by omega : i.1 ≤ n))]
          rw [hsplit]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : n + 1 - i.1 = (n - i.1) + 1 := by omega
          rw [hsub, pow_succ]; ring
      · intro x y ⟨rx, hx⟩ ⟨ry, hy⟩
        refine ⟨fun i ↦ rx i + ry i, ?_⟩
        rw [hx, hy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hLoc_decomp : ∀ r : Loc,
      ∃ (c : K) (m : Loc), m ∈ 𝔪L ∧ r = algebraMap A Loc (liftC c) + m := by
    intro r
    obtain ⟨⟨x, ⟨d, hd⟩⟩, hrd⟩ := IsLocalization.surj 𝔪.primeCompl r
    have hd_ne : ev d ≠ 0 := hd
    let c : K := ev x * (ev d)⁻¹
    refine ⟨c, r - algebraMap A Loc (liftC c), ?_, by ring⟩
    have hdiff_ker : x - d * liftC c ∈ 𝔪 := by
      rw [RingHom.mem_ker, map_sub, map_mul, hev_liftC]
      change ev x - ev d * (ev x * (ev d)⁻¹) = 0
      rw [mul_comm (ev x), ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, sub_self]
    have hmul : algebraMap A Loc d * (r - algebraMap A Loc (liftC c)) =
        algebraMap A Loc (x - d * liftC c) := by
      rw [mul_sub, mul_comm (algebraMap A Loc d) r, hrd, map_sub, map_mul]
    let dinv : Loc := IsLocalization.mk' Loc 1 ⟨d, hd⟩
    have hdinv : dinv * algebraMap A Loc d = 1 := by
      rw [mul_comm]; exact (IsLocalization.mk'_spec' Loc (1 : A) ⟨d, hd⟩).trans (map_one _)
    have hsol : r - algebraMap A Loc (liftC c) = dinv * algebraMap A Loc (x - d * liftC c) := by
      rw [← hmul, ← mul_assoc, hdinv, one_mul]
    rw [hsol]
    exact 𝔪L.mul_mem_left dinv (Ideal.mem_map_of_mem _ hdiff_ker)
  have hΦ_inj : ∀ (n : ℕ) (x : A), Φ x ∈ bivarIdeal K n → algebraMap A Loc x ∈ 𝔪L ^ n := by
    intro n
    induction n with
    | zero => intro _ _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      have hxn : algebraMap A Loc x ∈ 𝔪L ^ n :=
        ih x (fun i j hij ↦ hx i j (by omega))
      obtain ⟨r, hr⟩ := hpow_span n _ hxn
      choose c m hm hrm using fun i : Fin (n + 1) ↦ hLoc_decomp (r i)
      let polyA : A := ∑ i : Fin (n + 1), liftC (c i) * (tA ^ i.1 * uA ^ (n - i.1))
      have hdiff_L : algebraMap A Loc (x - polyA) ∈ 𝔪L ^ (n + 1) := by
        rw [map_sub, hr]
        have hpolyL : algebraMap A Loc polyA =
            ∑ i : Fin (n + 1), algebraMap A Loc (liftC (c i)) *
              (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1)) := by
          simp [polyA, map_sum, map_mul, map_pow]
        rw [hpolyL, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        have hterm : r i * (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1)) -
            algebraMap A Loc (liftC (c i)) *
              (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1)) =
            m i * (algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1)) := by
          rw [hrm i]; ring
        rw [hterm, pow_succ']
        have hmon : algebraMap A Loc tA ^ i.1 * algebraMap A Loc uA ^ (n - i.1) ∈ 𝔪L ^ n := by
          have h1 : algebraMap A Loc tA ^ i.1 ∈ 𝔪L ^ i.1 :=
            Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ htA_mem) i.1
          have h2 : algebraMap A Loc uA ^ (n - i.1) ∈ 𝔪L ^ (n - i.1) :=
            Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ huA_mem) (n - i.1)
          have h3 := Ideal.mul_mem_mul h1 h2
          rwa [← pow_add, Nat.add_sub_of_le (by omega : i.1 ≤ n)] at h3
        exact Ideal.mul_mem_mul (hm i) hmon
      obtain ⟨r', hr'⟩ := hpow_span (n + 1) _ hdiff_L
      choose frac hfrac using fun j : Fin (n + 2) ↦ IsLocalization.surj 𝔪.primeCompl (r' j)
      let num : Fin (n + 2) → A := fun j ↦ (frac j).1
      let den : Fin (n + 2) → 𝔪.primeCompl := fun j ↦ (frac j).2
      let D : A := ∏ j : Fin (n + 2), (den j).1
      have hD_ev : ev D ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff]
        intro j _; exact (den j).2
      have hDx : D * (x - polyA) =
          ∑ j : Fin (n + 2),
            (num j * ∏ k ∈ Finset.univ.erase j, (den k).1) * (tA ^ j.1 * uA ^ (n + 1 - j.1)) := by
        apply IsLocalization.injective Loc 𝔪.primeCompl_le_nonZeroDivisors
        rw [map_mul, hr', Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hD_eq : D = (den j).1 * ∏ k ∈ Finset.univ.erase j, (den k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ (den k).1) (Finset.mem_univ j)).symm
        rw [map_mul, map_mul, map_mul, map_pow, map_pow]
        have hj : r' j * algebraMap A Loc (den j).1 = algebraMap A Loc (num j) := hfrac j
        calc algebraMap A Loc D * (r' j * (algebraMap A Loc tA ^ j.1 *
                algebraMap A Loc uA ^ (n + 1 - j.1)))
            = (r' j * algebraMap A Loc (den j).1) *
                algebraMap A Loc (∏ k ∈ Finset.univ.erase j, (den k).1) *
                (algebraMap A Loc tA ^ j.1 * algebraMap A Loc uA ^ (n + 1 - j.1)) := by
              rw [hD_eq, map_mul]; ring
          _ = _ := by rw [hj]
      have hD_diff_mem : Φ (D * (x - polyA)) ∈ bivarIdeal K (n + 1) := by
        rw [hDx, map_sum]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        rw [RingHom.map_mul Φ, RingHom.map_mul Φ, RingHom.map_mul Φ, RingHom.map_pow Φ,
          RingHom.map_pow Φ, htA]
        have hmem := (coeff_X_pow_mul_u_pow huA0 huA1 j.1 (n + 1 - j.1)).1
        rw [Nat.add_sub_of_le (by omega : j.1 ≤ n + 1)] at hmem
        exact (bivarIdeal K (n + 1)).mul_mem_left _ hmem
      have hdiff_mem : Φ (x - polyA) ∈ bivarIdeal K (n + 1) := by
        rw [map_mul] at hD_diff_mem
        exact mem_bivarIdeal_of_mul_unit (by rw [hev]; exact hD_ev) hD_diff_mem
      have hpoly_mem : Φ polyA ∈ bivarIdeal K (n + 1) := by
        have heq : Φ polyA = Φ x - Φ (x - polyA) := by rw [map_sub]; ring
        rw [heq]; exact (bivarIdeal K (n + 1)).sub_mem hx hdiff_mem
      have hc0 : ∀ i : ℕ, (hi : i ≤ n) → c ⟨i, by omega⟩ = 0 := by
        intro i
        induction i using Nat.strong_induction_on with
        | ind i ihi =>
          intro hin
          have h0 := hpoly_mem i (n - i) (by omega)
          rw [show polyA = ∑ j : Fin (n + 1), liftC (c j) * (tA ^ j.1 * uA ^ (n - j.1)) from rfl,
            map_sum, map_sum, map_sum] at h0
          have hterm : ∀ j : Fin (n + 1),
              PowerSeries.coeff (n - i) (PowerSeries.coeff i
                (Φ (liftC (c j) * (tA ^ j.1 * uA ^ (n - j.1))))) =
                if j.1 = i then c j * α ^ (n - i) else 0 := fun j ↦ by
            rw [RingHom.map_mul Φ, RingHom.map_mul Φ, RingHom.map_pow Φ, RingHom.map_pow Φ,
              hliftC, htA, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
            split_ifs with hji
            · subst hji
              rw [(coeff_X_pow_mul_u_pow huA0 huA1 j.1 (n - j.1)).2.2]
            · rcases lt_or_gt_of_ne hji with hlt | hgt
              · rw [ihi j.1 hlt (by omega), zero_mul]
              · have h1 := (coeff_X_pow_mul_u_pow huA0 huA1 j.1 (n - j.1)).2.1 i hgt
                rw [Nat.add_sub_of_le (by omega : j.1 ≤ n)] at h1
                rw [h1, mul_zero]
          rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)] at h0
          rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (n + 1))] at h0
          · simp only [↓reduceIte] at h0
            exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hα)
          · intro j _ hjne
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hjne)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hpoly0 : polyA = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hc0 j.1 (by omega), hliftC0, zero_mul]
      rw [hpoly0, sub_zero] at hdiff_L
      exact hdiff_L
  exact krull_div_of_local_div ev 𝔪 rfl Φ (bivarIdeal K) hΦ_inj hΦ_dense hdiv

end BivarKrull

end AlgebraicGeometry
