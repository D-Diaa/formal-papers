/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Collatz.ParityCoding
public import PaperLib.NumberTheory.Collatz.StoppingTime
public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Terras Stopping-Time Density Theorems and Bernstein–Lagarias $2$-adic Shift Conjugacy

This module establishes three foundational results on compressed Collatz and generalized $qx + 1$
dynamical systems:

1. **Boolean hypercube second-moment bound & generalized $qx + 1$ parity coding**: exact variance
   identity $\sum_{v \in \{0,1\}^K} (2\,\mathrm{ones}(v) - K)^2 = K \cdot 2^K$, generalized
   compressed step `Nat.qxStep q`, modulo-$2^K$ parity-coding bijection
   `Nat.qxParityEquiv : ZMod (2 ^ K) ≃ (Fin K → ZMod 2)` for every odd `q`, and asymptotic natural
   density `S.card / 2 ^ K` for cylinder sets of length-`K` parity prefixes.
2. **Terras's density theorems for $3n + 1$ and $qx + 1$ ($q \ge 5$)**:
   - **Terras (1976)**: the set of positive integers with finite $1$-decay stopping time under
     `PaperLib.Nat.collatzStep` (`∃ k ≥ 1, collatzStep^[k] n < n`) — and equivalently under the
     unshortened classical map `Nat.collatzClassicStep` — has asymptotic natural density $1$.
   - **Lagarias / Kontorovich–Lagarias ($qx + 1$, odd $q \ge 5$)**: the set of positive integers
     with finite $1$-growth stopping time under `Nat.qxStep q` (`∃ k ≥ 1, n < (qxStep q)^[k] n`)
     has asymptotic natural density $1$ (with sharpness at $q = 1$, where the set is empty).
3. **Normalized Haar probability measure on $\mathbb{Z}_p$ & Bernstein–Lagarias $2$-adic shift
   conjugacy**:
   - Normalized Borel Haar probability measure `PadicInt.haarProbMeasure p` on $\mathbb{Z}_p$,
     exact coset measure $p^{-n}$, self-similar disintegration across `y ↦ p * y + j`, and measure
     preservation of every isometric homeomorphism `ℤ_[p] ≃ᵢ ℤ_[p]`.
   - For every odd $q \ge 1$, the $2$-adic shortened $qx + 1$ map `PadicInt.qxMap q` is a
     continuous non-injective map on $\mathbb{Z}_2$, while the parity-coding map
     `PadicInt.qxParityHomeomorph q hq : ℤ_[2] ≃ᵢ ℤ_[2]` is an isometric, Haar-measure-preserving
     homeomorphism conjugating `PadicInt.qxMap q` to the $2$-adic shift `PadicInt.digitShift`.

## Main declarations

* `Nat.zmodBitCount`, `Nat.sum_two_mul_zmodBitCount_sub_sq`: Boolean hypercube bit count and exact
  second-moment identity $K \cdot 2^K$.
* `Nat.qxStep`, `Nat.qxParityVec`, `Nat.qxParityEquiv`, `Nat.hasAsymptoticDensity_qxParityVec_mem`:
  generalized odd-$q$ compressed $qx + 1$ step, parity-coding bijection, and cylinder density.
* `Nat.hasAsymptoticDensity_terras_collatzStep`,
  `Nat.hasAsymptoticDensity_terras_collatzClassicStep`,
  `Nat.hasAsymptoticDensity_growth_qxStep`, `Nat.growthSet_qxStep_one_eq_empty`: Terras $1$-decay
  and odd-$q \ge 5$ $1$-growth stopping-time density theorems and $q = 1$ sharpness.
* `PadicInt.haarProbMeasure`, `PadicInt.haarProbMeasure_appr_eq`,
  `PadicInt.measurePreserving_isometryEquiv`, `PadicInt.integral_eq_avg_sum_mul_add`: normalized
  Borel Haar probability measure on $\mathbb{Z}_p$, coset volumes, isometry invariance, and coset
  disintegration.
* `PadicInt.qxMap`, `PadicInt.not_injective_qxMap`, `PadicInt.qxParityCoding`,
  `PadicInt.qxParityHomeomorph`, `PadicInt.qxParityHomeomorph_conj`,
  `PadicInt.measurePreserving_qxParityHomeomorph`: Bernstein–Lagarias $2$-adic shift conjugacy.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Pointwise Topology

/-! ### 1. Hypercube Second Moment & Generalized $qx + 1$ Parity Coding -/

namespace Nat

open PaperLib.Nat

/-- Number of `1`-entries in a length-`K` vector over `ZMod 2`. -/
def zmodBitCount {K : ℕ} (v : Fin K → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin K ↦ v i = 1).card

@[simp]
theorem zmodBitCount_zero_len (v : Fin 0 → ZMod 2) : zmodBitCount v = 0 := by
  simp [zmodBitCount]

theorem zmodBitCount_cons {K : ℕ} (b : ZMod 2) (w : Fin K → ZMod 2) :
    zmodBitCount (Fin.cons b w) = (if b = 1 then 1 else 0) + zmodBitCount w := by
  simp only [zmodBitCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Exact second-moment identity on `{0, 1}^K`:
$\sum_{v \in \{0, 1\}^K} (2\,\mathrm{zmodBitCount}(v) - K)^2 = K \cdot 2^K$. -/
theorem sum_two_mul_zmodBitCount_sub_sq (K : ℕ) :
    (∑ v : Fin K → ZMod 2, ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2) =
      (K : ℤ) * (2 : ℤ) ^ K := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    let e : (Fin K → ZMod 2) × ZMod 2 ≃ (Fin (K + 1) → ZMod 2) :=
      { toFun := fun wb ↦ Fin.cons wb.2 wb.1
        invFun := fun v ↦ (Fin.tail v, v 0)
        left_inv := fun ⟨w, b⟩ ↦ by simp
        right_inv := fun v ↦ Fin.cons_self_tail v }
    rw [← Equiv.sum_comp e]
    change ∑ wb : (Fin K → ZMod 2) × ZMod 2,
      ((2 : ℤ) * (zmodBitCount (Fin.cons wb.2 wb.1) : ℤ) - ((K + 1 : ℕ) : ℤ)) ^ 2 = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin K → ZMod 2,
        (∑ b : ZMod 2,
          ((2 : ℤ) * (zmodBitCount (Fin.cons b w) : ℤ) - ((K + 1 : ℕ) : ℤ)) ^ 2) =
          2 * ((2 : ℤ) * (zmodBitCount w : ℤ) - (K : ℤ)) ^ 2 + 2 := by
      intro w
      have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      have h0 : zmodBitCount (Fin.cons (0 : ZMod 2) w) = zmodBitCount w := by
        rw [zmodBitCount_cons]
        simp
      have h1 : zmodBitCount (Fin.cons (1 : ZMod 2) w) = 1 + zmodBitCount w := by
        rw [zmodBitCount_cons]
        simp
      rw [h0, h1]
      push_cast
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring

private lemma hasAsymptoticDensity_one_of_compl_le
    {A : Set ℕ} (N₀ : ℕ)
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ (E : Set ℕ) (d : ℝ),
      d < ε ∧ ProbabilityTheory.HasAsymptoticDensity E d ∧
      ∀ n : ℕ, N₀ ≤ n → n ∈ Aᶜ → n ∈ E) :
    ProbabilityTheory.HasAsymptoticDensity A 1 := by
  suffices h0 : ProbabilityTheory.HasAsymptoticDensity Aᶜ 0 by
    simpa using h0.compl
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E, d, hd_lt, hEd, hsub⟩ := hcov (ε / 3) (by linarith)
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hEd
  obtain ⟨N₁, hN₁⟩ := hEd (ε / 3) (by linarith)
  have hfin : Tendsto (fun N : ℕ ↦ (N₀ : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ (N₀ : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 ((N₀ : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hmul
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 3) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ 1) hN)
  classical
  have hcard_le : ProbabilityTheory.natInitialCount Aᶜ N ≤
      N₀ + ProbabilityTheory.natInitialCount E N := by
    rw [ProbabilityTheory.natInitialCount_eq_card_filter,
      ProbabilityTheory.natInitialCount_eq_card_filter]
    have hunion : (Finset.range N).filter (· ∈ Aᶜ) ⊆
        Finset.range N₀ ∪ (Finset.range N).filter (· ∈ E) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      by_cases hn₀ : n < N₀
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hn₀)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1, ?_⟩)
        exact hsub n (by omega) hn.2
    calc
      ((Finset.range N).filter (· ∈ Aᶜ)).card
        ≤ (Finset.range N₀ ∪ (Finset.range N).filter (· ∈ E)).card := Finset.card_le_card hunion
      _ ≤ (Finset.range N₀).card + ((Finset.range N).filter (· ∈ E)).card :=
        Finset.card_union_le _ _
      _ = N₀ + ((Finset.range N).filter (· ∈ E)).card := by rw [Finset.card_range]
  have hdens_nonneg : 0 ≤ ProbabilityTheory.natInitialDensity Aᶜ N :=
    ProbabilityTheory.natInitialDensity_nonneg Aᶜ N
  have hdens_le : ProbabilityTheory.natInitialDensity Aᶜ N ≤
      (N₀ : ℝ) / (N : ℝ) + ProbabilityTheory.natInitialDensity E N := by
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def]
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [← add_div, div_le_div_iff_of_pos_right hN_rpos]
    exact_mod_cast hcard_le
  have hdist1 : |(N₀ : ℝ) / (N : ℝ) - 0| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₂ N hN₂'
  have hdist2 : |ProbabilityTheory.natInitialDensity E N - d| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₁ N hN₁'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdens_nonneg]
  linarith [abs_lt.mp hdist1, abs_lt.mp hdist2]

/-- Generalized compressed $qx + 1$ step on `ℕ`: sends even `n` to `n / 2` and odd `n` to
`(q * n + 1) / 2`. -/
def qxStep (q n : ℕ) : ℕ :=
  if Even n then n / 2 else (q * n + 1) / 2

@[simp]
theorem qxStep_three : qxStep 3 = collatzStep := by
  ext n
  rfl

@[simp]
theorem qxStep_two_mul (q m : ℕ) : qxStep q (2 * m) = m := by
  simp [qxStep]

theorem qxStep_two_mul_add_one {q : ℕ} (hq : Odd q) (m : ℕ) :
    qxStep q (2 * m + 1) = q * m + (q + 1) / 2 := by
  have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  simp only [qxStep, hne, ↓reduceIte]
  rcases hq with ⟨r, rfl⟩
  have h1 : (2 * r + 1) * (2 * m + 1) + 1 = 2 * ((2 * r + 1) * m + (r + 1)) := by ring
  have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Length-`K` parity prefix vector `j ↦ ((qxStep q)^[j] n : ZMod 2)` (`0 ≤ j < K`). -/
def qxParityVec (q K n : ℕ) : Fin K → ZMod 2 :=
  fun j ↦ (((qxStep q)^[j.1] n : ℕ) : ZMod 2)

@[simp]
theorem qxParityVec_apply (q K n : ℕ) (j : Fin K) :
    qxParityVec q K n j = (((qxStep q)^[j.1] n : ℕ) : ZMod 2) := by
  rfl

private lemma modEq_of_two_mul {M a b : ℕ} (h : 2 * a ≡ 2 * b [MOD 2 * M]) :
    a ≡ b [MOD M] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

private lemma qxStep_modEq {q k m n : ℕ} (hq : Odd q) (hmn : m ≡ n [MOD 2 ^ (k + 1)]) :
    qxStep q m ≡ qxStep q n [MOD 2 ^ k] := by
  have hpar : m ≡ n [MOD 2] :=
    hmn.of_dvd ⟨2 ^ k, by rw [pow_succ']⟩
  rcases even_or_odd' m with ⟨a, rfl | rfl⟩
  · rcases even_or_odd' n with ⟨b, rfl | rfl⟩
    · rw [qxStep_two_mul, qxStep_two_mul]
      rw [pow_succ'] at hmn
      exact modEq_of_two_mul hmn
    · exfalso; rw [Nat.ModEq] at hpar; omega
  · rcases even_or_odd' n with ⟨b, rfl | rfl⟩
    · exfalso; rw [Nat.ModEq] at hpar; omega
    · rw [qxStep_two_mul_add_one hq, qxStep_two_mul_add_one hq]
      have hmn' : 2 * a ≡ 2 * b [MOD 2 * 2 ^ k] := by
        rw [← pow_succ']
        exact Nat.ModEq.add_right_cancel' 1 hmn
      exact ((modEq_of_two_mul hmn').mul_left q).add_right _

private lemma iterate_qxStep_modEq {q : ℕ} (hq : Odd q) :
    ∀ {j K m n : ℕ}, j < K → m ≡ n [MOD 2 ^ K] →
      (qxStep q)^[j] m ≡ (qxStep q)^[j] n [MOD 2 ^ (K - j)]
  | 0, _, _, _, _, hmn => by simpa using hmn
  | j + 1, K, m, n, hj, hmn => by
    have hj' : j < K - 1 := by omega
    have hmn' : qxStep q m ≡ qxStep q n [MOD 2 ^ (K - 1)] := by
      have hK : K = (K - 1) + 1 := by omega
      rw [hK] at hmn
      exact qxStep_modEq hq hmn
    have hstep := iterate_qxStep_modEq hq hj' hmn'
    rw [Function.iterate_succ_apply]
    rwa [show K - 1 - j = K - (j + 1) by omega] at hstep

private lemma two_mul_modEq_two_mul {M a b : ℕ} (h : a ≡ b [MOD M]) :
    2 * a ≡ 2 * b [MOD 2 * M] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

theorem qxParityVec_eq_iff_modEq {q : ℕ} (hq : Odd q) (K m n : ℕ) :
    qxParityVec q K m = qxParityVec q K n ↔ m ≡ n [MOD 2 ^ K] := by
  constructor
  · induction K generalizing m n with
    | zero =>
      intro _
      simp [Nat.ModEq, Nat.mod_one]
    | succ K ih =>
      intro hvec
      have h0 : (m : ZMod 2) = (n : ZMod 2) := congrFun hvec 0
      have htail : qxParityVec q K (qxStep q m) = qxParityVec q K (qxStep q n) := by
        ext j
        have hs := congrFun hvec j.succ
        simpa [qxParityVec, Function.iterate_succ_apply] using hs
      have hstep_mod : qxStep q m ≡ qxStep q n [MOD 2 ^ K] := ih (qxStep q m) (qxStep q n) htail
      have hm_n_mod2 : m % 2 = n % 2 := by
        rwa [ZMod.natCast_eq_natCast_iff'] at h0
      rcases even_or_odd' m with ⟨a, rfl | rfl⟩
      · rcases even_or_odd' n with ⟨b, rfl | rfl⟩
        · rw [qxStep_two_mul, qxStep_two_mul] at hstep_mod
          rw [pow_succ']
          exact two_mul_modEq_two_mul hstep_mod
        · omega
      · rcases even_or_odd' n with ⟨b, rfl | rfl⟩
        · omega
        · rw [qxStep_two_mul_add_one hq, qxStep_two_mul_add_one hq] at hstep_mod
          have hmul : q * a ≡ q * b [MOD 2 ^ K] := Nat.ModEq.add_right_cancel' _ hstep_mod
          have hcop : Nat.Coprime q (2 ^ K) :=
            (Nat.coprime_two_right.mpr hq).pow_right K
          have hab : a ≡ b [MOD 2 ^ K] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
          rw [pow_succ']
          exact (two_mul_modEq_two_mul hab).add_right 1
  · intro hmn
    ext j
    have hit := iterate_qxStep_modEq hq j.2 hmn
    have hdvd : 2 ∣ 2 ^ (K - j.1) := dvd_pow_self 2 (by omega)
    have h2 : (qxStep q)^[j.1] m ≡ (qxStep q)^[j.1] n [MOD 2] := hit.of_dvd hdvd
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr h2

/-- Lagarias parity-coding bijection `ZMod (2 ^ K) ≃ (Fin K → ZMod 2)` for `Nat.qxStep q`
(`Odd q`). -/
noncomputable def qxParityEquiv (q : ℕ) (hq : Odd q) (K : ℕ) :
    ZMod (2 ^ K) ≃ (Fin K → ZMod 2) := by
  have : NeZero (2 ^ K) := ⟨pow_ne_zero K two_ne_zero⟩
  let f : ZMod (2 ^ K) → (Fin K → ZMod 2) := fun r ↦ qxParityVec q K r.val
  have hinj : Function.Injective f := by
    intro r₁ r₂ hf
    have hmod : r₁.val ≡ r₂.val [MOD 2 ^ K] := (qxParityVec_eq_iff_modEq hq K _ _).mp hf
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt r₁), Nat.mod_eq_of_lt (ZMod.val_lt r₂)] at hmod
    exact ZMod.val_injective (2 ^ K) hmod
  have hcard : Fintype.card (ZMod (2 ^ K)) = Fintype.card (Fin K → ZMod 2) := by
    simp [ZMod.card]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp]
theorem qxParityEquiv_natCast (q : ℕ) (hq : Odd q) (K n : ℕ) :
    qxParityEquiv q hq K (n : ZMod (2 ^ K)) = qxParityVec q K n := by
  have : NeZero (2 ^ K) := ⟨pow_ne_zero K two_ne_zero⟩
  change qxParityVec q K ((n : ZMod (2 ^ K)).val) = qxParityVec q K n
  rw [qxParityVec_eq_iff_modEq hq, ZMod.val_natCast]
  exact Nat.mod_modEq n (2 ^ K)

/-- Every cylinder `{n : ℕ | qxParityVec q K n ∈ S}` has asymptotic natural density
`S.card / 2 ^ K`. -/
theorem hasAsymptoticDensity_qxParityVec_mem {q : ℕ} (hq : Odd q) (K : ℕ)
    (S : Finset (Fin K → ZMod 2)) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | qxParityVec q K n ∈ S}
      ((S.card : ℝ) / (2 : ℝ) ^ K) := by
  let M := 2 ^ K
  have hM : M ≠ 0 := pow_ne_zero K two_ne_zero
  have : NeZero M := ⟨hM⟩
  let B : (Fin K → ZMod 2) → Set ℕ :=
    fun v ↦ {n : ℕ | n % M = ((qxParityEquiv q hq K).symm v).val % M}
  have hunion : {n : ℕ | qxParityVec q K n ∈ S} = ⋃ v ∈ S, B v := by
    ext n
    simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, B]
    constructor
    · intro hn
      refine ⟨qxParityVec q K n, hn, ?_⟩
      have heq : (n : ZMod M) = (qxParityEquiv q hq K).symm (qxParityVec q K n) := by
        rw [← qxParityEquiv_natCast q hq K n, Equiv.symm_apply_apply]
      rwa [← ZMod.natCast_zmod_val ((qxParityEquiv q hq K).symm (qxParityVec q K n)),
        ZMod.natCast_eq_natCast_iff'] at heq
    · rintro ⟨v, hv, hn⟩
      have heq : (n : ZMod M) = (qxParityEquiv q hq K).symm v := by
        rwa [← ZMod.natCast_zmod_val ((qxParityEquiv q hq K).symm v),
          ZMod.natCast_eq_natCast_iff']
      have hvec : qxParityVec q K n = v := by
        rw [← qxParityEquiv_natCast q hq K n, heq, Equiv.apply_symm_apply]
      exact hvec ▸ hv
  have hdisj : (S : Set (Fin K → ZMod 2)).PairwiseDisjoint B := by
    intro v₁ _ v₂ _ hne
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    simp only [Set.mem_ofPred, B] at hn₁ hn₂
    have hmod := hn₁.symm.trans hn₂
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact hne ((qxParityEquiv q hq K).symm.injective (ZMod.val_injective M hmod))
  have hpiece : ∀ v ∈ S, ProbabilityTheory.HasAsymptoticDensity (B v) (1 / (M : ℝ)) :=
    fun v _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod hM ((qxParityEquiv q hq K).symm v).val
  have hsum : (∑ _v ∈ S, (1 / (M : ℝ))) = (S.card : ℝ) / (2 : ℝ) ^ K := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    push_cast [M]
    rfl
  rw [hunion, ← hsum]
  exact ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint S hdisj hpiece

/-! ### 2. Terras's Stopping-Time Density Theorems ($3n + 1$ and $qx + 1$, $q \ge 5$) -/

private lemma odd_iff_zmod_two_eq_one' (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
  rcases even_or_odd' m with ⟨a, rfl | rfl⟩
  · constructor
    · intro h; exact False.elim ((not_even_iff_odd.mpr h) (even_two_mul a))
    · intro h
      have h0 : ((2 * a : ℕ) : ZMod 2) = 0 := by
        simp [show (2 : ZMod 2) = 0 from by decide]
      exact False.elim (zero_ne_one (h0 ▸ h))
  · constructor
    · intro _
      simp [show (2 : ZMod 2) = 0 from by decide]
    · intro _; exact ⟨a, rfl⟩

private lemma zmodBitCount_qxParityVec_three (K n : ℕ) :
    zmodBitCount (qxParityVec 3 K n) = collatzOddCount n K := by
  rw [zmodBitCount, collatzOddCount_def, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if Odd (collatzStep^[i] n) then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact if_congr (odd_iff_zmod_two_eq_one' _).symm rfl rfl

/-- **Terras's Theorem (1976)** for the compressed Collatz map `PaperLib.Nat.collatzStep`: the set
of positive integers with finite $1$-decay stopping time (`∃ k ≥ 1, collatzStep^[k] n < n`) has
asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_terras_collatzStep :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n < n} 1 := by
  refine hasAsymptoticDensity_one_of_compl_le 10 fun ε hε ↦ ?_
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (25 / ε)
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK_gt
    have : (0 : ℝ) < 25 / ε := by positivity
    linarith
  let S_bad : Finset (Fin K → ZMod 2) :=
    Finset.univ.filter fun v ↦ 3 * K ≤ 5 * zmodBitCount v
  have hcard_bound : (S_bad.card : ℝ) / (2 : ℝ) ^ K < ε := by
    have hmarkov : (K : ℤ) ^ 2 * (S_bad.card : ℤ) ≤ 25 * ((K : ℤ) * (2 : ℤ) ^ K) := by
      have hpt : ∀ v ∈ S_bad,
          (K : ℤ) ^ 2 ≤ 25 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hge : (K : ℤ) ≤ 5 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) := by
          have : 3 * K ≤ 5 * zmodBitCount v := hv.2
          omega
        have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
        nlinarith
      calc
        (K : ℤ) ^ 2 * (S_bad.card : ℤ)
          = ∑ _v ∈ S_bad, (K : ℤ) ^ 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ S_bad, 25 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 :=
          Finset.sum_le_sum hpt
        _ ≤ ∑ v : Fin K → ZMod 2, 25 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 25 * ∑ v : Fin K → ZMod 2, ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 := by
          rw [← Finset.mul_sum]
        _ = 25 * ((K : ℤ) * (2 : ℤ) ^ K) := by rw [sum_two_mul_zmodBitCount_sub_sq]
    have hmarkov_r : (K : ℝ) ^ 2 * (S_bad.card : ℝ) ≤ 25 * ((K : ℝ) * (2 : ℝ) ^ K) := by
      exact_mod_cast hmarkov
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hle : (S_bad.card : ℝ) / (2 : ℝ) ^ K ≤ 25 / (K : ℝ) := by
      rw [div_le_div_iff₀ h2K_pos hK_rpos]
      nlinarith
    have hlt25 : 25 / (K : ℝ) < ε := (div_lt_iff₀ hK_rpos).mpr (by
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith)
    exact lt_of_le_of_lt hle hlt25
  refine ⟨{n : ℕ | qxParityVec 3 K n ∈ S_bad}, (S_bad.card : ℝ) / (2 : ℝ) ^ K, hcard_bound,
    hasAsymptoticDensity_qxParityVec_mem ⟨1, rfl⟩ K S_bad, ?_⟩
  intro n hn10 hn_compl
  simp only [Set.mem_compl_iff, Set.mem_ofPred, not_and, not_exists] at hn_compl
  have hno_drop : ∀ k : ℕ, 1 ≤ k → n ≤ collatzStep^[k] n := by
    intro k hk
    have h := hn_compl (by omega) k
    omega
  have hmin_prefix : ∀ i : ℕ, i ≤ K → n ≤ collatzStep^[i] n := by
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · exact hno_drop i hi_pos
  have hbound : (collatzStep^[K] n : ℝ) ≤
      (31 / 10 : ℝ) ^ collatzOddCount n K / (2 : ℝ) ^ K * (n : ℝ) := by
    have hrec : ∀ j : ℕ, j ≤ K →
        (collatzStep^[j] n : ℝ) ≤
          (31 / 10 : ℝ) ^ collatzOddCount n j / (2 : ℝ) ^ j * (n : ℝ) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have ih' := ih (by omega)
        rw [Function.iterate_succ_apply', collatzOddCount_succ]
        set m := collatzStep^[j] n
        have hm10 : 10 ≤ m := le_trans hn10 (hmin_prefix j (by omega))
        rcases Nat.even_or_odd m with hm_ev | hm_odd
        · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_ev
          have hstep : (collatzStep m : ℝ) = (m : ℝ) / 2 := by
            have h2 : 2 * collatzStep m = m := two_mul_collatzStep_of_even hm_ev
            have h2r : 2 * (collatzStep m : ℝ) = (m : ℝ) := by exact_mod_cast h2
            linarith
          simp only [hno, ↓reduceIte, add_zero, hstep, pow_succ]
          calc
            (m : ℝ) / 2 ≤ ((31 / 10 : ℝ) ^ collatzOddCount n j / (2 : ℝ) ^ j * (n : ℝ)) / 2 :=
              div_le_div_of_nonneg_right ih' (by norm_num)
            _ = (31 / 10 : ℝ) ^ collatzOddCount n j / ((2 : ℝ) ^ j * 2) * (n : ℝ) := by ring
        · have hstep_le : (collatzStep m : ℝ) ≤ (31 / 10 : ℝ) / 2 * (m : ℝ) := by
            have h2 : 2 * collatzStep m = 3 * m + 1 := two_mul_collatzStep_of_odd hm_odd
            have h20 : 20 * collatzStep m ≤ 31 * m := by omega
            have h20r : (20 : ℝ) * (collatzStep m : ℝ) ≤ 31 * (m : ℝ) := by exact_mod_cast h20
            linarith
          simp only [hm_odd, ↓reduceIte]
          rw [pow_succ, pow_succ]
          calc
            (collatzStep m : ℝ) ≤ (31 / 10 : ℝ) / 2 * (m : ℝ) := hstep_le
            _ ≤ (31 / 10 : ℝ) / 2 *
                ((31 / 10 : ℝ) ^ collatzOddCount n j / (2 : ℝ) ^ j * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left ih' (by norm_num)
            _ = ((31 / 10 : ℝ) ^ collatzOddCount n j * (31 / 10 : ℝ)) /
                ((2 : ℝ) ^ j * 2) * (n : ℝ) := by ring
    exact hrec K le_rfl
  rw [Set.mem_ofPred, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [zmodBitCount_qxParityVec_three]
  by_contra hlt
  have hrat_lt : (collatzOddCount n K : ℝ) / (K : ℝ) < 3 / 5 := by
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_lt_div_iff₀ hK_rpos (by norm_num)]
    exact_mod_cast (by omega : collatzOddCount n K * 5 < 3 * K)
  have hlog_lt := lt_trans hrat_lt three_fifths_lt_log_two_div_log
  have hratio_lt := (three_one_tenths_pow_div_two_pow_lt_one_iff hK_pos).mpr hlog_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt_n : (collatzStep^[K] n : ℝ) < (n : ℝ) := by
    calc
      (collatzStep^[K] n : ℝ)
        ≤ (31 / 10 : ℝ) ^ collatzOddCount n K / (2 : ℝ) ^ K * (n : ℝ) := hbound
      _ < 1 * (n : ℝ) := mul_lt_mul_of_pos_right hratio_lt hn_pos
      _ = (n : ℝ) := one_mul _
  have hge_n : (n : ℝ) ≤ (collatzStep^[K] n : ℝ) := by exact_mod_cast hno_drop K hK_pos
  linarith

/-- **Terras's Theorem (1976)** for the unshortened classical Collatz map `Nat.collatzClassicStep`:
the set of positive integers with finite $1$-decay stopping time
(`∃ m ≥ 1, collatzClassicStep^[m] n < n`) has asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_terras_collatzClassicStep :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ m : ℕ, 1 ≤ m ∧ collatzClassicStep^[m] n < n} 1 := by
  have hstep_to_classic : ∀ (k n : ℕ), 1 ≤ k →
      ∃ m : ℕ, 1 ≤ m ∧ collatzClassicStep^[m] n = collatzStep^[k] n := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro n _
      have h1 : ∃ r : ℕ, 1 ≤ r ∧ collatzClassicStep^[r] n = collatzStep n := by
        rcases even_or_odd' n with ⟨a, rfl | rfl⟩
        · exact ⟨1, le_rfl, by simp [collatzClassicStep_two_mul]⟩
        · refine ⟨2, by omega, ?_⟩
          rw [collatzClassicStep_iterate_two_of_odd ⟨a, rfl⟩, collatzStep_two_mul_add_one]
      obtain ⟨r, hr1, hr_eq⟩ := h1
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact ⟨r, hr1, hr_eq⟩
      · obtain ⟨m, hm1, hm_eq⟩ := ih (collatzStep n) hk_pos
        refine ⟨m + r, by omega, ?_⟩
        rw [Function.iterate_add_apply, hr_eq, hm_eq, ← Function.iterate_succ_apply]
  have hsub : {n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n < n} ⊆
      {n : ℕ | 1 ≤ n ∧ ∃ m : ℕ, 1 ≤ m ∧ collatzClassicStep^[m] n < n} := by
    rintro n ⟨hn1, k, hk1, hk_lt⟩
    obtain ⟨m, hm1, hm_eq⟩ := hstep_to_classic k n hk1
    exact ⟨hn1, m, hm1, hm_eq ▸ hk_lt⟩
  refine hasAsymptoticDensity_one_of_compl_le 0 fun ε hε ↦ ?_
  refine ⟨{n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n < n}ᶜ, 0, hε, ?_, ?_⟩
  · simpa using hasAsymptoticDensity_terras_collatzStep.compl
  · intro n _ hn_c
    exact fun h ↦ hn_c (hsub h)

private lemma two_pow_mul_iterate_qxStep_ge {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) (K n : ℕ) :
    5 ^ zmodBitCount (qxParityVec q K n) * n ≤ 2 ^ K * (qxStep q)^[K] n := by
  induction K generalizing n with
  | zero => simp
  | succ K ih =>
    have hcons : qxParityVec q (K + 1) n =
        Fin.cons ((n : ℕ) : ZMod 2) (qxParityVec q K (qxStep q n)) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro i
        simp [qxParityVec, Function.iterate_succ_apply]
    rw [hcons, zmodBitCount_cons, Function.iterate_succ_apply, pow_succ']
    rcases even_or_odd' n with ⟨a, rfl | rfl⟩
    · have h0 : ¬ (((2 * a : ℕ) : ZMod 2) = 1) := by
        simp [show (2 : ZMod 2) = 0 from by decide]
      simp only [h0, ↓reduceIte, zero_add, qxStep_two_mul]
      have ih' := ih a
      nlinarith
    · have h1 : ((2 * a + 1 : ℕ) : ZMod 2) = 1 :=
        (odd_iff_zmod_two_eq_one' _).mp ⟨a, rfl⟩
      simp only [h1, ↓reduceIte]
      rw [add_comm 1, pow_succ]
      have hstep : 5 * (2 * a + 1) ≤ 2 * qxStep q (2 * a + 1) := by
        rw [qxStep_two_mul_add_one hq]
        rcases hq with ⟨r, rfl⟩
        have hr : 2 ≤ r := by omega
        have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        rw [hdiv]
        nlinarith
      have ih' := ih (qxStep q (2 * a + 1))
      calc
        5 ^ zmodBitCount (qxParityVec q K (qxStep q (2 * a + 1))) * 5 * (2 * a + 1)
          = 5 ^ zmodBitCount (qxParityVec q K (qxStep q (2 * a + 1))) * (5 * (2 * a + 1)) := by
            ring
        _ ≤ 5 ^ zmodBitCount (qxParityVec q K (qxStep q (2 * a + 1))) *
            (2 * qxStep q (2 * a + 1)) :=
          Nat.mul_le_mul_left _ hstep
        _ = 2 * (5 ^ zmodBitCount (qxParityVec q K (qxStep q (2 * a + 1))) *
            qxStep q (2 * a + 1)) := by ring
        _ ≤ 2 * (2 ^ K * (qxStep q)^[K] (qxStep q (2 * a + 1))) :=
          Nat.mul_le_mul_left 2 ih'
        _ = 2 * 2 ^ K * (qxStep q)^[K] (qxStep q (2 * a + 1)) := by ring

/-- **Generalized Terras Growth Theorem for $qx + 1$ ($q \ge 5$ odd)**: for every odd integer
`q ≥ 5`, the set of positive integers with finite $1$-growth stopping time under `Nat.qxStep q`
(`∃ k ≥ 1, n < (qxStep q)^[k] n`) has asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_growth_qxStep {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ n < (qxStep q)^[k] n} 1 := by
  refine hasAsymptoticDensity_one_of_compl_le 1 fun ε hε ↦ ?_
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (100 / ε)
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK_gt
    have : (0 : ℝ) < 100 / ε := by positivity
    linarith
  let S_bad : Finset (Fin K → ZMod 2) :=
    Finset.univ.filter fun v ↦ 20 * zmodBitCount v ≤ 9 * K
  have hcard_bound : (S_bad.card : ℝ) / (2 : ℝ) ^ K < ε := by
    have hmarkov : (K : ℤ) ^ 2 * (S_bad.card : ℤ) ≤ 100 * ((K : ℤ) * (2 : ℤ) ^ K) := by
      have hpt : ∀ v ∈ S_bad,
          (K : ℤ) ^ 2 ≤ 100 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hle : (K : ℤ) ≤ 10 * ((K : ℤ) - (2 : ℤ) * (zmodBitCount v : ℤ)) := by
          have : 20 * zmodBitCount v ≤ 9 * K := hv.2
          omega
        have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
        nlinarith
      calc
        (K : ℤ) ^ 2 * (S_bad.card : ℤ)
          = ∑ _v ∈ S_bad, (K : ℤ) ^ 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ S_bad, 100 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 :=
          Finset.sum_le_sum hpt
        _ ≤ ∑ v : Fin K → ZMod 2, 100 * ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 100 * ∑ v : Fin K → ZMod 2, ((2 : ℤ) * (zmodBitCount v : ℤ) - (K : ℤ)) ^ 2 := by
          rw [← Finset.mul_sum]
        _ = 100 * ((K : ℤ) * (2 : ℤ) ^ K) := by rw [sum_two_mul_zmodBitCount_sub_sq]
    have hmarkov_r : (K : ℝ) ^ 2 * (S_bad.card : ℝ) ≤ 100 * ((K : ℝ) * (2 : ℝ) ^ K) := by
      exact_mod_cast hmarkov
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hle : (S_bad.card : ℝ) / (2 : ℝ) ^ K ≤ 100 / (K : ℝ) := by
      rw [div_le_div_iff₀ h2K_pos hK_rpos]
      nlinarith
    have hlt100 : 100 / (K : ℝ) < ε := (div_lt_iff₀ hK_rpos).mpr (by
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith)
    exact lt_of_le_of_lt hle hlt100
  refine ⟨{n : ℕ | qxParityVec q K n ∈ S_bad}, (S_bad.card : ℝ) / (2 : ℝ) ^ K, hcard_bound,
    hasAsymptoticDensity_qxParityVec_mem hq K S_bad, ?_⟩
  intro n hn1 hn_compl
  simp only [Set.mem_compl_iff, Set.mem_ofPred, not_and, not_exists] at hn_compl
  have hle_n : (qxStep q)^[K] n ≤ n := by
    have h := hn_compl hn1 K
    omega
  rw [Set.mem_ofPred, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hgt
  have h9 : 9 * K < 20 * zmodBitCount (qxParityVec q K n) := by omega
  have h5_gt_2 : 2 ^ K < 5 ^ zmodBitCount (qxParityVec q K n) := by
    by_contra hpow_le
    have hle20 : (5 ^ zmodBitCount (qxParityVec q K n)) ^ 20 ≤ (2 ^ K) ^ 20 :=
      Nat.pow_le_pow_left (by omega) 20
    rw [← pow_mul, ← pow_mul, mul_comm _ 20, mul_comm K 20] at hle20
    have h2_lt_5 : (2 ^ 20) ^ K < (5 ^ 9) ^ K :=
      Nat.pow_lt_pow_left (by decide : 2 ^ 20 < 5 ^ 9) (by omega : K ≠ 0)
    rw [← pow_mul, ← pow_mul] at h2_lt_5
    have h5_mono : 5 ^ (9 * K) < 5 ^ (20 * zmodBitCount (qxParityVec q K n)) :=
      Nat.pow_lt_pow_right (by decide : 1 < 5) h9
    omega
  have hstep_ge := two_pow_mul_iterate_qxStep_ge hq hq5 K n
  have hmul_lt : 2 ^ K * n < 5 ^ zmodBitCount (qxParityVec q K n) * n :=
    Nat.mul_lt_mul_of_pos_right h5_gt_2 hn1
  have : 2 ^ K * n < 2 ^ K * (qxStep q)^[K] n := lt_of_lt_of_le hmul_lt hstep_ge
  have : n < (qxStep q)^[K] n := Nat.lt_of_mul_lt_mul_left this
  omega

/-- Sharpness of `5 ≤ q` at `q = 1`: `{n : ℕ | 1 ≤ n ∧ ∃ k ≥ 1, n < (qxStep 1)^[k] n}` is empty. -/
theorem growthSet_qxStep_one_eq_empty :
    {n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ n < (qxStep 1)^[k] n} = ∅ := by
  have hle_step : ∀ m : ℕ, 1 ≤ m → qxStep 1 m ≤ m ∧ 1 ≤ qxStep 1 m := by
    intro m hm
    rcases even_or_odd' m with ⟨a, rfl | rfl⟩
    · rw [qxStep_two_mul]; omega
    · rw [qxStep_two_mul_add_one (q := 1) ⟨0, rfl⟩]; omega
  have hle_iter : ∀ k m : ℕ, 1 ≤ m → (qxStep 1)^[k] m ≤ m ∧ 1 ≤ (qxStep 1)^[k] m := by
    intro k
    induction k with
    | zero => intro m hm; exact ⟨le_rfl, hm⟩
    | succ k ih =>
      intro m hm
      obtain ⟨h1, h2⟩ := hle_step m hm
      obtain ⟨ih1, ih2⟩ := ih (qxStep 1 m) h2
      rw [Function.iterate_succ_apply]
      exact ⟨ih1.trans h1, ih2⟩
  ext n
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hn1 k _
  have := (hle_iter k n hn1).1
  omega

end Nat

/-! ### 3. Normalized Haar Probability Measure on $\mathbb{Z}_p$ & $2$-adic Shift Conjugacy -/

namespace PadicInt

namespace Borel

/-- Canonical Borel measurable space on $p$-adic integers `ℤ_[p]`, scoped to `PadicInt.Borel`. -/
noncomputable scoped instance instMeasurableSpace (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] :=
  borel ℤ_[p]

/-- `PadicInt.Borel.instMeasurableSpace` is a `BorelSpace`. -/
scoped instance instBorelSpace (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] :=
  ⟨rfl⟩

end Borel

section HaarProb

variable (p : ℕ) [hp : Fact p.Prime]

/-- Compact `Set.univ` packaged as `PositiveCompacts ℤ_[p]`. -/
noncomputable def univPositiveCompacts : PositiveCompacts ℤ_[p] where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := ⟨0, by simp⟩

/-- Canonical normalized Borel additive Haar probability measure on `ℤ_[p]`. -/
noncomputable def haarProbMeasure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    Measure ℤ_[p] :=
  Measure.addHaarMeasure (univPositiveCompacts p)

instance instIsAddHaarMeasureHaarProb [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (haarProbMeasure p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure (univPositiveCompacts p)

theorem haarProbMeasure_univ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    haarProbMeasure p Set.univ = 1 :=
  Measure.addHaarMeasure_self (K₀ := univPositiveCompacts p)

instance instIsProbabilityMeasureHaarProb [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    IsProbabilityMeasure (haarProbMeasure p) :=
  ⟨haarProbMeasure_univ p⟩

/-- Coset cylinder `{z : ℤ_[p] | z.appr n = k}`. -/
def apprCylinder (n k : ℕ) : Set ℤ_[p] :=
  {z : ℤ_[p] | z.appr n = k}

theorem mem_apprCylinder_iff {n k : ℕ} {z : ℤ_[p]} :
    z ∈ apprCylinder (p := p) n k ↔ z.appr n = k := by
  rfl

theorem isOpen_apprCylinder (n k : ℕ) : IsOpen (apprCylinder (p := p) n k) :=
  (isOpen_discrete ({k} : Set ℕ)).preimage (PadicInt.continuous_appr (p := p) n)

theorem measurableSet_apprCylinder [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) :
    MeasurableSet (apprCylinder (p := p) n k) :=
  (isOpen_apprCylinder p n k).measurableSet

private lemma appr_eq_iff_dvd_sub {n : ℕ} {u v : ℤ_[p]} :
    u.appr n = v.appr n ↔ (p : ℤ_[p]) ^ n ∣ u - v := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero, ← (ZMod.val_injective (p ^ n)).eq_iff, PadicInt.val_toZModPow_eq_appr,
    PadicInt.val_toZModPow_eq_appr]

private lemma appr_eq_appr_iff_norm_sub_le {n : ℕ} {u v : ℤ_[p]} :
    u.appr n = v.appr n ↔ ‖u - v‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [appr_eq_iff_dvd_sub (p := p), ← Ideal.mem_span_singleton,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]

private lemma appr_eq_mod_of_le {n m : ℕ} (hnm : n ≤ m) (z : ℤ_[p]) :
    z.appr n = z.appr m % p ^ n := by
  have hdvd : (p : ℤ_[p]) ^ n ∣ (z.appr m : ℤ_[p]) - (z.appr n : ℤ_[p]) := by
    have h1 : (p : ℤ_[p]) ^ n ∣ z - (z.appr n : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec n z)
    have h2 : (p : ℤ_[p]) ^ n ∣ z - (z.appr m : ℤ_[p]) :=
      dvd_trans (pow_dvd_pow _ hnm) (Ideal.mem_span_singleton.mp (PadicInt.appr_spec m z))
    have hsub := dvd_sub h1 h2
    simpa [sub_sub_sub_cancel_left] using hsub
  have hmod_zmod : ((z.appr n : ℕ) : ZMod (p ^ n)) = ((z.appr m : ℕ) : ZMod (p ^ n)) := by
    have hker : PadicInt.toZModPow n ((z.appr m : ℤ_[p]) - (z.appr n : ℤ_[p])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hdvd
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hker
    exact hker.symm
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (z.appr_lt n)] at hmod_zmod

private lemma isTopologicalBasis_apprCylinders :
    IsTopologicalBasis (insert (∅ : Set ℤ_[p])
      {s : Set ℤ_[p] | ∃ n k : ℕ, k < p ^ n ∧ s = apprCylinder (p := p) n k}) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s (rfl | ⟨n, k, _, rfl⟩)
    · exact isOpen_empty
    · exact isOpen_apprCylinder p n k
  · intro x U hxU hU
    rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
    have htend : Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    rcases (tendsto_atTop_nhds.mp htend (Set.Iio ε) hε isOpen_Iio) with ⟨N, hN⟩
    have hpow_lt : (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) < ε := by
      have h1 : ((p : ℝ)⁻¹) ^ (N + 1) < ε := hN (N + 1) (Nat.le_succ N)
      rwa [inv_pow, ← zpow_natCast, ← zpow_neg] at h1
    refine ⟨apprCylinder (p := p) (N + 1) (x.appr (N + 1)),
      Or.inr ⟨N + 1, x.appr (N + 1), x.appr_lt (N + 1), rfl⟩, rfl, ?_⟩
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖z - x‖ ≤ (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) :=
      (appr_eq_appr_iff_norm_sub_le (p := p)).mp hz
    exact lt_of_le_of_lt hle hpow_lt

private lemma isPiSystem_apprCylinders :
    IsPiSystem (insert (∅ : Set ℤ_[p])
      {s : Set ℤ_[p] | ∃ n k : ℕ, k < p ^ n ∧ s = apprCylinder (p := p) n k}) := by
  rintro s₁ (rfl | ⟨n₁, k₁, hk₁, rfl⟩) s₂ (rfl | ⟨n₂, k₂, hk₂, rfl⟩) hne
  · simp
  · simp
  · simp
  · rcases hne with ⟨w, hw₁, hw₂⟩
    change w.appr n₁ = k₁ at hw₁
    change w.appr n₂ = k₂ at hw₂
    rcases le_total n₁ n₂ with hle | hle
    · have heq : apprCylinder (p := p) n₁ k₁ ∩ apprCylinder (p := p) n₂ k₂ =
          apprCylinder (p := p) n₂ k₂ := by
        ext z
        simp only [mem_inter_iff, apprCylinder, mem_ofPred, and_iff_right_iff_imp]
        intro hz₂
        rw [appr_eq_mod_of_le p hle z, hz₂, ← hw₂, ← appr_eq_mod_of_le p hle w, hw₁]
      rw [heq]
      exact Or.inr ⟨n₂, k₂, hk₂, rfl⟩
    · have heq : apprCylinder (p := p) n₁ k₁ ∩ apprCylinder (p := p) n₂ k₂ =
          apprCylinder (p := p) n₁ k₁ := by
        ext z
        simp only [mem_inter_iff, apprCylinder, mem_ofPred, and_iff_left_iff_imp]
        intro hz₁
        rw [appr_eq_mod_of_le p hle z, hz₁, ← hw₁, ← appr_eq_mod_of_le p hle w, hw₂]
      rw [heq]
      exact Or.inr ⟨n₁, k₁, hk₁, rfl⟩

private lemma measure_eq_of_apprCylinder_eq [m0 : MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {μ ν : Measure ℤ_[p]} [IsFiniteMeasure μ]
    (hcyl : ∀ n k : ℕ, k < p ^ n →
      μ (apprCylinder (p := p) n k) = ν (apprCylinder (p := p) n k))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite
    (insert (∅ : Set ℤ_[p])
      {s : Set ℤ_[p] | ∃ n k : ℕ, k < p ^ n ∧ s = apprCylinder (p := p) n k}) ?_
    (isPiSystem_apprCylinders p) ?_ huniv
  · rw [BorelSpace.measurable_eq (α := ℤ_[p])]
    exact (isTopologicalBasis_apprCylinders p).borel_eq_generateFrom
  · rintro s (rfl | ⟨n, k, hk, rfl⟩)
    · simp
    · exact hcyl n k hk

/-- Every `p ^ n`-coset `{z : ℤ_[p] | z.appr n = k}` (`k < p ^ n`) has normalized Haar measure
`(p ^ n : ℝ≥0∞)⁻¹`. -/
theorem haarProbMeasure_appr_eq [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) {k : ℕ} (hk : k < p ^ n) :
    haarProbMeasure p (apprCylinder (p := p) n k) = ((p ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpre : ∀ m : ℕ, m < p ^ n →
      apprCylinder (p := p) n m = (fun z : ℤ_[p] ↦ -(m : ℤ_[p]) + z) ⁻¹'
        apprCylinder (p := p) n 0 := by
    intro m hm
    have hm_appr : ((m : ℕ) : ℤ_[p]).appr n = m := by
      rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hm]
    have h0_appr : (0 : ℤ_[p]).appr n = 0 := by
      simpa using PadicInt.appr_natCast (p := p) 0 n
    ext z
    simp only [apprCylinder, mem_ofPred, mem_preimage]
    nth_rw 1 [← hm_appr]
    rw [← h0_appr, appr_eq_iff_dvd_sub (p := p), appr_eq_iff_dvd_sub (p := p)]
    have heq : -(m : ℤ_[p]) + z - 0 = z - (m : ℤ_[p]) := by ring
    rw [heq]
  have heq_zero : ∀ m : ℕ, m < p ^ n →
      haarProbMeasure p (apprCylinder (p := p) n m) =
        haarProbMeasure p (apprCylinder (p := p) n 0) := by
    intro m hm
    rw [hpre m hm, measure_preimage_add]
  have hunion : (Set.univ : Set ℤ_[p]) = ⋃ j : Fin (p ^ n), apprCylinder (p := p) n j.1 := by
    ext z
    simp only [mem_univ, mem_iUnion, apprCylinder, mem_ofPred, true_iff]
    exact ⟨⟨z.appr n, z.appr_lt n⟩, rfl⟩
  have hdisj : Pairwise fun i j : Fin (p ^ n) ↦
      Disjoint (apprCylinder (p := p) n i.1) (apprCylinder (p := p) n j.1) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ hij (Fin.ext ?_)
    exact hzi.symm.trans hzj
  have hsum : (1 : ℝ≥0∞) =
      ((p ^ n : ℕ) : ℝ≥0∞) * haarProbMeasure p (apprCylinder (p := p) n 0) := by
    rw [← haarProbMeasure_univ p, hunion,
      measure_iUnion hdisj fun j ↦ measurableSet_apprCylinder p n j.1]
    have hconst : (fun j : Fin (p ^ n) ↦ haarProbMeasure p (apprCylinder (p := p) n j.1)) =
        fun _ : Fin (p ^ n) ↦ haarProbMeasure p (apprCylinder (p := p) n 0) := by
      ext j
      exact heq_zero j.1 j.2
    rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 : ((p ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero n hp.out.ne_zero
  have htop : ((p ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    haarProbMeasure p (apprCylinder (p := p) n k)
      = haarProbMeasure p (apprCylinder (p := p) n 0) := heq_zero k hk
    _ = (((p ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((p ^ n : ℕ) : ℝ≥0∞)) *
          haarProbMeasure p (apprCylinder (p := p) n 0) := by
        rw [ENNReal.inv_mul_cancel hp0 htop, one_mul]
    _ = ((p ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          (((p ^ n : ℕ) : ℝ≥0∞) * haarProbMeasure p (apprCylinder (p := p) n 0)) := by
        rw [mul_assoc]
    _ = ((p ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [← hsum, mul_one]

/-- Every isometric homeomorphism `Φ : ℤ_[p] ≃ᵢ ℤ_[p]` preserves `PadicInt.haarProbMeasure p`. -/
theorem measurePreserving_isometryEquiv [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (Φ : ℤ_[p] ≃ᵢ ℤ_[p]) :
    MeasurePreserving Φ (haarProbMeasure p) (haarProbMeasure p) := by
  have hmeas : Measurable Φ := Φ.continuous.measurable
  refine ⟨hmeas, measure_eq_of_apprCylinder_eq p ?_ ?_⟩
  · intro n k hk
    rw [Measure.map_apply hmeas (measurableSet_apprCylinder p n k)]
    have hk_appr : ((k : ℕ) : ℤ_[p]).appr n = k := by
      rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hk]
    let w : ℤ_[p] := Φ.symm (k : ℤ_[p])
    have hpre_eq : Φ ⁻¹' apprCylinder (p := p) n k = apprCylinder (p := p) n (w.appr n) := by
      ext z
      simp only [mem_preimage, apprCylinder, mem_ofPred]
      nth_rw 1 [← hk_appr]
      rw [appr_eq_appr_iff_norm_sub_le (p := p), appr_eq_appr_iff_norm_sub_le (p := p)]
      have hnorm : ‖Φ z - (k : ℤ_[p])‖ = ‖z - w‖ := by
        have hw : (k : ℤ_[p]) = Φ w := (Φ.apply_symm_apply _).symm
        rw [hw, ← dist_eq_norm, ← dist_eq_norm]
        exact Φ.isometry.dist_eq z w
      rw [hnorm]
    rw [hpre_eq, haarProbMeasure_appr_eq p n (w.appr_lt n), haarProbMeasure_appr_eq p n hk]
  · rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]

/-- Self-similar coset map `y ↦ p * y + j` on `ℤ_[p]` pushes `(p : ℝ≥0∞)⁻¹ • haarProbMeasure p` to
the restriction of `haarProbMeasure p` to `{z | z.appr 1 = j.1}`. -/
theorem map_mul_add_haarProbMeasure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (j : Fin p) :
    Measure.map (fun y : ℤ_[p] ↦ (p : ℤ_[p]) * y + (j.1 : ℤ_[p]))
      (((p : ℝ≥0∞)⁻¹) • haarProbMeasure p) =
      (haarProbMeasure p).restrict (apprCylinder (p := p) 1 j.1) := by
  let f : ℤ_[p] → ℤ_[p] := fun y ↦ (p : ℤ_[p]) * y + (j.1 : ℤ_[p])
  have hf_cont : Continuous f :=
    (continuous_const.mul continuous_id).add continuous_const
  have hf_meas : Measurable f := hf_cont.measurable
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have : IsFiniteMeasure (Measure.map f (((p : ℝ≥0∞)⁻¹) • haarProbMeasure p)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, smul_apply,
      haarProbMeasure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp_ne0)
  refine measure_eq_of_apprCylinder_eq p ?_ ?_
  · intro n k hk
    rw [Measure.map_apply hf_meas (measurableSet_apprCylinder p n k),
      Measure.restrict_apply (measurableSet_apprCylinder p n k)]
    rcases n with _ | m
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      have hc0 : apprCylinder (p := p) 0 0 = Set.univ := by
        ext z; simp [apprCylinder]
      rw [hc0, Set.preimage_univ, Set.univ_inter, smul_apply, haarProbMeasure_univ,
        smul_eq_mul, mul_one, haarProbMeasure_appr_eq p 1 (by simp)]
      simp
    · by_cases hrem : k % p = j.1
      · let q : ℕ := k / p
        have hq_lt : q < p ^ m := by
          have hk' : k < p * p ^ m := by simpa [pow_succ'] using hk
          exact Nat.div_lt_of_lt_mul hk'
        have hk_decomp : j.1 + p * q = k := by
          rw [← hrem]
          exact Nat.mod_add_div k p
        have hpre : f ⁻¹' apprCylinder (p := p) (m + 1) k = apprCylinder (p := p) m q := by
          have hk_appr : ((k : ℕ) : ℤ_[p]).appr (m + 1) = k := by
            rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hk]
          have hq_appr : ((q : ℕ) : ℤ_[p]).appr m = q := by
            rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hq_lt]
          ext y
          simp only [mem_preimage, apprCylinder, mem_ofPred, f]
          nth_rw 1 [← hk_appr]
          nth_rw 1 [← hq_appr]
          rw [appr_eq_iff_dvd_sub (p := p), appr_eq_iff_dvd_sub (p := p)]
          have hdiff : (p : ℤ_[p]) * y + (j.1 : ℤ_[p]) - (k : ℤ_[p]) =
              (p : ℤ_[p]) * (y - (q : ℤ_[p])) := by
            rw [← hk_decomp]
            push_cast
            ring
          rw [hdiff, pow_succ']
          exact mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hinter : apprCylinder (p := p) (m + 1) k ∩ apprCylinder (p := p) 1 j.1 =
            apprCylinder (p := p) (m + 1) k := by
          ext z
          simp only [mem_inter_iff, apprCylinder, mem_ofPred, and_iff_left_iff_imp]
          intro hz
          rw [appr_eq_mod_of_le p (Nat.succ_le_succ (Nat.zero_le m)) z, hz, pow_one, hrem]
        rw [hpre, hinter, smul_apply, smul_eq_mul, haarProbMeasure_appr_eq p m hq_lt,
          haarProbMeasure_appr_eq p (m + 1) hk]
        rw [pow_succ', Nat.cast_mul, ENNReal.mul_inv (Or.inl hp_ne0) (Or.inl hp_top)]
      · have hpre : f ⁻¹' apprCylinder (p := p) (m + 1) k = ∅ := by
          ext y
          simp only [mem_preimage, apprCylinder, mem_ofPred, mem_empty_iff_false, iff_false, f]
          intro hy
          have h1 := appr_eq_mod_of_le p (Nat.succ_le_succ (Nat.zero_le m))
            ((p : ℤ_[p]) * y + (j.1 : ℤ_[p]))
          rw [hy, pow_one] at h1
          have hj_appr : ((p : ℤ_[p]) * y + (j.1 : ℤ_[p])).appr 1 = j.1 := by
            have hj_cast : ((j.1 : ℕ) : ℤ_[p]).appr 1 = j.1 := by
              rw [PadicInt.appr_natCast, pow_one, Nat.mod_eq_of_lt j.2]
            nth_rw 2 [← hj_cast]
            rw [appr_eq_iff_dvd_sub (p := p)]
            exact ⟨y, by ring⟩
          exact hrem (h1.symm.trans hj_appr)
        have hinter : apprCylinder (p := p) (m + 1) k ∩ apprCylinder (p := p) 1 j.1 = ∅ := by
          ext z
          simp only [mem_inter_iff, apprCylinder, mem_ofPred, mem_empty_iff_false, iff_false,
            not_and]
          intro hzk hzj
          have h1 := appr_eq_mod_of_le p (Nat.succ_le_succ (Nat.zero_le m)) z
          rw [hzk, hzj, pow_one] at h1
          exact hrem h1.symm
        simp [hpre, hinter]
  · rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, smul_apply, haarProbMeasure_univ, smul_eq_mul, mul_one,
      haarProbMeasure_appr_eq p 1 (by simp)]
    simp

/-- Self-similar coset disintegration for Bochner integrals over `ℤ_[p]`:
$\int_{\mathbb{Z}_p} g(z)\,d\mu(z) =
  p^{-1} \sum_{j=0}^{p-1} \int_{\mathbb{Z}_p} g(p y + j)\,d\mu(y)$. -/
theorem integral_eq_avg_sum_mul_add [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℤ_[p] → E}
    (hg : Integrable g (haarProbMeasure p)) :
    (∫ z, g z ∂(haarProbMeasure p)) =
      ((p : ℝ)⁻¹) • ∑ j : Fin p,
        ∫ y, g ((p : ℤ_[p]) * y + (j.1 : ℤ_[p])) ∂(haarProbMeasure p) := by
  have hunion : (Set.univ : Set ℤ_[p]) = ⋃ j ∈ (Finset.univ : Finset (Fin p)),
      apprCylinder (p := p) 1 j.1 := by
    ext z
    simp only [mem_univ, mem_iUnion, Finset.mem_univ, exists_const, apprCylinder, mem_ofPred,
      true_iff]
    exact ⟨⟨z.appr 1, by simpa using z.appr_lt 1⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)))
      (fun j : Fin p ↦ apprCylinder (p := p) 1 j.1) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ hij (Fin.ext ?_)
    exact hzi.symm.trans hzj
  rw [← setIntegral_univ, hunion,
    integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_apprCylinder p 1 j.1) hdisj
      (fun j _ ↦ hg.integrableOn),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let f : ℤ_[p] → ℤ_[p] := fun y ↦ (p : ℤ_[p]) * y + (j.1 : ℤ_[p])
  have hf_aemeas : AEMeasurable f (((p : ℝ≥0∞)⁻¹) • haarProbMeasure p) :=
    ((continuous_const.mul continuous_id).add continuous_const).measurable.aemeasurable
  have hmap := map_mul_add_haarProbMeasure p j
  have haesm : AEStronglyMeasurable g
      (Measure.map f (((p : ℝ≥0∞)⁻¹) • haarProbMeasure p)) := by
    rw [hmap]
    exact hg.restrict.aestronglyMeasurable
  change ∫ z, g z ∂((haarProbMeasure p).restrict (apprCylinder (p := p) 1 j.1)) = _
  rw [← hmap, integral_map hf_aemeas haesm, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

end HaarProb

section ShiftConjugacy

open scoped Borel

/-- The $2$-adic extension of the shortened $qx + 1$ map on `ℤ_[2]`: sends `2 * w` to `w` and
`2 * w + 1` to `q * w + (q + 1) / 2`. -/
noncomputable def qxMap (q : ℕ) (z : ℤ_[2]) : ℤ_[2] :=
  if z.digit 0 = 0 then z.digitShift else ((q + 1) / 2 : ℕ) + (q : ℤ_[2]) * z.digitShift

theorem two_mul_qxMap {q : ℕ} (hq : Odd q) (z : ℤ_[2]) :
    (2 : ℤ_[2]) * qxMap q z =
      if z.digit 0 = 0 then z else (q : ℤ_[2]) * z + 1 := by
  dsimp [qxMap]
  split_ifs with h0
  · have h := mul_digitShift (p := 2) z
    rw [h0] at h
    simpa using h
  · have hlt : z.digit 0 < 2 := z.digit_lt 0
    have h1 : z.digit 0 = 1 := by omega
    have h := mul_digitShift (p := 2) z
    rw [h1] at h
    rcases hq with ⟨m, rfl⟩
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    push_cast
    linear_combination (2 * (m : ℤ_[2]) + 1) * h

theorem continuous_qxMap (q : ℕ) : Continuous (qxMap q) := by
  have h : qxMap q = fun z : ℤ_[2] ↦
      if z.appr 1 = 0 then z.digitShift else ((q + 1) / 2 : ℕ) + (q : ℤ_[2]) * z.digitShift := by
    ext z
    simp [qxMap]
  rw [h]
  refine Continuous.if ?_ continuous_digitShift
    (continuous_const.add (continuous_const.mul continuous_digitShift))
  intro z hz
  have hclopen : IsClopen {w : ℤ_[2] | w.appr 1 = 0} :=
    ⟨(isClosed_discrete {0}).preimage (continuous_appr 1), isOpen_apprCylinder 2 1 0⟩
  rw [hclopen.frontier_eq] at hz
  exact False.elim hz

/-- For every odd `q`, `PadicInt.qxMap q` is $2$-to-$1$ and therefore **not** injective (hence not a
homeomorphism of `ℤ_[2]`): both `0` and `-q⁻¹` map to `0`. -/
theorem not_injective_qxMap {q : ℕ} (hq : Odd q) :
    ¬ Function.Injective (qxMap q) := by
  intro hinj
  have h2_ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
  have hnorm_q : ‖(q : ℤ_[2])‖ = 1 := by
    have hndvd : ¬ (2 : ℤ) ∣ (q : ℤ) := by
      rcases hq with ⟨m, rfl⟩
      omega
    have hle : ‖((q : ℤ) : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
    have hnlt : ¬ ‖((q : ℤ) : ℤ_[2])‖ < 1 := by
      rwa [PadicInt.norm_int_lt_one_iff_dvd]
    simpa using le_antisymm hle (not_lt.mp hnlt)
  have hu : IsUnit (q : ℤ_[2]) := PadicInt.isUnit_iff.mpr hnorm_q
  rcases hu with ⟨u, hu_val⟩
  let z₁ : ℤ_[2] := -(↑u⁻¹ : ℤ_[2])
  have hqz₁ : (q : ℤ_[2]) * z₁ = -1 := by
    dsimp [z₁]
    rw [← hu_val, mul_neg, Units.mul_inv]
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqz₁
    exact one_ne_zero (neg_eq_zero.mp hqz₁.symm)
  have hz₁_d0 : z₁.digit 0 = 1 := by
    by_contra hne1
    have hlt : z₁.digit 0 < 2 := z₁.digit_lt 0
    have hd0 : z₁.digit 0 = 0 := by omega
    have h2dvd : (2 : ℤ_[2]) ∣ z₁ := ⟨z₁.digitShift, by
      have h := eq_digit_zero_add_mul_digitShift z₁
      rw [hd0] at h
      simpa using h⟩
    have h2dvd_neg1 : (2 : ℤ_[2]) ∣ -1 := hqz₁ ▸ dvd_mul_of_dvd_right h2dvd _
    have hnorm_le : ‖(-1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (-1) 1).mpr
        (Ideal.mem_span_singleton.mpr (by simpa using h2dvd_neg1))
    norm_num at hnorm_le
  have hqx_z₁ : qxMap q z₁ = 0 := by
    have hmul := two_mul_qxMap hq z₁
    have hz₁_ne0 : ¬ (z₁.digit 0 = 0) := by omega
    simp only [hz₁_ne0, ↓reduceIte, hqz₁, neg_add_cancel] at hmul
    exact mul_left_cancel₀ h2_ne (hmul.trans (mul_zero _).symm)
  have hqx_0 : qxMap q 0 = 0 := by
    have hmul := two_mul_qxMap hq 0
    simp only [zero_digit 0, ↓reduceIte] at hmul
    exact mul_left_cancel₀ h2_ne (hmul.trans (mul_zero _).symm)
  exact hz₁_ne (hinj (hqx_z₁.trans hqx_0.symm))

/-- Parity-coding map $\Phi_q(z) = \sum_{k=0}^\infty ((T_q^k z).\mathrm{digit}\,0) \cdot 2^k$ on
`ℤ_[2]`. -/
noncomputable def qxParityCoding (q : ℕ) (z : ℤ_[2]) : ℤ_[2] :=
  ∑' k : ℕ, ((((qxMap q)^[k] z).digit 0 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ k

@[simp]
theorem digit_qxParityCoding (q : ℕ) (z : ℤ_[2]) (k : ℕ) :
    (qxParityCoding q z).digit k = ((qxMap q)^[k] z).digit 0 :=
  digit_tsum_natCast_mul_pow (fun n ↦ ((qxMap q)^[n] z).digit_lt 0) k

/-- Semi-conjugacy identity $\Phi_q(T_q(z)) = \theta(\Phi_q(z))$ (`PadicInt.digitShift`). -/
theorem qxParityCoding_qxMap (q : ℕ) (z : ℤ_[2]) :
    qxParityCoding q (qxMap q z) = (qxParityCoding q z).digitShift := by
   apply ext_digit
   intro k
   rw [digit_qxParityCoding, digit_digitShift, digit_qxParityCoding, Function.iterate_succ_apply]

private lemma appr_succ_eq_iff_digit_zero_and_shift {u v : ℤ_[2]} {N : ℕ} :
    u.appr (N + 1) = v.appr (N + 1) ↔
      u.digit 0 = v.digit 0 ∧ u.digitShift.appr N = v.digitShift.appr N := by
  have h2_ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
  rw [appr_eq_iff_dvd_sub (p := 2), appr_eq_iff_dvd_sub (p := 2)]
  constructor
  · intro hdvd
    have hdvd1 : (2 : ℤ_[2]) ^ 1 ∣ u - v :=
      dvd_trans (pow_dvd_pow _ (Nat.succ_pos N)) hdvd
    have happr1 : u.appr 1 = v.appr 1 := (appr_eq_iff_dvd_sub (p := 2)).mpr hdvd1
    have hd0 : u.digit 0 = v.digit 0 := by simpa only [digit_zero] using happr1
    refine ⟨hd0, ?_⟩
    have hdiff : u - v = (2 : ℤ_[2]) * (u.digitShift - v.digitShift) := by
      have hu := eq_digit_zero_add_mul_digitShift u
      have hv := eq_digit_zero_add_mul_digitShift v
      rw [hd0] at hu
      linear_combination hu - hv
    rw [hdiff, pow_succ'] at hdvd
    exact (mul_dvd_mul_iff_left h2_ne).mp hdvd
  · rintro ⟨hd0, hdvdN⟩
    have hdiff : u - v = (2 : ℤ_[2]) * (u.digitShift - v.digitShift) := by
      have hu := eq_digit_zero_add_mul_digitShift u
      have hv := eq_digit_zero_add_mul_digitShift v
      rw [hd0] at hu
      linear_combination hu - hv
    rw [hdiff, pow_succ']
    exact mul_dvd_mul_left 2 hdvdN

theorem appr_qxParityCoding_eq_iff {q : ℕ} (hq : Odd q) (N : ℕ) (x y : ℤ_[2]) :
    (qxParityCoding q x).appr N = (qxParityCoding q y).appr N ↔ x.appr N = y.appr N := by
  induction N generalizing x y with
  | zero =>
    have h0 : ∀ z : ℤ_[2], z.appr 0 = 0 := fun z ↦ Nat.lt_one_iff.mp (z.appr_lt 0)
    simp [h0]
  | succ N ih =>
    rw [appr_succ_eq_iff_digit_zero_and_shift, appr_succ_eq_iff_digit_zero_and_shift,
      digit_qxParityCoding, Function.iterate_zero_apply,
      digit_qxParityCoding, Function.iterate_zero_apply,
      ← qxParityCoding_qxMap, ← qxParityCoding_qxMap, ih]
    refine and_congr_right fun hd0 ↦ ?_
    rw [appr_eq_iff_dvd_sub (p := 2), appr_eq_iff_dvd_sub (p := 2)]
    by_cases hx0 : x.digit 0 = 0
    · have hy0 : y.digit 0 = 0 := hd0 ▸ hx0
      simp [qxMap, hx0, hy0]
    · have hy0 : ¬ (y.digit 0 = 0) := hd0 ▸ hx0
      have hdiff : qxMap q x - qxMap q y = (q : ℤ_[2]) * (x.digitShift - y.digitShift) := by
        simp only [qxMap, hx0, hy0, ↓reduceIte]
        ring
      rw [hdiff]
      have hnorm_q : ‖(q : ℤ_[2])‖ = 1 := by
        have hndvd : ¬ (2 : ℤ) ∣ (q : ℤ) := by
          rcases hq with ⟨m, rfl⟩
          omega
        simpa using le_antisymm (PadicInt.norm_le_one _)
          (not_lt.mp ((PadicInt.norm_int_lt_one_iff_dvd _).not.mpr hndvd))
      rcases PadicInt.isUnit_iff.mpr hnorm_q with ⟨u, hu⟩
      rw [← hu]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨↑u⁻¹ * c, by
          calc
            x.digitShift - y.digitShift = ↑u⁻¹ * ((u : ℤ_[2]) * (x.digitShift - y.digitShift)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = ↑u⁻¹ * (((2 : ℕ) : ℤ_[2]) ^ N * c) := by rw [hc]
            _ = ((2 : ℕ) : ℤ_[2]) ^ N * (↑u⁻¹ * c) := by ring⟩,
        fun hd ↦ dvd_mul_of_dvd_right hd _⟩

private lemma exists_nat_norm_eq_two_zpow_neg {w : ℤ_[2]} (hw : w ≠ 0) :
    ∃ N : ℕ, ‖w‖ = ((2 : ℕ) : ℝ) ^ (-(N : ℤ)) := by
  have hqw : (w : ℚ_[2]) ≠ 0 := fun h0 ↦ hw (Subtype.ext h0)
  have hnorm : ‖w‖ = ((2 : ℕ) : ℝ) ^ (-(w : ℚ_[2]).valuation) := by
    rw [PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation hqw]
  have hle1 : ((2 : ℕ) : ℝ) ^ (-(w : ℚ_[2]).valuation) ≤ ((2 : ℕ) : ℝ) ^ (0 : ℤ) := by
    simpa [hnorm] using PadicInt.norm_le_one w
  have hneg_le : -(w : ℚ_[2]).valuation ≤ 0 :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ))).mp hle1
  have hv_nonneg : 0 ≤ (w : ℚ_[2]).valuation := by omega
  refine ⟨(w : ℚ_[2]).valuation.toNat, ?_⟩
  rw [hnorm, Int.toNat_of_nonneg hv_nonneg]

theorem isometry_qxParityCoding {q : ℕ} (hq : Odd q) :
    Isometry (qxParityCoding q) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hphi_ne : qxParityCoding q x ≠ qxParityCoding q y := by
      intro heq
      apply hxy
      apply ext_digit
      intro k
      have hk := congrArg (fun z : ℤ_[2] ↦ z.appr (k + 1)) heq
      have hkx := (appr_qxParityCoding_eq_iff hq (k + 1) x y).mp hk
      have hk0 : x.appr k = y.appr k := by
        rw [appr_eq_mod_of_le 2 (Nat.le_succ k) x, appr_eq_mod_of_le 2 (Nat.le_succ k) y, hkx]
      rw [digit_def, digit_def, hkx, hk0]
    have hle_iff : ∀ N : ℕ,
        ‖qxParityCoding q x - qxParityCoding q y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(N : ℤ)) ↔
          ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(N : ℤ)) := by
      intro N
      rw [← appr_eq_appr_iff_norm_sub_le (p := 2), ← appr_eq_appr_iff_norm_sub_le (p := 2)]
      exact appr_qxParityCoding_eq_iff hq N x y
    obtain ⟨vx, hnx⟩ := exists_nat_norm_eq_two_zpow_neg (sub_ne_zero.mpr hxy)
    obtain ⟨vp, hnp⟩ := exists_nat_norm_eq_two_zpow_neg (sub_ne_zero.mpr hphi_ne)
    have hle1 : ((2 : ℕ) : ℝ) ^ (-(vp : ℤ)) ≤ ((2 : ℕ) : ℝ) ^ (-(vx : ℤ)) := by
      rw [← hnp]
      exact (hle_iff vx).mpr (le_of_eq hnx)
    have hle2 : ((2 : ℕ) : ℝ) ^ (-(vx : ℤ)) ≤ ((2 : ℕ) : ℝ) ^ (-(vp : ℤ)) := by
      rw [← hnx]
      exact (hle_iff vp).mp (le_of_eq hnp)
    rw [hnp, hnx]
    exact le_antisymm hle1 hle2

theorem bijective_qxParityCoding {q : ℕ} (hq : Odd q) :
    Function.Bijective (qxParityCoding q) := by
  have hiso := isometry_qxParityCoding hq
  refine ⟨hiso.injective, fun w ↦ ?_⟩
  have hdense : ∀ N : ℕ, ∃ z : ℤ_[2], (qxParityCoding q z).appr N = w.appr N := by
    intro N
    let g : Fin (2 ^ N) → Fin (2 ^ N) :=
      fun r ↦ ⟨(qxParityCoding q (r.1 : ℤ_[2])).appr N, (qxParityCoding q _).appr_lt N⟩
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hg
      have happr : (qxParityCoding q (r₁.1 : ℤ_[2])).appr N =
          (qxParityCoding q (r₂.1 : ℤ_[2])).appr N := congrArg Fin.val hg
      have h1 := (appr_qxParityCoding_eq_iff hq N (r₁.1 : ℤ_[2]) (r₂.1 : ℤ_[2])).mp happr
      rw [PadicInt.appr_natCast, PadicInt.appr_natCast,
        Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at h1
      exact Fin.ext h1
    obtain ⟨r, hr⟩ := (Finite.surjective_of_injective hg_inj) ⟨w.appr N, w.appr_lt N⟩
    exact ⟨(r.1 : ℤ_[2]), congrArg Fin.val hr⟩
  have hmem_cl : w ∈ closure (Set.range (qxParityCoding q)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    rcases (tendsto_atTop_nhds.mp htend (Set.Iio ε) hε isOpen_Iio) with ⟨N, hN⟩
    obtain ⟨z, hz⟩ := hdense (N + 1)
    refine ⟨qxParityCoding q z, ⟨z, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle : ‖qxParityCoding q z - w‖ ≤ (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) :=
      (appr_eq_appr_iff_norm_sub_le (p := 2)).mp hz
    have hlt : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) < ε := by
      have h1 := hN (N + 1) (Nat.le_succ N)
      rwa [inv_pow, ← zpow_natCast, ← zpow_neg] at h1
    exact lt_of_le_of_lt hle hlt
  have hclosed : IsClosed (Set.range (qxParityCoding q)) :=
    (isCompact_range hiso.continuous).isClosed
  rwa [hclosed.closure_eq] at hmem_cl

/-- **Bernstein–Lagarias $2$-adic Parity-Coding Isometric Homeomorphism**: for every odd `q`,
`qxParityCoding q` upgrades to an isometric bijection `ℤ_[2] ≃ᵢ ℤ_[2]`. -/
noncomputable def qxParityHomeomorph (q : ℕ) (hq : Odd q) : ℤ_[2] ≃ᵢ ℤ_[2] where
  toEquiv := Equiv.ofBijective (qxParityCoding q) (bijective_qxParityCoding hq)
  isometry_toFun := isometry_qxParityCoding hq

@[simp]
theorem qxParityHomeomorph_apply (q : ℕ) (hq : Odd q) (z : ℤ_[2]) :
    qxParityHomeomorph q hq z = qxParityCoding q z := by
  rfl

/-- **Bernstein–Lagarias Topological Conjugacy Identity**:
$(\Phi_q \circ T_q \circ \Phi_q^{-1})(z) = \theta(z)$ (`PadicInt.digitShift`) for `z : ℤ_[2]`. -/
theorem qxParityHomeomorph_conj {q : ℕ} (hq : Odd q) (z : ℤ_[2]) :
    qxParityHomeomorph q hq (qxMap q ((qxParityHomeomorph q hq).symm z)) = z.digitShift := by
  have h := qxParityCoding_qxMap q ((qxParityHomeomorph q hq).symm z)
  have hs : qxParityCoding q ((qxParityHomeomorph q hq).symm z) = z :=
    (qxParityHomeomorph q hq).apply_symm_apply z
  simpa [hs] using h

/-- **Bernstein–Lagarias Haar Measure-Preserving Property**: `qxParityHomeomorph q hq` preserves the
normalized Borel Haar probability measure on `ℤ_[2]`. -/
theorem measurePreserving_qxParityHomeomorph {q : ℕ} (hq : Odd q) :
    MeasurePreserving (qxParityHomeomorph q hq) (haarProbMeasure 2) (haarProbMeasure 2) :=
  measurePreserving_isometryEquiv 2 (qxParityHomeomorph q hq)

end ShiftConjugacy

end PadicInt

end
