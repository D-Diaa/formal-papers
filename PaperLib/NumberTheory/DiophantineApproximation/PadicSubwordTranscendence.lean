module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.RingTheory.PowerSeries.Automatic

/-!
# Subword Complexity and Transcendence of Automatic $p$-Adic Numbers

This module develops subword-complexity lower bounds and automatic transcendence criteria for
$p$-adic integers in $\mathbb{Z}_p$ under standard Lean axioms via Schmidt's Subspace Theorem
(`NumberField.schmidt_subspace_theorem`):

- **Linear subword complexity of $k$-automatic sequences**: for any integer $k \ge 2$ and any
  $k$-automatic sequence $a : \mathbb{N} \to \Delta$ over a finite alphabet $\Delta$, there exists
  a constant $C \ge 1$ such that the one-sided subword complexity satisfies $p_a(n) \le C n$ for
  all $n \ge 1$ (`TauCeti.IsAutomatic.exists_oneSidedComplexity_le_mul`).
- **Adamczewski--Bugeaud subword-complexity divergence theorem**: if $p$ is prime and
  $\xi \in \mathbb{Z}_p$ is algebraic over $\mathbb{Q}$ and irrational, then the canonical
  base-$p$ digit sequence $d(\xi)$ satisfies $\lim_{n \to \infty} p_{d(\xi)}(n) / n = \infty$
  (`IsAlgebraic.tendsto_oneSidedComplexity_digit_div_atTop`).
- **Automatic transcendence in $\mathbb{Z}_p$**: for any prime $p$, any integer $k \ge 2$, and
  any $\xi \in \mathbb{Z}_p$ whose canonical base-$p$ digit sequence $d(\xi)$ is $k$-automatic
  and not eventually periodic, $\xi$ is transcendental over $\mathbb{Q}$
  (`TauCeti.IsAutomatic.not_isAlgebraic_of_not_eventuallyPeriodic`).
- **Joint algebraicity and eventual periodicity characterization**: for a sequence
  $s : \mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$, $s$ is eventually periodic if and only if both
  the formal power series
  $\sum_{n=0}^{\infty} s(n) X^n \in (\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$
  is algebraic over $(\mathbb{Z}/p\mathbb{Z})[X]$ and the $p$-adic integer
  $\sum_{n=0}^{\infty} \mathrm{val}(s(n)) p^n \in \mathbb{Z}_p$ is algebraic over $\mathbb{Q}$
  (`PadicInt.isEventuallyPeriodicOneSided_iff_isAlgebraic_powerSeries_and_padic`).

## Main declarations

- `TauCeti.IsAutomatic.exists_oneSidedComplexity_le_mul`: linear upper bound $p_a(n) \le C n$
  for $k$-automatic sequences ($k \ge 2$).
- `PadicInt.IsAlgebraic.tendsto_oneSidedComplexity_digit_div_atTop`: Adamczewski--Bugeaud's theorem
  that $p_{d(\xi)}(n) / n \to \infty$ for algebraic irrational $\xi \in \mathbb{Z}_p$.
- `TauCeti.IsAutomatic.not_isAlgebraic_of_not_eventuallyPeriodic`: transcendence of
  non-eventually-periodic $k$-automatic $p$-adic integers.
- `PadicInt.isEventuallyPeriodicOneSided_iff_isAlgebraic_powerSeries_and_padic`: equivalence between
  eventual periodicity of $s : \mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$ and simultaneous algebraicity
  in $(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$ and $\mathbb{Q}_p$.

## References

- B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer
  bases*, Ann. of Math. 165 (2007), 547--565, Theorems 1B, 6, and 7.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press (2003), Theorem 10.3.1.
- Y. Bugeaud, *Distribution Modulo One and Diophantine Approximation*, Cambridge Tracts in
  Mathematics 193 (2012), Theorem 4.3.
- Y. Bugeaud and J.-Y. Yao, *On the transcendence of $p$-adic automatic numbers*, J. Number Theory
  (2017).
-/

public section

open Filter Height IsDedekindDomain Module NumberField Real
open scoped NumberField Polynomial PowerSeries

namespace TauCeti.IsAutomatic

/-! ### Linear Subword Complexity of $k$-Automatic Sequences -/

/-- **Cobham's linear subword complexity bound for $k$-automatic sequences
(`[AS2003, Thm. 10.3.1]`)**: for every integer `k ≥ 2` and every `k`-automatic sequence
`a : ℕ → Δ` over a finite alphabet `Δ`, there exists `C : ℕ` with `1 ≤ C` such that
`InfiniteWord.oneSidedComplexity a n ≤ C * n` for all `n ≥ 1`. -/
theorem exists_oneSidedComplexity_le_mul {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {Δ : Type*} [Finite Δ] {a : ℕ → Δ} (ha : IsAutomatic k a) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → InfiniteWord.oneSidedComplexity a n ≤ C * n := by
  classical
  have := Fintype.ofFinite Δ
  have hfin : (kernel k a).Finite := ha.finite_kernel
  set K : Finset (ℕ → Δ) := hfin.toFinset
  set C : ℕ := k * (Fintype.card Δ ^ K.card) ^ 2
  have hΔ_pos : 0 < Fintype.card Δ := Fintype.card_pos_iff.mpr ⟨a 0⟩
  have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) (pow_pos (pow_pos hΔ_pos _) 2)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  set m : ℕ := Nat.log k n
  set M : ℕ := k ^ (m + 1)
  have hm_le : k ^ m ≤ n := Nat.pow_log_le_self k (by omega)
  have hn_lt : n < M := Nat.lt_pow_succ_log_self (by omega : 1 < k) n
  have hM_pos : 0 < M := pow_pos (by omega) (m + 1)
  have hM_le : M ≤ k * n := by
    calc M = k * k ^ m := pow_succ' k m
      _ ≤ k * n := Nat.mul_le_mul_left k hm_le
  let Idx := Fin M × (K → Δ) × (K → Δ)
  let decode : Idx → List Δ := fun p ↦
    List.ofFn fun j : Fin n ↦
      if hlt : p.1.1 + j.1 < M then
        p.2.1 ⟨fun t ↦ a (M * t + (p.1.1 + j.1)),
          hfin.mem_toFinset.mpr (TauCeti.mem_kernel.mpr ⟨m + 1, p.1.1 + j.1, hlt, rfl⟩)⟩
      else
        p.2.2 ⟨fun t ↦ a (M * t + (p.1.1 + j.1 - M)),
          hfin.mem_toFinset.mpr (TauCeti.mem_kernel.mpr ⟨m + 1, p.1.1 + j.1 - M, by omega, rfl⟩)⟩
  have hsub : InfiniteWord.oneSidedLanguageOfLength a n ⊆ Set.range decode := by
    rintro _ ⟨i, rfl⟩
    let u : ℕ := i / M
    let r : Fin M := ⟨i % M, Nat.mod_lt i hM_pos⟩
    let φ₀ : K → Δ := fun b ↦ b.1 u
    let φ₁ : K → Δ := fun b ↦ b.1 (u + 1)
    refine ⟨(r, φ₀, φ₁), List.ext_getElem (by simp [decode]) fun j hj1 hj2 ↦ ?_⟩
    simp only [decode, InfiniteWord.getElem_infSlice, List.getElem_ofFn, φ₀, φ₁]
    have hdiv : M * u + r.1 = i := Nat.div_add_mod i M
    split_ifs with hlt
    · congr 1
      omega
    · congr 1
      have hle : M ≤ r.1 + j := Nat.le_of_not_lt hlt
      have hmul : M * (u + 1) = M * u + M := Nat.mul_succ M u
      omega
  rw [InfiniteWord.oneSidedComplexity_def]
  calc (InfiniteWord.oneSidedLanguageOfLength a n).ncard
      ≤ (Set.range decode).ncard := Set.ncard_le_ncard hsub (Set.finite_range decode)
    _ ≤ Fintype.card Idx := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
    _ = M * (Fintype.card Δ ^ K.card) ^ 2 := by
          simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          ring
    _ ≤ (k * n) * (Fintype.card Δ ^ K.card) ^ 2 := Nat.mul_le_mul_right _ hM_le
    _ = C * n := by dsimp [C]; ring

end TauCeti.IsAutomatic

namespace PadicInt

/-! ### Private Helpers for Adamczewski--Bugeaud's Theorem -/

section SubwordHelpers

private noncomputable def padicFieldAbsValue (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ ℚ_[p]) : AbsoluteValue F ℝ where
  toFun y := ‖(y : ℚ_[p])‖
  map_mul' _ _ := norm_mul _ _
  nonneg' _ := norm_nonneg _
  eq_zero' _ := ⟨fun h ↦ Subtype.ext (norm_eq_zero.mp h), fun h ↦ by simp [h]⟩
  add_le' _ _ := norm_add_le _ _

private lemma liesOver_padicFieldAbsValue (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ ℚ_[p]) :
    (padicFieldAbsValue p F).LiesOver
      (NumberField.FinitePlace.mk
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
          (⟨p, Fact.out⟩ : Nat.Primes))).1 := by
  let vp : Nat.Primes := ⟨p, Fact.out⟩
  refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
  change ‖((algebraMap ℚ F q : F) : ℚ_[p])‖ =
    NumberField.FinitePlace.mk
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp) q
  rw [Nat.Primes.finitePlace_mk_apply]
  exact Padic.eq_padicNorm q

private lemma finitePlace_val_ne_ratInfinitePlace (v : FinitePlace ℚ) :
    v.1 ≠ Rat.infinitePlace.1 := fun heq ↦ by
  have h2 : v.1 (2 : ℚ) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show Rat.infinitePlace (2 : ℚ) = 2 by simp]

/-- Pigeonhole repetition lemma: if `oneSidedComplexity w L ≤ D * L` with `1 ≤ D` and `1 ≤ L`,
there exist `r₁ < r₂ ≤ D * L` with `infSlice w r₁ L = infSlice w r₂ L`. -/
private lemma exists_infSlice_eq_of_complexity_le {α : Type*} [Finite α] {w : ℕ → α}
    {D L : ℕ} (hcomp : InfiniteWord.oneSidedComplexity w L ≤ D * L) :
    ∃ r₁ r₂ : ℕ, r₁ < r₂ ∧ r₂ ≤ D * L ∧
      InfiniteWord.infSlice w r₁ L = InfiniteWord.infSlice w r₂ L := by
  classical
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite w L
  have : Fintype (InfiniteWord.oneSidedLanguageOfLength w L) := hfin.fintype
  let φ : Fin (D * L + 1) → InfiniteWord.oneSidedLanguageOfLength w L := fun r ↦
    ⟨InfiniteWord.infSlice w r.1 L, ⟨r.1, rfl⟩⟩
  have hcard : Fintype.card (InfiniteWord.oneSidedLanguageOfLength w L) <
      Fintype.card (Fin (D * L + 1)) := by
    rw [Set.fintypeCard_eq_ncard, ← InfiniteWord.oneSidedComplexity_def, Fintype.card_fin]
    omega
  obtain ⟨a, b, hab_ne, hφab⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have heq : InfiniteWord.infSlice w a.1 L = InfiniteWord.infSlice w b.1 L :=
    congrArg Subtype.val hφab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, heq⟩
  · exact ⟨b.1, a.1, hgt, Nat.le_of_lt_succ a.2, heq.symm⟩

/-- Key $p$-adic approximation identity from a repeated digit block of length `L` at positions
`r₁ < r₂`: setting `t = r₂ - r₁` and `f = p ^ t * ξ.appr r₁ - ξ.appr r₂`, we have
`|f| ≤ p ^ r₂` and `‖(p ^ t - 1) * ξ - f‖_p ≤ p ^ (-(r₂ + L))`. -/
private lemma appr_repetition_bounds {p : ℕ} [Fact p.Prime] (ξ : ℤ_[p])
    {r₁ r₂ L : ℕ} (hr : r₁ < r₂)
    (hslice : InfiniteWord.infSlice (PadicInt.digit ξ) r₁ L =
      InfiniteWord.infSlice (PadicInt.digit ξ) r₂ L) :
    let t := r₂ - r₁
    let f : ℤ := (p : ℤ) ^ t * (ξ.appr r₁ : ℤ) - (ξ.appr r₂ : ℤ)
    |f| ≤ (p : ℤ) ^ r₂ ∧
      ‖(((p : ℚ_[p]) ^ t - 1) * (ξ : ℚ_[p]) - (f : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-(r₂ + L : ℤ)) := by
  intro t f
  have hr2 : r₁ + t = r₂ := Nat.add_sub_of_le hr.le
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · have h1 : (0 : ℤ) ≤ (p : ℤ) ^ t * (ξ.appr r₁ : ℤ) := by positivity
    have h2 : (p : ℤ) ^ t * (ξ.appr r₁ : ℤ) ≤ (p : ℤ) ^ r₂ := by
      have happr1 : (ξ.appr r₁ : ℤ) ≤ (p : ℤ) ^ r₁ := by exact_mod_cast (ξ.appr_lt r₁).le
      calc (p : ℤ) ^ t * (ξ.appr r₁ : ℤ)
          ≤ (p : ℤ) ^ t * (p : ℤ) ^ r₁ := mul_le_mul_of_nonneg_left happr1 (by positivity)
        _ = (p : ℤ) ^ (t + r₁) := (pow_add _ _ _).symm
        _ = (p : ℤ) ^ r₂ := by rw [add_comm, hr2]
    have h3 : (0 : ℤ) ≤ (ξ.appr r₂ : ℤ) := Nat.cast_nonneg _
    have h4 : (ξ.appr r₂ : ℤ) ≤ (p : ℤ) ^ r₂ := by exact_mod_cast (ξ.appr_lt r₂).le
    dsimp [f]
    rw [abs_le]
    constructor <;> linarith
  · have hshift1 := eq_appr_add_pow_mul_iterate_digitShift ξ r₁
    have hshift2 := eq_appr_add_pow_mul_iterate_digitShift ξ r₂
    have hid : ((p : ℤ_[p]) ^ t - 1) * ξ - (f : ℤ_[p]) =
        (p : ℤ_[p]) ^ r₂ *
          ((digitShift (p := p))^[r₁] ξ - (digitShift (p := p))^[r₂] ξ) := by
      dsimp [f]
      push_cast
      have hmul1 : (p : ℤ_[p]) ^ t * ξ =
          (p : ℤ_[p]) ^ t * (ξ.appr r₁ : ℤ_[p]) +
            (p : ℤ_[p]) ^ r₂ * (digitShift (p := p))^[r₁] ξ := by
        calc (p : ℤ_[p]) ^ t * ξ
            = (p : ℤ_[p]) ^ t * ((ξ.appr r₁ : ℤ_[p]) +
                (p : ℤ_[p]) ^ r₁ * (digitShift (p := p))^[r₁] ξ) := by rw [← hshift1]
          _ = (p : ℤ_[p]) ^ t * (ξ.appr r₁ : ℤ_[p]) +
                ((p : ℤ_[p]) ^ r₁ * (p : ℤ_[p]) ^ t) * (digitShift (p := p))^[r₁] ξ := by ring
          _ = (p : ℤ_[p]) ^ t * (ξ.appr r₁ : ℤ_[p]) +
                (p : ℤ_[p]) ^ r₂ * (digitShift (p := p))^[r₁] ξ := by rw [← pow_add, hr2]
      linear_combination hmul1 - hshift2
    have happr_shift : ((digitShift (p := p))^[r₁] ξ).appr L =
        ((digitShift (p := p))^[r₂] ξ).appr L := by
      rw [appr_eq_sum_digit_mul_pow, appr_eq_sum_digit_mul_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j < L := Finset.mem_range.mp hj
      rw [digit_iterate_digitShift, digit_iterate_digitShift]
      have hget := congrArg (fun l : List ℕ ↦ l[j]?) hslice
      rw [List.getElem?_eq_getElem (by simp [hjL]), List.getElem?_eq_getElem (by simp [hjL]),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hget
      have hdig := Option.some.inj hget
      rw [add_comm j r₁, add_comm j r₂, hdig]
    have hdvd_L : (p : ℤ_[p]) ^ L ∣
        ((digitShift (p := p))^[r₁] ξ - (digitShift (p := p))^[r₂] ξ) := by
      have hd1 := ((digitShift (p := p))^[r₁] ξ).dvd_sub_appr L
      have hd2 := ((digitShift (p := p))^[r₂] ξ).dvd_sub_appr L
      rw [happr_shift] at hd1
      simpa using hd1.sub hd2
    have hdvd_tot : (p : ℤ_[p]) ^ (r₂ + L) ∣ (((p : ℤ_[p]) ^ t - 1) * ξ - (f : ℤ_[p])) := by
      rw [hid, pow_add]
      exact mul_dvd_mul_left _ hdvd_L
    have hnorm_zp := (PadicInt.norm_le_pow_iff_mem_span_pow _ (r₂ + L)).mpr
      (Ideal.mem_span_singleton.mpr hdvd_tot)
    simpa [PadicInt.norm_def, Nat.cast_add] using hnorm_zp

/-- Applying Schmidt's Subspace Theorem in `ℚ^3` to an infinite family of good repetitions
`(L, r₁ L, r₂ L)` with `r₁ L < r₂ L ≤ D * L` produces a fixed nonzero triple `(a, b, c) ∈ ℚ^3`
such that `a * p^(r₂ L - r₁ L) + b + c * f L = 0` for infinitely many `L`. -/
private lemma exists_linear_relation_of_infinite_repetitions {p : ℕ} [Fact p.Prime] (ξ : ℤ_[p])
    (hξ : IsAlgebraic ℚ (ξ : ℚ_[p])) {D : ℕ} (hD : 1 ≤ D)
    {Λ : Set ℕ} (hΛ : Λ.Infinite) (r₁ r₂ : ℕ → ℕ)
    (hr_spec : ∀ L ∈ Λ, 1 ≤ L ∧ r₁ L < r₂ L ∧ r₂ L ≤ D * L ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L) L =
        InfiniteWord.infSlice (PadicInt.digit ξ) (r₂ L) L) :
    ∃ (a b c : ℚ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      {L ∈ Λ |
        let t := r₂ L - r₁ L
        let f : ℤ := (p : ℤ) ^ t * (ξ.appr (r₁ L) : ℤ) - (ξ.appr (r₂ L) : ℤ)
        a * (p : ℚ) ^ t + b + c * (f : ℚ) = 0}.Infinite := by
  classical
  let F : IntermediateField ℚ ℚ_[p] := IntermediateField.adjoin ℚ {(ξ : ℚ_[p])}
  have : Algebra.IsAlgebraic ℚ F :=
    IntermediateField.isAlgebraic_adjoin (by simpa using hξ.isIntegral)
  have : Module.Finite ℚ F := IntermediateField.adjoin.finiteDimensional hξ.isIntegral
  have : NumberField F := ⟨⟩
  let w_inf_place : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  let w_p : AbsoluteValue F ℝ := padicFieldAbsValue p F
  let vp : Nat.Primes := ⟨p, Fact.out⟩
  let v_p : FinitePlace ℚ :=
    NumberField.FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp)
  have hv_ne : v_p.1 ≠ Rat.infinitePlace.1 := finitePlace_val_ne_ratInfinitePlace v_p
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun u ↦ if u = v_p.1 then w_p else w_inf_place.1
  have hwInf : ∀ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)), (w v.1).LiesOver v.1 := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hw_eq : w Rat.infinitePlace.1 = w_inf_place.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne.symm
    rw [hw_eq]
    refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
    change w_inf_place (algebraMap ℚ F q) = Rat.infinitePlace q
    simp [← InfinitePlace.norm_embedding_eq]
  have hwFin : ∀ v ∈ ({v_p} : Finset (FinitePlace ℚ)), (w v.1).LiesOver v.1 := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hw_eq : w v_p.1 = w_p := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hw_eq]
    exact liesOver_padicFieldAbsValue p F
  let aF : F := ⟨(ξ : ℚ_[p]), IntermediateField.mem_adjoin_simple_self ℚ (ξ : ℚ_[p])⟩
  let L_inf : Fin 3 → Module.Dual F (Fin 3 → F) := fun m ↦ LinearMap.proj (R := F) m
  let L_fin : Fin 3 → Module.Dual F (Fin 3 → F) :=
    ![LinearMap.proj (R := F) 0,
      LinearMap.proj (R := F) 1,
      aF • LinearMap.proj (R := F) 0 - aF • LinearMap.proj (R := F) 1 -
        LinearMap.proj (R := F) 2]
  have hLI_inf : LinearIndependent F L_inf :=
    Fintype.linearIndependent_iff.mpr fun c hc m ↦ by
      simpa [L_inf, Pi.single_apply] using LinearMap.congr_fun hc (Pi.single m 1)
  have hLI_fin : LinearIndependent F L_fin :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hc2 : c 2 = 0 := by
        simpa [L_fin, Fin.sum_univ_three] using LinearMap.congr_fun hc ![0, 0, -1]
      intro m
      fin_cases m
      · have hc0 : c 0 + c 2 * aF = 0 := by
          simpa [L_fin, Fin.sum_univ_three] using LinearMap.congr_fun hc ![1, 0, 0]
        simpa [hc2] using hc0
      · have hc1 : c 1 + -(c 2 * aF) = 0 := by
          simpa [L_fin, Fin.sum_univ_three] using LinearMap.congr_fun hc ![0, 1, 0]
        simpa [hc2] using hc1
      · exact hc2
  let L_forms : AbsoluteValue ℚ ℝ → Fin 3 → Module.Dual F (Fin 3 → F) :=
    fun u ↦ if u = v_p.1 then L_fin else L_inf
  have hLInf : ∀ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
      LinearIndependent F (L_forms v.1) := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    simpa [L_forms, hv_ne.symm] using hLI_inf
  have hLFin : ∀ v ∈ ({v_p} : Finset (FinitePlace ℚ)), LinearIndependent F (L_forms v.1) := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    simpa [L_forms] using hLI_fin
  have hε : (0 : ℝ) < 1 / (D : ℝ) := by positivity
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem (K := ℚ) (F := F)
    (ι := Fin 3) (by decide) {Rat.infinitePlace} {v_p} w hwInf hwFin L_forms hLInf hLFin hε
  let xVec : ℕ → Fin 3 → ℚ := fun L ↦
    let t := r₂ L - r₁ L
    let f : ℤ := (p : ℤ) ^ t * (ξ.appr (r₁ L) : ℤ) - (ξ.appr (r₂ L) : ℤ)
    ![(p : ℚ) ^ t, 1, (f : ℚ)]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hcov_Λ : ∀ L ∈ Λ, ∃ W ∈ T, xVec L ∈ W := fun L hL_mem ↦ by
    obtain ⟨hL1, hr12, hr2D, hslice⟩ := hr_spec L hL_mem
    obtain ⟨hf_le, hnorm_le⟩ := appr_repetition_bounds ξ hr12 hslice
    set t := r₂ L - r₁ L
    set f : ℤ := (p : ℤ) ^ t * (ξ.appr (r₁ L) : ℤ) - (ξ.appr (r₂ L) : ℤ)
    have hx_ne : xVec L ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
    have hH_le_r2 : Height.mulHeight (xVec L) ≤ (p : ℝ) ^ (r₂ L) := by
      let z : Fin 3 → ℤ := ![(p : ℤ) ^ t, 1, f]
      have hx_eq : xVec L = ((↑) : ℤ → ℚ) ∘ z := by
        ext i; fin_cases i <;> simp [xVec, z, t, f]
      rw [hx_eq]
      refine (Rat.mulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 1))).trans ?_
      have hsup_le : (⨆ i : Fin 3, |z i|) ≤ (p : ℤ) ^ (r₂ L) := by
        refine ciSup_le fun i ↦ ?_
        fin_cases i
        · simp only [z]
          rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) t)]
          exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
        · simp only [z]
          exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
        · simpa [z] using hf_le
      exact_mod_cast hsup_le
    have hH_le_DL : Height.mulHeight (xVec L) ≤ (p : ℝ) ^ (D * L) :=
      hH_le_r2.trans (pow_le_pow_right₀ hp1 hr2D)
    have hH_pos : 0 < Height.mulHeight (xVec L) := Height.mulHeight_pos _
    have hH_ge1 : 1 ≤ Height.mulHeight (xVec L) := Height.one_le_mulHeight _
    have hsup_inf : Height.mulHeight (xVec L) ≤ ⨆ j : Fin 3, Rat.infinitePlace (xVec L j) := by
      let z : Fin 3 → ℤ := ![(p : ℤ) ^ t, 1, f]
      have hx_eq : xVec L = ((↑) : ℤ → ℚ) ∘ z := by
        ext i; fin_cases i <;> simp [xVec, z, t, f]
      rw [hx_eq]
      refine (Rat.mulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 1))).trans ?_
      have hle : ((⨆ i : Fin 3, |z i| : ℤ) : ℝ) ≤
          ⨆ j : Fin 3, Rat.infinitePlace (((↑) : ℤ → ℚ) (z j)) := by
        have hci : (⨆ i : Fin 3, |z i|) ≤
            ⌊⨆ j : Fin 3, Rat.infinitePlace (((↑) : ℤ → ℚ) (z j))⌋ := by
          refine ciSup_le fun i ↦ Int.le_floor.mpr ?_
          have habs : ((|z i| : ℤ) : ℝ) = Rat.infinitePlace (((↑) : ℤ → ℚ) (z i)) := by
            rw [Rat.infinitePlace_apply]
            exact_mod_cast (Int.cast_abs : ((|z i| : ℤ) : ℚ) = |((z i : ℤ) : ℚ)|)
          rw [habs]
          exact le_ciSup (f := fun j : Fin 3 ↦ Rat.infinitePlace (((↑) : ℤ → ℚ) (z j)))
            (Finite.bddAbove_range _) i
        exact (Int.cast_le.mpr hci).trans (Int.floor_le _)
      exact hle
    have hinf_fac :
        (∏ i : Fin 3, w Rat.infinitePlace.1
            (L_forms Rat.infinitePlace.1 i fun j ↦ algebraMap ℚ F (xVec L j)) /
          ⨆ j : Fin 3, Rat.infinitePlace (xVec L j)) ≤
          (p : ℝ) ^ t * Height.mulHeight (xVec L) ^ (-2 : ℝ) := by
      have hw_inf_apply (q : ℚ) : w Rat.infinitePlace.1 (algebraMap ℚ F q) = |(q : ℝ)| := by
        rw [(hwInf Rat.infinitePlace (Finset.mem_singleton_self _)).apply_algebraMap
          Rat.infinitePlace.1 q]
        change Rat.infinitePlace q = |(q : ℝ)|
        rw [Rat.infinitePlace_apply, Rat.cast_abs]
      set S_inf : ℝ := ⨆ j : Fin 3, Rat.infinitePlace (xVec L j)
      have hS_pos : 0 < S_inf := lt_of_lt_of_le zero_lt_one (hH_ge1.trans hsup_inf)
      rw [Fin.prod_univ_three]
      simp only [L_forms, hv_ne.symm, ↓reduceIte, L_inf, LinearMap.proj_apply, hw_inf_apply]
      have hf0 : |(xVec L 0 : ℝ)| / S_inf = (p : ℝ) ^ t / S_inf := by
        simp [xVec, t]
      have hf1 : |(xVec L 1 : ℝ)| / S_inf = S_inf⁻¹ := by
        simp [xVec, one_div]
      have hf2' : |(xVec L 2 : ℝ)| / S_inf ≤ 1 := by
        rw [div_le_one hS_pos]
        have h2_le_H : |(xVec L 2 : ℝ)| ≤ Height.mulHeight (xVec L) := by
          have hz_gcd : Finset.univ.gcd ![(p : ℤ) ^ t, (1 : ℤ), f] = 1 := by
            refine Int.eq_one_of_dvd_one Finset.Int.finsetGcd_nonneg ?_
            have hdvd := Finset.gcd_dvd (f := ![(p : ℤ) ^ t, (1 : ℤ), f])
              (Finset.mem_univ (1 : Fin 3))
            simpa using hdvd
          have hH_eq := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz_gcd
          have hx_eq : xVec L = ((↑) : ℤ → ℚ) ∘ ![(p : ℤ) ^ t, 1, f] := by
            ext i; fin_cases i <;> simp [xVec, t, f]
          rw [hx_eq, hH_eq]
          have hle_sup := le_ciSup (f := fun i : Fin 3 ↦ |![(p : ℤ) ^ t, (1 : ℤ), f] i|)
            (Finite.bddAbove_range _) 2
          have hcast : ((|![(p : ℤ) ^ t, (1 : ℤ), f] 2| : ℤ) : ℝ) ≤
              ((⨆ i : Fin 3, |![(p : ℤ) ^ t, (1 : ℤ), f] i| : ℤ) : ℝ) := Int.cast_le.mpr hle_sup
          simpa [xVec, f, t] using hcast
        exact h2_le_H.trans hsup_inf
      have hinv_le : S_inf⁻¹ ≤ (Height.mulHeight (xVec L))⁻¹ := inv_anti₀ hH_pos hsup_inf
      calc (|(xVec L 0 : ℝ)| / S_inf) * (|(xVec L 1 : ℝ)| / S_inf) * (|(xVec L 2 : ℝ)| / S_inf)
          ≤ ((p : ℝ) ^ t / S_inf) * S_inf⁻¹ * 1 := by
            rw [hf0, hf1]
            gcongr
        _ = (p : ℝ) ^ t * (S_inf⁻¹) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ t * ((Height.mulHeight (xVec L))⁻¹) ^ 2 := by
            gcongr
        _ = (p : ℝ) ^ t * Height.mulHeight (xVec L) ^ (-2 : ℝ) := by
            rw [rpow_neg hH_pos.le, rpow_two]
            field_simp [hH_pos.ne']
    have hfin_fac :
        (∏ i : Fin 3, w v_p.1
            (L_forms v_p.1 i fun j ↦ algebraMap ℚ F (xVec L j)) /
          ⨆ j : Fin 3, v_p (xVec L j)) ≤
          (p : ℝ) ^ (-(t + r₂ L + L : ℤ)) := by
      have hsup_vp : (⨆ j : Fin 3, v_p (xVec L j)) = 1 := by
        refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
        · fin_cases j
          · change v_p (xVec L 0) ≤ 1
            have hv0 : v_p (xVec L 0) = (padicNorm p ((p ^ t : ℕ) : ℚ) : ℝ) := by
              change NumberField.FinitePlace.mk
                ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp) (xVec L 0) = _
              rw [Nat.Primes.finitePlace_mk_apply]
              dsimp [xVec, t, vp]
              simp
            rw [hv0]
            exact_mod_cast padicNorm.of_nat (p ^ t)
          · change v_p (xVec L 1) ≤ 1
            simp [xVec, v_p]
          · change v_p (xVec L 2) ≤ 1
            have hv2 : v_p (xVec L 2) = (padicNorm p (f : ℚ) : ℝ) := by
              change NumberField.FinitePlace.mk
                ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp) (xVec L 2) = _
              rw [Nat.Primes.finitePlace_mk_apply]
              dsimp [xVec, f, t, vp]
            rw [hv2]
            exact_mod_cast padicNorm.of_int f
        · have h1 := le_ciSup (f := fun j : Fin 3 ↦ v_p (xVec L j)) (Finite.bddAbove_range _) 1
          simpa [xVec] using h1
      rw [Fin.prod_univ_three, hsup_vp]
      simp only [div_one, L_forms, ↓reduceIte, w, L_fin, Matrix.cons_val_zero, Matrix.cons_val_one,
        LinearMap.proj_apply, w_p, padicFieldAbsValue, AbsoluteValue.coe_mk, MulHom.coe_mk]
      have hf0 : ‖((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p])‖ = (p : ℝ) ^ (-(t : ℤ)) := by
        have hcast : ((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p]) = (p : ℚ_[p]) ^ t := by
          dsimp [xVec, t]
          simp
        rw [hcast, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      have hf1 : ‖((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p])‖ = 1 := by
        have hcast : ((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p]) = 1 := by simp [xVec]
        rw [hcast, norm_one]
      have hf2 : ‖(aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p]) -
          (aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p]) -
          ((algebraMap ℚ F (xVec L 2) : F) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(r₂ L + L : ℤ)) := by
        have heq : (aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p]) -
            (aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p]) -
            ((algebraMap ℚ F (xVec L 2) : F) : ℚ_[p]) =
            ((p : ℚ_[p]) ^ t - 1) * (ξ : ℚ_[p]) - (f : ℚ_[p]) := by
          have h0 : ((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p]) = (p : ℚ_[p]) ^ t := by
            dsimp [xVec, t]; simp
          have h1 : ((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p]) = 1 := by simp [xVec]
          have h2 : ((algebraMap ℚ F (xVec L 2) : F) : ℚ_[p]) = (f : ℚ_[p]) := by
            dsimp [xVec, f, t]; simp
          rw [h0, h1, h2]
          dsimp [aF]
          ring
        rw [heq]
        exact hnorm_le
      rw [hf0, hf1, mul_one]
      calc (p : ℝ) ^ (-(t : ℤ)) *
            ‖(aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 0) : F) : ℚ_[p]) -
              (aF : ℚ_[p]) * ((algebraMap ℚ F (xVec L 1) : F) : ℚ_[p]) -
              ((algebraMap ℚ F (xVec L 2) : F) : ℚ_[p])‖
          ≤ (p : ℝ) ^ (-(t : ℤ)) * (p : ℝ) ^ (-(r₂ L + L : ℤ)) :=
            mul_le_mul_of_nonneg_left hf2 (zpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-(t + r₂ L + L : ℤ)) := by
            rw [← zpow_add₀ hp_pos.ne']
            congr 1
            ring
    have happrox : approxProd {Rat.infinitePlace} {v_p} w L_forms (xVec L) ≤
        Height.mulHeight (xVec L) ^ (-(Fintype.card (Fin 3) : ℝ) - 1 / (D : ℝ)) := by
      rw [approxProd_def, Finset.prod_singleton, Finset.prod_singleton,
        Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fintype.card_fin, Nat.cast_ofNat]
      have hr2_inv : (p : ℝ) ^ (-(r₂ L : ℤ)) ≤ Height.mulHeight (xVec L) ^ (-1 : ℝ) := by
        rw [zpow_neg, zpow_natCast, rpow_neg_one]
        exact inv_anti₀ hH_pos hH_le_r2
      have hL_inv : (p : ℝ) ^ (-(L : ℤ)) ≤ Height.mulHeight (xVec L) ^ (-(1 / (D : ℝ))) := by
        have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
        have h1 : Height.mulHeight (xVec L) ^ (1 / (D : ℝ)) ≤ (p : ℝ) ^ L := by
          calc Height.mulHeight (xVec L) ^ (1 / (D : ℝ))
              ≤ ((p : ℝ) ^ (D * L)) ^ (1 / (D : ℝ)) :=
                rpow_le_rpow hH_pos.le hH_le_DL (by positivity)
            _ = (p : ℝ) ^ L := by
                rw [← rpow_natCast, ← rpow_mul hp_pos.le, Nat.cast_mul, mul_comm (D : ℝ) (L : ℝ),
                  mul_assoc, one_div, mul_inv_cancel₀ hD_pos.ne', mul_one, rpow_natCast]
        rw [zpow_neg, zpow_natCast, rpow_neg hH_pos.le]
        exact inv_anti₀ (rpow_pos_of_pos hH_pos _) h1
      calc (∏ i : Fin 3, w Rat.infinitePlace.1
              (L_forms Rat.infinitePlace.1 i fun j ↦ algebraMap ℚ F (xVec L j)) /
            ⨆ j : Fin 3, Rat.infinitePlace (xVec L j)) *
          (∏ i : Fin 3, w v_p.1
              (L_forms v_p.1 i fun j ↦ algebraMap ℚ F (xVec L j)) /
            ⨆ j : Fin 3, v_p (xVec L j))
          ≤ ((p : ℝ) ^ t * Height.mulHeight (xVec L) ^ (-2 : ℝ)) *
              (p : ℝ) ^ (-(t + r₂ L + L : ℤ)) :=
            mul_le_mul hinf_fac hfin_fac
              (Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
                (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
              (by positivity)
        _ = Height.mulHeight (xVec L) ^ (-2 : ℝ) * (p : ℝ) ^ (-(r₂ L : ℤ)) *
              (p : ℝ) ^ (-(L : ℤ)) := by
            have hsplit : (p : ℝ) ^ t * (p : ℝ) ^ (-(t + r₂ L + L : ℤ)) =
                (p : ℝ) ^ (-(r₂ L : ℤ)) * (p : ℝ) ^ (-(L : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne']
              congr 1
              ring
            calc ((p : ℝ) ^ t * Height.mulHeight (xVec L) ^ (-2 : ℝ)) *
                  (p : ℝ) ^ (-(t + r₂ L + L : ℤ))
                = Height.mulHeight (xVec L) ^ (-2 : ℝ) *
                    ((p : ℝ) ^ t * (p : ℝ) ^ (-(t + r₂ L + L : ℤ))) := by ring
              _ = Height.mulHeight (xVec L) ^ (-2 : ℝ) *
                    ((p : ℝ) ^ (-(r₂ L : ℤ)) * (p : ℝ) ^ (-(L : ℤ))) := by rw [hsplit]
              _ = Height.mulHeight (xVec L) ^ (-2 : ℝ) * (p : ℝ) ^ (-(r₂ L : ℤ)) *
                    (p : ℝ) ^ (-(L : ℤ)) := by ring
        _ ≤ Height.mulHeight (xVec L) ^ (-2 : ℝ) * Height.mulHeight (xVec L) ^ (-1 : ℝ) *
              Height.mulHeight (xVec L) ^ (-(1 / (D : ℝ))) := by
            gcongr
        _ = Height.mulHeight (xVec L) ^ (-(3 : ℝ) - 1 / (D : ℝ)) := by
            rw [← rpow_add hH_pos, ← rpow_add hH_pos]
            congr 1
            ring
    exact hT_cov (xVec L) hx_ne happrox
  have hcov_union : Λ ⊆ ⋃ W ∈ T, {L ∈ Λ | xVec L ∈ W} := by
    intro L hL_mem
    obtain ⟨W, hWT, hxW⟩ := hcov_Λ L hL_mem
    exact Set.mem_biUnion hWT ⟨hL_mem, hxW⟩
  obtain ⟨W, hWT, hW_inf⟩ : ∃ W ∈ T, {L ∈ Λ | xVec L ∈ W}.Infinite := by
    by_contra! hfin_all
    exact hΛ ((T.finite_toSet.biUnion hfin_all).subset hcov_union)
  obtain ⟨φ, hφ_ne, hφW⟩ : ∃ φ : Module.Dual ℚ (Fin 3 → ℚ), φ ≠ 0 ∧ ∀ v ∈ W, φ v = 0 := by
    obtain ⟨φ, hφ_ne, hφW⟩ :=
      Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr (hT_prop W hWT))
    exact ⟨φ, hφ_ne, fun v hv ↦ hφW hv⟩
  set a : ℚ := φ ![1, 0, 0]
  set b : ℚ := φ ![0, 1, 0]
  set c : ℚ := φ ![0, 0, 1]
  have habc_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h0
    dsimp [a, b, c] at h0
    apply hφ_ne
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, h0.1, h0.2.1, h0.2.2]
    simp
  refine ⟨a, b, c, habc_ne, hW_inf.mono ?_⟩
  rintro L ⟨hL_mem, hxW⟩
  have h0 : φ (xVec L) = 0 := hφW (xVec L) hxW
  have hx_decomp : xVec L =
      (xVec L 0) • ![1, 0, 0] + (xVec L 1) • ![0, 1, 0] + (xVec L 2) • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [xVec]
  rw [hx_decomp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at h0
  dsimp [a, b, c, xVec] at h0 ⊢
  exact ⟨hL_mem, by simpa [mul_comm] using h0⟩

/-- Derives a contradiction from a fixed nonzero linear relation `a * p^(t L) + b + c * f L = 0`
along an infinite set `Λ` on which `t L` is unbounded. -/
private lemma false_of_unbounded_shift_relation {p : ℕ} [Fact p.Prime] (ξ : ℤ_[p])
    (hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ (ξ : ℚ_[p]))
    {Λ : Set ℕ} (r₁ r₂ : ℕ → ℕ)
    (hr_spec : ∀ L ∈ Λ, 1 ≤ L ∧ r₁ L < r₂ L ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L) L =
        InfiniteWord.infSlice (PadicInt.digit ξ) (r₂ L) L)
    {a b c : ℚ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hrel : ∀ L ∈ Λ,
      let t := r₂ L - r₁ L
      let f : ℤ := (p : ℤ) ^ t * (ξ.appr (r₁ L) : ℤ) - (ξ.appr (r₂ L) : ℤ)
      a * (p : ℚ) ^ t + b + c * (f : ℚ) = 0)
    (hunbdd : ∀ M : ℕ, ∃ L ∈ Λ, M ≤ r₂ L - r₁ L) : False := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbc : (b : ℚ_[p]) - (c : ℚ_[p]) * (ξ : ℚ_[p]) = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    set M₀ : ℝ := max (‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p])‖) 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M₀) / ε)
    obtain ⟨L, hL_mem, ht_ge⟩ := hunbdd N
    obtain ⟨_, hr12, hslice⟩ := hr_spec L hL_mem
    obtain ⟨_, hnorm_le⟩ := appr_repetition_bounds ξ hr12 hslice
    set t := r₂ L - r₁ L
    set f : ℤ := (p : ℤ) ^ t * (ξ.appr (r₁ L) : ℤ) - (ξ.appr (r₂ L) : ℤ)
    have hrel' : a * (p : ℚ) ^ t + b + c * (f : ℚ) = 0 := hrel L hL_mem
    have hrel_qp : (a : ℚ_[p]) * (p : ℚ_[p]) ^ t + (b : ℚ_[p]) + (c : ℚ_[p]) * (f : ℚ_[p]) = 0 := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hrel'
    let err : ℚ_[p] := ((p : ℚ_[p]) ^ t - 1) * (ξ : ℚ_[p]) - (f : ℚ_[p])
    have herr_norm : ‖err‖ ≤ (p : ℝ) ^ (-(t : ℤ)) := by
      refine hnorm_le.trans ?_
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    have hdecomp : (b : ℚ_[p]) - (c : ℚ_[p]) * (ξ : ℚ_[p]) =
        -((a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p])) * (p : ℚ_[p]) ^ t + (c : ℚ_[p]) * err := by
      dsimp [err]
      linear_combination hrel_qp
    have hξ_le1 : ‖(ξ : ℚ_[p])‖ ≤ 1 :=
      (PadicInt.norm_coe ξ).trans_le (PadicInt.norm_le_one ξ)
    have hcoeff_le : ‖-((a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p]))‖ ≤ M₀ := by
      rw [norm_neg]
      calc ‖(a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p])‖
          ≤ ‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p]) * (ξ : ℚ_[p])‖ := norm_add_le _ _
        _ = ‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p])‖ * ‖(ξ : ℚ_[p])‖ := by rw [norm_mul]
        _ ≤ ‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p])‖ * 1 := by gcongr
        _ = ‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p])‖ := by ring
        _ ≤ M₀ := le_max_left _ _
    have hpt_norm : ‖(p : ℚ_[p]) ^ t‖ = (p : ℝ) ^ (-(t : ℤ)) := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    have hpt_le : (p : ℝ) ^ (-(t : ℤ)) ≤ ε / (2 * M₀) := by
      have hlt : (2 * M₀) / ε < (p : ℝ) ^ t := by
        have h1 : (2 * M₀) / ε < (N : ℝ) := hN
        have h2 : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
        have h3 : (t : ℝ) < (p : ℝ) ^ t := by
          exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
        linarith
      rw [zpow_neg, zpow_natCast]
      have hinv := inv_anti₀ (div_pos (by positivity) hε) hlt.le
      rwa [inv_div] at hinv
    have hc_le : ‖(c : ℚ_[p])‖ ≤ M₀ := by
      have : ‖(c : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ + ‖(c : ℚ_[p])‖ :=
        le_add_of_nonneg_left (norm_nonneg _)
      exact this.trans (le_max_left _ _)
    rw [hdecomp]
    calc ‖-((a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p])) * (p : ℚ_[p]) ^ t + (c : ℚ_[p]) * err‖
        ≤ ‖-((a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p])) * (p : ℚ_[p]) ^ t‖ +
            ‖(c : ℚ_[p]) * err‖ := norm_add_le _ _
      _ = ‖-((a : ℚ_[p]) + (c : ℚ_[p]) * (ξ : ℚ_[p]))‖ * ‖(p : ℚ_[p]) ^ t‖ +
            ‖(c : ℚ_[p])‖ * ‖err‖ := by rw [norm_mul, norm_mul]
      _ ≤ M₀ * (p : ℝ) ^ (-(t : ℤ)) + M₀ * (p : ℝ) ^ (-(t : ℤ)) := by
            rw [hpt_norm]
            gcongr
      _ = 2 * (M₀ * (p : ℝ) ^ (-(t : ℤ))) := by ring
      _ ≤ 2 * (M₀ * (ε / (2 * M₀))) := by gcongr
      _ = ε := by field_simp [hM₀_pos.ne']
  have hc0 : c = 0 := by
    by_contra hc_ne
    apply hirr (b / c)
    have hc_qp : (c : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
    rw [Rat.cast_div, div_eq_iff hc_qp]
    linear_combination hbc
  have hb0 : b = 0 := by
    rw [hc0, Rat.cast_zero, zero_mul, sub_zero, Rat.cast_eq_zero] at hbc
    exact hbc
  obtain ⟨L, hL_mem, _⟩ := hunbdd 0
  have hrelL := hrel L hL_mem
  simp only [hb0, hc0, add_zero, zero_mul] at hrelL
  have hp_ne : (p : ℚ) ^ (r₂ L - r₁ L) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have ha0 : a = 0 := (mul_eq_zero.mp hrelL).resolve_right hp_ne
  rcases habc with h | h | h <;> contradiction

end SubwordHelpers

/-! ### Adamczewski--Bugeaud Subword-Complexity Divergence Theorem -/

private lemma oneSidedComplexity_digit_fin {p : ℕ} [Fact p.Prime] (ξ : ℤ_[p]) (n : ℕ) :
    InfiniteWord.oneSidedComplexity
      (fun m : ℕ ↦ (⟨PadicInt.digit ξ m, PadicInt.digit_lt ξ m⟩ : Fin p)) n =
      InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n := by
  let digFin : ℕ → Fin p := fun m ↦ ⟨PadicInt.digit ξ m, PadicInt.digit_lt ξ m⟩
  rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def]
  have hmap : InfiniteWord.oneSidedLanguageOfLength (PadicInt.digit ξ) n =
      (List.map Fin.val) '' InfiniteWord.oneSidedLanguageOfLength digFin n := by
    ext w
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨InfiniteWord.infSlice digFin i n, ⟨i, rfl⟩,
        List.ext_getElem (by simp) fun j hj1 _ ↦ ?_⟩
      simp [digFin]
    · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, List.ext_getElem (by simp) fun j hj1 _ ↦ by simp [digFin]⟩
  rw [hmap]
  exact (Set.ncard_image_of_injective _ (List.map_injective_iff.mpr Fin.val_injective)).symm

/-- **Adamczewski--Bugeaud subword-complexity divergence theorem (`[AB2007, Thm. 1B]`,
`[B2012, Thm. 4.3]`)**: for any prime $p$ and any $p$-adic integer $\xi \in \mathbb{Z}_p$
that is algebraic over $\mathbb{Q}$ and irrational, the canonical base-$p$ digit sequence
$d(\xi)$ has superlinear one-sided subword complexity:
$\lim_{n \to \infty} p_{d(\xi)}(n) / n = \infty$. -/
theorem IsAlgebraic.tendsto_oneSidedComplexity_digit_div_atTop
    {p : ℕ} [Fact p.Prime] {ξ : ℤ_[p]}
    (hξ : IsAlgebraic ℚ (ξ : ℚ_[p])) (hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ (ξ : ℚ_[p])) :
    Filter.Tendsto
      (fun n : ℕ ↦ (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n : ℝ) / (n : ℝ))
      Filter.atTop Filter.atTop := by
  classical
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  obtain ⟨C, hC⟩ := exists_nat_gt (max B 1 : ℝ)
  have hC1 : 1 ≤ C := by exact_mod_cast (le_max_right B 1).trans hC.le
  have hBC : B ≤ (C : ℝ) := (le_max_left B 1).trans hC.le
  let digFin : ℕ → Fin p := fun n ↦ ⟨PadicInt.digit ξ n, PadicInt.digit_lt ξ n⟩
  have hcomp_eq (n : ℕ) :
      InfiniteWord.oneSidedComplexity digFin n =
        InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n :=
    oneSidedComplexity_digit_fin ξ n
  let Λ : Set ℕ := {L : ℕ | 1 ≤ L ∧ InfiniteWord.oneSidedComplexity digFin L ≤ C * L}
  have hΛ_inf : Λ.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
    obtain ⟨L, hLN, hLB⟩ := hB (N + 1)
    have hL1 : 1 ≤ L := by omega
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
    have hcomp_le : (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) L : ℝ) ≤
        (C : ℝ) * (L : ℝ) := by
      have hlt : (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) L : ℝ) / (L : ℝ) ≤ (C : ℝ) :=
        hLB.le.trans hBC
      exact (div_le_iff₀ hL_pos).mp hlt
    have hcomp_nat : InfiniteWord.oneSidedComplexity digFin L ≤ C * L := by
      rw [hcomp_eq L]
      exact_mod_cast hcomp_le
    exact ⟨L, ⟨hL1, hcomp_nat⟩, by omega⟩
  have hex_r : ∀ L ∈ Λ, ∃ r : ℕ × ℕ, r.1 < r.2 ∧ r.2 ≤ C * L ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) r.1 L =
        InfiniteWord.infSlice (PadicInt.digit ξ) r.2 L := fun L hL ↦ by
    obtain ⟨r₁, r₂, hr1, hr2, hslice⟩ := exists_infSlice_eq_of_complexity_le hL.2
    have hslice_nat : InfiniteWord.infSlice (PadicInt.digit ξ) r₁ L =
        InfiniteWord.infSlice (PadicInt.digit ξ) r₂ L := by
      have hmap := congrArg (List.map Fin.val) hslice
      refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      rw [InfiniteWord.length_infSlice] at hj1
      have hget := congrArg (fun l : List ℕ ↦ l[j]?) hmap
      rw [List.getElem?_eq_getElem (by simp [hj1]), List.getElem?_eq_getElem (by simp [hj1]),
        List.getElem_map, List.getElem_map,
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hget
      dsimp [digFin] at hget
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
      exact Option.some.inj hget
    exact ⟨(r₁, r₂), hr1, hr2, hslice_nat⟩
  let r₁ : ℕ → ℕ := fun L ↦ if h : L ∈ Λ then (Classical.choose (hex_r L h)).1 else 0
  let r₂ : ℕ → ℕ := fun L ↦ if h : L ∈ Λ then (Classical.choose (hex_r L h)).2 else 1
  have hr_spec : ∀ L ∈ Λ, 1 ≤ L ∧ r₁ L < r₂ L ∧ r₂ L ≤ C * L ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L) L =
        InfiniteWord.infSlice (PadicInt.digit ξ) (r₂ L) L := fun L hL ↦ by
    have hc := Classical.choose_spec (hex_r L hL)
    simp only [r₁, r₂, hL, ↓reduceDIte]
    exact ⟨hL.1, hc.1, hc.2.1, hc.2.2⟩
  obtain ⟨a, b, c, habc, hΛ₁_inf⟩ :=
    exists_linear_relation_of_infinite_repetitions ξ hξ hC1 hΛ_inf r₁ r₂ hr_spec
  set Λ₁ : Set ℕ := {L ∈ Λ |
    a * (p : ℚ) ^ (r₂ L - r₁ L) + b +
      c * (((p : ℤ) ^ (r₂ L - r₁ L) * (ξ.appr (r₁ L) : ℤ) -
        (ξ.appr (r₂ L) : ℤ) : ℤ) : ℚ) = 0}
  by_cases hunbdd : ∀ M : ℕ, ∃ L ∈ Λ₁, M ≤ r₂ L - r₁ L
  · refine false_of_unbounded_shift_relation (Λ := Λ₁) ξ hirr r₁ r₂ ?_ habc ?_ hunbdd
    · intro L hL
      rcases hL with ⟨hL_mem, _⟩
      exact ⟨(hr_spec L hL_mem).1, (hr_spec L hL_mem).2.1, (hr_spec L hL_mem).2.2.2⟩
    · intro L hL
      rcases hL with ⟨_, hL_eq⟩
      exact hL_eq
  push Not at hunbdd
  obtain ⟨T₀, hT₀⟩ := hunbdd
  have hT₀_pos : 1 ≤ T₀ := by
    obtain ⟨L, hL⟩ := hΛ₁_inf.nonempty
    have h12 := (hr_spec L hL.1).2.1
    have ht := hT₀ L hL
    omega
  -- When the shift `t L = r₂ L - r₁ L` is bounded by `T₀`, repeating the period `m = L / (2 * T₀)`
  -- times yields arbitrarily long adjacent repeated blocks of length `L' = t L * m`.
  let Λ_big : Set ℕ := {L ∈ Λ₁ | 2 * T₀ ≤ L}
  have hΛ_big_inf : Λ_big.Infinite := by
    have heq : Λ_big = Λ₁ \ {L : ℕ | L < 2 * T₀} := by
      ext L
      simp only [Λ_big, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    rw [heq]
    exact hΛ₁_inf.sdiff (Set.finite_lt_nat (2 * T₀))
  let g : ℕ → ℕ := fun L ↦ (r₂ L - r₁ L) * (L / (2 * T₀))
  have hg_prop : ∀ L ∈ Λ_big,
      1 ≤ g L ∧ L / (2 * T₀) ≤ g L ∧ L ≤ 4 * T₀ * g L ∧
      r₁ L < r₁ L + g L ∧ r₁ L + g L ≤ (4 * T₀ * (C + 1)) * g L ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L) (g L) =
        InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L + g L) (g L) := by
    intro L hL
    obtain ⟨hL1, hL2T⟩ := hL
    obtain ⟨_, hr12, hr2C, hslice⟩ := hr_spec L hL1.1
    have ht_lt : r₂ L - r₁ L < T₀ := hT₀ L hL1
    set t := r₂ L - r₁ L
    set m := L / (2 * T₀)
    have hg_eq : g L = t * m := rfl
    have ht1 : 1 ≤ t := by omega
    have hm1 : 1 ≤ m := Nat.div_pos hL2T (by omega)
    have hg1 : 1 ≤ g L := Nat.mul_pos ht1 hm1
    have hm_le_g : m ≤ g L := Nat.le_mul_of_pos_left m ht1
    have h2tm_le_L : 2 * t * m ≤ L := by
      calc 2 * t * m ≤ 2 * T₀ * m := Nat.mul_le_mul_right m (by omega)
        _ ≤ L := Nat.mul_div_le L (2 * T₀)
    have hL_le_4T : L ≤ 4 * T₀ * g L := by
      have hdiv_lt : L < 2 * T₀ * (m + 1) := Nat.lt_mul_div_succ L (by omega)
      have hm1_le : m + 1 ≤ 2 * m := by omega
      have h4 : L ≤ 4 * T₀ * m := by nlinarith
      exact h4.trans (Nat.mul_le_mul_left (4 * T₀) hm_le_g)
    have hr2_bound : r₁ L + g L ≤ (4 * T₀ * (C + 1)) * g L := by
      have h1 : r₁ L + g L ≤ C * L + T₀ * m := by
        have : t * m ≤ T₀ * m := Nat.mul_le_mul_right m (by omega)
        rw [hg_eq]
        omega
      have hm_mul : 2 * T₀ * m ≤ L := Nat.mul_div_le L (2 * T₀)
      have h2 : T₀ * m ≤ L := by nlinarith
      have h3 : r₁ L + g L ≤ (C + 1) * L := by nlinarith
      calc r₁ L + g L ≤ (C + 1) * L := h3
        _ ≤ (C + 1) * (4 * T₀ * g L) := Nat.mul_le_mul_left (C + 1) hL_le_4T
        _ = (4 * T₀ * (C + 1)) * g L := by ring
    have hper_s : ∀ s : ℕ, s ≤ m → ∀ j : ℕ, j < t * m →
        PadicInt.digit ξ (r₁ L + j) = PadicInt.digit ξ (r₁ L + j + s * t) := by
      intro s
      induction s with
      | zero => intro _ j _; simp
      | succ s ih =>
        intro hs j hj
        rw [ih (by omega) j hj]
        have hidx : j + s * t < L := by
          have h1 : (s + 1) * t ≤ t * m := by
            rw [mul_comm t m]
            exact Nat.mul_le_mul_right t hs
          have h2 : s * t + t = (s + 1) * t := (Nat.succ_mul s t).symm
          have h3 : (2 * t) * m = t * m + t * m := by ring
          omega
        have hget := congrArg (fun l : List ℕ ↦ l[j + s * t]?) hslice
        rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem?_eq_getElem (by simp [hidx]),
          InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hget
        have hdig := Option.some.inj hget
        have hr2_eq : r₂ L = r₁ L + t := (Nat.add_sub_of_le hr12.le).symm
        have h1 : r₁ L + (j + s * t) = r₁ L + j + s * t := by omega
        have h2 : r₂ L + (j + s * t) = r₁ L + j + (s + 1) * t := by
          rw [hr2_eq]
          have : (s + 1) * t = s * t + t := Nat.succ_mul s t
          omega
        rw [← h1, ← h2]
        exact hdig
    have hslice_g : InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L) (g L) =
        InfiniteWord.infSlice (PadicInt.digit ξ) (r₁ L + g L) (g L) := by
      refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      simp only [InfiniteWord.length_infSlice] at hj1
      simp only [InfiniteWord.getElem_infSlice]
      rw [hper_s m le_rfl j hj1]
      congr 1
      rw [hg_eq]
      have : m * t = t * m := mul_comm m t
      omega
    exact ⟨hg1, hm_le_g, hL_le_4T, by omega, hr2_bound, hslice_g⟩
  let Λ₂ : Set ℕ := g '' Λ_big
  have hΛ₂_inf : Λ₂.Infinite := Set.infinite_of_forall_exists_gt fun M ↦ by
    have hdiff : (Λ_big \ {L : ℕ | L ≤ 2 * T₀ * (M + 1)}).Infinite :=
      hΛ_big_inf.sdiff (Set.finite_le_nat (2 * T₀ * (M + 1)))
    obtain ⟨L, hL_big, hL_gt⟩ := hdiff.nonempty
    simp only [Set.mem_ofPred_eq, not_le] at hL_gt
    have hdiv_gt : M < L / (2 * T₀) := by
      have hstrict : 2 * T₀ * (M + 1) < 2 * T₀ * (L / (2 * T₀) + 1) :=
        hL_gt.trans (Nat.lt_mul_div_succ L (by omega))
      have hlt1 : M + 1 < L / (2 * T₀) + 1 := Nat.lt_of_mul_lt_mul_left hstrict
      omega
    exact ⟨g L, ⟨L, hL_big, rfl⟩, lt_of_lt_of_le hdiv_gt (hg_prop L hL_big).2.1⟩
  have hex_pre : ∀ L' ∈ Λ₂, ∃ L ∈ Λ_big, g L = L' := fun L' hL' ↦ hL'
  let R₁ : ℕ → ℕ := fun L' ↦ if h : L' ∈ Λ₂ then r₁ (Classical.choose (hex_pre L' h)) else 0
  let R₂ : ℕ → ℕ := fun L' ↦ if h : L' ∈ Λ₂ then r₁ (Classical.choose (hex_pre L' h)) + L' else 1
  have hR_spec : ∀ L' ∈ Λ₂, 1 ≤ L' ∧ R₁ L' < R₂ L' ∧ R₂ L' ≤ (4 * T₀ * (C + 1)) * L' ∧
      InfiniteWord.infSlice (PadicInt.digit ξ) (R₁ L') L' =
        InfiniteWord.infSlice (PadicInt.digit ξ) (R₂ L') L' := fun L' hL' ↦ by
    obtain ⟨hL_big, hgL⟩ := Classical.choose_spec (hex_pre L' hL')
    have hp := hg_prop (Classical.choose (hex_pre L' hL')) hL_big
    rw [hgL] at hp
    simp only [R₁, R₂, hL', ↓reduceDIte]
    exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hD'_pos : 1 ≤ 4 * T₀ * (C + 1) := by nlinarith
  obtain ⟨a', b', c', habc', hΛ₃_inf⟩ :=
    exists_linear_relation_of_infinite_repetitions ξ hξ hD'_pos hΛ₂_inf R₁ R₂ hR_spec
  set Λ₃ : Set ℕ := {L' ∈ Λ₂ |
    a' * (p : ℚ) ^ (R₂ L' - R₁ L') + b' +
      c' * (((p : ℤ) ^ (R₂ L' - R₁ L') * (ξ.appr (R₁ L') : ℤ) -
        (ξ.appr (R₂ L') : ℤ) : ℤ) : ℚ) = 0}
  refine false_of_unbounded_shift_relation (Λ := Λ₃) ξ hirr R₁ R₂ ?_ habc' ?_ fun M ↦ ?_
  · intro L' hL'
    rcases hL' with ⟨hL'_mem, _⟩
    exact ⟨(hR_spec L' hL'_mem).1, (hR_spec L' hL'_mem).2.1, (hR_spec L' hL'_mem).2.2.2⟩
  · intro L' hL'
    rcases hL' with ⟨_, hL'_eq⟩
    exact hL'_eq
  · obtain ⟨L', hL'⟩ := (hΛ₃_inf.sdiff (Set.finite_lt_nat M)).nonempty
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hL'
    refine ⟨L', hL'.1, ?_⟩
    have hR_eq : R₂ L' - R₁ L' = L' := by
      simp only [R₁, R₂, hL'.1.1, ↓reduceDIte]
      omega
    omega

end PadicInt

/-! ### Automatic Transcendence and Joint Algebraicity Characterization -/

namespace TauCeti.IsAutomatic

/-- **Automatic transcendence in $\mathbb{Z}_p$ (`[AB2007, Thm. 6]`, `[BY2017]`)**: for any prime
$p$, any integer $k \ge 2$, and any $p$-adic integer $\xi \in \mathbb{Z}_p$ whose canonical
base-$p$ digit sequence $d(\xi)$ is $k$-automatic and not eventually periodic, $\xi$ is
transcendental over $\mathbb{Q}$. -/
theorem not_isAlgebraic_of_not_eventuallyPeriodic
    {p k : ℕ} [Fact p.Prime] [NeZero k] (hk : 2 ≤ k) {ξ : ℤ_[p]}
    (hauto : IsAutomatic k (PadicInt.digit ξ))
    (hnper : ¬ InfiniteWord.IsEventuallyPeriodicOneSided (PadicInt.digit ξ)) :
    ¬ IsAlgebraic ℚ (ξ : ℚ_[p]) := by
  intro hξ
  have hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ (ξ : ℚ_[p]) := fun q hq ↦ hnper (by
    have hev : ξ.HasEventuallyPeriodicDigits :=
      (PadicInt.coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits ξ).mp ⟨q, hq⟩
    rw [PadicInt.hasEventuallyPeriodicDigits_iff] at hev
    obtain ⟨N, T, hT, hper⟩ := hev
    exact ⟨T, hT, N, fun n hn ↦ hper n hn⟩)
  have htend := PadicInt.IsAlgebraic.tendsto_oneSidedComplexity_digit_div_atTop hξ hirr
  let digFin : ℕ → Fin p := fun n ↦ ⟨PadicInt.digit ξ n, PadicInt.digit_lt ξ n⟩
  have hautoFin : IsAutomatic k digFin := by
    have h1 := hauto.map fun m : ℕ ↦ (⟨m % p, Nat.mod_lt m (Fact.out : p.Prime).pos⟩ : Fin p)
    convert h1 using 1
    ext n
    exact (Nat.mod_eq_of_lt (PadicInt.digit_lt ξ n)).symm
  obtain ⟨C, _, hC⟩ := hautoFin.exists_oneSidedComplexity_le_mul hk
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend (C + 1)
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : (C : ℝ) + 1 ≤
      (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n : ℝ) / (n : ℝ) :=
    hN n (le_max_left N 1)
  have h2 : (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
    rw [← PadicInt.oneSidedComplexity_digit_fin ξ n]
    exact_mod_cast hC n hn1
  have h3 : (InfiniteWord.oneSidedComplexity (PadicInt.digit ξ) n : ℝ) / (n : ℝ) ≤ (C : ℝ) :=
    (div_le_iff₀ hn_pos).mpr h2
  linarith

end TauCeti.IsAutomatic

namespace PadicInt

/-- **Joint algebraicity and eventual periodicity characterization (`[AB2007, Thm. 7]`)**:
for a prime $p$ and a sequence $s : \mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$, $s$ is eventually
periodic if and only if both the formal power series $\sum_{n=0}^{\infty} s(n) X^n \in
(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$ is algebraic over $(\mathbb{Z}/p\mathbb{Z})[X]$
and the $p$-adic integer $\sum_{n=0}^{\infty} \mathrm{val}(s(n)) p^n \in \mathbb{Z}_p$ is
algebraic over $\mathbb{Q}$. -/
theorem isEventuallyPeriodicOneSided_iff_isAlgebraic_powerSeries_and_padic
    {p : ℕ} [Fact p.Prime] (s : ℕ → ZMod p) :
    InfiniteWord.IsEventuallyPeriodicOneSided s ↔
      IsAlgebraic (Polynomial (ZMod p)) (PowerSeries.mk s) ∧
      IsAlgebraic ℚ
        ((∑' n : ℕ, ((s n).val : ℤ_[p]) * (p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) := by
  classical
  set ξ : ℤ_[p] := ∑' n : ℕ, ((s n).val : ℤ_[p]) * (p : ℤ_[p]) ^ n
  have hdig : ξ.digit = fun n ↦ (s n).val := funext fun n ↦
    PadicInt.digit_tsum_natCast_mul_pow (fun m ↦ ZMod.val_lt (s m)) n
  constructor
  · rintro ⟨T, hT, N, hper⟩
    refine ⟨?_, ?_⟩
    · -- `(1 - X ^ T) * PowerSeries.mk s` is a polynomial of degree `< N + T`.
      let P : Polynomial (ZMod p) := 1 - Polynomial.X ^ T
      let Q : Polynomial (ZMod p) :=
        ∑ n ∈ Finset.range (N + T),
          Polynomial.monomial n (if n < T then s n else s n - s (n - T))
      have hPQ : algebraMap (Polynomial (ZMod p)) (PowerSeries (ZMod p)) P * PowerSeries.mk s =
          algebraMap (Polynomial (ZMod p)) (PowerSeries (ZMod p)) Q := by
        have halg (f : Polynomial (ZMod p)) :
            algebraMap (Polynomial (ZMod p)) (PowerSeries (ZMod p)) f =
              (f : PowerSeries (ZMod p)) := by
          rw [PowerSeries.algebraMap_apply']
          exact congrFun PowerSeries.map_id (f : PowerSeries (ZMod p))
        have hQ_coeff (k : ℕ) :
            Q.coeff k = ∑ m ∈ Finset.range (N + T),
              if m = k then (if m < T then s m else s m - s (m - T)) else 0 := by
          change Polynomial.lcoeff (ZMod p) k Q = _
          simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        rw [halg P, halg Q]
        ext n
        simp only [P, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
          Polynomial.coe_X, sub_mul, one_mul, PowerSeries.coeff_mk, Polynomial.coeff_coe,
          map_sub, hQ_coeff]
        by_cases hnT : n < T
        · have hnot : ¬ T ≤ n := Nat.not_le.mpr hnT
          have hnNT : n < N + T := Nat.lt_add_left N hnT
          rw [PowerSeries.coeff_X_pow_mul',
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero,
            Finset.sum_eq_single n
              (fun b _ hbn ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hbn))
              (fun hmem ↦ absurd (Finset.mem_range.mpr hnNT) hmem),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hnT h)]
        · have hleT : T ≤ n := Nat.le_of_not_lt hnT
          rw [PowerSeries.coeff_X_pow_mul',
            ite_eq_left_iff.mpr (fun h ↦ absurd hleT h), PowerSeries.coeff_mk]
          by_cases hnNT : n < N + T
          · rw [Finset.sum_eq_single n
                (fun b _ hbn ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hbn))
                (fun hmem ↦ absurd (Finset.mem_range.mpr hnNT) hmem),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnT)]
          · have hgeNT : N + T ≤ n := Nat.le_of_not_lt hnNT
            have hper_n : s (n - T + T) = s (n - T) := hper (n - T) (by omega)
            rw [Nat.sub_add_cancel hleT] at hper_n
            rw [hper_n, sub_self, Finset.sum_eq_zero]
            intro b hb
            have hb_lt := Finset.mem_range.mp hb
            have hbn : b ≠ n := by omega
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h hbn)
      refine ⟨Polynomial.C P * Polynomial.X - Polynomial.C Q, ?_, ?_⟩
      · intro h0
        have hc1 := congrArg (fun f : Polynomial (Polynomial (ZMod p)) ↦ f.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc1
        have hc0 := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff 0) hc1
        simp only [P, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
          Polynomial.coeff_X_pow, show 0 ≠ T by omega, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at hc0
        exact one_ne_zero hc0
      · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, hPQ]
    · have hev : ξ.HasEventuallyPeriodicDigits :=
        PadicInt.hasEventuallyPeriodicDigits_iff.mpr
          ⟨N, T, hT, fun n hn ↦ by simp [hdig, hper n hn]⟩
      obtain ⟨q, hq⟩ := (PadicInt.coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits ξ).mpr hev
      refine ⟨Polynomial.X - Polynomial.C q, Polynomial.X_sub_C_ne_zero q, ?_⟩
      simp [Polynomial.aeval_def, hq]
  · rintro ⟨halg_ps, halg_padic⟩
    have hauto_ps : TauCeti.IsAutomatic p s := by
      have h : TauCeti.IsAutomatic (Fintype.card (ZMod p)) s := by
        simpa using PowerSeries.isAutomatic_coeff_of_isAlgebraic halg_ps
      convert h using 1
      exact (ZMod.card p).symm
    have hauto_dig : TauCeti.IsAutomatic p ξ.digit := by
      rw [hdig]
      exact hauto_ps.map ZMod.val
    have hper_dig : InfiniteWord.IsEventuallyPeriodicOneSided ξ.digit := by
      by_contra hnper
      exact TauCeti.IsAutomatic.not_isAlgebraic_of_not_eventuallyPeriodic
        (Fact.out : p.Prime).two_le hauto_dig hnper halg_padic
    obtain ⟨T, hT, N, hper⟩ := hper_dig
    refine ⟨T, hT, N, fun n hn ↦ ZMod.val_injective p ?_⟩
    have h := hper n hn
    simpa [hdig] using h

end PadicInt
