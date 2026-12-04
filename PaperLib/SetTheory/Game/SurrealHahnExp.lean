module

public import PaperLib.SetTheory.Game.SurrealNormalForm

import PaperLib.SetTheory.Game.SurrealValuation
import Mathlib.RingTheory.HahnSeries.HEval
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hahn-Series Construction of the Kruskal–Gonshor Exponential

This module constructs the Kruskal–Gonshor exponential and logarithm on the universe-`u`
small-support surreal Hahn field `SurrealHahnSeries.{u}` following van den Dries and Ehrlich (2001)
and Gonshor (1986, Ch. 10), transports the resulting ordered exponential field structure across
Conway's Normal Form isomorphism to `SetTheory.Surreal.{u}`, and proves the `ω`-tower and
`log ω = ω^(ω^(-1))` identities.

## Main definitions

* `PaperLib.SetTheory.Surreal.hahnExpInf`: formal exponential power series on infinitesimals.
* `PaperLib.SetTheory.Surreal.hahnLogInf`: formal logarithmic power series on infinitesimals.
* `PaperLib.SetTheory.Surreal.hahnExp`: Kruskal–Gonshor exponential on `SurrealHahnSeries.{u}`.
* `PaperLib.SetTheory.Surreal.hahnLog`: Kruskal–Gonshor logarithm on `SurrealHahnSeries.{u}`.
* `PaperLib.SetTheory.Surreal.kruskalGonshorOrderedExpField`: `SetTheory.OrderedExpField` structure
  on `SetTheory.Surreal.{u}`.

## Main results

* `PaperLib.SetTheory.Surreal.hahnExpInf_add`,
  `PaperLib.SetTheory.Surreal.hahnExpInf_hahnLogInf`,
  `PaperLib.SetTheory.Surreal.hahnLogInf_hahnExpInf`,
  `PaperLib.SetTheory.Surreal.one_add_le_hahnExpInf`: power-series laws on infinitesimals.
* `PaperLib.SetTheory.Surreal.kruskalGonshorExp_omegaMap_nat`,
  `PaperLib.SetTheory.Surreal.kruskalGonshorExp_omegaMap_omega`,
  `PaperLib.SetTheory.Surreal.kruskalGonshorLog_omega`: explicit `ω`-tower values.

## References

* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
* [L. van den Dries and P. Ehrlich, *Fields of surreal numbers and exponentiation*][vandendries2001]
-/

public section

open Order Set
open scoped BigOperators

universe u

namespace PaperLib.SetTheory.Surreal

open SurrealHahnSeries

/-! ### 1. Smallness and Infinitesimal Power-Series Evaluation -/

private abbrev DualSurreal := OrderDual _root_.SetTheory.Surreal.{u}

private theorem small_of_subset_exp {α : Type*} {s t : Set α} (hst : s ⊆ t) [Small.{u} t] :
    Small.{u} s :=
  small_of_injective (Set.inclusion_injective hst)

private theorem small_empty_exp {α : Type*} : Small.{u} (∅ : Set α) :=
  small_of_injective (f := fun (x : ↥(∅ : Set α)) ↦ (False.elim x.2 : PEmpty.{u + 1}))
    (fun x ↦ False.elim x.2)

private theorem small_singleton_exp {α : Type*} (a : α) : Small.{u} ({a} : Set α) :=
  small_of_injective (f := fun (_ : ↥({a} : Set α)) ↦ ULift.up.{u} ())
    (fun x y _ ↦ Subtype.ext (x.2.trans y.2.symm))

private theorem small_iUnion_nat_exp {α : Type*} (S : ℕ → Set α) (hS : ∀ n, Small.{u} (S n)) :
    Small.{u} (⋃ n : ℕ, S n) := by
  have := hS
  let T : Set α := Set.range
    (fun p : Σ n : ULift.{u} ℕ, Shrink.{u} (S n.down) ↦
      ((equivShrink (S p.1.down)).symm p.2).1)
  have : Small.{u} T := small_range _
  refine small_of_subset_exp (t := T) fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
  exact ⟨⟨ULift.up n, equivShrink (S n) ⟨a, hn⟩⟩, by simp⟩

private theorem small_pow_support {x : HahnSeries DualSurreal.{u} ℝ}
    (hx : Small.{u} x.support) : ∀ n : ℕ, Small.{u} (x ^ n).support
  | 0 => by
    rw [pow_zero]
    have : Small.{u} ({(0 : DualSurreal.{u})} : Set _) := small_singleton_exp 0
    exact small_of_subset_exp HahnSeries.support_single_subset
  | n + 1 => by
    rw [pow_succ]
    have := small_pow_support hx n
    have := hx
    let T : Set DualSurreal.{u} := Set.range
      (fun p : Shrink.{u} (x ^ n).support × Shrink.{u} x.support ↦
        ((equivShrink (x ^ n).support).symm p.1).1 + ((equivShrink x.support).symm p.2).1)
    have : Small.{u} T := small_range _
    refine small_of_subset_exp (t := T) fun g hg ↦ ?_
    obtain ⟨i, hi, j, hj, rfl⟩ := HahnSeries.support_mul_subset hg
    exact ⟨(equivShrink _ ⟨i, hi⟩, equivShrink _ ⟨j, hj⟩), by simp⟩

private theorem small_heval_support (f : SurrealHahnSeries.{u}) (p : PowerSeries ℝ) :
    Small.{u} (PowerSeries.heval (ofLex f.toLex) p).support := by
  let x := ofLex f.toLex
  have hterm : ∀ n : ℕ,
      Small.{u} (HahnSeries.SummableFamily.powerSeriesFamily x p n).support := fun n ↦ by
    change Small.{u} (PowerSeries.coeff n p •
      ((if 0 < x.orderTop then x else 0) ^ n)).support
    have hpow : Small.{u} ((if 0 < x.orderTop then x else 0) ^ n).support := by
      split_ifs
      · exact small_pow_support f.small_support n
      · refine small_pow_support ?_ n
        rw [HahnSeries.support_zero]; exact small_empty_exp
    exact small_of_subset_exp (HahnSeries.support_smul_subset _ _)
  have : Small.{u} (⋃ n : ℕ, (HahnSeries.SummableFamily.powerSeriesFamily x p n).support) :=
    small_iUnion_nat_exp _ hterm
  exact small_of_subset_exp HahnSeries.SummableFamily.support_hsum_subset

/-- Formal exponential power series `∑ ε^n / n!` evaluated on a surreal Hahn series `ε`. -/
noncomputable def hahnExpInf (ε : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} where
  toLex := _root_.toLex (PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ))
  small_support := by exact small_heval_support ε (PowerSeries.exp ℝ)

/-- Formal logarithmic power series `∑ (-1)^(n+1) ε^n / n` evaluated on `ε`. -/
noncomputable def hahnLogInf (ε : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} where
  toLex := _root_.toLex (PowerSeries.heval (ofLex ε.toLex) (PowerSeries.log ℝ))
  small_support := by exact small_heval_support ε (PowerSeries.log ℝ)

private theorem toLex_hahnExpInf (ε : SurrealHahnSeries.{u}) :
    ofLex (hahnExpInf ε).toLex = PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ) := rfl

private theorem toLex_hahnLogInf (ε : SurrealHahnSeries.{u}) :
    ofLex (hahnLogInf ε).toLex = PowerSeries.heval (ofLex ε.toLex) (PowerSeries.log ℝ) := rfl

private theorem ofLex_toLex_zero :
    ofLex (0 : SurrealHahnSeries.{u}).toLex = 0 := by
  rw [SurrealHahnSeries.toLex_zero]; rfl

private theorem ofLex_toLex_one :
    ofLex (1 : SurrealHahnSeries.{u}).toLex = 1 := by
  rw [SurrealHahnSeries.toLex_one]; rfl

private theorem ofLex_toLex_add (f g : SurrealHahnSeries.{u}) :
    ofLex (f + g).toLex = ofLex f.toLex + ofLex g.toLex := by
  rw [SurrealHahnSeries.toLex_add]; rfl

private theorem ofLex_toLex_sub (f g : SurrealHahnSeries.{u}) :
    ofLex (f - g).toLex = ofLex f.toLex - ofLex g.toLex := by
  rw [SurrealHahnSeries.toLex_sub]; rfl

private theorem ofLex_toLex_mul (f g : SurrealHahnSeries.{u}) :
    ofLex (f * g).toLex = ofLex f.toLex * ofLex g.toLex := by
  rw [SurrealHahnSeries.toLex_mul]; rfl

private theorem zero_lt_orderTop_iff_coeff_zero (ε : SurrealHahnSeries.{u}) :
    0 < (ofLex ε.toLex).orderTop ↔
      ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0 := by
  constructor
  · intro h y hy
    let jy : DualSurreal.{u} := OrderDual.toDual y
    have hle : (jy : WithTop DualSurreal.{u}) ≤ 0 := WithTop.coe_le_coe.mpr hy
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hle.trans_lt h)
  · intro h
    rcases eq_or_ne (ofLex ε.toLex) 0 with h0 | hne
    · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.top_pos
    · rw [HahnSeries.zero_lt_orderTop_iff hne]
      by_contra hle
      have hy : (0 : _root_.SetTheory.Surreal.{u}) ≤
          OrderDual.ofDual (ofLex ε.toLex).order := not_lt.mp hle
      exact HahnSeries.coeff_order_eq_zero.not.mpr hne (h _ hy)

private theorem hahn_coeff_sum {ι : Type*} (s : Finset ι)
    (F : ι → HahnSeries DualSurreal.{u} ℝ) (g : DualSurreal.{u}) :
    (∑ i ∈ s, F i).coeff g = ∑ i ∈ s, (F i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, HahnSeries.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_pow_eq_zero_of_le {x : HahnSeries DualSurreal.{u} ℝ}
    (hx : 0 < x.orderTop) {n : ℕ} (hn : n ≠ 0) {g : DualSurreal.{u}} (hg : g ≤ 0) :
    (x ^ n).coeff g = 0 := by
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
  have hpos : (0 : WithTop DualSurreal.{u}) < n • x.orderTop := (nsmul_pos_iff hn).mpr hx
  have hle : (g : WithTop DualSurreal.{u}) ≤ 0 := WithTop.coe_le_coe.mpr hg
  exact (hle.trans_lt hpos).trans_le HahnSeries.orderTop_nsmul_le_orderTop_pow

private theorem orderTop_heval_pos_of_constantCoeff_zero {x : HahnSeries DualSurreal.{u} ℝ}
    (hx : 0 < x.orderTop) {g : PowerSeries ℝ} (hg0 : PowerSeries.constantCoeff g = 0) :
    0 < (PowerSeries.heval x g).orderTop := by
  rcases eq_or_ne (PowerSeries.heval x g) 0 with h0 | hne
  · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.top_pos
  · rw [HahnSeries.zero_lt_orderTop_iff hne]
    by_contra hle
    have hj : (PowerSeries.heval x g).order ≤ 0 := not_lt.mp hle
    have hcz : (PowerSeries.heval x g).coeff (PowerSeries.heval x g).order = 0 := by
      rcases hj.eq_or_lt with heq | hlt
      · rw [heq, PowerSeries.coeff_heval_zero, hg0]
      · rw [PowerSeries.coeff_heval]
        refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
        · change ((PowerSeries.coeff n g) • (HahnSeries.SummableFamily.powers x n)).coeff
            (PowerSeries.heval x g).order = 0
          rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hx, HahnSeries.coeff_smul,
            coeff_pow_eq_zero_of_le hx hn hlt.le, smul_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne hcz

private theorem heval_subst {x : HahnSeries DualSurreal.{u} ℝ} (hx : 0 < x.orderTop)
    (f : PowerSeries ℝ) {g : PowerSeries ℝ} (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.heval x (f.subst g) = PowerSeries.heval (PowerSeries.heval x g) f := by
  have hy : 0 < (PowerSeries.heval x g).orderTop :=
    orderTop_heval_pos_of_constantCoeff_zero hx hg0
  have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  ext j
  let Px := HahnSeries.SummableFamily.powers x
  let Nx : ℕ := (Px.finite_co_support j).toFinset.sup id + 1
  have hpow_zero : ∀ {n : ℕ}, Nx ≤ n → (x ^ n).coeff j = 0 := by
    intro n hn
    by_contra hne
    have hmem : n ∈ (Px.finite_co_support j).toFinset := by
      refine (Set.Finite.mem_toFinset _).mpr ?_
      simpa [Px, HahnSeries.SummableFamily.powers_of_orderTop_pos hx] using hne
    have hle : n ≤ (Px.finite_co_support j).toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  have hlhs : (PowerSeries.heval x (f.subst g)).coeff j =
      ∑ n ∈ Finset.range Nx, PowerSeries.coeff n (f.subst g) * (x ^ n).coeff j := by
    rw [PowerSeries.heval_apply,
      HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range Nx)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hn (by simp [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
        hpow_zero (not_lt.mp hge)])
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hg_sub.eventually_coeff_pow_eq_zero Nx)
  let Py := HahnSeries.SummableFamily.powerSeriesFamily (PowerSeries.heval x g) f
  let M : ℕ := max M₀ ((Py.finite_co_support j).toFinset.sup id + 1)
  have hrhs : (PowerSeries.heval (PowerSeries.heval x g) f).coeff j =
      ∑ m ∈ Finset.range M,
        PowerSeries.coeff m f * (PowerSeries.heval x (g ^ m)).coeff j := by
    rw [PowerSeries.heval_apply,
      HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range M)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hy,
        HahnSeries.coeff_smul, smul_eq_mul, ← map_pow]
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range]
      have hmem : m ∈ (Py.finite_co_support j).toFinset :=
        (Set.Finite.mem_toFinset _).mpr hm
      have hle : m ≤ (Py.finite_co_support j).toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
  have hgm_coeff : ∀ m : ℕ, (PowerSeries.heval x (g ^ m)).coeff j =
      ∑ n ∈ Finset.range Nx, PowerSeries.coeff n (g ^ m) * (x ^ n).coeff j := by
    intro m
    rw [PowerSeries.heval_apply,
      HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range Nx)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hn (by simp [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
        hpow_zero (not_lt.mp hge)])
  have hsubst_coeff : ∀ n ∈ Finset.range Nx, PowerSeries.coeff n (f.subst g) =
      ∑ m ∈ Finset.range M, PowerSeries.coeff m f * PowerSeries.coeff n (g ^ m) := by
    intro n hn
    have hn_le : n ≤ Nx := (Finset.mem_range.mp hn).le
    rw [PowerSeries.coeff_subst' hg_sub f n]
    simp only [smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ (s := Finset.range M) fun m hm ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) (not_lt.mp hge)
    exact hm (by dsimp only; rw [hM₀ m hm0 n hn_le, mul_zero])
  rw [hlhs, hrhs]
  trans ∑ n ∈ Finset.range Nx, ∑ m ∈ Finset.range M,
      PowerSeries.coeff m f * PowerSeries.coeff n (g ^ m) * (x ^ n).coeff j
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hsubst_coeff n hn, Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hgm_coeff m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _

/-- Additive-to-multiplicative law `hahnExpInf (ε₁ + ε₂) = hahnExpInf ε₁ * hahnExpInf ε₂` on
infinitesimal surreal Hahn series (`coeff y = 0` for all `y ≥ 0`). -/
theorem hahnExpInf_add {ε₁ ε₂ : SurrealHahnSeries.{u}}
    (h₁ : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε₁.coeff y = 0)
    (h₂ : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε₂.coeff y = 0) :
    hahnExpInf (ε₁ + ε₂) = hahnExpInf ε₁ * hahnExpInf ε₂ := by
  have hx₁ : 0 < (ofLex ε₁.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε₁).mpr h₁
  have hx₂ : 0 < (ofLex ε₂.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε₂).mpr h₂
  have h₁₂ : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → (ε₁ + ε₂).coeff y = 0 :=
    fun y hy ↦ by rw [coeff_add, h₁ y hy, h₂ y hy, add_zero]
  have hx₁₂ : 0 < (ofLex (ε₁ + ε₂).toLex).orderTop :=
    (zero_lt_orderTop_iff_coeff_zero (ε₁ + ε₂)).mpr h₁₂
  let x := ofLex ε₁.toLex
  let y := ofLex ε₂.toLex
  rw [ofLex_toLex_add] at hx₁₂
  ext1
  refine ofLex.injective ?_
  rw [toLex_hahnExpInf, ofLex_toLex_add, ofLex_toLex_mul, toLex_hahnExpInf, toLex_hahnExpInf]
  refine HahnSeries.ext ?_
  funext g
  rw [PowerSeries.heval_apply, PowerSeries.heval_apply, PowerSeries.heval_apply,
    ← HahnSeries.SummableFamily.hsum_mul]
  let S := HahnSeries.SummableFamily.powerSeriesFamily (x + y) (PowerSeries.exp ℝ)
  let M := (HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ)).mul
    (HahnSeries.SummableFamily.powerSeriesFamily y (PowerSeries.exp ℝ))
  let N : ℕ := ((S.finite_co_support g).toFinset ∪
    (M.finite_co_support g).toFinset.image (fun p ↦ p.1 + p.2)).sup id + 1
  let antidiagNat (n : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1)).image (fun m ↦ (m, n - m))
  have hmem_antidiag : ∀ {p : ℕ × ℕ} {i : ℕ}, p ∈ antidiagNat i → p.1 + p.2 = i := by
    intro p i hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hS_sum : S.hsum.coeff g = ∑ n ∈ Finset.range N, (S n).coeff g := by
    refine HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    have hmem : n ∈ (S.finite_co_support g).toFinset ∪
        (M.finite_co_support g).toFinset.image (fun p ↦ p.1 + p.2) :=
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hn)
    have hle := Finset.le_sup (f := id) hmem
    dsimp only [id] at hle
    omega
  have hM_sum : M.hsum.coeff g =
      ∑ p ∈ (Finset.range N).biUnion antidiagNat, (M p).coeff g := by
    refine HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset fun p hp ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    have hmem : p.1 + p.2 ∈ (S.finite_co_support g).toFinset ∪
        (M.finite_co_support g).toFinset.image (fun q ↦ q.1 + q.2) :=
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩)
    have hle := Finset.le_sup (f := id) hmem
    dsimp only [id] at hle
    refine ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
    exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)⟩
  rw [hS_sum, hM_sum, Finset.sum_biUnion (fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      hij ((hmem_antidiag hp1).symm.trans (hmem_antidiag hp2)))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← hahn_coeff_sum]
  congr 1
  have hanti_sum : ∑ p ∈ antidiagNat n, M p =
      ∑ m ∈ Finset.range (n + 1), M (m, n - m) :=
    Finset.sum_image fun m₁ _ m₂ _ h ↦ (Prod.mk.inj h).1
  rw [hanti_sum]
  change (HahnSeries.SummableFamily.powerSeriesFamily (x + y) (PowerSeries.exp ℝ) n) = _
  rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx₁₂, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  change PowerSeries.coeff n (PowerSeries.exp ℝ) •
      (x ^ m * y ^ (n - m) * (n.choose m : HahnSeries DualSurreal.{u} ℝ)) =
    (HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ) m) *
      (HahnSeries.SummableFamily.powerSeriesFamily y (PowerSeries.exp ℝ) (n - m))
  rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx₁,
    HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx₂, smul_mul_smul_comm]
  have hfac_real : PowerSeries.coeff n (PowerSeries.exp ℝ) * (n.choose m : ℝ) =
      PowerSeries.coeff m (PowerSeries.exp ℝ) *
        PowerSeries.coeff (n - m) (PowerSeries.exp ℝ) := by
    have hcexp (k : ℕ) : PowerSeries.coeff k (PowerSeries.exp ℝ) = (k.factorial : ℝ)⁻¹ := by
      simp [PowerSeries.coeff_exp]
    rw [hcexp, hcexp, hcexp]
    have fn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have f1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have f2 : ((n - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hchoose : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    refine mul_left_cancel₀ (mul_ne_zero fn (mul_ne_zero f1 f2)) ?_
    calc
      (n.factorial : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) *
          ((n.factorial : ℝ)⁻¹ * (n.choose m : ℝ))
        = ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) *
            ((n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by ring
      _ = (n.factorial : ℝ) := by rw [mul_inv_cancel₀ fn, one_mul, hchoose]
      _ = (n.factorial : ℝ) * (((m.factorial : ℝ) * (m.factorial : ℝ)⁻¹) *
            (((n - m).factorial : ℝ) * ((n - m).factorial : ℝ)⁻¹)) := by
          rw [mul_inv_cancel₀ f1, mul_inv_cancel₀ f2, mul_one, mul_one]
      _ = (n.factorial : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) *
            ((m.factorial : ℝ)⁻¹ * ((n - m).factorial : ℝ)⁻¹) := by ring
  ext k
  rw [← HahnSeries.single_zero_natCast, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_mul_single_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_right_comm (PowerSeries.coeff n (PowerSeries.exp ℝ)), hfac_real]

/-- Formal inverse law `hahnExpInf (hahnLogInf ε) = 1 + ε` on infinitesimal surreal Hahn series. -/
theorem hahnExpInf_hahnLogInf {ε : SurrealHahnSeries.{u}}
    (hε : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0) :
    hahnExpInf (hahnLogInf ε) = 1 + ε := by
  have hx : 0 < (ofLex ε.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε).mpr hε
  ext1
  refine ofLex.injective ?_
  rw [toLex_hahnExpInf, toLex_hahnLogInf, ofLex_toLex_add, ofLex_toLex_one,
    ← heval_subst hx (PowerSeries.exp ℝ) PowerSeries.constantCoeff_log,
    PowerSeries.subst_exp_log ℝ, map_add, map_one, PowerSeries.heval_X _ hx]

/-- Formal inverse law `hahnLogInf (hahnExpInf ε - 1) = ε` on infinitesimal surreal Hahn series. -/
theorem hahnLogInf_hahnExpInf {ε : SurrealHahnSeries.{u}}
    (hε : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0) :
    hahnLogInf (hahnExpInf ε - 1) = ε := by
  have hx : 0 < (ofLex ε.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε).mpr hε
  have hc0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  ext1
  refine ofLex.injective ?_
  rw [toLex_hahnLogInf, ofLex_toLex_sub, toLex_hahnExpInf, ofLex_toLex_one,
    show PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ) - 1 =
      PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ - 1) by rw [map_sub, map_one],
    ← heval_subst hx (PowerSeries.log ℝ) hc0,
    PowerSeries.subst_log_exp_sub_one ℝ, PowerSeries.heval_X _ hx]

private theorem hahnExpInf_zero : hahnExpInf (0 : SurrealHahnSeries.{u}) = 1 := by
  ext1; refine ofLex.injective ?_
  rw [toLex_hahnExpInf, ofLex_toLex_zero, ofLex_toLex_one]
  change (HahnSeries.SummableFamily.powerSeriesFamily 0 (PowerSeries.exp ℝ)).hsum = 1
  rw [HahnSeries.SummableFamily.powerSeriesFamily_hsum_zero,
    PowerSeries.constantCoeff_exp, one_smul]

/-- Convexity inequality `1 + ε ≤ hahnExpInf ε` on infinitesimal surreal Hahn series. -/
theorem one_add_le_hahnExpInf {ε : SurrealHahnSeries.{u}}
    (hε : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0) :
    1 + ε ≤ hahnExpInf ε := by
  have hx : 0 < (ofLex ε.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε).mpr hε
  let x := ofLex ε.toLex
  rcases eq_or_ne x 0 with hx0 | hx_ne
  · have hε0 : ε = 0 := by ext1; exact ofLex.injective hx0
    rw [hε0, add_zero, hahnExpInf_zero]
  · refine le_of_lt (sub_pos.mp ?_)
    rw [← toLex_lt_toLex_iff, SurrealHahnSeries.toLex_zero, HahnSeries.lt_iff]
    let g₀ := x.order
    have hg₀_pos : 0 < g₀ := (HahnSeries.zero_lt_orderTop_iff hx_ne).mp hx
    have hord_eq : x.orderTop = (g₀ : WithTop DualSurreal.{u}) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hx_ne).symm
    have hcoeff_le : ∀ {j : DualSurreal.{u}}, j ≤ g₀ + g₀ →
        (PowerSeries.heval x (PowerSeries.exp ℝ) - (1 + x)).coeff j =
          (2⁻¹ : ℝ) * (x * x).coeff j := by
      intro j hj
      rw [HahnSeries.coeff_sub, PowerSeries.heval_apply,
        HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range 3)]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hp0 : HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ) 0 = 1 := by
          rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
          simp [PowerSeries.coeff_exp]
        have hp1 : HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ) 1 = x := by
          rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
          simp [PowerSeries.coeff_exp]; rfl
        have hp2 : HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ) 2 =
            (2⁻¹ : ℝ) • (x * x) := by
          rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
          simp [PowerSeries.coeff_exp, sq]; rfl
        rw [hp0, hp1, hp2, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
        ring
      · intro n hn
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        have hn3 : 3 ≤ n := not_lt.mp hge
        have hlt_ord : (j : WithTop DualSurreal.{u}) < (x ^ n).orderTop := by
          have h23 : g₀ + g₀ < n • g₀ := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
            rw [add_nsmul, show (3 : ℕ) • g₀ = g₀ + g₀ + g₀ by
              rw [succ_nsmul, succ_nsmul, one_nsmul]]
            exact (lt_add_of_pos_right (g₀ + g₀) hg₀_pos).trans_le
              (le_add_of_nonneg_left (nsmul_nonneg hg₀_pos.le k))
          exact ((WithTop.coe_le_coe.mpr hj).trans_lt (WithTop.coe_lt_coe.mpr h23)).trans_le
            (by
              rw [WithTop.coe_nsmul, ← hord_eq]
              exact HahnSeries.orderTop_nsmul_le_orderTop_pow)
        have hzn : (HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.exp ℝ) n).coeff j =
            0 := by
          rw [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
            HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_orderTop hlt_ord, smul_zero]
        exact hn hzn
    refine ⟨g₀ + g₀, fun j hj ↦ ?_, ?_⟩
    · rw [ofLex_toLex_sub, toLex_hahnExpInf, ofLex_toLex_add, ofLex_toLex_one]
      change (0 : ℝ) = (PowerSeries.heval x (PowerSeries.exp ℝ) - (1 + x)).coeff j
      rw [hcoeff_le hj.le]
      have hxx_ord : (x * x).orderTop = ((g₀ + g₀ : DualSurreal.{u}) : WithTop DualSurreal.{u}) :=
        by rw [HahnSeries.orderTop_mul, hord_eq, WithTop.coe_add]
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (hxx_ord ▸ WithTop.coe_lt_coe.mpr hj), mul_zero]
    · rw [ofLex_toLex_sub, toLex_hahnExpInf, ofLex_toLex_add, ofLex_toLex_one]
      change (0 : ℝ) < (PowerSeries.heval x (PowerSeries.exp ℝ) - (1 + x)).coeff (g₀ + g₀)
      rw [hcoeff_le le_rfl, HahnSeries.coeff_mul_order_add_order]
      exact mul_pos (by norm_num)
        (mul_self_pos.mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx_ne))

/-! ### 2. Kruskal Index Re-Indexing and Full Hahn Exponential / Logarithm -/

private noncomputable def kruskalInvEmb : DualSurreal.{u} ↪o DualSurreal.{u} where
  toFun w := OrderDual.toDual (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w)).1
  inj' w₁ w₂ h := OrderDual.ofDual.injective
    (kruskalIndexOrderIso.{u}.symm.injective (Subtype.ext (OrderDual.toDual.injective h)))
  map_rel_iff' {w₁ w₂} := by
    change (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w₂)).1 ≤
        (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w₁)).1 ↔ w₁ ≤ w₂
    exact (Subtype.coe_le_coe.trans (kruskalIndexOrderIso.{u}.symm.le_iff_le)).trans Iff.rfl

private noncomputable def unshiftKruskal (h : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} where
  toLex := _root_.toLex (HahnSeries.embDomain kruskalInvEmb (ofLex h.toLex))
  small_support := by
    have := h.small_support
    let T : Set DualSurreal.{u} := Set.range
      (fun k : Shrink.{u} (ofLex h.toLex).support ↦
        kruskalInvEmb ((equivShrink (ofLex h.toLex).support).symm k).1)
    have : Small.{u} T := small_range _
    refine small_of_subset_exp (t := T) fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := HahnSeries.support_embDomain_subset hw
    exact ⟨equivShrink _ ⟨z, hz⟩, by simp⟩

private theorem coeff_unshiftKruskal_pos (h : SurrealHahnSeries.{u})
    {y : _root_.SetTheory.Surreal.{u}} (hy : 0 < y) :
    (unshiftKruskal h).coeff y = h.coeff (kruskalIndex ⟨y, hy⟩) := by
  have heq : OrderDual.toDual y = kruskalInvEmb (OrderDual.toDual (kruskalIndex ⟨y, hy⟩)) := by
    rw [← kruskalIndexOrderIso_apply ⟨y, hy⟩]
    change OrderDual.toDual y =
      OrderDual.toDual (kruskalIndexOrderIso.{u}.symm (kruskalIndexOrderIso.{u} ⟨y, hy⟩)).1
    rw [OrderIso.symm_apply_apply]
  change (HahnSeries.embDomain kruskalInvEmb (ofLex h.toLex)).coeff (OrderDual.toDual y) = _
  rw [heq, HahnSeries.embDomain_coeff]
  rfl

private theorem coeff_unshiftKruskal_nonpos (h : SurrealHahnSeries.{u})
    {y : _root_.SetTheory.Surreal.{u}} (hy : y ≤ 0) :
    (unshiftKruskal h).coeff y = 0 := by
  change (HahnSeries.embDomain kruskalInvEmb (ofLex h.toLex)).coeff (OrderDual.toDual y) = 0
  refine HahnSeries.embDomain_of_notMem_range fun ⟨w, hw⟩ ↦ ?_
  have hpos : 0 < (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w)).1 :=
    (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w)).2
  have heq : (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w)).1 = y :=
    OrderDual.toDual.injective hw
  exact hy.not_gt (heq ▸ hpos)

private noncomputable def shiftKruskal (f : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} where
  toLex := _root_.toLex
    { coeff := fun w ↦ (ofLex f.toLex).coeff (kruskalInvEmb w)
      isPWO_support' := by
        let Sneg : Set DualSurreal.{u} := (ofLex f.toLex).support ∩ {z | z < 0}
        let g : DualSurreal.{u} → DualSurreal.{u} := fun z ↦
          if hz : z < 0 then OrderDual.toDual (kruskalIndex ⟨OrderDual.ofDual z, hz⟩) else 0
        have hg_mono : MonotoneOn g Sneg := by
          intro z₁ hz₁ z₂ hz₂ h12
          have h1 : z₁ < 0 := hz₁.2
          have h2 : z₂ < 0 := hz₂.2
          dsimp only [g]
          rw [dite_eq_left h1, dite_eq_left h2]
          exact kruskalIndex_strictMono.monotone h12
        have hpwo_S : Sneg.IsPWO := (ofLex f.toLex).isPWO_support.mono Set.inter_subset_left
        refine (hpwo_S.image_of_monotoneOn hg_mono).mono fun w hw ↦ ?_
        have hz_lt : kruskalInvEmb w < 0 :=
          (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w)).2
        refine ⟨kruskalInvEmb w, ⟨hw, hz_lt⟩, ?_⟩
        dsimp only [g]
        rw [dite_eq_left hz_lt]
        change OrderDual.toDual
          (kruskalIndex (kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual w))) = w
        rw [← kruskalIndexOrderIso_apply, OrderIso.apply_symm_apply, OrderDual.toDual_ofDual] }
  small_support := by
    have := f.small_support
    refine small_of_injective
      (f := fun w : ↥(Function.support fun w ↦ (ofLex f.toLex).coeff (kruskalInvEmb w)) ↦
        equivShrink (ofLex f.toLex).support ⟨kruskalInvEmb w.1, w.2⟩) ?_
    intro w₁ w₂ h
    have hsub := (equivShrink (ofLex f.toLex).support).injective h
    exact Subtype.ext (kruskalInvEmb.injective (Subtype.mk.inj hsub))

private theorem coeff_shiftKruskal (f : SurrealHahnSeries.{u})
    (z : _root_.SetTheory.Surreal.{u}) :
    (shiftKruskal f).coeff z = f.coeff (kruskalIndexOrderIso.{u}.symm z).1 := rfl

private theorem shiftKruskal_add (f g : SurrealHahnSeries.{u}) :
    shiftKruskal (f + g) = shiftKruskal f + shiftKruskal g :=
  ext_coeff fun _ ↦ rfl

private theorem shiftKruskal_zero : shiftKruskal (0 : SurrealHahnSeries.{u}) = 0 :=
  ext_coeff fun _ ↦ rfl

private theorem shiftKruskal_unshiftKruskal (h : SurrealHahnSeries.{u}) :
    shiftKruskal (unshiftKruskal h) = h := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_shiftKruskal, coeff_unshiftKruskal_pos _ (kruskalIndexOrderIso.{u}.symm z).2,
    ← kruskalIndexOrderIso_apply, OrderIso.apply_symm_apply]

private theorem unshiftKruskal_shiftKruskal (f : SurrealHahnSeries.{u}) :
    unshiftKruskal (shiftKruskal f) = truncGT 0 f := by
  refine ext_coeff fun y ↦ ?_
  rw [coeff_truncGT]
  split_ifs with hy
  · rw [coeff_unshiftKruskal_pos _ hy, coeff_shiftKruskal,
      ← kruskalIndexOrderIso_apply ⟨y, hy⟩, OrderIso.symm_apply_apply]
  · exact coeff_unshiftKruskal_nonpos _ (not_lt.mp hy)

private theorem shiftKruskal_truncGT_zero (f : SurrealHahnSeries.{u}) :
    shiftKruskal (truncGT 0 f) = shiftKruskal f := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_shiftKruskal, coeff_shiftKruskal, coeff_truncGT,
    ite_eq_left (kruskalIndexOrderIso.{u}.symm z).2]

private theorem shiftKruskal_single_pos {y : _root_.SetTheory.Surreal.{u}} (hy : 0 < y) (r : ℝ) :
    shiftKruskal (single y r) = single (kruskalIndex ⟨y, hy⟩) r := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_shiftKruskal, coeff_single, coeff_single]
  have heq : (kruskalIndexOrderIso.{u}.symm z).1 = y ↔ z = kruskalIndex ⟨y, hy⟩ := by
    constructor
    · intro h
      have hsub : kruskalIndexOrderIso.{u}.symm z = ⟨y, hy⟩ := Subtype.ext h
      simpa only [OrderIso.apply_symm_apply, kruskalIndexOrderIso_apply] using
        congrArg kruskalIndexOrderIso.{u} hsub
    · rintro rfl
      rw [← kruskalIndexOrderIso_apply ⟨y, hy⟩, OrderIso.symm_apply_apply]
  simp only [heq]

private noncomputable def infPart (f : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} :=
  f - truncGT 0 f - single 0 (f.coeff 0)

private theorem coeff_infPart (f : SurrealHahnSeries.{u}) (y : _root_.SetTheory.Surreal.{u}) :
    (infPart f).coeff y = if y < 0 then f.coeff y else 0 := by
  rw [infPart, coeff_sub, coeff_sub, coeff_truncGT, coeff_single]
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · simp [hlt, hlt.ne, hlt.not_gt]
  · simp
  · simp [hgt, hgt.ne', hgt.not_gt]

private theorem coeff_infPart_eq_zero_of_nonneg (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) (hy : 0 ≤ y) :
    (infPart f).coeff y = 0 := by
  rw [coeff_infPart, ite_eq_right hy.not_gt]

private theorem infPart_zero : infPart (0 : SurrealHahnSeries.{u}) = 0 :=
  ext_coeff fun y ↦ by simp [coeff_infPart]

private theorem infPart_add (f g : SurrealHahnSeries.{u}) :
    infPart (f + g) = infPart f + infPart g := by
  refine ext_coeff fun y ↦ ?_
  rw [coeff_add, coeff_infPart, coeff_infPart, coeff_infPart, coeff_add]
  split_ifs <;> simp

private theorem decomp_series (f : SurrealHahnSeries.{u}) :
    truncGT 0 f + single 0 (f.coeff 0) + infPart f = f := by
  rw [infPart]; ring

private noncomputable def expExponent (f : SurrealHahnSeries.{u}) :
    _root_.SetTheory.Surreal.{u} :=
  normalFormRingEquiv.{u} (shiftKruskal f)

private theorem expExponent_zero : expExponent (0 : SurrealHahnSeries.{u}) = 0 := by
  rw [expExponent, shiftKruskal_zero, map_zero]

private theorem expExponent_add (f g : SurrealHahnSeries.{u}) :
    expExponent (f + g) = expExponent f + expExponent g := by
  rw [expExponent, shiftKruskal_add, map_add]; rfl

/-- Kruskal–Gonshor exponential map on the small-support surreal Hahn field. -/
noncomputable def hahnExp (f : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} :=
  single (expExponent f) (Real.exp (f.coeff 0)) * hahnExpInf (infPart f)

/-- Kruskal–Gonshor logarithm map on the small-support surreal Hahn field (`0` on `w ≤ 0`). -/
noncomputable def hahnLog (w : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} := by
  classical
  exact if 0 < w then
    let c := OrderDual.ofDual (ofLex w.toLex).order
    let r := (ofLex w.toLex).leadingCoeff
    unshiftKruskal (normalFormRingEquiv.{u}.symm c) +
      single 0 (Real.log r) +
      hahnLogInf (single (-c) r⁻¹ * w - 1)
  else 0

private theorem hahnExpInf_coeff_zero {ε : SurrealHahnSeries.{u}} :
    (hahnExpInf ε).coeff 0 = 1 := by
  change (PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ)).coeff 0 = 1
  rw [PowerSeries.coeff_heval_zero, PowerSeries.constantCoeff_exp]

private theorem hahnExpInf_coeff_pos_eq_zero {ε : SurrealHahnSeries.{u}}
    (hε : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0)
    {y : _root_.SetTheory.Surreal.{u}} (hy : 0 < y) :
    (hahnExpInf ε).coeff y = 0 := by
  have hx : 0 < (ofLex ε.toLex).orderTop := (zero_lt_orderTop_iff_coeff_zero ε).mpr hε
  change (PowerSeries.heval (ofLex ε.toLex) (PowerSeries.exp ℝ)).coeff (OrderDual.toDual y) = 0
  rw [PowerSeries.coeff_heval]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [show OrderDual.toDual y ≠ 0 from hy.ne']
  · change ((PowerSeries.coeff n (PowerSeries.exp ℝ)) •
      (HahnSeries.SummableFamily.powers (ofLex ε.toLex) n)).coeff (OrderDual.toDual y) = 0
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hx, HahnSeries.coeff_smul,
      coeff_pow_eq_zero_of_le hx hn (show OrderDual.toDual y ≤ 0 from hy.le), smul_zero]

private theorem hahnExpInf_order_and_leadingCoeff {ε : SurrealHahnSeries.{u}}
    (hε : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0) :
    (ofLex (hahnExpInf ε).toLex).order = 0 ∧
      (ofLex (hahnExpInf ε).toLex).leadingCoeff = 1 := by
  let u := ofLex (hahnExpInf ε).toLex
  have hu0 : u.coeff 0 = 1 := hahnExpInf_coeff_zero
  have hot : u.orderTop = 0 := by
    refine HahnSeries.orderTop_eq_of_le (by rw [HahnSeries.mem_support, hu0]; exact one_ne_zero) ?_
    intro j hj
    by_contra hlt
    rw [not_le] at hlt
    exact hj (hahnExpInf_coeff_pos_eq_zero hε hlt)
  have hne : u ≠ 0 := fun h ↦ by rw [h, HahnSeries.coeff_zero] at hu0; exact zero_ne_one hu0
  have hord : u.order = 0 := by
    have h1 := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [hot] at h1
    exact WithTop.coe_inj.mp h1
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord, hu0]

private theorem hahnExp_order_and_leadingCoeff (f : SurrealHahnSeries.{u}) :
    (ofLex (hahnExp f).toLex).order = OrderDual.toDual (expExponent f) ∧
      (ofLex (hahnExp f).toLex).leadingCoeff = Real.exp (f.coeff 0) := by
  obtain ⟨hu_ord, hu_lc⟩ := hahnExpInf_order_and_leadingCoeff (coeff_infPart_eq_zero_of_nonneg f)
  have hre : Real.exp (f.coeff 0) ≠ 0 := (Real.exp_pos _).ne'
  rw [hahnExp, ofLex_toLex_mul, toLex_single]
  change (HahnSeries.single (OrderDual.toDual (expExponent f)) (Real.exp (f.coeff 0)) *
      ofLex (hahnExpInf (infPart f)).toLex).order = _ ∧
    (HahnSeries.single (OrderDual.toDual (expExponent f)) (Real.exp (f.coeff 0)) *
      ofLex (hahnExpInf (infPart f)).toLex).leadingCoeff = _
  have hprod_ne : (HahnSeries.single (OrderDual.toDual (expExponent f))
      (Real.exp (f.coeff 0))).leadingCoeff *
      (ofLex (hahnExpInf (infPart f)).toLex).leadingCoeff ≠ 0 := by
    rw [HahnSeries.leadingCoeff_of_single, hu_lc, mul_one]; exact hre
  rw [HahnSeries.order_mul_of_ne_zero hprod_ne, HahnSeries.order_single hre, hu_ord, add_zero,
    HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_of_single, hu_lc, mul_one]
  exact ⟨rfl, rfl⟩

private theorem hahnExp_pos (f : SurrealHahnSeries.{u}) : 0 < hahnExp f := by
  rw [← toLex_lt_toLex_iff, SurrealHahnSeries.toLex_zero, ← HahnSeries.leadingCoeff_pos_iff,
    (hahnExp_order_and_leadingCoeff f).2]
  exact Real.exp_pos _

/-- `hahnExp 0 = 1`. -/
@[simp]
theorem hahnExp_zero : hahnExp (0 : SurrealHahnSeries.{u}) = 1 := by
  rw [hahnExp, expExponent_zero, coeff_zero, Real.exp_zero, infPart_zero,
    hahnExpInf_zero, single_zero_one, mul_one]

/-- `hahnExp (f + g) = hahnExp f * hahnExp g`. -/
theorem hahnExp_add (f g : SurrealHahnSeries.{u}) :
    hahnExp (f + g) = hahnExp f * hahnExp g := by
  rw [hahnExp, hahnExp, hahnExp, expExponent_add, coeff_add, Real.exp_add,
    ← single_mul_single_eq, infPart_add,
    hahnExpInf_add (coeff_infPart_eq_zero_of_nonneg f) (coeff_infPart_eq_zero_of_nonneg g),
    mul_mul_mul_comm]

/-- Left inverse `hahnLog (hahnExp f) = f` for all `f : SurrealHahnSeries.{u}`. -/
@[simp]
theorem hahnLog_hahnExp (f : SurrealHahnSeries.{u}) : hahnLog (hahnExp f) = f := by
  unfold hahnLog
  simp only [hahnExp_pos f, ↓reduceIte]
  obtain ⟨hord, hlc⟩ := hahnExp_order_and_leadingCoeff f
  rw [hord, OrderDual.ofDual_toDual, hlc, Real.log_exp]
  have hunit : single (-expExponent f) (Real.exp (f.coeff 0))⁻¹ * hahnExp f =
      hahnExpInf (infPart f) := by
    rw [hahnExp, ← mul_assoc, single_mul_single_eq, neg_add_cancel,
      inv_mul_cancel₀ (Real.exp_pos _).ne', single_zero_one, one_mul]
  have hexp_eq : normalFormRingEquiv.{u}.symm (expExponent f) = shiftKruskal f :=
    normalFormRingEquiv.{u}.symm_apply_apply (shiftKruskal f)
  rw [hexp_eq, unshiftKruskal_shiftKruskal, hunit,
    hahnLogInf_hahnExpInf (coeff_infPart_eq_zero_of_nonneg f), decomp_series]

/-- Right inverse `hahnExp (hahnLog w) = w` for all `0 < w` in `SurrealHahnSeries.{u}`. -/
theorem hahnExp_hahnLog {w : SurrealHahnSeries.{u}} (hw : 0 < w) :
    hahnExp (hahnLog w) = w := by
  unfold hahnLog
  simp only [hw, ↓reduceIte]
  let c := OrderDual.ofDual (ofLex w.toLex).order
  let r := (ofLex w.toLex).leadingCoeff
  have hr_pos : 0 < r := HahnSeries.leadingCoeff_pos_iff.mpr hw
  let ε := single (-c) r⁻¹ * w - 1
  have hε_ord : 0 < (ofLex ε.toLex).orderTop := by
    have hu := HahnSeries.unit_aux (ofLex w.toLex) (inv_mul_cancel₀ hr_pos.ne')
      (-(ofLex w.toLex).order) (neg_add_cancel _)
    have hneg : ofLex ε.toLex =
        -(1 - HahnSeries.single (-(ofLex w.toLex).order) r⁻¹ * ofLex w.toLex) := by
      dsimp only [ε]
      rw [ofLex_toLex_sub, ofLex_toLex_mul, toLex_single, ofLex_toLex_one]
      change HahnSeries.single (OrderDual.toDual (-c)) r⁻¹ * ofLex w.toLex - 1 = _
      have hdc : OrderDual.toDual (-c) = -(ofLex w.toLex).order := rfl
      rw [hdc, neg_sub]
    rw [hneg, HahnSeries.orderTop_neg]
    exact hu
  have hε_zero : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → ε.coeff y = 0 :=
    (zero_lt_orderTop_iff_coeff_zero ε).mp hε_ord
  let l := hahnLogInf ε
  have hl_ord : 0 < (ofLex l.toLex).orderTop :=
    orderTop_heval_pos_of_constantCoeff_zero hε_ord PowerSeries.constantCoeff_log
  have hl_zero : ∀ y : _root_.SetTheory.Surreal.{u}, 0 ≤ y → l.coeff y = 0 :=
    (zero_lt_orderTop_iff_coeff_zero l).mp hl_ord
  let L := unshiftKruskal (normalFormRingEquiv.{u}.symm c) + single 0 (Real.log r) + l
  change hahnExp L = w
  have htrunc_L : truncGT 0 L = unshiftKruskal (normalFormRingEquiv.{u}.symm c) := by
    refine ext_coeff fun y ↦ ?_
    rw [coeff_truncGT]
    split_ifs with hy
    · dsimp only [L]
      rw [coeff_add, coeff_add, coeff_single_of_ne hy.ne', hl_zero y hy.le, add_zero, add_zero]
    · exact (coeff_unshiftKruskal_nonpos _ (not_lt.mp hy)).symm
  have hc0_L : L.coeff 0 = Real.log r := by
    dsimp only [L]
    rw [coeff_add, coeff_add, coeff_unshiftKruskal_nonpos _ le_rfl, coeff_single_same,
      hl_zero 0 le_rfl, zero_add, add_zero]
  have hinf_L : infPart L = l := by
    rw [infPart, htrunc_L, hc0_L]
    dsimp only [L]; ring
  have hexp_L : expExponent L = c := by
    rw [expExponent, ← shiftKruskal_truncGT_zero L, htrunc_L, shiftKruskal_unshiftKruskal,
      RingEquiv.apply_symm_apply]
  rw [hahnExp, hexp_L, hc0_L, Real.exp_log hr_pos, hinf_L, hahnExpInf_hahnLogInf hε_zero]
  have h1ε : 1 + ε = single (-c) r⁻¹ * w := by dsimp only [ε]; ring
  rw [h1ε, ← mul_assoc, single_mul_single_eq, add_neg_cancel, mul_inv_cancel₀ hr_pos.ne',
    single_zero_one, one_mul]

/-- Convexity lower bound `1 + f ≤ hahnExp f` on `SurrealHahnSeries.{u}`. -/
theorem one_add_le_hahnExp (f : SurrealHahnSeries.{u}) : 1 + f ≤ hahnExp f := by
  have hs1 : (1 : SurrealHahnSeries.{u}) = single 0 1 := single_zero_one.symm
  rcases lt_trichotomy (truncGT 0 f) 0 with hneg | hzero | hpos
  · have h1f_neg : 1 + f < 0 := by
      let tf := ofLex (truncGT 0 f).toLex
      have hlc_neg : tf.leadingCoeff < 0 := HahnSeries.leadingCoeff_neg_iff.mpr hneg
      let y₀ := OrderDual.ofDual tf.order
      have hy₀_coeff : (truncGT 0 f).coeff y₀ = tf.leadingCoeff :=
        HahnSeries.leadingCoeff_eq.symm
      have hy₀_pos : 0 < y₀ := by
        by_contra hle
        rw [coeff_truncGT, ite_eq_right hle] at hy₀_coeff
        exact hlc_neg.ne hy₀_coeff.symm
      rw [← toLex_lt_toLex_iff, SurrealHahnSeries.toLex_zero, HahnSeries.lt_iff]
      refine ⟨tf.order, fun j hj ↦ ?_, ?_⟩
      · have hj_gt : y₀ < OrderDual.ofDual j := hj
        have h0j : 0 < OrderDual.ofDual j := hy₀_pos.trans hj_gt
        have hfj : f.coeff (OrderDual.ofDual j) = 0 := by
          have ht : (truncGT 0 f).coeff (OrderDual.ofDual j) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_order hj
          rwa [coeff_truncGT, ite_eq_left h0j] at ht
        change (1 + f).coeff (OrderDual.ofDual j) = 0
        rw [hs1, coeff_add, coeff_single_of_ne h0j.ne', hfj, add_zero]
      · change (1 + f).coeff y₀ < 0
        have hfy₀ : f.coeff y₀ = tf.leadingCoeff := by
          rwa [coeff_truncGT, ite_eq_left hy₀_pos] at hy₀_coeff
        rw [hs1, coeff_add, coeff_single_of_ne hy₀_pos.ne', hfy₀, zero_add]
        exact hlc_neg
    exact (h1f_neg.trans (hahnExp_pos f)).le
  · have hshift0 : shiftKruskal f = 0 := by
      rw [← shiftKruskal_truncGT_zero, hzero, shiftKruskal_zero]
    have hexp0 : expExponent f = 0 := by rw [expExponent, hshift0, map_zero]
    rcases eq_or_ne (f.coeff 0) 0 with hf0 | hf0_ne
    · have hf_eq : f = infPart f := by
        have hd := decomp_series f
        rw [hzero, hf0, single_zero_right, zero_add, zero_add] at hd
        exact hd.symm
      rw [hahnExp, hexp0, hf0, Real.exp_zero, ← hs1, one_mul, ← hf_eq]
      exact one_add_le_hahnExpInf (hf_eq ▸ coeff_infPart_eq_zero_of_nonneg f)
    · refine le_of_lt (sub_pos.mp ?_)
      rw [← toLex_lt_toLex_iff, SurrealHahnSeries.toLex_zero, HahnSeries.lt_iff]
      have hf_pos_zero : ∀ {z : _root_.SetTheory.Surreal.{u}}, 0 < z → f.coeff z = 0 := by
        intro z hz
        have ht : (truncGT 0 f).coeff z = 0 := by rw [hzero, coeff_zero]
        rwa [coeff_truncGT, ite_eq_left hz] at ht
      have hexp_eq : hahnExp f = Real.exp (f.coeff 0) • hahnExpInf (infPart f) := by
        rw [hahnExp, hexp0, single_zero_mul_eq_smul]
      refine ⟨(0 : DualSurreal.{u}), fun j hj ↦ ?_, ?_⟩
      · have hj_pos : 0 < OrderDual.ofDual j := hj
        change (0 : ℝ) = (hahnExp f - (1 + f)).coeff (OrderDual.ofDual j)
        rw [hexp_eq, hs1, coeff_sub, coeff_smul,
          hahnExpInf_coeff_pos_eq_zero (coeff_infPart_eq_zero_of_nonneg f) hj_pos,
          mul_zero, coeff_add, coeff_single_of_ne hj_pos.ne', hf_pos_zero hj_pos,
          add_zero, sub_zero]
      · change (0 : ℝ) < (hahnExp f - (1 + f)).coeff 0
        rw [hexp_eq, hs1, coeff_sub, coeff_smul, hahnExpInf_coeff_zero, mul_one,
          coeff_add, coeff_single_same]
        have hlt := Real.add_one_lt_exp hf0_ne
        linarith
  · refine le_of_lt (sub_pos.mp ?_)
    let tf := ofLex (truncGT 0 f).toLex
    have hlc_pos : 0 < tf.leadingCoeff := HahnSeries.leadingCoeff_pos_iff.mpr hpos
    let y₀ := OrderDual.ofDual tf.order
    have hy₀_coeff : (truncGT 0 f).coeff y₀ = tf.leadingCoeff :=
      HahnSeries.leadingCoeff_eq.symm
    have hy₀_pos : 0 < y₀ := by
      by_contra hle
      rw [coeff_truncGT, ite_eq_right hle] at hy₀_coeff
      exact hlc_pos.ne hy₀_coeff
    have hfy₀ : f.coeff y₀ = tf.leadingCoeff := by
      rwa [coeff_truncGT, ite_eq_left hy₀_pos] at hy₀_coeff
    have hf_gt_y₀ : ∀ {z : _root_.SetTheory.Surreal.{u}}, y₀ < z → f.coeff z = 0 := by
      intro z hz
      have ht : (truncGT 0 f).coeff z = 0 := HahnSeries.coeff_eq_zero_of_lt_order hz
      rwa [coeff_truncGT, ite_eq_left (hy₀_pos.trans hz)] at ht
    let k₀ := kruskalIndex ⟨y₀, hy₀_pos⟩
    have hk₀_symm : kruskalIndexOrderIso.{u}.symm k₀ = ⟨y₀, hy₀_pos⟩ := by
      dsimp only [k₀]
      rw [← kruskalIndexOrderIso_apply ⟨y₀, hy₀_pos⟩, OrderIso.symm_apply_apply]
    have hsk_lt : single k₀ (tf.leadingCoeff / 2) < shiftKruskal f := by
      rw [← toLex_lt_toLex_iff, HahnSeries.lt_iff]
      refine ⟨OrderDual.toDual k₀, fun j hj ↦ ?_, ?_⟩
      · have hj_gt : k₀ < OrderDual.ofDual j := hj
        change (single k₀ (tf.leadingCoeff / 2)).coeff (OrderDual.ofDual j) =
          (shiftKruskal f).coeff (OrderDual.ofDual j)
        rw [coeff_single_of_ne hj_gt.ne', coeff_shiftKruskal]
        have hsymm_lt : (⟨y₀, hy₀_pos⟩ : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) <
            kruskalIndexOrderIso.{u}.symm (OrderDual.ofDual j) := by
          rw [← hk₀_symm]
          exact kruskalIndexOrderIso.{u}.symm.strictMono hj_gt
        exact (hf_gt_y₀ hsymm_lt).symm
      · change (single k₀ (tf.leadingCoeff / 2)).coeff k₀ < (shiftKruskal f).coeff k₀
        rw [coeff_single_same, coeff_shiftKruskal, hk₀_symm, hfy₀]
        linarith
    have hexp_gt_mon : ofReal.{u} (tf.leadingCoeff / 2) *
        _root_.SetTheory.Surreal.omegaMap k₀ < expExponent f := by
      rw [expExponent, normalFormRingEquiv_apply]
      have hm := evalSurreal_strictMono hsk_lt
      rwa [evalSurreal_single] at hm
    have hy₀_lt_exp : y₀ < expExponent f := by
      obtain ⟨m, _, _, hm_le⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal ⟨y₀, hy₀_pos⟩
      have hy₀_le : y₀ ≤ ofReal.{u} (m : ℝ) *
          _root_.SetTheory.Surreal.omegaMap (omegaVal ⟨y₀, hy₀_pos⟩) := by
        have hm1 : (y₀ * _root_.SetTheory.Surreal.omegaMap (-omegaVal ⟨y₀, hy₀_pos⟩)) *
            _root_.SetTheory.Surreal.omegaMap (omegaVal ⟨y₀, hy₀_pos⟩) ≤
            (m : _root_.SetTheory.Surreal.{u}) *
              _root_.SetTheory.Surreal.omegaMap (omegaVal ⟨y₀, hy₀_pos⟩) := by
          rw [← sub_nonneg, ← sub_mul]
          exact mul_nonneg (sub_nonneg.mpr hm_le)
            (_root_.SetTheory.Surreal.omegaMap_pos _).le
        rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
          _root_.SetTheory.Surreal.omegaMap_zero, mul_one, ← map_natCast ofReal.{u}] at hm1
        exact hm1
      have hdom : ofReal.{u} (m : ℝ) *
          _root_.SetTheory.Surreal.omegaMap (omegaVal ⟨y₀, hy₀_pos⟩) <
          ofReal.{u} (tf.leadingCoeff / 2) * _root_.SetTheory.Surreal.omegaMap k₀ := by
        have hd := ofReal_mul_omegaMap_lt_of_lt
          ((m : ℝ) / (tf.leadingCoeff / 2)) (omegaVal_lt_kruskalIndex ⟨y₀, hy₀_pos⟩)
        have hc2_pos : 0 < ofReal.{u} (tf.leadingCoeff / 2) := by
          simpa using ofReal_strictMono.{u} (half_pos hlc_pos)
        have hm2 : ofReal.{u} (tf.leadingCoeff / 2) *
            (ofReal.{u} ((m : ℝ) / (tf.leadingCoeff / 2)) *
              _root_.SetTheory.Surreal.omegaMap (omegaVal ⟨y₀, hy₀_pos⟩)) <
            ofReal.{u} (tf.leadingCoeff / 2) * _root_.SetTheory.Surreal.omegaMap k₀ := by
          rw [← sub_pos, ← mul_sub]
          exact mul_pos hc2_pos (sub_pos.mpr hd)
        rwa [← mul_assoc, ← map_mul, mul_div_cancel₀ _ (half_pos hlc_pos).ne'] at hm2
      exact (hy₀_le.trans_lt hdom).trans hexp_gt_mon
    obtain ⟨hord_exp, hlc_exp⟩ := hahnExp_order_and_leadingCoeff f
    rw [← toLex_lt_toLex_iff, toLex_zero, HahnSeries.lt_iff]
    refine ⟨OrderDual.toDual (expExponent f), fun j hj ↦ ?_, ?_⟩
    · have hj_gt : expExponent f < OrderDual.ofDual j := hj
      have hexp_j : (hahnExp f).coeff (OrderDual.ofDual j) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (hord_exp ▸ hj)
      have h0j : 0 < OrderDual.ofDual j := (hy₀_pos.trans hy₀_lt_exp).trans hj_gt
      change (0 : ℝ) = (hahnExp f - (1 + f)).coeff (OrderDual.ofDual j)
      rw [hs1, coeff_sub, hexp_j, coeff_add, coeff_single_of_ne h0j.ne',
        hf_gt_y₀ (hy₀_lt_exp.trans hj_gt), add_zero, sub_zero]
    · change (0 : ℝ) < (hahnExp f - (1 + f)).coeff (expExponent f)
      have hexp_at : (hahnExp f).coeff (expExponent f) = Real.exp (f.coeff 0) := by
        change (ofLex (hahnExp f).toLex).coeff (OrderDual.toDual (expExponent f)) = _
        rw [← hord_exp, ← HahnSeries.leadingCoeff_eq, hlc_exp]
      rw [hs1, coeff_sub, hexp_at, coeff_add,
        coeff_single_of_ne (hy₀_pos.trans hy₀_lt_exp).ne', hf_gt_y₀ hy₀_lt_exp,
        add_zero, sub_zero]
      exact Real.exp_pos _

/-- `hahnExp` is strictly monotone on `SurrealHahnSeries.{u}`. -/
theorem hahnExp_strictMono : StrictMono (hahnExp.{u}) := by
  intro f g hfg
  have h1 : (1 : SurrealHahnSeries.{u}) < hahnExp (g - f) :=
    (lt_add_of_pos_right 1 (sub_pos.mpr hfg)).trans_le (one_add_le_hahnExp (g - f))
  have hmul : hahnExp f * 1 < hahnExp f * hahnExp (g - f) := by
    rw [← sub_pos, ← mul_sub]
    exact mul_pos (hahnExp_pos f) (sub_pos.mpr h1)
  rwa [mul_one, ← hahnExp_add, add_sub_cancel] at hmul

/-! ### 3. Transport to `SetTheory.Surreal.{u}` and Explicit `ω`-Tower Evaluations -/

private theorem normalFormRingEquiv_one :
    normalFormRingEquiv.{u} 1 = 1 := by
  rw [normalFormRingEquiv_apply, ← single_zero_one, evalSurreal_single, map_one,
    _root_.SetTheory.Surreal.omegaMap_zero, mul_one]

/-- The Kruskal–Gonshor ordered exponential field structure on `SetTheory.Surreal.{u}`, obtained
by transporting `(hahnExp, hahnLog)` across Conway's Normal Form isomorphism. -/
@[instance_reducible]
noncomputable def kruskalGonshorOrderedExpField :
    _root_.SetTheory.OrderedExpField _root_.SetTheory.Surreal.{u} where
  exp x := normalFormRingEquiv.{u} (hahnExp (normalFormRingEquiv.{u}.symm x))
  log x := normalFormRingEquiv.{u} (hahnLog (normalFormRingEquiv.{u}.symm x))
  exp_zero := by
    rw [map_zero, hahnExp_zero, normalFormRingEquiv_one]
  exp_add x y := by
    rw [map_add, hahnExp_add, map_mul]
  exp_strictMono x y hxy := by
    dsimp only
    rw [normalFormRingEquiv_apply, normalFormRingEquiv_apply,
      ← normalFormOrderIso_symm_apply, ← normalFormOrderIso_symm_apply]
    exact evalSurreal_strictMono (hahnExp_strictMono (normalFormOrderIso.{u}.symm.strictMono hxy))
  log_exp x := by
    rw [RingEquiv.symm_apply_apply, hahnLog_hahnExp, RingEquiv.apply_symm_apply]
  exp_log {x} hx := by
    have h0 : normalFormOrderIso.{u}.symm 0 = 0 := by
      rw [normalFormOrderIso_symm_apply, map_zero]
    have hw : 0 < normalFormRingEquiv.{u}.symm x := by
      rw [← normalFormOrderIso_symm_apply, ← h0]
      exact normalFormOrderIso.{u}.symm.strictMono hx
    rw [RingEquiv.symm_apply_apply, hahnExp_hahnLog hw, RingEquiv.apply_symm_apply]
  one_add_le_exp x := by
    rw [normalFormRingEquiv_apply]
    have hle := evalSurreal_strictMono.monotone
      (one_add_le_hahnExp (normalFormRingEquiv.{u}.symm x))
    rwa [← normalFormRingEquiv_apply, map_add, normalFormRingEquiv_one,
      RingEquiv.apply_symm_apply] at hle

private theorem kruskalGonshorExp_omegaMap_pos {y : _root_.SetTheory.Surreal.{u}} (hy : 0 < y) :
    (kruskalGonshorOrderedExpField.{u}).exp (_root_.SetTheory.Surreal.omegaMap y) =
      _root_.SetTheory.Surreal.omegaMap
        (_root_.SetTheory.Surreal.omegaMap (kruskalIndex ⟨y, hy⟩)) := by
  have hsymm : normalFormRingEquiv.{u}.symm (_root_.SetTheory.Surreal.omegaMap y) =
      single y 1 := by
    apply normalFormRingEquiv.{u}.injective
    rw [RingEquiv.apply_symm_apply, normalFormRingEquiv_apply, evalSurreal_single,
      map_one, one_mul]
  have hinf0 : infPart (single y 1) = 0 := by
    refine ext_coeff fun z ↦ ?_
    rw [coeff_infPart, coeff_zero]
    split_ifs with hz
    · exact coeff_single_of_ne (hz.trans hy).ne 1
    · rfl
  have hexp_y : expExponent (single y 1) =
      _root_.SetTheory.Surreal.omegaMap (kruskalIndex ⟨y, hy⟩) := by
    rw [expExponent, shiftKruskal_single_pos hy 1, normalFormRingEquiv_apply,
      evalSurreal_single, map_one, one_mul]
  change normalFormRingEquiv.{u}
    (hahnExp (normalFormRingEquiv.{u}.symm (_root_.SetTheory.Surreal.omegaMap y))) = _
  rw [hsymm, hahnExp, hexp_y, coeff_single_of_ne hy.ne 1, Real.exp_zero, hinf0,
    hahnExpInf_zero, mul_one, normalFormRingEquiv_apply, evalSurreal_single, map_one, one_mul]

/-- For every integer `n ≥ 1`, the Kruskal–Gonshor exponential satisfies
`exp (ω^n) = ω^(ω^n)`. -/
theorem kruskalGonshorExp_omegaMap_nat (n : ℕ) (hn : 1 ≤ n) :
    (kruskalGonshorOrderedExpField.{u}).exp
      (_root_.SetTheory.Surreal.omegaMap (n : _root_.SetTheory.Surreal.{u})) =
    _root_.SetTheory.Surreal.omegaMap
      (_root_.SetTheory.Surreal.omegaMap (n : _root_.SetTheory.Surreal.{u})) := by
  rw [kruskalGonshorExp_omegaMap_pos (Nat.cast_pos.mpr (by omega)), kruskalIndex_natCast n hn]

/-- At Conway's `ω = ω^1`, the Kruskal–Gonshor exponential satisfies
`exp (ω^(ω^1)) = ω^(ω^(ω^1))`. -/
theorem kruskalGonshorExp_omegaMap_omega :
    (kruskalGonshorOrderedExpField.{u}).exp
      (_root_.SetTheory.Surreal.omegaMap
        (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u}))) =
    _root_.SetTheory.Surreal.omegaMap
      (_root_.SetTheory.Surreal.omegaMap
        (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u}))) := by
  rw [kruskalGonshorExp_omegaMap_pos (_root_.SetTheory.Surreal.omegaMap_pos 1),
    kruskalIndex_omega]

/-- At Conway's `ω = ω^1`, the Kruskal–Gonshor logarithm satisfies `log (ω^1) = ω^(ω^(-1))`. -/
theorem kruskalGonshorLog_omega :
    (kruskalGonshorOrderedExpField.{u}).log
      (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u})) =
    _root_.SetTheory.Surreal.omegaMap
      (_root_.SetTheory.Surreal.omegaMap (-1 : _root_.SetTheory.Surreal.{u})) := by
  have hexp : (kruskalGonshorOrderedExpField.{u}).exp
      (_root_.SetTheory.Surreal.omegaMap
        (_root_.SetTheory.Surreal.omegaMap (-1 : _root_.SetTheory.Surreal.{u}))) =
      _root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u}) := by
    rw [kruskalGonshorExp_omegaMap_pos (_root_.SetTheory.Surreal.omegaMap_pos (-1)),
      kruskalIndex_omegaInv, _root_.SetTheory.Surreal.omegaMap_zero]
  rw [← hexp]
  exact (kruskalGonshorOrderedExpField.{u}).log_exp _

end PaperLib.SetTheory.Surreal
