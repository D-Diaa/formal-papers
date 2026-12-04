module

public import PaperLib.NumberTheory.Additive.AdditiveBasis.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Nat

/-!
# Sumset Union Decomposition, Modular Density Bounds, and Ferreira's Criterion

This module develops the structural and asymptotic finite-stability theory for additive bases.
All results are proved under standard Lean axioms.

1. **Sumset union decomposition**: `PaperLib.Set.nsmul_union_subset` bounds `m • (A ∪ F)` by
   `m • A ∪ ((m - 1) • A + ⋃ s ∈ Finset.Icc 1 m, s • F)` whenever `0 ∈ A` and `1 ≤ m`.
2. **Modular density upper bounds**: `PaperLib.Set.ncard_inter_Icc_le_sub_mul_div_of_mod_notMem`,
   `PaperLib.Set.ncard_inter_Icc_le_of_notMem_mod`,
   `PaperLib.Set.limsup_ncard_inter_Icc_div_le_of_mod_notMem`, and
   `PaperLib.Set.limsup_ncard_inter_Icc_div_lt_one_of_notMem_mod` bound
   `(B ∩ Set.Icc 1 n).ncard` and the upper asymptotic density of subsets of `ℕ` avoiding residue
   classes modulo `q`.
3. **Ferreira's finite-stability criterion (2018)**:
   `PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one` (and its modular
   corollary `PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_notMem_mod`) proves that
   an additive basis `A` of `ℕ` of order `h ≥ 3` is finitely stable whenever
   `(((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / n → 0` and
   `Filter.limsup (fun n ↦ (((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop < 1`.
4. **Sharpness of both asymptotic hypotheses**:
   - `PaperLib.Set.exists_not_isFinitelyStableAddBasis_of_tendsto_zero_of_limsup_eq_one`
     constructs an order-`3` unstable additive basis `A` (via shifted binary even/odd
     bit-position integers) satisfying `(((3 - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / n → 0` and
     `Filter.limsup (fun n ↦ (((3 - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop = 1`,
     proving that the strict bound `< 1` cannot be relaxed to `≤ 1`.
   - `PaperLib.Set.exists_not_isFinitelyStableAddBasis_of_limsup_lt_one` constructs an order-`3`
     unstable additive basis `B = {1} ∪ {n | n % 3 = 0}` satisfying
     `Filter.limsup (fun n ↦ (((3 - 1) • B ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop < 1`,
     proving that the density-zero hypothesis on `(h - 2) • A` cannot be omitted.

## Main results

- `PaperLib.Set.nsmul_union_subset`: algebraic sumset decomposition of `m • (A ∪ F)`.
- `PaperLib.Set.ncard_inter_Icc_le_sub_mul_div_of_mod_notMem`,
  `PaperLib.Set.ncard_inter_Icc_le_of_notMem_mod`,
  `PaperLib.Set.limsup_ncard_inter_Icc_div_le_of_mod_notMem`,
  `PaperLib.Set.limsup_ncard_inter_Icc_div_lt_one_of_notMem_mod`: modular counting and `limsup`
  bounds.
- `PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one`,
  `PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_notMem_mod`: Ferreira's
  finite-stability criterion (2018) and its modular avoidance corollary.
- `PaperLib.Set.exists_not_isFinitelyStableAddBasis_of_tendsto_zero_of_limsup_eq_one`: sharpness
  showing `< 1` cannot be relaxed to `≤ 1` even when `((h - 2) • A)(n) / n → 0`.
- `PaperLib.Set.exists_not_isFinitelyStableAddBasis_of_limsup_lt_one`: sharpness showing the
  density-zero hypothesis on `(h - 2) • A` cannot be omitted even when
  `limsup ((h - 1) • A)(n) / n < 1`.

## References

- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, `doi:10.1007/978-1-4757-3845-2`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
- L. A. Ferreira, *Finitely Stable Additive Bases*, Bull. Aust. Math. Soc. **97** (2018), no. 3,
  360–362, `doi:10.1017/s0004972717001204`.
- A. Stöhr, *Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe. I*, J. Reine
  Angew. Math. **194** (1955), 40–65, `doi:10.1515/crll.1955.194.40`.

## Tags

additive basis, finite stability, asymptotic density, sumset, Ferreira's criterion
-/

public section

namespace PaperLib.Set

open scoped Pointwise

/-! ### 1. Algebraic Sumset Union Decomposition -/

section SumsetUnion

private lemma finite_nsmul {M : Type*} [AddMonoid M] {F : Set M} (hF : F.Finite) :
    ∀ s : ℕ, (s • F).Finite
  | 0 => by simp
  | s + 1 => by
    rw [succ_nsmul]
    exact (finite_nsmul hF s).add hF

/-- Sumset union decomposition for `0 ∈ A` and `1 ≤ m` in an additive commutative monoid:
every element of `m • (A ∪ F)` lies either in `m • A` or in
`(m - 1) • A + ⋃ s ∈ Finset.Icc 1 m, s • F`. -/
theorem nsmul_union_subset {M : Type*} [AddCommMonoid M] {A F : Set M} (h0 : 0 ∈ A)
    {m : ℕ} (hm : 1 ≤ m) :
    m • (A ∪ F) ⊆ m • A ∪ ((m - 1) • A + (⋃ s ∈ Finset.Icc 1 m, s • F)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [one_nsmul, Nat.sub_self, zero_nsmul, zero_add]
    intro x hx
    rcases hx with hxA | hxF
    · exact Or.inl hxA
    · refine Or.inr (Set.mem_biUnion (Finset.left_mem_Icc.mpr le_rfl) ?_)
      simpa [one_nsmul] using hxF
  | succ m hm ih =>
    rw [succ_nsmul]
    refine (Set.add_subset_add ih Set.Subset.rfl).trans ?_
    intro x hx
    rw [Set.mem_add] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have hsub_Icc : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ m)
    rcases hy with hyA | hyU <;> rcases hz with hzA | hzF
    · left
      rw [succ_nsmul]
      exact Set.add_mem_add hyA hzA
    · right
      simp only [Nat.add_sub_cancel]
      refine Set.add_mem_add hyA (Set.mem_biUnion (x := 1) ?_ ?_)
      · exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 m⟩
      · simpa [one_nsmul] using hzF
    · right
      simp only [Nat.add_sub_cancel]
      rw [Set.mem_add] at hyU
      obtain ⟨a', ha', u, hu, rfl⟩ := hyU
      have ha'z : a' + z ∈ m • A := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        rw [hm_eq, succ_nsmul]
        exact Set.add_mem_add ha' hzA
      have hu' : u ∈ ⋃ s ∈ Finset.Icc 1 (m + 1), s • F := by
        rw [Set.mem_iUnion₂] at hu ⊢
        obtain ⟨s, hs, hsu⟩ := hu
        exact ⟨s, hsub_Icc hs, hsu⟩
      rw [add_right_comm]
      exact Set.add_mem_add ha'z hu'
    · right
      simp only [Nat.add_sub_cancel]
      rw [Set.mem_add] at hyU
      obtain ⟨a', ha', u, hu, rfl⟩ := hyU
      have ha'm : a' ∈ m • A :=
        nsmul_subset_nsmul_of_zero_mem h0 (Nat.sub_le m 1) ha'
      rw [Set.mem_iUnion₂] at hu
      obtain ⟨s, hs, hsu⟩ := hu
      have hsm : s ∈ Finset.Icc 1 m := hs
      have hs1 : s + 1 ∈ Finset.Icc 1 (m + 1) := by
        rw [Finset.mem_Icc] at hsm ⊢
        omega
      have huz : u + z ∈ ⋃ t ∈ Finset.Icc 1 (m + 1), t • F := by
        refine Set.mem_biUnion hs1 ?_
        rw [succ_nsmul]
        exact Set.add_mem_add hsu hzF
      rw [add_assoc]
      exact Set.add_mem_add ha'm huz

end SumsetUnion

/-! ### 2. Modular Density Upper Bounds -/

section ModularDensity

private lemma ncard_inter_Icc_eq_card_filter (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    (A ∩ Set.Icc 1 n).ncard = ((Finset.Icc 1 n).filter (· ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma ncard_inter_Icc_le_self (A : Set ℕ) (n : ℕ) :
    (A ∩ Set.Icc 1 n).ncard ≤ n := by
  calc
    (A ∩ Set.Icc 1 n).ncard ≤ (Set.Icc 1 n).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 n)
    _ = n := by rw [Set.ncard_Icc_nat]; omega

private lemma card_filter_Icc_mod_eq {q m r : ℕ} (hq : 0 < q) (hr : r < q) :
    ((Finset.Icc 1 (q * m)).filter (fun x ↦ x % q = r)).card = m := by
  have hcard : (Finset.range m).card =
      ((Finset.Icc 1 (q * m)).filter (fun x ↦ x % q = r)).card := by
    refine Finset.card_bij (fun t _ ↦ if r = 0 then (t + 1) * q else t * q + r) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      simp only [Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hr0
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.mul_pos (Nat.succ_pos t) hq
        · exact (Nat.mul_le_mul_right q ht).trans_eq (Nat.mul_comm m q)
        · simp [hr0]
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          omega
        · exact le_of_lt <| calc
            t * q + r < t * q + q := Nat.add_lt_add_left hr (t * q)
            _ = (t + 1) * q := by ring
            _ ≤ m * q := Nat.mul_le_mul_right q ht
            _ = q * m := Nat.mul_comm m q
        · rw [Nat.mul_comm t q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · intro t₁ _ t₂ _ heq
      split_ifs at heq with hr0
      · exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hq heq)
      · have hmul : t₁ * q = t₂ * q := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_right hq hmul
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hxm⟩, hmod⟩
      split_ifs with hr0
      · have hmod0 : x % q = 0 := hmod.trans hr0
        have hdvd : q ∣ x := Nat.dvd_of_mod_eq_zero hmod0
        have hdiv_pos : 0 < x / q := by
          by_contra h0
          have hdiv0 : x / q = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
          have hx0 : x = 0 := by
            calc
              x = q * (x / q) := (Nat.mul_div_cancel' hdvd).symm
              _ = 0 := by rw [hdiv0, mul_zero]
          omega
        have hdiv_le : x / q ≤ m := by
          refine Nat.le_of_mul_le_mul_left ?_ hq
          simpa [Nat.mul_div_cancel' hdvd] using hxm
        refine ⟨x / q - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hdiv_pos, Nat.mul_comm]
        exact Nat.mul_div_cancel' hdvd
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hx_decomp : q * (x / q) + r = x := by
          rw [← hmod]
          exact Nat.div_add_mod x q
        have hdiv_lt : x / q < m :=
          Nat.lt_of_mul_lt_mul_left (by omega : q * (x / q) < q * m)
        refine ⟨x / q, Finset.mem_range.mpr hdiv_lt, ?_⟩
        rw [Nat.mul_comm, hx_decomp]
  rw [← hcard, Finset.card_range]

/-- If `B : Set ℕ` avoids every residue class in `R` modulo `q > 0` (where `∀ r ∈ R, r < q`),
then `(B ∩ Set.Icc 1 n).ncard ≤ n - R.card * (n / q)` for every `n : ℕ`. -/
theorem ncard_inter_Icc_le_sub_mul_div_of_mod_notMem {B : Set ℕ} {q : ℕ} (hq : 0 < q)
    {R : Finset ℕ} (hRq : ∀ r ∈ R, r < q) (havoid : ∀ b ∈ B, b % q ∉ R) (n : ℕ) :
    (B ∩ Set.Icc 1 n).ncard ≤ n - R.card * (n / q) := by
  classical
  let Bfin : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ B)
  let Afin : Finset ℕ := (Finset.Icc 1 (q * (n / q))).filter (fun x ↦ x % q ∈ R)
  have hB_card : (B ∩ Set.Icc 1 n).ncard = Bfin.card := ncard_inter_Icc_eq_card_filter B n
  have hB_sub : Bfin ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hA_sub : Afin ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Afin, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    exact ⟨hx.1.1, hx.1.2.trans (Nat.mul_div_le n q)⟩
  have hdisj : Disjoint Bfin Afin := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    simp only [Bfin, Finset.mem_filter] at hxB
    simp only [Afin, Finset.mem_filter] at hxA
    exact havoid x hxB.2 hxA.2
  have hAfin_eq :
      Afin = R.biUnion (fun r ↦ (Finset.Icc 1 (q * (n / q))).filter (fun x ↦ x % q = r)) := by
    ext x
    simp only [Afin, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hmod⟩
      exact ⟨x % q, hmod, hx, rfl⟩
    · rintro ⟨r, hrR, hx, rfl⟩
      exact ⟨hx, hrR⟩
  have hA_card : Afin.card = R.card * (n / q) := by
    rw [hAfin_eq, Finset.card_biUnion]
    · calc
        ∑ r ∈ R, ((Finset.Icc 1 (q * (n / q))).filter (fun x ↦ x % q = r)).card
          = ∑ _r ∈ R, (n / q) := by
            refine Finset.sum_congr rfl fun r hrR ↦ card_filter_Icc_mod_eq hq (hRq r hrR)
        _ = R.card * (n / q) := by simp
    · intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hcard_sum : Bfin.card + Afin.card ≤ n := by
    calc
      Bfin.card + Afin.card = (Bfin ∪ Afin).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.union_subset hB_sub hA_sub)
      _ = n := by simp
  rw [hB_card]
  rw [hA_card] at hcard_sum
  omega

/-- Single-residue modular counting upper bound: if `B : Set ℕ` avoids `r < q` modulo `q > 0`,
then `(B ∩ Set.Icc 1 n).ncard ≤ n - n / q`. -/
theorem ncard_inter_Icc_le_of_notMem_mod {B : Set ℕ} {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (havoid : ∀ b ∈ B, b % q ≠ r) (n : ℕ) :
    (B ∩ Set.Icc 1 n).ncard ≤ n - n / q := by
  simpa using ncard_inter_Icc_le_sub_mul_div_of_mod_notMem hq (R := {r})
    (fun s hs ↦ by simpa using (Finset.mem_singleton.mp hs) ▸ hr)
    (fun b hb hmem ↦ havoid b hb (Finset.mem_singleton.mp hmem)) n

private lemma ncard_inter_Icc_div_isCoboundedUnder (B : Set ℕ) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) :=
  Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
    (Filter.Frequently.of_forall fun _ ↦ by positivity)

private lemma ncard_inter_Icc_div_isBoundedUnder (B : Set ℕ) :
    Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) := by
  refine ⟨1, ?_⟩
  rw [Filter.eventually_map]
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast ncard_inter_Icc_le_self B n

/-- If `B : Set ℕ` avoids `R.card` residue classes modulo `q > 0`, then its upper asymptotic
density is at most `1 - (R.card : ℝ) / q`. -/
theorem limsup_ncard_inter_Icc_div_le_of_mod_notMem {B : Set ℕ} {q : ℕ} (hq : 0 < q)
    {R : Finset ℕ} (hRq : ∀ r ∈ R, r < q) (havoid : ∀ b ∈ B, b % q ∉ R) :
    Filter.limsup (fun n : ℕ ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) Filter.atTop ≤
      1 - (R.card : ℝ) / (q : ℝ) := by
  rw [Filter.limsup_le_iff (ncard_inter_Icc_div_isCoboundedUnder B)
    (ncard_inter_Icc_div_isBoundedUnder B)]
  intro y hy
  set ε : ℝ := y - (1 - (R.card : ℝ) / (q : ℝ))
  have hε : 0 < ε := sub_pos.mpr hy
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (R.card : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (R.card : ℝ)
  have hR_le_q : R.card ≤ q := by
    calc
      R.card ≤ (Finset.range q).card :=
        Finset.card_le_card fun r hr ↦ Finset.mem_range.mpr (hRq r hr)
      _ = q := Finset.card_range q
  filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n hn1 hnε
  have hnat : (B ∩ Set.Icc 1 n).ncard ≤ n - R.card * (n / q) :=
    ncard_inter_Icc_le_sub_mul_div_of_mod_notMem hq hRq havoid n
  have hmul_le : R.card * (n / q) ≤ n :=
    (Nat.mul_le_mul_right (n / q) hR_le_q).trans (Nat.mul_div_le n q)
  have hcast : ((B ∩ Set.Icc 1 n).ncard : ℝ) ≤ (n : ℝ) - (R.card : ℝ) * ((n / q : ℕ) : ℝ) := by
    have h1 : ((B ∩ Set.Icc 1 n).ncard : ℝ) ≤ ((n - R.card * (n / q) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hmul_le, Nat.cast_mul] at h1
  have hdiv_gt : (n : ℝ) / (q : ℝ) - 1 < ((n / q : ℕ) : ℝ) := by
    have hlt_nat : n < q * (n / q + 1) := by
      have hrem := Nat.div_add_mod n q
      have hmod_lt : n % q < q := Nat.mod_lt n hq
      nlinarith
    have hlt_real : (n : ℝ) < (q : ℝ) * (((n / q : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_pos]
    linarith
  have hR_nonneg : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  have hmul_div : (R.card : ℝ) * ((n : ℝ) / (q : ℝ) - 1) ≤
      (R.card : ℝ) * ((n / q : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hdiv_gt.le hR_nonneg
  have hmul_eq : (R.card : ℝ) * ((n : ℝ) / (q : ℝ)) = ((R.card : ℝ) / (q : ℝ)) * (n : ℝ) := by
    ring
  have hlin : ((B ∩ Set.Icc 1 n).ncard : ℝ) ≤
      (1 - (R.card : ℝ) / (q : ℝ)) * (n : ℝ) + (R.card : ℝ) := by
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdiv_le : ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) ≤
      1 - (R.card : ℝ) / (q : ℝ) + (R.card : ℝ) / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    calc
      ((B ∩ Set.Icc 1 n).ncard : ℝ) ≤
          (1 - (R.card : ℝ) / (q : ℝ)) * (n : ℝ) + (R.card : ℝ) := hlin
      _ = (1 - (R.card : ℝ) / (q : ℝ) + (R.card : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp [hn_pos.ne']
  linarith

/-- If `B : Set ℕ` avoids at least one residue class `r < q` modulo `q > 0`, then
`Filter.limsup (fun n ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop < 1`. -/
theorem limsup_ncard_inter_Icc_div_lt_one_of_notMem_mod {B : Set ℕ} {q r : ℕ} (hq : 0 < q)
    (hr : r < q) (havoid : ∀ b ∈ B, b % q ≠ r) :
    Filter.limsup (fun n : ℕ ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) Filter.atTop < 1 := by
  have hle := limsup_ncard_inter_Icc_div_le_of_mod_notMem hq (R := {r})
    (fun s hs ↦ by simpa using (Finset.mem_singleton.mp hs) ▸ hr)
    (fun b hb hmem ↦ havoid b hb (Finset.mem_singleton.mp hmem))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hinv_pos : (0 : ℝ) < 1 / (q : ℝ) := one_div_pos.mpr hq_pos
  simp only [Finset.card_singleton, Nat.cast_one] at hle
  linarith

end ModularDensity

/-! ### 3. Ferreira's Finite-Stability Criterion (2018) -/

section FerreiraCriterion

/-- **Ferreira's finite-stability criterion (2018)**: an additive basis `A : Set ℕ` of order
`h ≥ 3` is finitely stable whenever `(((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / n → 0` and
`Filter.limsup (fun n ↦ (((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop < 1`. -/
theorem IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one
    {A : Set ℕ} (hA : IsAddBasis A) {h : ℕ} (ho : addBasisOrder A = h) (hh : 3 ≤ h)
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0))
    (hsup : Filter.limsup
      (fun n : ℕ ↦ ((((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
      Filter.atTop < 1) :
    IsFinitelyStableAddBasis A := by
  classical
  rw [isFinitelyStableAddBasis_iff]
  refine ⟨hA, fun F hF ↦ ?_⟩
  by_contra hne
  have hle : addBasisOrder (A ∪ F) ≤ addBasisOrder A :=
    addBasisOrder_le_of_subset Set.subset_union_left hA
  have hk_le : addBasisOrder (A ∪ F) ≤ h - 1 := by omega
  have h0A : 0 ∈ A := zero_mem_of_isAddBasis hA
  have h0AF : 0 ∈ A ∪ F := Set.mem_union_left F h0A
  have huniv : (h - 1) • (A ∪ F) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← addBasisOrder_nsmul_eq_univ (hA.mono Set.subset_union_left)]
    exact nsmul_subset_nsmul_of_zero_mem h0AF hk_le
  let U : Set ℕ := ⋃ s ∈ Finset.Icc 1 (h - 1), s • F
  have hU_fin : U.Finite :=
    (Finset.Icc 1 (h - 1)).finite_toSet.biUnion fun s _ ↦ finite_nsmul hF s
  let Ufin : Finset ℕ := hU_fin.toFinset
  have hU_coe : (Ufin : Set ℕ) = U := hU_fin.coe_toFinset
  have hcover : (Set.univ : Set ℕ) ⊆ (h - 1) • A ∪ ((h - 2) • A + U) := by
    have hsub := nsmul_union_subset h0A (F := F) (m := h - 1) (by omega)
    rw [huniv, show h - 1 - 1 = h - 2 by omega] at hsub
    exact hsub
  have hcount : ∀ n : ℕ, n ≤ ((h - 1) • A ∩ Set.Icc 1 n).ncard +
      Ufin.card * (((h - 2) • A ∩ Set.Icc 1 n).ncard + 1) := by
    intro n
    have hIcc_card : n = ((Set.univ : Set ℕ) ∩ Set.Icc 1 n).ncard := by
      rw [Set.univ_inter, Set.ncard_Icc_nat]
      omega
    have hfin_rhs : (((h - 1) • A ∪ ((h - 2) • A + U)) ∩ Set.Icc 1 n).Finite :=
      (Set.finite_Icc 1 n).subset Set.inter_subset_right
    calc
      n = ((Set.univ : Set ℕ) ∩ Set.Icc 1 n).ncard := hIcc_card
      _ ≤ (((h - 1) • A ∪ ((h - 2) • A + U)) ∩ Set.Icc 1 n).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Icc 1 n) hcover) hfin_rhs
      _ ≤ ((h - 1) • A ∩ Set.Icc 1 n).ncard + (((h - 2) • A + U) ∩ Set.Icc 1 n).ncard := by
        rw [Set.union_inter_distrib_right]
        exact Set.ncard_union_le _ _
      _ = ((h - 1) • A ∩ Set.Icc 1 n).ncard +
          (((h - 2) • A + (Ufin : Set ℕ)) ∩ Set.Icc 1 n).ncard := by
        rw [hU_coe]
      _ ≤ ((h - 1) • A ∩ Set.Icc 1 n).ncard +
          Ufin.card * (((h - 2) • A ∩ Set.Icc 1 n).ncard + 1) :=
        Nat.add_le_add_left (ncard_add_finset_inter_Icc_le ((h - 2) • A) Ufin n) _
  let f : ℕ → ℝ := fun n ↦ ((((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ))
  let g : ℕ → ℝ := fun n ↦
    (Ufin.card : ℝ) * (((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) + 1 / (n : ℝ))
  let r : ℝ := (1 + Filter.limsup f Filter.atTop) / 2
  have hr_gt : Filter.limsup f Filter.atTop < r := by
    dsimp only [r]
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    linarith
  have hlt : ∀ᶠ n in Filter.atTop, f n < r :=
    Filter.eventually_lt_of_limsup_lt hr_gt (ncard_inter_Icc_div_isBoundedUnder ((h - 1) • A))
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ ((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) + 1 / (n : ℝ))
        Filter.atTop (nhds (0 + 0)) := hlim.add tendsto_one_div_atTop_nhds_zero_nat
    simpa [g] using h0.const_mul (Ufin.card : ℝ)
  have hg_lt : ∀ᶠ n in Filter.atTop, g n < 1 - r :=
    hg_lim.eventually (gt_mem_nhds (sub_pos.mpr hr_lt))
  obtain ⟨n, hn1, hfn, hgn⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlt.and hg_lt)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbound : 1 ≤ f n + g n := by
    have hreal : (n : ℝ) ≤ (((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) +
        (Ufin.card : ℝ) * ((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) + 1) := by
      exact_mod_cast hcount n
    rw [← div_le_div_iff_of_pos_right hn_pos] at hreal
    rw [div_self hn_pos.ne'] at hreal
    calc
      1 ≤ ((((h - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) +
          (Ufin.card : ℝ) * ((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) + 1)) / (n : ℝ) := hreal
      _ = f n + g n := by
        dsimp only [f, g]
        field_simp [hn_pos.ne']
  linarith

/-- Modular corollary of Ferreira's finite-stability criterion: if `A : Set ℕ` is an additive
basis of order `h ≥ 3`, `(((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / n → 0`, and `(h - 1) • A`
avoids a residue class `r < q` modulo `q > 0`, then `A` is finitely stable. -/
theorem IsFinitelyStableAddBasis.of_tendsto_zero_of_notMem_mod
    {A : Set ℕ} (hA : IsAddBasis A) {h : ℕ} (ho : addBasisOrder A = h) (hh : 3 ≤ h)
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((((h - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0))
    {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (havoid : ∀ b ∈ (h - 1) • A, b % q ≠ r) :
    IsFinitelyStableAddBasis A :=
  IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one hA ho hh hlim
    (limsup_ncard_inter_Icc_div_lt_one_of_notMem_mod hq hr havoid)

end FerreiraCriterion

/-! ### 4. Sharpness of Both Asymptotic Hypotheses -/

section Sharpness

private def evenBitNat : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * evenBitNat ((n + 1) / 2) + (n + 1) % 2
termination_by n => n

private lemma evenBitNat_zero : evenBitNat 0 = 0 := by
  rw [evenBitNat]

private lemma evenBitNat_one : evenBitNat 1 = 1 := by
  rw [evenBitNat]
  simp [evenBitNat_zero]

private lemma evenBitNat_two_mul_add (m r : ℕ) (hr : r ≤ 1) :
    evenBitNat (2 * m + r) = 4 * evenBitNat m + r := by
  cases m with
  | zero =>
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl <;> simp [evenBitNat_zero, evenBitNat_one]
  | succ m =>
    have hpos : 0 < 2 * (m + 1) + r := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, evenBitNat]
    have hdiv : (k + 1) / 2 = m + 1 := by omega
    have hmod : (k + 1) % 2 = r := by omega
    rw [hdiv, hmod]

private lemma exists_evenBitNat_add_two_mul (n : ℕ) :
    ∃ a b : ℕ, evenBitNat a + 2 * evenBitNat b = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, by simp [evenBitNat_zero]⟩
    · have hlt : n / 4 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨a', b', hab⟩ := ih (n / 4) hlt
      set r₀ : ℕ := n % 2
      set r₁ : ℕ := (n / 2) % 2
      have hr₀ : r₀ ≤ 1 := by omega
      have hr₁ : r₁ ≤ 1 := by omega
      refine ⟨2 * a' + r₀, 2 * b' + r₁, ?_⟩
      rw [evenBitNat_two_mul_add a' r₀ hr₀, evenBitNat_two_mul_add b' r₁ hr₁]
      omega

private lemma sq_add_two_mul_le_three_mul_evenBitNat (n : ℕ) :
    n ^ 2 + 2 * n ≤ 3 * evenBitNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [evenBitNat_zero]
    · have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hih := ih (n / 2) hlt
      have heq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hmod : n % 2 ≤ 1 := by omega
      have hbit : evenBitNat n = 4 * evenBitNat (n / 2) + n % 2 := by
        conv_lhs => rw [heq]
        exact evenBitNat_two_mul_add (n / 2) (n % 2) hmod
      have hmod_cases : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod_cases with hr | hr <;> nlinarith

private def thinUnstableBasis : Set ℕ :=
  {0, 1} ∪ Set.range (fun k ↦ evenBitNat k + 4) ∪ Set.range (fun k ↦ 2 * evenBitNat k + 4)

private lemma mem_thinUnstableBasis_cases {x : ℕ} (hx : x ∈ thinUnstableBasis) :
    x = 0 ∨ x = 1 ∨ 4 ≤ x := by
  rcases hx with (hx01 | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx01
    rcases hx01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Nat.le_add_left 4 _))
  · exact Or.inr (Or.inr (Nat.le_add_left 4 _))

private lemma two_nsmul_thinUnstableBasis :
    2 • thinUnstableBasis = (Set.univ \ {3} : Set ℕ) := by
  have h0 : 0 ∈ thinUnstableBasis := Or.inl (Or.inl (Set.mem_insert 0 _))
  have h1 : 1 ∈ thinUnstableBasis :=
    Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))
  have h4 : 4 ∈ thinUnstableBasis := Or.inl (Or.inr ⟨0, by simp [evenBitNat_zero]⟩)
  have h6 : 6 ∈ thinUnstableBasis := Or.inr ⟨1, by simp [evenBitNat_one]⟩
  ext x
  simp only [two_nsmul, Set.mem_add, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ h3
    have ha' := mem_thinUnstableBasis_cases ha
    have hb' := mem_thinUnstableBasis_cases hb
    omega
  · intro hx3
    rcases le_or_gt 8 x with hx8 | hx8
    · obtain ⟨a, b, hab⟩ := exists_evenBitNat_add_two_mul (x - 8)
      refine ⟨evenBitNat a + 4, Or.inl (Or.inr ⟨a, rfl⟩),
        2 * evenBitNat b + 4, Or.inr ⟨b, rfl⟩, by omega⟩
    · have hsmall : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, h0, 0, h0, rfl⟩
      · exact ⟨0, h0, 1, h1, rfl⟩
      · exact ⟨1, h1, 1, h1, rfl⟩
      · exact ⟨0, h0, 4, h4, rfl⟩
      · exact ⟨1, h1, 4, h4, rfl⟩
      · exact ⟨0, h0, 6, h6, rfl⟩
      · exact ⟨1, h1, 6, h6, rfl⟩

private lemma three_nsmul_thinUnstableBasis : 3 • thinUnstableBasis = Set.univ := by
  have h0 : 0 ∈ thinUnstableBasis := Or.inl (Or.inl (Set.mem_insert 0 _))
  have h1 : 1 ∈ thinUnstableBasis :=
    Or.inl (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, Set.mem_add]
  by_cases hx3 : x = 3
  · subst hx3
    refine ⟨2, ?_, 1, h1, rfl⟩
    rw [two_nsmul_thinUnstableBasis]
    simp
  · refine ⟨x, ?_, 0, h0, add_zero x⟩
    rw [two_nsmul_thinUnstableBasis]
    simp [hx3]

private lemma addBasisOrder_thinUnstableBasis : addBasisOrder thinUnstableBasis = 3 := by
  rw [addBasisOrder_eq_iff (by omega)]
  refine ⟨three_nsmul_thinUnstableBasis, fun k hk hkuniv ↦ ?_⟩
  by_contra hlt
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · rw [one_nsmul] at hkuniv
    have h2 : (2 : ℕ) ∈ thinUnstableBasis := by rw [hkuniv]; trivial
    have hcases := mem_thinUnstableBasis_cases h2
    omega
  · have h3 : (3 : ℕ) ∈ 2 • thinUnstableBasis := by rw [hkuniv]; trivial
    rw [two_nsmul_thinUnstableBasis] at h3
    simp at h3

private lemma ncard_thinUnstableBasis_inter_Icc_le (n : ℕ) :
    (thinUnstableBasis ∩ Set.Icc 1 n).ncard ≤ 2 * Nat.sqrt (3 * n) + 3 := by
  let S : Set ℕ := Set.Icc 0 (Nat.sqrt (3 * n))
  have hS_fin : S.Finite := Set.finite_Icc 0 (Nat.sqrt (3 * n))
  have hS_card : S.ncard = Nat.sqrt (3 * n) + 1 := by
    rw [Set.ncard_Icc_nat]
    omega
  let E : Set ℕ := (fun k ↦ evenBitNat k + 4) '' S
  let O : Set ℕ := (fun k ↦ 2 * evenBitNat k + 4) '' S
  have hE_fin : E.Finite := hS_fin.image _
  have hO_fin : O.Finite := hS_fin.image _
  have hsub : thinUnstableBasis ∩ Set.Icc 1 n ⊆ ({1} ∪ E) ∪ O := by
    rintro y ⟨hy, hy1, hyn⟩
    rcases hy with (hy01 | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy01
      rcases hy01 with rfl | rfl
      · omega
      · exact Or.inl (Or.inl rfl)
    · refine Or.inl (Or.inr ⟨k, ⟨Nat.zero_le k, ?_⟩, rfl⟩)
      rw [Nat.le_sqrt]
      have hsq := sq_add_two_mul_le_three_mul_evenBitNat k
      nlinarith
    · refine Or.inr ⟨k, ⟨Nat.zero_le k, ?_⟩, rfl⟩
      rw [Nat.le_sqrt]
      have hsq := sq_add_two_mul_le_three_mul_evenBitNat k
      nlinarith
  have hfin_rhs : (({1} ∪ E) ∪ O : Set ℕ).Finite :=
    ((Set.finite_singleton 1).union hE_fin).union hO_fin
  have h1 : (thinUnstableBasis ∩ Set.Icc 1 n).ncard ≤ (({1} ∪ E) ∪ O : Set ℕ).ncard :=
    Set.ncard_le_ncard hsub hfin_rhs
  have h2 : (({1} ∪ E) ∪ O : Set ℕ).ncard ≤ ({1} ∪ E : Set ℕ).ncard + O.ncard :=
    Set.ncard_union_le _ _
  have h3 : ({1} ∪ E : Set ℕ).ncard ≤ ({1} : Set ℕ).ncard + E.ncard :=
    Set.ncard_union_le _ _
  have h4 : E.ncard ≤ S.ncard := Set.ncard_image_le hS_fin
  have h5 : O.ncard ≤ S.ncard := Set.ncard_image_le hS_fin
  have h6 : ({1} : Set ℕ).ncard = 1 := Set.ncard_singleton 1
  omega

private lemma tendsto_ncard_inter_Icc_div_thinUnstableBasis :
    Filter.Tendsto
      (fun n : ℕ ↦ ((((3 - 2) • thinUnstableBasis ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : (3 - 2) • thinUnstableBasis = thinUnstableBasis := one_nsmul thinUnstableBasis
  rw [h1, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (48 / ε ^ 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (6 / ε)
  refine ⟨max M₁ M₂ + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : 48 / ε ^ 2 < (n : ℝ) := hM₁.trans (Nat.cast_lt.mpr (by omega))
  have hn_gt2 : 6 / ε < (n : ℝ) := hM₂.trans (Nat.cast_lt.mpr (by omega))
  have hε2 : 0 < ε ^ 2 := by positivity
  have h48 : 48 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hn_gt1
  have h3_lt : 3 < (n : ℝ) * (ε / 2) := by
    have h6 : 6 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt2
    linarith
  have hsqrt_sq_nat : Nat.sqrt (3 * n) * Nat.sqrt (3 * n) ≤ 3 * n := Nat.sqrt_le (3 * n)
  have hsqrt_sq : (Nat.sqrt (3 * n) : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by
    have hcast : ((Nat.sqrt (3 * n) * Nat.sqrt (3 * n) : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
      exact_mod_cast hsqrt_sq_nat
    push_cast at hcast
    nlinarith
  have h2sqrt_sq : (2 * (Nat.sqrt (3 * n) : ℝ)) ^ 2 < ((n : ℝ) * (ε / 2)) ^ 2 := by
    nlinarith
  have h2sqrt_lt : 2 * (Nat.sqrt (3 * n) : ℝ) < (n : ℝ) * (ε / 2) := by
    have hprod :
        0 < ((n : ℝ) * (ε / 2) - 2 * (Nat.sqrt (3 * n) : ℝ)) *
          ((n : ℝ) * (ε / 2) + 2 * (Nat.sqrt (3 * n) : ℝ)) := by
      nlinarith
    have hsum : 0 < (n : ℝ) * (ε / 2) + 2 * (Nat.sqrt (3 * n) : ℝ) := by positivity
    exact sub_pos.mp (pos_of_mul_pos_left hprod hsum.le)
  have hcnt : ((thinUnstableBasis ∩ Set.Icc 1 n).ncard : ℝ) ≤
      2 * (Nat.sqrt (3 * n) : ℝ) + 3 := by
    exact_mod_cast ncard_thinUnstableBasis_inter_Icc_le n
  have hnum_lt : ((thinUnstableBasis ∩ Set.Icc 1 n).ncard : ℝ) < ε * (n : ℝ) := by
    linarith
  exact (div_lt_iff₀ hn_pos).mpr hnum_lt

/-- **Sharpness of `< 1` in Ferreira's criterion**: there exists an additive basis `A : Set ℕ` of
exact order `3` satisfying `(((3 - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / n → 0` and
`Filter.limsup (fun n ↦ (((3 - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop = 1` that is
not finitely stable. Thus the strict inequality `< 1` in
`PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one` cannot be relaxed to
`≤ 1`. -/
theorem exists_not_isFinitelyStableAddBasis_of_tendsto_zero_of_limsup_eq_one :
    ∃ A : Set ℕ, IsAddBasis A ∧ addBasisOrder A = 3 ∧
      Filter.Tendsto (fun n : ℕ ↦ ((((3 - 2) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) ∧
      Filter.limsup (fun n : ℕ ↦ ((((3 - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
        Filter.atTop = 1 ∧
      ¬ IsFinitelyStableAddBasis A := by
  refine ⟨thinUnstableBasis, ⟨3, by omega, three_nsmul_thinUnstableBasis⟩,
    addBasisOrder_thinUnstableBasis, tendsto_ncard_inter_Icc_div_thinUnstableBasis, ?_, ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((((3 - 1) • thinUnstableBasis ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hcount : ((3 - 1) • thinUnstableBasis ∩ Set.Icc 1 n).ncard = n - 1 := by
        rw [show (3 - 1 : ℕ) = 2 by rfl, two_nsmul_thinUnstableBasis]
        exact ncard_univ_sdiff_singleton_inter_Icc (by omega) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [hcount, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn_pos.ne']
    exact hlim.limsup_eq
  · intro hstab
    have h0 : 0 ∈ thinUnstableBasis := Or.inl (Or.inl (Set.mem_insert 0 _))
    have h2univ : 2 • (thinUnstableBasis ∪ {3}) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx3 : x = 3
      · subst hx3
        rw [two_nsmul, Set.mem_add]
        exact ⟨0, Set.mem_union_left _ h0, 3, Set.mem_union_right _ rfl, zero_add 3⟩
      · have hx2 : x ∈ 2 • thinUnstableBasis := by
          rw [two_nsmul_thinUnstableBasis]
          simp [hx3]
        exact Set.nsmul_subset_nsmul_left Set.subset_union_left hx2
    have hle2 : addBasisOrder (thinUnstableBasis ∪ {3}) ≤ 2 :=
      addBasisOrder_le (by omega) h2univ
    have hord := hstab.addBasisOrder_union_eq (Set.finite_singleton 3)
    rw [addBasisOrder_thinUnstableBasis] at hord
    omega

private def modThreeBasis : Set ℕ :=
  {1} ∪ {n : ℕ | n % 3 = 0}

private lemma mem_modThreeBasis_iff {n : ℕ} :
    n ∈ modThreeBasis ↔ n = 1 ∨ n % 3 = 0 :=
  Iff.rfl

private theorem three_nsmul_modThreeBasis :
    3 • modThreeBasis = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro n
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul, add_assoc, Set.mem_add]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact ⟨0, mem_modThreeBasis_iff.mpr (Or.inr rfl), n,
      Set.mem_add.mpr ⟨0, mem_modThreeBasis_iff.mpr (Or.inr rfl), n,
        mem_modThreeBasis_iff.mpr (Or.inr h0), zero_add n⟩, zero_add n⟩
  · refine ⟨0, mem_modThreeBasis_iff.mpr (Or.inr rfl), n,
      Set.mem_add.mpr ⟨1, mem_modThreeBasis_iff.mpr (Or.inl rfl), n - 1, ?_, ?_⟩, zero_add n⟩
    · exact mem_modThreeBasis_iff.mpr (Or.inr (by omega))
    · omega
  · refine ⟨1, mem_modThreeBasis_iff.mpr (Or.inl rfl), n - 1,
      Set.mem_add.mpr ⟨1, mem_modThreeBasis_iff.mpr (Or.inl rfl), n - 2, ?_, ?_⟩, ?_⟩
    · exact mem_modThreeBasis_iff.mpr (Or.inr (by omega))
    · omega
    · omega

private theorem five_notMem_two_nsmul_modThreeBasis :
    5 ∉ 2 • modThreeBasis := by
  rw [two_nsmul, Set.mem_add]
  rintro ⟨a, ha, b, hb, hab⟩
  rw [mem_modThreeBasis_iff] at ha hb
  omega

private theorem addBasisOrder_modThreeBasis : addBasisOrder modThreeBasis = 3 := by
  rw [addBasisOrder_eq_iff (by omega)]
  refine ⟨three_nsmul_modThreeBasis, fun k hk hkuniv ↦ ?_⟩
  by_contra hlt
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · rw [one_nsmul] at hkuniv
    have h2 : (2 : ℕ) ∈ modThreeBasis := by rw [hkuniv]; trivial
    rw [mem_modThreeBasis_iff] at h2
    omega
  · have h5 : (5 : ℕ) ∈ 2 • modThreeBasis := by rw [hkuniv]; trivial
    exact five_notMem_two_nsmul_modThreeBasis h5

/-- **Sharpness of the density-zero hypothesis in Ferreira's criterion**: there exists an additive
basis `A : Set ℕ` of exact order `3` satisfying
`Filter.limsup (fun n ↦ (((3 - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop < 1` that is
not finitely stable (witnessed by `{1} ∪ {n : ℕ | n % 3 = 0}`, whose basis order drops to `2` upon
adjoining `{2}`). Thus the density-zero assumption on `(h - 2) • A` in
`PaperLib.Set.IsFinitelyStableAddBasis.of_tendsto_zero_of_limsup_lt_one` cannot be omitted. -/
theorem exists_not_isFinitelyStableAddBasis_of_limsup_lt_one :
    ∃ A : Set ℕ, IsAddBasis A ∧ addBasisOrder A = 3 ∧
      Filter.limsup (fun n : ℕ ↦ ((((3 - 1) • A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
        Filter.atTop < 1 ∧
      ¬ IsFinitelyStableAddBasis A := by
  refine ⟨modThreeBasis, ⟨3, by omega, three_nsmul_modThreeBasis⟩, addBasisOrder_modThreeBasis,
    ?_, ?_⟩
  · let B : Set ℕ := ((3 - 1) • modThreeBasis) \ {2}
    have havoid : ∀ b ∈ B, b % 3 ≠ 2 := by
      intro b hb hmod
      simp only [B, Set.mem_sdiff, Set.mem_singleton_iff, show (3 - 1 : ℕ) = 2 by rfl,
        two_nsmul, Set.mem_add] at hb
      rcases hb with ⟨⟨x, hx, y, hy, rfl⟩, hne2⟩
      rw [mem_modThreeBasis_iff] at hx hy
      omega
    have hsub : (3 - 1) • modThreeBasis ⊆ B ∪ {2} := by
      intro x hx
      by_cases hx2 : x = 2
      · exact Or.inr hx2
      · exact Or.inl ⟨hx, hx2⟩
    have hB_sup : Filter.limsup (fun n : ℕ ↦ ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ))
        Filter.atTop ≤ 2 / 3 := by
      have hle := limsup_ncard_inter_Icc_div_le_of_mod_notMem (B := B) (q := 3) (by omega)
        (R := {2}) (fun s hs ↦ by simpa using (Finset.mem_singleton.mp hs) ▸ (by omega))
        (fun b hb hmem ↦ havoid b hb (Finset.mem_singleton.mp hmem))
      norm_num at hle
      exact hle
    have hf_sup : Filter.limsup
        (fun n : ℕ ↦ ((((3 - 1) • modThreeBasis ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)))
        Filter.atTop ≤ 2 / 3 := by
      rw [Filter.limsup_le_iff
        (ncard_inter_Icc_div_isCoboundedUnder ((3 - 1) • modThreeBasis))
        (ncard_inter_Icc_div_isBoundedUnder ((3 - 1) • modThreeBasis))]
      intro y hy
      set ε : ℝ := (y - 2 / 3) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hB_lt : ∀ᶠ n : ℕ in Filter.atTop,
          ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) < 2 / 3 + ε :=
        Filter.eventually_lt_of_limsup_lt (by linarith) (ncard_inter_Icc_div_isBoundedUnder B)
      have h1_lt : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n : ℝ) < ε :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
      filter_upwards [Filter.eventually_ge_atTop 1, hB_lt, h1_lt] with n hn1 hBn h1n
      have hfin_rhs : ((B ∪ {2}) ∩ Set.Icc 1 n).Finite :=
        (Set.finite_Icc 1 n).subset Set.inter_subset_right
      have hsing_le : (({2} : Set ℕ) ∩ Set.Icc 1 n).ncard ≤ 1 :=
        (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton 2)).trans_eq
          (Set.ncard_singleton 2)
      have hcnt : ((3 - 1) • modThreeBasis ∩ Set.Icc 1 n).ncard ≤
          (B ∩ Set.Icc 1 n).ncard + 1 := by
        calc
          ((3 - 1) • modThreeBasis ∩ Set.Icc 1 n).ncard
            ≤ ((B ∪ {2}) ∩ Set.Icc 1 n).ncard :=
              Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Icc 1 n) hsub) hfin_rhs
          _ ≤ (B ∩ Set.Icc 1 n).ncard + (({2} : Set ℕ) ∩ Set.Icc 1 n).ncard := by
            rw [Set.union_inter_distrib_right]
            exact Set.ncard_union_le _ _
          _ ≤ (B ∩ Set.Icc 1 n).ncard + 1 := Nat.add_le_add_left hsing_le _
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdiv : ((((3 - 1) • modThreeBasis ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) ≤
          ((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        rw [← add_div, div_le_div_iff_of_pos_right hn_pos]
        exact_mod_cast hcnt
      dsimp only [ε] at hBn h1n
      linarith
    linarith
  · intro hstab
    have h2univ : 2 • (modThreeBasis ∪ {2}) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro n
      rw [two_nsmul, Set.mem_add]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact ⟨0, Set.mem_union_left _ (mem_modThreeBasis_iff.mpr (Or.inr rfl)), n,
          Set.mem_union_left _ (mem_modThreeBasis_iff.mpr (Or.inr h0)), zero_add n⟩
      · exact ⟨1, Set.mem_union_left _ (mem_modThreeBasis_iff.mpr (Or.inl rfl)), n - 1,
          Set.mem_union_left _ (mem_modThreeBasis_iff.mpr (Or.inr (by omega))), by omega⟩
      · exact ⟨2, Set.mem_union_right _ rfl, n - 2,
          Set.mem_union_left _ (mem_modThreeBasis_iff.mpr (Or.inr (by omega))), by omega⟩
    have hle2 : addBasisOrder (modThreeBasis ∪ {2}) ≤ 2 := addBasisOrder_le (by omega) h2univ
    have hord := hstab.addBasisOrder_union_eq (Set.finite_singleton 2)
    rw [addBasisOrder_modThreeBasis] at hord
    omega

end Sharpness

end PaperLib.Set
