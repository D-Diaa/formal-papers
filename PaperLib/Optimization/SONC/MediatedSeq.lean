module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Mediated Sequences and the `medSeq` Algorithm

Reusable infrastructure for one-dimensional integer `(s, p)`-mediated sequences supporting sums of
binomial squares decompositions of sums of nonnegative circuit polynomials (SONC):

1. **One-dimensional mediated sequences**: `Optimization.SONC.IsMediatedSeq` on `Finset ℤ`,
   translation and reflection invariance (`isMediatedSeq_image_add_iff`,
   `isMediatedSeq_image_sub_iff`), minimal cardinality `Optimization.SONC.minMediatedSeqCard`,
   unconditional verification of the exact logarithmic formula `Nat.clog 2 p + 2` for `q = 1`
   (`minMediatedSeqCard_one`), and the canonical open conjecture
   `Optimization.SONC.MedSeqMinimalConjecture`, together with the concrete `(0, 11)` benchmark
   `minMediatedSeqCard_eleven_five`.
2. **Constructive `medSeq` algorithm**: `Optimization.SONC.medSeq` implementing the recursive
   dyadic-halving algorithm together with `IsMedTripleList` invariants, membership of `q`, and
   the strict quadratic logarithmic length bound `< (1 / 2) * (Real.logb 2 p + 3 / 2) ^ 2`
   (`medSeq_length_add_two_lt`, `exists_isMediatedSeq_card_lt`).

## Main declarations

* `Optimization.SONC.IsMediatedSeq`, `Optimization.SONC.minMediatedSeqCard`,
  `Optimization.SONC.minMediatedSeqCard_one`, `Optimization.SONC.MedSeqMinimalConjecture`,
  `Optimization.SONC.minMediatedSeqCard_eleven_five`.
* `Optimization.SONC.IsMedTripleList`, `Optimization.SONC.splitTwo`,
  `Optimization.SONC.dyadicChainAux`, `Optimization.SONC.medSeqAux`, `Optimization.SONC.medSeq`,
  `Optimization.SONC.medSeq_isMedTripleList`, `Optimization.SONC.mem_map_fst_medSeq`,
  `Optimization.SONC.medSeq_length_add_two_lt`, `Optimization.SONC.exists_isMediatedSeq_card_lt`.
-/

@[expose] public section

namespace Optimization.SONC

/-! ### 1. One-dimensional `(s, p)`-mediated sequences and minimality -/

/-- A finite set `A ⊆ ℤ` is an `(s, p)`-mediated sequence if it contains `s` and `p`, lies in
`[s, p]`, and every interior element `x ∈ A \ {s, p}` is the average of two distinct elements of
`A`. -/
def IsMediatedSeq (s p : ℤ) (A : Finset ℤ) : Prop :=
  s ∈ A ∧ p ∈ A ∧ (∀ x ∈ A, s ≤ x ∧ x ≤ p) ∧
    ∀ x ∈ A, x ≠ s → x ≠ p → ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ 2 * x = v + w

theorem isMediatedSeq_def (s p : ℤ) (A : Finset ℤ) :
    IsMediatedSeq s p A ↔
      s ∈ A ∧ p ∈ A ∧ (∀ x ∈ A, s ≤ x ∧ x ≤ p) ∧
        ∀ x ∈ A, x ≠ s → x ≠ p → ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ 2 * x = v + w :=
  Iff.rfl

@[simp, grind =]
theorem isMediatedSeq_iff (s p : ℤ) (A : Finset ℤ) :
    IsMediatedSeq s p A ↔
      s ∈ A ∧ p ∈ A ∧ (∀ x ∈ A, s ≤ x ∧ x ≤ p) ∧
        ∀ x ∈ A, x ≠ s → x ≠ p → ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ 2 * x = v + w :=
  Iff.rfl

lemma IsMediatedSeq.left_mem {s p : ℤ} {A : Finset ℤ} (hA : IsMediatedSeq s p A) : s ∈ A :=
  hA.1

lemma IsMediatedSeq.right_mem {s p : ℤ} {A : Finset ℤ} (hA : IsMediatedSeq s p A) : p ∈ A :=
  hA.2.1

lemma IsMediatedSeq.le_bounds {s p : ℤ} {A : Finset ℤ} (hA : IsMediatedSeq s p A) {x : ℤ}
    (hx : x ∈ A) : s ≤ x ∧ x ≤ p :=
  hA.2.2.1 x hx

lemma IsMediatedSeq.exists_avg {s p : ℤ} {A : Finset ℤ} (hA : IsMediatedSeq s p A) {x : ℤ}
    (hx : x ∈ A) (hxs : x ≠ s) (hxp : x ≠ p) :
    ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ 2 * x = v + w :=
  hA.2.2.2 x hx hxs hxp

lemma IsMediatedSeq.exists_strict_avg {s p : ℤ} {A : Finset ℤ} (hA : IsMediatedSeq s p A)
    {x : ℤ} (hx : x ∈ A) (hxs : x ≠ s) (hxp : x ≠ p) :
    ∃ v ∈ A, ∃ w ∈ A, v < x ∧ x < w ∧ 2 * x = v + w := by
  obtain ⟨v, hv, w, hw, hne, havg⟩ := hA.exists_avg hx hxs hxp
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · exact ⟨v, hv, w, hw, by omega, by omega, havg⟩
  · exact ⟨w, hw, v, hv, by omega, by omega, by omega⟩

theorem isMediatedSeq_singleton (s : ℤ) : IsMediatedSeq s s {s} := by
  simp [IsMediatedSeq]

theorem isMediatedSeq_image_add_iff (r s p : ℤ) (A : Finset ℤ) :
    IsMediatedSeq (s + r) (p + r) (A.image (· + r)) ↔ IsMediatedSeq s p A := by
  constructor
  · rintro ⟨hs, hp, hbd, havg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨x, hx, hxr⟩
      exact (add_right_cancel hxr) ▸ hx
    · rcases Finset.mem_image.mp hp with ⟨x, hx, hxr⟩
      exact (add_right_cancel hxr) ▸ hx
    · intro x hx
      have := hbd (x + r) (Finset.mem_image_of_mem _ hx)
      omega
    · intro x hx hxs hxp
      obtain ⟨v', hv', w', hw', hne, heq⟩ :=
        havg (x + r) (Finset.mem_image_of_mem _ hx) (by omega) (by omega)
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      exact ⟨v, hv, w, hw, by omega, by omega⟩
  · rintro ⟨hs, hp, hbd, havg⟩
    refine ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hp, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have := hbd x hx
      omega
    · intro y hy hys hyp
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      obtain ⟨v, hv, w, hw, hne, heq⟩ := havg x hx (by omega) (by omega)
      exact ⟨v + r, Finset.mem_image_of_mem _ hv, w + r, Finset.mem_image_of_mem _ hw,
        by omega, by omega⟩

theorem isMediatedSeq_image_sub_iff (c s p : ℤ) (A : Finset ℤ) :
    IsMediatedSeq (c - p) (c - s) (A.image (c - ·)) ↔ IsMediatedSeq s p A := by
  constructor
  · rintro ⟨hp, hs, hbd, havg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨x, hx, hxc⟩
      have : x = s := by omega
      exact this ▸ hx
    · rcases Finset.mem_image.mp hp with ⟨x, hx, hxc⟩
      have : x = p := by omega
      exact this ▸ hx
    · intro x hx
      have := hbd (c - x) (Finset.mem_image_of_mem _ hx)
      omega
    · intro x hx hxs hxp
      obtain ⟨v', hv', w', hw', hne, heq⟩ :=
        havg (c - x) (Finset.mem_image_of_mem _ hx) (by omega) (by omega)
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      exact ⟨v, hv, w, hw, by omega, by omega⟩
  · rintro ⟨hs, hp, hbd, havg⟩
    refine ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hs, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have := hbd x hx
      omega
    · intro y hy hyp hys
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      obtain ⟨v, hv, w, hw, hne, heq⟩ := havg x hx (by omega) (by omega)
      exact ⟨c - v, Finset.mem_image_of_mem _ hv, c - w, Finset.mem_image_of_mem _ hw,
        by omega, by omega⟩

theorem isMediatedSeq_image_sub_self_iff (p : ℕ) (A : Finset ℤ) :
    IsMediatedSeq 0 p (A.image ((p : ℤ) - ·)) ↔ IsMediatedSeq 0 p A := by
  simpa using isMediatedSeq_image_sub_iff (p : ℤ) 0 p A

/-- Minimal cardinality of a `(0, p)`-mediated sequence containing `q`. -/
noncomputable def minMediatedSeqCard (p q : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset ℤ, IsMediatedSeq 0 p A ∧ (q : ℤ) ∈ A ∧ A.card = n}

theorem minMediatedSeqCard_def (p q : ℕ) :
    minMediatedSeqCard p q =
      sInf {n : ℕ | ∃ A : Finset ℤ, IsMediatedSeq 0 p A ∧ (q : ℤ) ∈ A ∧ A.card = n} :=
  rfl

theorem minMediatedSeqCard_le_of_isMediatedSeq {p q : ℕ} {A : Finset ℤ}
    (hA : IsMediatedSeq 0 p A) (hq : (q : ℤ) ∈ A) : minMediatedSeqCard p q ≤ A.card :=
  Nat.sInf_le ⟨A, hA, hq, rfl⟩

private lemma isMediatedSeq_Icc (p : ℕ) : IsMediatedSeq 0 p (Finset.Icc (0 : ℤ) p) := by
  refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg p⟩,
    Finset.mem_Icc.mpr ⟨Int.natCast_nonneg p, le_rfl⟩, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_Icc.mp hx
  · intro x hx hx0 hxp
    have hbd := Finset.mem_Icc.mp hx
    refine ⟨x - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      x + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

theorem exists_isMediatedSeq_card_eq_min {p q : ℕ} (hq : q ≤ p) :
    ∃ A : Finset ℤ, IsMediatedSeq 0 p A ∧ (q : ℤ) ∈ A ∧ A.card = minMediatedSeqCard p q := by
  have hne : {n : ℕ | ∃ A : Finset ℤ, IsMediatedSeq 0 p A ∧ (q : ℤ) ∈ A ∧ A.card = n}.Nonempty :=
    ⟨(Finset.Icc (0 : ℤ) p).card, Finset.Icc (0 : ℤ) p, isMediatedSeq_Icc p,
      Finset.mem_Icc.mpr ⟨Int.natCast_nonneg q, Int.ofNat_le.mpr hq⟩, rfl⟩
  exact Nat.sInf_mem hne

private lemma nat_clog_add_one_le_filter_card {p : ℕ} (hp : 1 < p) {A : Finset ℤ}
    (hA : IsMediatedSeq 0 p A) (h1 : (1 : ℤ) ∈ A) :
    Nat.clog 2 p + 1 ≤ (A.filter (fun x : ℤ => 1 ≤ x)).card := by
  let B : Finset ℤ := A.filter (fun x : ℤ => 1 ≤ x)
  have h1B : (1 : ℤ) ∈ B := Finset.mem_filter.mpr ⟨h1, le_rfl⟩
  have hpB : (p : ℤ) ∈ B := Finset.mem_filter.mpr ⟨hA.right_mem, by omega⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨1, h1B⟩
  have hstep : ∀ j : ℕ,
      (∃ i ≤ j, (p : ℤ) ≤ (2 : ℤ) ^ i) ∨
        j + 1 ≤ (B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ j)).card := by
    intro j
    induction j with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1B, by norm_num⟩⟩
    | succ j ih =>
      rcases ih with ⟨i, hij, hi⟩ | ih
      · exact Or.inl ⟨i, Nat.le_succ_of_le hij, hi⟩
      · by_cases hpj : (p : ℤ) ≤ (2 : ℤ) ^ j
        · exact Or.inl ⟨j, Nat.le_succ j, hpj⟩
        · right
          let S : Finset ℤ := B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ j)
          let S' : Finset ℤ := B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ (j + 1))
          change j + 1 ≤ S.card at ih
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
          let m : ℤ := S.max' hS_ne
          have hmS : m ∈ S := Finset.max'_mem S hS_ne
          have hmB : m ∈ B := (Finset.mem_filter.mp hmS).1
          have hmA : m ∈ A := (Finset.mem_filter.mp hmB).1
          have hm1 : 1 ≤ m := (Finset.mem_filter.mp hmB).2
          have hmj : m ≤ (2 : ℤ) ^ j := (Finset.mem_filter.mp hmS).2
          have hmp : m ≠ (p : ℤ) := fun h => hpj (h ▸ hmj)
          obtain ⟨v, hv, w, hw, hvm, hmw, havg⟩ := hA.exists_strict_avg hmA (by omega) hmp
          have hv0 : 0 ≤ v := (hA.le_bounds hv).1
          have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hw, by omega⟩
          have hw_le : w ≤ (2 : ℤ) ^ (j + 1) := by
            have : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by ring
            omega
          have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwB, hw_le⟩
          have hwS : w ∉ S := fun hw' => by
            have := Finset.le_max' S w hw'
            omega
          have hSS' : S ⊂ S' := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨w, hwS', hwS⟩
            · intro x hx
              have hx' := Finset.mem_filter.mp hx
              have hpow : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (j + 1) := by
                have h2j : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
                have : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by ring
                omega
              exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.trans hpow⟩
          have hlt := Finset.card_lt_card hSS'
          change S.card < (B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ (j + 1))).card at hlt
          omega
  have hk := hstep (B.card - 1)
  have hp_le : p ≤ 2 ^ (B.card - 1) := by
    rcases hk with ⟨i, hik, hi⟩ | hk
    · have hi' : p ≤ 2 ^ i := by exact_mod_cast hi
      exact hi'.trans (Nat.pow_le_pow_right (by norm_num) hik)
    · have hle : (B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ (B.card - 1))).card ≤ B.card :=
        Finset.card_filter_le _ _
      have heq : B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ (B.card - 1)) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hp_mem : (p : ℤ) ∈ B.filter (fun x : ℤ => x ≤ (2 : ℤ) ^ (B.card - 1)) := by
        rw [heq]; exact hpB
      have hpow : (p : ℤ) ≤ (2 : ℤ) ^ (B.card - 1) := (Finset.mem_filter.mp hp_mem).2
      exact_mod_cast hpow
  have hclog : Nat.clog 2 p ≤ B.card - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hp_le
  change Nat.clog 2 p + 1 ≤ B.card
  omega

/-- Lower bound `Nat.clog 2 p + 2 ≤ A.card` for any `(0, p)`-mediated sequence containing `1`
when `1 < p`. -/
theorem nat_clog_add_two_le_card {p : ℕ} (hp : 1 < p) {A : Finset ℤ}
    (hA : IsMediatedSeq 0 p A) (h1 : (1 : ℤ) ∈ A) : Nat.clog 2 p + 2 ≤ A.card := by
  let B : Finset ℤ := A.filter (fun x : ℤ => 1 ≤ x)
  have hB_sub : B ⊂ A := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨0, hA.left_mem, ?_⟩
    simp
  have hlt : B.card < A.card := Finset.card_lt_card hB_sub
  have hlow : Nat.clog 2 p + 1 ≤ B.card := nat_clog_add_one_le_filter_card hp hA h1
  omega

/-- Explicit minimal `(0, p)`-mediated sequence containing `1` for `2 ≤ p`, achieving cardinality
`Nat.clog 2 p + 2`. -/
def minSeqOne (p : ℕ) : Finset ℤ :=
  if hp : p ≤ 2 then {0, 1, 2}
  else if p % 2 = 0 then insert (p : ℤ) (minSeqOne (p / 2))
  else insert (p : ℤ) (minSeqOne (p / 2 + 1))
termination_by p
decreasing_by all_goals omega

private lemma clog_two_two_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (2 * k + 1) = Nat.clog 2 (k + 1) + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hle : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) (k + 1)
    rw [Nat.pow_add_one']
    omega
  · have hpos : 0 < Nat.clog 2 (2 * k + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hle : 2 * k + 1 ≤ 2 ^ Nat.clog 2 (2 * k + 1) :=
      Nat.le_pow_clog (by norm_num) (2 * k + 1)
    have heq : Nat.clog 2 (2 * k + 1) = (Nat.clog 2 (2 * k + 1) - 1) + 1 := by omega
    rw [heq, Nat.add_le_add_iff_right, Nat.clog_le_iff_le_pow (by norm_num)]
    rw [heq, Nat.pow_add_one'] at hle
    omega

private lemma clog_two_two_mul (k : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (2 * k) = Nat.clog 2 k + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.pow_add_one']
    have := Nat.le_pow_clog (b := 2) (by norm_num) k
    omega
  · have hpos : 0 < Nat.clog 2 (2 * k) := Nat.clog_pos (by norm_num) (by omega)
    have hle : 2 * k ≤ 2 ^ Nat.clog 2 (2 * k) := Nat.le_pow_clog (b := 2) (by norm_num) (2 * k)
    have heq : Nat.clog 2 (2 * k) = (Nat.clog 2 (2 * k) - 1) + 1 := by omega
    rw [heq, Nat.add_le_add_iff_right, Nat.clog_le_iff_le_pow (by norm_num)]
    rw [heq, Nat.pow_add_one'] at hle
    omega

private lemma minSeqOne_spec (p : ℕ) (hp : 2 ≤ p) :
    IsMediatedSeq 0 p (minSeqOne p) ∧ (1 : ℤ) ∈ minSeqOne p ∧
      (minSeqOne p).card = Nat.clog 2 p + 2 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp2 : p = 2
    · subst hp2
      have hcard : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
      have hclog : Nat.clog 2 2 = 1 := by decide
      rw [minSeqOne]
      split_ifs
      refine ⟨⟨by decide, by decide, ?_, ?_⟩, by decide, by omega⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · intro x hx hx0 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact False.elim (hx0 rfl)
        · exact ⟨0, by decide, 2, by decide, by omega, by omega⟩
        · exact False.elim (hx2 rfl)
    · have hp_gt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
      rw [minSeqOne, dite_eq_right (by omega)]
      split_ifs with hmod
      · have hhalf : 2 ≤ p / 2 := by omega
        obtain ⟨hmed, h1, hcard⟩ := ih (p / 2) (by omega) hhalf
        have hp_not_mem : (p : ℤ) ∉ minSeqOne (p / 2) := fun h => by
          have := (hmed.le_bounds h).2
          omega
        refine ⟨⟨Finset.mem_insert_of_mem hmed.left_mem, Finset.mem_insert_self _ _, ?_, ?_⟩,
          Finset.mem_insert_of_mem h1, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · have := hmed.le_bounds hx'
            omega
        · intro x hx hx0 hxp
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact False.elim (hxp rfl)
          · by_cases hxh : x = (p / 2 : ℕ)
            · exact ⟨0, Finset.mem_insert_of_mem hmed.left_mem, p, Finset.mem_insert_self _ _,
                by omega, by omega⟩
            · obtain ⟨v, hv, w, hw, hne, havg⟩ := hmed.exists_avg hx' hx0 hxh
              exact ⟨v, Finset.mem_insert_of_mem hv, w, Finset.mem_insert_of_mem hw, hne, havg⟩
        · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
          have hpeq : p = 2 * (p / 2) := by omega
          conv_rhs => rw [hpeq, clog_two_two_mul (p / 2) (by omega)]
      · have hhalf : 2 ≤ p / 2 + 1 := by omega
        obtain ⟨hmed, h1, hcard⟩ := ih (p / 2 + 1) (by omega) hhalf
        have hp_not_mem : (p : ℤ) ∉ minSeqOne (p / 2 + 1) := fun h => by
          have := (hmed.le_bounds h).2
          omega
        refine ⟨⟨Finset.mem_insert_of_mem hmed.left_mem, Finset.mem_insert_self _ _, ?_, ?_⟩,
          Finset.mem_insert_of_mem h1, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · have := hmed.le_bounds hx'
            omega
        · intro x hx hx0 hxp
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact False.elim (hxp rfl)
          · by_cases hxh : x = ((p / 2 + 1 : ℕ) : ℤ)
            · exact ⟨1, Finset.mem_insert_of_mem h1, p, Finset.mem_insert_self _ _,
                by omega, by omega⟩
            · obtain ⟨v, hv, w, hw, hne, havg⟩ := hmed.exists_avg hx' hx0 hxh
              exact ⟨v, Finset.mem_insert_of_mem hv, w, Finset.mem_insert_of_mem hw, hne, havg⟩
        · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
          have hpeq : p = 2 * (p / 2) + 1 := by omega
          conv_rhs => rw [hpeq, clog_two_two_mul_add_one (p / 2) (by omega)]

/-- Exact minimal `(0, p)`-mediated sequence cardinality for `q = 1` and `1 < p`. -/
theorem minMediatedSeqCard_one {p : ℕ} (hp : 1 < p) :
    minMediatedSeqCard p 1 = Nat.clog 2 p + 2 := by
  obtain ⟨hmed, h1, hcard⟩ := minSeqOne_spec p hp
  apply le_antisymm
  · exact hcard ▸ minMediatedSeqCard_le_of_isMediatedSeq hmed h1
  · obtain ⟨A, hA, h1A, hAmin⟩ := exists_isMediatedSeq_card_eq_min (Nat.one_le_of_lt hp)
    rw [← hAmin]
    exact nat_clog_add_two_le_card hp hA h1A

/-- Minimal cardinality conjecture for coprime `(0, p)`-mediated sequences containing `q`: for
every coprime pair `0 < q < p`, `minMediatedSeqCard p q = Nat.clog 2 p + 2`. -/
def MedSeqMinimalConjecture : Prop :=
  ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime p q →
    minMediatedSeqCard p q = Nat.clog 2 p + 2

theorem medSeqMinimalConjecture_def :
    MedSeqMinimalConjecture ↔
      ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime p q →
        minMediatedSeqCard p q = Nat.clog 2 p + 2 :=
  Iff.rfl

@[simp, grind =]
theorem medSeqMinimalConjecture_iff :
    MedSeqMinimalConjecture ↔
      ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime p q →
        minMediatedSeqCard p q = Nat.clog 2 p + 2 :=
  Iff.rfl

/-- Concrete `(0, 11)`-mediated sequence `{0, 2, 4, 5, 8, 11}`. -/
theorem isMediatedSeq_example_eleven : IsMediatedSeq 0 11 {0, 2, 4, 5, 8, 11} := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro x hx hx0 hx11
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hx0 rfl)
    · exact ⟨0, by decide, 4, by decide, by omega, by omega⟩
    · exact ⟨0, by decide, 8, by decide, by omega, by omega⟩
    · exact ⟨2, by decide, 8, by decide, by omega, by omega⟩
    · exact ⟨5, by decide, 11, by decide, by omega, by omega⟩
    · exact False.elim (hx11 rfl)

theorem minMediatedSeqCard_eleven_five : minMediatedSeqCard 11 5 = 6 := by
  apply le_antisymm
  · have h6 : ({0, 2, 4, 5, 8, 11} : Finset ℤ).card = 6 := by decide
    exact h6 ▸ minMediatedSeqCard_le_of_isMediatedSeq isMediatedSeq_example_eleven (by decide)
  · obtain ⟨A, hA, h5A, hAmin⟩ := exists_isMediatedSeq_card_eq_min (p := 11) (q := 5) (by decide)
    rw [← hAmin]
    by_contra! hlt
    have hcard_le : A.card ≤ 5 := Nat.lt_succ_iff.mp hlt
    have h0 : (0 : ℤ) ∈ A := hA.left_mem
    have h11 : (11 : ℤ) ∈ A := hA.right_mem
    obtain ⟨v5, hv5, w5, hw5, hlt5, hgt5, havg5⟩ := hA.exists_strict_avg h5A (by decide) (by decide)
    have hv0 : 0 ≤ v5 := (hA.le_bounds hv5).1
    have hw11 : w5 ≤ 11 := (hA.le_bounds hw5).2
    have hsub3 : ({0, v5, 5, w5, 11} : Finset ℤ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases hv5_0 : v5 = 0
    · subst hv5_0
      have hw5_eq : w5 = 10 := by omega
      subst hw5_eq
      obtain ⟨v10, hv10, w10, hw10, hlt10, hgt10, havg10⟩ :=
        hA.exists_strict_avg hw5 (by decide) (by decide)
      have hv10_bd := hA.le_bounds hv10
      have hw10_bd := hA.le_bounds hw10
      have hw10_eq : w10 = 11 := by omega
      subst hw10_eq
      have hv10_eq : v10 = 9 := by omega
      subst hv10_eq
      have hcard6 : ({0, 5, 9, 10, 11} : Finset ℤ) ⊆ A := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have heqA : A = {0, 5, 9, 10, 11} := by
        have h5 : ({0, 5, 9, 10, 11} : Finset ℤ).card = 5 := by decide
        exact (Finset.eq_of_subset_of_card_le hcard6 (by omega)).symm
      obtain ⟨v9, hv9, w9, hw9, hlt9, hgt9, havg9⟩ :=
        hA.exists_strict_avg hv10 (by decide) (by decide)
      rw [heqA] at hv9 hw9
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv9 hw9
      omega
    · by_cases hw5_11 : w5 = 11
      · subst hw5_11
        have : 2 * 5 = v5 + 11 := havg5
        omega
      · have hcard5 : ({0, v5, 5, w5, 11} : Finset ℤ).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp; omega)]
          rw [Finset.card_insert_of_notMem (by simp; omega)]
          rw [Finset.card_insert_of_notMem (by simp; omega)]
          rw [Finset.card_insert_of_notMem (by simp; omega)]
          simp
        have heqA : A = {0, v5, 5, w5, 11} :=
          (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
        obtain ⟨va, hva, wa, hwa, hlta, hgta, havga⟩ :=
          hA.exists_strict_avg hv5 (by exact hv5_0) (by omega)
        obtain ⟨wb, hwb, wc, hwc, hltb, hgtb, havgb⟩ :=
          hA.exists_strict_avg hw5 (by omega) (by exact hw5_11)
        rw [heqA] at hva hwa hwb hwc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hva hwa hwb hwc
        omega

/-! ### 2. The `medSeq` algorithm and quadratic logarithmic bound -/

/-- A list `L` of triples `(u, v, w)` forms an `(s, p)`-mediated witness list if `s ≤ p`, every
triple satisfies `s ≤ v < u < w ≤ p` with `2 * u = v + w`, and every `v` and `w` is either an
endpoint in `{s, p}` or appears as a midpoint `t'.1` in `L`. -/
def IsMedTripleList (s p : ℤ) (L : List (ℤ × ℤ × ℤ)) : Prop :=
  s ≤ p ∧
  (∀ t ∈ L, s ≤ t.2.1 ∧ t.2.1 < t.1 ∧ t.1 < t.2.2 ∧ t.2.2 ≤ p ∧ 2 * t.1 = t.2.1 + t.2.2) ∧
  (∀ t ∈ L, t.2.1 = s ∨ t.2.1 = p ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
  (∀ t ∈ L, t.2.2 = s ∨ t.2.2 = p ∨ ∃ t' ∈ L, t'.1 = t.2.2)

theorem isMedTripleList_def (s p : ℤ) (L : List (ℤ × ℤ × ℤ)) :
    IsMedTripleList s p L ↔
      s ≤ p ∧
      (∀ t ∈ L, s ≤ t.2.1 ∧ t.2.1 < t.1 ∧ t.1 < t.2.2 ∧ t.2.2 ≤ p ∧ 2 * t.1 = t.2.1 + t.2.2) ∧
      (∀ t ∈ L, t.2.1 = s ∨ t.2.1 = p ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
      (∀ t ∈ L, t.2.2 = s ∨ t.2.2 = p ∨ ∃ t' ∈ L, t'.1 = t.2.2) :=
  Iff.rfl

@[simp, grind =]
theorem isMedTripleList_iff (s p : ℤ) (L : List (ℤ × ℤ × ℤ)) :
    IsMedTripleList s p L ↔
      s ≤ p ∧
      (∀ t ∈ L, s ≤ t.2.1 ∧ t.2.1 < t.1 ∧ t.1 < t.2.2 ∧ t.2.2 ≤ p ∧ 2 * t.1 = t.2.1 + t.2.2) ∧
      (∀ t ∈ L, t.2.1 = s ∨ t.2.1 = p ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
      (∀ t ∈ L, t.2.2 = s ∨ t.2.2 = p ∨ ∃ t' ∈ L, t'.1 = t.2.2) :=
  Iff.rfl

lemma IsMedTripleList.le {s p : ℤ} {L : List (ℤ × ℤ × ℤ)} (hL : IsMedTripleList s p L) : s ≤ p :=
  hL.1

lemma IsMedTripleList.bounds {s p : ℤ} {L : List (ℤ × ℤ × ℤ)} (hL : IsMedTripleList s p L)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ L) :
    s ≤ t.2.1 ∧ t.2.1 < t.1 ∧ t.1 < t.2.2 ∧ t.2.2 ≤ p ∧ 2 * t.1 = t.2.1 + t.2.2 :=
  hL.2.1 t ht

lemma IsMedTripleList.left_resolved {s p : ℤ} {L : List (ℤ × ℤ × ℤ)} (hL : IsMedTripleList s p L)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ L) : t.2.1 = s ∨ t.2.1 = p ∨ ∃ t' ∈ L, t'.1 = t.2.1 :=
  hL.2.2.1 t ht

lemma IsMedTripleList.right_resolved {s p : ℤ} {L : List (ℤ × ℤ × ℤ)} (hL : IsMedTripleList s p L)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ L) : t.2.2 = s ∨ t.2.2 = p ∨ ∃ t' ∈ L, t'.1 = t.2.2 :=
  hL.2.2.2 t ht

theorem isMediatedSeq_toFinset_of_isMedTripleList {s p : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hL : IsMedTripleList s p L) :
    IsMediatedSeq s p (insert s (insert p (L.map Prod.fst).toFinset)) := by
  let A : Finset ℤ := insert s (insert p (L.map Prod.fst).toFinset)
  have hmem_of_res : ∀ x : ℤ, (x = s ∨ x = p ∨ ∃ t' ∈ L, t'.1 = x) → x ∈ A := by
    rintro x (rfl | rfl | ⟨t', ht', rfl⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map_of_mem ht')))
  refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨t, ht, rfl⟩
    · exact ⟨le_rfl, hL.1⟩
    · exact ⟨hL.1, le_rfl⟩
    · have hbd := hL.2.1 t ht
      omega
  · intro x hx hxs hxp
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨t, ht, rfl⟩
    · exact False.elim (hxs rfl)
    · exact False.elim (hxp rfl)
    · have hbd := hL.2.1 t ht
      exact ⟨t.2.1, hmem_of_res _ (hL.2.2.1 t ht), t.2.2, hmem_of_res _ (hL.2.2.2 t ht),
        by omega, hbd.2.2.2.2⟩

theorem card_toFinset_of_isMedTripleList_le (s p : ℤ) (L : List (ℤ × ℤ × ℤ)) :
    (insert s (insert p (L.map Prod.fst).toFinset)).card ≤ L.length + 2 := by
  have h1 : (insert s (insert p (L.map Prod.fst).toFinset)).card ≤
      (insert p (L.map Prod.fst).toFinset).card + 1 := Finset.card_insert_le _ _
  have h2 : (insert p (L.map Prod.fst).toFinset).card ≤ (L.map Prod.fst).toFinset.card + 1 :=
    Finset.card_insert_le _ _
  have h3 : (L.map Prod.fst).toFinset.card ≤ L.length := by
    calc
      (L.map Prod.fst).toFinset.card ≤ (L.map Prod.fst).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  omega

/-- Shift all entries of an integer triple `(u, v, w)` by `r`. -/
def shiftTriple (r : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.1 + r, t.2.1 + r, t.2.2 + r)

/-- Reflect an integer triple `(u, v, w)` across `[0, c]`, swapping the endpoints. -/
def reflectTriple (c : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (c - t.1, c - t.2.2, c - t.2.1)

/-- Scale all entries of an integer triple `(u, v, w)` by `g`. -/
def scaleTriple (g : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (g * t.1, g * t.2.1, g * t.2.2)

private lemma isMedTripleList_map_shift {r s p : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hL : IsMedTripleList s p L) :
    IsMedTripleList (s + r) (p + r) (L.map (shiftTriple r)) := by
  refine ⟨by have := hL.1; omega, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    have := hL.2.1 t₀ ht₀
    simp only [shiftTriple]
    omega
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.1 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inl (by simp [shiftTriple, h])
    · exact Or.inr (Or.inl (by simp [shiftTriple, h]))
    · exact Or.inr (Or.inr ⟨shiftTriple r t', List.mem_map_of_mem ht',
        by simp [shiftTriple, ht'eq]⟩)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.2 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inl (by simp [shiftTriple, h])
    · exact Or.inr (Or.inl (by simp [shiftTriple, h]))
    · exact Or.inr (Or.inr ⟨shiftTriple r t', List.mem_map_of_mem ht',
        by simp [shiftTriple, ht'eq]⟩)

private lemma isMedTripleList_map_reflect {p : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hL : IsMedTripleList 0 p L) :
    IsMedTripleList 0 p (L.map (reflectTriple p)) := by
  refine ⟨hL.1, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    have := hL.2.1 t₀ ht₀
    simp only [reflectTriple]
    omega
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.2 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inr (Or.inl (by simp [reflectTriple, h]))
    · exact Or.inl (by simp [reflectTriple, h])
    · exact Or.inr (Or.inr ⟨reflectTriple p t', List.mem_map_of_mem ht',
        by simp [reflectTriple, ht'eq]⟩)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.1 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inr (Or.inl (by simp [reflectTriple, h]))
    · exact Or.inl (by simp [reflectTriple, h])
    · exact Or.inr (Or.inr ⟨reflectTriple p t', List.mem_map_of_mem ht',
        by simp [reflectTriple, ht'eq]⟩)

private lemma isMedTripleList_map_scale {g : ℤ} (hg : 0 < g) {s p : ℤ} {L : List (ℤ × ℤ × ℤ)}
    (hL : IsMedTripleList s p L) :
    IsMedTripleList (g * s) (g * p) (L.map (scaleTriple g)) := by
  refine ⟨mul_le_mul_of_nonneg_left hL.1 hg.le, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    have ⟨h1, h2, h3, h4, h5⟩ := hL.2.1 t₀ ht₀
    simp only [scaleTriple]
    refine ⟨mul_le_mul_of_nonneg_left h1 hg.le, mul_lt_mul_of_pos_left h2 hg,
      mul_lt_mul_of_pos_left h3 hg, mul_le_mul_of_nonneg_left h4 hg.le,
      by calc 2 * (g * t₀.1) = g * (2 * t₀.1) := by ring
        _ = g * (t₀.2.1 + t₀.2.2) := by rw [h5]
        _ = g * t₀.2.1 + g * t₀.2.2 := by ring⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.1 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inl (by simp [scaleTriple, h])
    · exact Or.inr (Or.inl (by simp [scaleTriple, h]))
    · exact Or.inr (Or.inr ⟨scaleTriple g t', List.mem_map_of_mem ht',
        by simp [scaleTriple, ht'eq]⟩)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.2.2.2 t₀ ht₀ with h | h | ⟨t', ht', ht'eq⟩
    · exact Or.inl (by simp [scaleTriple, h])
    · exact Or.inr (Or.inl (by simp [scaleTriple, h]))
    · exact Or.inr (Or.inr ⟨scaleTriple g t', List.mem_map_of_mem ht',
        by simp [scaleTriple, ht'eq]⟩)

/-- Split a positive integer `n` as `2 ^ k * r` with `r` odd. -/
def splitTwo (n : ℕ) : ℕ × ℕ :=
  if n = 0 then (0, 0)
  else if n % 2 = 0 then
    let res := splitTwo (n / 2)
    (res.1 + 1, res.2)
  else (0, n)
termination_by n
decreasing_by omega

theorem splitTwo_spec {n : ℕ} (hn : 0 < n) :
    let (k, r) := splitTwo n
    Odd r ∧ 0 < r ∧ n = 2 ^ k * r ∧ (n % 2 = 0 → 1 ≤ k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [splitTwo]
    split_ifs with h0 hmod
    · exact absurd h0 (Nat.ne_of_gt hn)
    · obtain ⟨hrodd, hrpos, heq, _⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨hrodd, hrpos, ?_, fun _ => Nat.succ_le_succ (Nat.zero_le _)⟩
      rw [Nat.pow_add_one', mul_assoc, ← heq]
      omega
    · refine ⟨Nat.odd_iff.mpr (by omega), hn, by simp, fun h => False.elim (hmod h)⟩

private lemma splitTwo_two_mul_le {v : ℕ} (hv : 0 < v) (h2 : v % 2 = 0) :
    2 * (splitTwo v).2 ≤ v := by
  have hk := splitTwo_spec hv
  have h1k : 1 ≤ (splitTwo v).1 := hk.2.2.2 h2
  have h2k : 2 ≤ 2 ^ (splitTwo v).1 := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (splitTwo v).1 := Nat.pow_le_pow_right (by norm_num) h1k
  calc
    2 * (splitTwo v).2 ≤ 2 ^ (splitTwo v).1 * (splitTwo v).2 := Nat.mul_le_mul_right _ h2k
    _ = v := hk.2.2.1.symm

/-- Dyadic halving chain from `v` toward `0` of length `t` with odd step `r`. -/
def dyadicChainAux (v r : ℕ) : ℕ → List (ℤ × ℤ × ℤ)
  | 0 => []
  | m + 1 => ((v - 2 ^ m * r : ℤ), (v - 2 ^ (m + 1) * r : ℤ), (v : ℤ)) :: dyadicChainAux v r m

private lemma length_dyadicChainAux (v r t : ℕ) : (dyadicChainAux v r t).length = t := by
  induction t with
  | zero => rfl
  | succ m ih => simp [dyadicChainAux, ih]

private lemma mem_dyadicChainAux_iff (v r t : ℕ) (x : ℤ × ℤ × ℤ) :
    x ∈ dyadicChainAux v r t ↔
      ∃ m < t, x = ((v - 2 ^ m * r : ℤ), (v - 2 ^ (m + 1) * r : ℤ), (v : ℤ)) := by
  induction t with
  | zero => simp [dyadicChainAux]
  | succ m ih =>
    simp only [dyadicChainAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl rfl

/-- Recursive construction of a `(0, u)`-mediated triple list containing `v` (`0 < v < u`). -/
def medSeqAux (u v : ℕ) : List (ℤ × ℤ × ℤ) :=
  if 0 < v ∧ v < u then
    if u % 2 = 0 then
      if v = u / 2 then [((u / 2 : ℕ), 0, u)]
      else if v < u / 2 then ((u / 2 : ℕ), 0, u) :: medSeqAux (u / 2) v
      else ((u / 2 : ℕ), 0, u) :: (medSeqAux (u / 2) (v - u / 2)).map (shiftTriple (u / 2))
    else if v % 2 = 0 then
      let kr := splitTwo v
      let k := kr.1
      let r := kr.2
      if v = u - r then ((v : ℤ), (v - r : ℤ), (u : ℤ)) :: dyadicChainAux v r k
      else if v < u - r then
        (((v - r + u) / 2 : ℕ), (v - r : ℤ), (u : ℤ)) ::
          (dyadicChainAux v r k ++ (medSeqAux ((u + r - v) / 2) r).map (shiftTriple (v - r)))
      else
        (((v - r + u) / 2 : ℕ), (v - r : ℤ), (u : ℤ)) ::
          (dyadicChainAux v r k ++
            (medSeqAux ((u + r - v) / 2) ((v + r - u) / 2)).map
              (shiftTriple ((v - r + u) / 2 : ℕ)))
    else (medSeqAux u (u - v)).map (reflectTriple u)
  else []
termination_by (u, v % 2)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hv2r : 2 * (splitTwo v).2 ≤ v := splitTwo_two_mul_le (v := v) (by omega) (by assumption)
    have hr_def : r = (splitTwo v).2 := rfl
    exact Prod.Lex.left _ _ (by omega)
  · have hv2r : 2 * (splitTwo v).2 ≤ v := splitTwo_two_mul_le (v := v) (by omega) (by assumption)
    have hr_def : r = (splitTwo v).2 := rfl
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Construct a `(0, p)`-mediated triple list containing `q` for integers `0 < q < p`. -/
def medSeq (p q : ℕ) : List (ℤ × ℤ × ℤ) :=
  let g := Nat.gcd p q
  if g = 0 then []
  else (medSeqAux (p / g) (q / g)).map (scaleTriple g)

private lemma real_quad_log_step {n u' u k : ℕ} (hu' : 2 ≤ u') (h2u' : 2 * u' ≤ u)
    (h2k : 2 ^ k < u) (hlen : (n : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 u' + 3 / 2) ^ 2) :
    (n : ℝ) + k + 1 + 2 < (1 / 2 : ℝ) * (Real.logb 2 u + 3 / 2) ^ 2 := by
  have hu'_pos : (0 : ℝ) < u' := by positivity
  have hu_pos : (0 : ℝ) < u := by
    have : 4 ≤ u := by omega
    positivity
  have hlog_u' : 1 ≤ Real.logb 2 u' := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hu')
  have hlog_le : Real.logb 2 u' ≤ Real.logb 2 u - 1 := by
    have hdiv : (u' : ℝ) ≤ (u : ℝ) / 2 := by
      have : (2 : ℝ) * u' ≤ u := by exact_mod_cast h2u'
      linarith
    calc
      Real.logb 2 u' ≤ Real.logb 2 ((u : ℝ) / 2) :=
        Real.logb_le_logb_of_le (by norm_num) hu'_pos hdiv
      _ = Real.logb 2 u - Real.logb 2 2 := Real.logb_div hu_pos.ne' (by norm_num)
      _ = Real.logb 2 u - 1 := by rw [Real.logb_self_eq_one (by norm_num)]
  have hsq : (Real.logb 2 u' + 3 / 2) ^ 2 ≤ (Real.logb 2 u + 1 / 2) ^ 2 := by
    have hnonneg : 0 ≤ Real.logb 2 u' + 3 / 2 := by linarith
    have hle1 : Real.logb 2 u' + 3 / 2 ≤ Real.logb 2 u + 1 / 2 := by linarith
    nlinarith
  have hk_lt : (k : ℝ) < Real.logb 2 u := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hu_pos, Real.rpow_natCast]
    exact_mod_cast h2k
  nlinarith

private lemma real_quad_log_two_pow_add_one (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) + 3 < (1 / 2 : ℝ) * (Real.logb 2 (2 ^ k + 1 : ℕ) + 3 / 2) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hlt : (3 / 2 : ℝ) < Real.logb 2 (2 ^ 1 + 1 : ℕ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      have hpow_pos : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h3 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by linarith
      push_cast
      nlinarith
    nlinarith
  · have hu_pos : (0 : ℝ) < (2 ^ k + 1 : ℕ) := by positivity
    have hk_lt : (k : ℝ) < Real.logb 2 (2 ^ k + 1 : ℕ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hu_pos, Real.rpow_natCast]
      push_cast
      linarith
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk_sq : (k : ℝ) + 3 ≤ (1 / 2 : ℝ) * (k + 3 / 2) ^ 2 := by nlinarith
    nlinarith

private lemma coprime_half_left {u v : ℕ} (hcop : Nat.Coprime u v) (h2 : u % 2 = 0) :
    Nat.Coprime (u / 2) v :=
  hcop.coprime_dvd_left ⟨2, by omega⟩

private lemma coprime_sub_half {u v : ℕ} (hcop : Nat.Coprime u v) (h2 : u % 2 = 0)
    (hv : u / 2 < v) : Nat.Coprime (u / 2) (v - u / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let d := Nat.gcd (u / 2) (v - u / 2)
  have hd_u2 : d ∣ u / 2 := Nat.gcd_dvd_left _ _
  have hd_sub : d ∣ v - u / 2 := Nat.gcd_dvd_right _ _
  have hd_v : d ∣ v := by
    have : v = (v - u / 2) + u / 2 := by omega
    exact this ▸ dvd_add hd_sub hd_u2
  have hd_u : d ∣ u := dvd_trans hd_u2 ⟨2, by omega⟩
  have hd_gcd : d ∣ Nat.gcd u v := Nat.dvd_gcd hd_u hd_v
  rw [hcop.gcd_eq_one] at hd_gcd
  exact hne (Nat.eq_one_of_dvd_one hd_gcd)

private lemma isMedTripleList_dyadic_branch {u v r k : ℕ} {s_sub p_sub : ℤ}
    (hk : 1 ≤ k) (hrpos : 0 < r) (hv_eq : v = 2 ^ k * r) (hvu : v < u)
    (hodd_vu : (v - r + u) % 2 = 0) (hr_le_v : r ≤ v) (hvr_lt_u : v - r < u)
    {L_sub : List (ℤ × ℤ × ℤ)} (hL_sub : IsMedTripleList s_sub p_sub L_sub)
    (hs_mem : s_sub = (v - r : ℤ) ∨ s_sub = (((v - r + u) / 2 : ℕ) : ℤ))
    (hp_mem : p_sub = (((v - r + u) / 2 : ℕ) : ℤ) ∨ p_sub = (u : ℤ))
    {t_v : ℤ × ℤ × ℤ} (ht_v_mem : t_v ∈ L_sub) (ht_v_eq : t_v.1 = (v : ℤ)) :
    let res := ((((v - r + u) / 2 : ℕ) : ℤ), (v - r : ℤ), (u : ℤ)) ::
      (dyadicChainAux v r k ++ L_sub)
    IsMedTripleList 0 u res ∧ ∃ t ∈ res, t.1 = (v : ℤ) := by
  let mid : ℤ := ((v - r + u) / 2 : ℕ)
  let res : List (ℤ × ℤ × ℤ) :=
    (mid, (v - r : ℤ), (u : ℤ)) :: (dyadicChainAux v r k ++ L_sub)
  have hmid_mem : (mid, (v - r : ℤ), (u : ℤ)) ∈ res := List.mem_cons_self
  have hvr_mem : ((v - 2 ^ 0 * r : ℤ), (v - 2 ^ 1 * r : ℤ), (v : ℤ)) ∈ res :=
    List.mem_cons_of_mem _ (List.mem_append_left _
      ((mem_dyadicChainAux_iff v r k _).mpr ⟨0, hk, rfl⟩))
  have hv_mem : t_v ∈ res := List.mem_cons_of_mem _ (List.mem_append_right _ ht_v_mem)
  have hchain_le : ∀ m < k, 2 ^ (m + 1) * r ≤ v := fun m hm => by
    rw [hv_eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm)
  have hv_int : (v : ℤ) = (2 ^ k * r : ℕ) := by exact_mod_cast hv_eq
  have hresolve_end : ∀ e : ℤ, (e = (v - r : ℤ) ∨ e = mid) ∨ (e = mid ∨ e = (u : ℤ)) →
      e = 0 ∨ e = (u : ℤ) ∨ ∃ t' ∈ res, t'.1 = e := by
    intro e he
    rcases he with (rfl | rfl) | (rfl | rfl)
    · exact Or.inr (Or.inr ⟨_, hvr_mem, by simp⟩)
    · exact Or.inr (Or.inr ⟨_, hmid_mem, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, hmid_mem, rfl⟩)
    · exact Or.inr (Or.inl rfl)
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ⟨t_v, hv_mem, ht_v_eq⟩⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · dsimp only [mid]; omega
    · rcases List.mem_append.mp ht' with hch | hsh
      · rcases (mem_dyadicChainAux_iff v r k t).mp hch with ⟨m, hm, rfl⟩
        have hle : (2 : ℤ) ^ (m + 1) * (r : ℤ) ≤ v := by exact_mod_cast hchain_le m hm
        have h2m : 2 ^ m * r < 2 ^ (m + 1) * r := by
          rw [Nat.pow_add_one', mul_assoc]
          have := Nat.mul_pos (Nat.pow_pos (a := 2) (n := m) (by norm_num)) hrpos
          omega
        have h2m_int : (2 : ℤ) ^ m * (r : ℤ) < (2 : ℤ) ^ (m + 1) * (r : ℤ) := by
          exact_mod_cast h2m
        have h2m_eq : (2 : ℤ) ^ (m + 1) * (r : ℤ) = 2 * ((2 : ℤ) ^ m * (r : ℤ)) := by ring
        dsimp only
        omega
      · have hbd := hL_sub.2.1 t hsh
        rcases hs_mem with h1 | h1 <;> rcases hp_mem with h2 | h2 <;>
          dsimp only [mid] at * <;> omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inr (Or.inr ⟨_, hvr_mem, by simp⟩)
    · rcases List.mem_append.mp ht' with hch | hsh
      · rcases (mem_dyadicChainAux_iff v r k t).mp hch with ⟨m, hm, rfl⟩
        by_cases hm1 : m + 1 = k
        · exact Or.inl (by dsimp only; rw [hm1, hv_int]; push_cast; ring)
        · exact Or.inr (Or.inr ⟨((v - 2 ^ (m + 1) * r : ℤ), (v - 2 ^ (m + 2) * r : ℤ), v),
            List.mem_cons_of_mem _ (List.mem_append_left _
              ((mem_dyadicChainAux_iff v r k _).mpr ⟨m + 1, by omega, rfl⟩)), rfl⟩)
      · rcases hL_sub.2.2.1 t hsh with h | h | ⟨t', ht'mem, ht'eq⟩
        · rw [h]; exact hresolve_end s_sub (Or.inl hs_mem)
        · rw [h]; exact hresolve_end p_sub (Or.inr hp_mem)
        · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ (List.mem_append_right _ ht'mem),
            ht'eq⟩)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_append.mp ht' with hch | hsh
      · rcases (mem_dyadicChainAux_iff v r k t).mp hch with ⟨m, hm, rfl⟩
        exact Or.inr (Or.inr ⟨_, hv_mem, ht_v_eq⟩)
      · rcases hL_sub.2.2.2 t hsh with h | h | ⟨t', ht'mem, ht'eq⟩
        · rw [h]; exact hresolve_end s_sub (Or.inl hs_mem)
        · rw [h]; exact hresolve_end p_sub (Or.inr hp_mem)
        · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ (List.mem_append_right _ ht'mem),
            ht'eq⟩)

private lemma medSeqAux_spec (u v : ℕ) (hv0 : 0 < v) (hvu : v < u) (hcop : Nat.Coprime u v) :
    IsMedTripleList 0 u (medSeqAux u v) ∧
      (∃ t ∈ medSeqAux u v, t.1 = (v : ℤ)) ∧
      ((medSeqAux u v).length : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 u + 3 / 2) ^ 2 := by
  suffices hmain : ∀ u : ℕ, ∀ v : ℕ, 0 < v → v < u → Nat.Coprime u v →
      IsMedTripleList 0 u (medSeqAux u v) ∧
        (∃ t ∈ medSeqAux u v, t.1 = (v : ℤ)) ∧
        ((medSeqAux u v).length : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 u + 3 / 2) ^ 2 from
    hmain u v hv0 hvu hcop
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have h_even : ∀ v : ℕ, 0 < v → v < u → Nat.Coprime u v → (u % 2 = 0 ∨ v % 2 = 0) →
        IsMedTripleList 0 u (medSeqAux u v) ∧
          (∃ t ∈ medSeqAux u v, t.1 = (v : ℤ)) ∧
          ((medSeqAux u v).length : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 u + 3 / 2) ^ 2 := by
      intro v hv0 hvu hcop hpar
      rw [medSeqAux, ite_eq_left ⟨hv0, hvu⟩]
      by_cases h2u : u % 2 = 0
      · rw [ite_eq_left h2u]
        by_cases hveq : v = u / 2
        · rw [ite_eq_left hveq]
          have hu2 : u = 2 := by
            have hd : v ∣ u := ⟨2, by omega⟩
            have hgcd : Nat.gcd u v = v := Nat.gcd_eq_right hd
            rw [hcop.gcd_eq_one] at hgcd
            omega
          subst hu2
          have hveq1 : v = 1 := by omega
          subst hveq1
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, ⟨(1, 0, 2), by simp, rfl⟩, ?_⟩
          · intro t ht; simp only [List.mem_singleton] at ht; subst ht; norm_num
          · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl
          · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inr (Or.inl rfl)
          · norm_num [Real.logb_self_eq_one]
        · rw [ite_eq_right hveq]
          by_cases hvlt : v < u / 2
          · rw [ite_eq_left hvlt]
            have hu4 : 4 ≤ u := by omega
            obtain ⟨ihMed, ⟨t₀, ht₀, ht₀eq⟩, ihLen⟩ :=
              ih (u / 2) (by omega) v hv0 hvlt (coprime_half_left hcop h2u)
            refine ⟨⟨by omega, ?_, ?_, ?_⟩, ⟨t₀, List.mem_cons_of_mem _ ht₀, ht₀eq⟩, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · dsimp only; omega
              · have := ihMed.2.1 t ht'; omega
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inl rfl
              · rcases ihMed.2.2.1 t ht' with h | h | ⟨t', ht'mem, ht'eq⟩
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨((u / 2 : ℕ), 0, u), List.mem_cons_self, h.symm⟩)
                · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ ht'mem, ht'eq⟩)
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inr (Or.inl rfl)
              · rcases ihMed.2.2.2 t ht' with h | h | ⟨t', ht'mem, ht'eq⟩
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨((u / 2 : ℕ), 0, u), List.mem_cons_self, h.symm⟩)
                · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ ht'mem, ht'eq⟩)
            · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              have hstep := real_quad_log_step (u' := u / 2) (u := u) (k := 0)
                (by omega) (by omega) (by omega) ihLen
              simpa using hstep
          · rw [ite_eq_right hvlt]
            have hu4 : 4 ≤ u := by omega
            obtain ⟨ihMed, ⟨t₀, ht₀, ht₀eq⟩, ihLen⟩ :=
              ih (u / 2) (by omega) (v - u / 2) (by omega) (by omega)
                (coprime_sub_half hcop h2u (by omega))
            have hshift := isMedTripleList_map_shift (r := (u / 2 : ℕ)) ihMed
            refine ⟨⟨by omega, ?_, ?_, ?_⟩,
              ⟨shiftTriple (u / 2 : ℕ) t₀, List.mem_cons_of_mem _ (List.mem_map_of_mem ht₀),
                by simp only [shiftTriple]; omega⟩, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · dsimp only; omega
              · have := hshift.2.1 t ht'; omega
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inl rfl
              · rcases hshift.2.2.1 t ht' with h | h | ⟨t', ht'mem, ht'eq⟩
                · exact Or.inr (Or.inr ⟨((u / 2 : ℕ), 0, u), List.mem_cons_self, by simp; omega⟩)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ ht'mem, ht'eq⟩)
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inr (Or.inl rfl)
              · rcases hshift.2.2.2 t ht' with h | h | ⟨t', ht'mem, ht'eq⟩
                · exact Or.inr (Or.inr ⟨((u / 2 : ℕ), 0, u), List.mem_cons_self, by simp; omega⟩)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ ht'mem, ht'eq⟩)
            · simp only [List.length_cons, List.length_map, Nat.cast_add, Nat.cast_one]
              have hstep := real_quad_log_step (u' := u / 2) (u := u) (k := 0)
                (by omega) (by omega) (by omega) ihLen
              simpa using hstep
      · have h2v : v % 2 = 0 := hpar.resolve_left h2u
        rw [ite_eq_right h2u, ite_eq_left h2v]
        dsimp only
        obtain ⟨hrodd, hrpos, hv_eq, hk1⟩ := splitTwo_spec hv0
        have hk : 1 ≤ (splitTwo v).1 := hk1 h2v
        set k := (splitTwo v).1
        set r := (splitTwo v).2
        by_cases hveq : v = u - r
        · rw [ite_eq_left hveq]
          have hr1 : r = 1 := by
            have hr_v : r ∣ v := ⟨2 ^ k, by rw [hv_eq, mul_comm]⟩
            have hr_u : r ∣ u := by
              have : u = v + r := by omega
              exact this ▸ dvd_add hr_v (dvd_refl r)
            exact Nat.eq_one_of_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hr_u hr_v)
          have hchain_mem : ∀ m < k, 2 ^ (m + 1) * r ≤ v := fun m hm => by
            rw [hv_eq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm)
          have hv_int : (v : ℤ) = (2 ^ k * r : ℕ) := by exact_mod_cast hv_eq
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, ⟨(v, v - r, u), List.mem_cons_self, rfl⟩, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · dsimp only; omega
            · rcases (mem_dyadicChainAux_iff v r k t).mp ht' with ⟨m, hm, rfl⟩
              have hle : (2 : ℤ) ^ (m + 1) * (r : ℤ) ≤ v := by exact_mod_cast hchain_mem m hm
              have h2m : 2 ^ m * r < 2 ^ (m + 1) * r := by
                rw [Nat.pow_add_one', mul_assoc]
                have := Nat.mul_pos (Nat.pow_pos (a := 2) (n := m) (by norm_num)) hrpos
                omega
              have h2m_int : (2 : ℤ) ^ m * (r : ℤ) < (2 : ℤ) ^ (m + 1) * (r : ℤ) := by
                exact_mod_cast h2m
              have h2m_eq : (2 : ℤ) ^ (m + 1) * (r : ℤ) = 2 * ((2 : ℤ) ^ m * (r : ℤ)) := by ring
              dsimp only
              omega
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inr (Or.inr ⟨((v - 2 ^ 0 * r : ℤ), (v - 2 ^ 1 * r : ℤ), v),
                List.mem_cons_of_mem _ ((mem_dyadicChainAux_iff v r k _).mpr ⟨0, hk, rfl⟩),
                by simp⟩)
            · rcases (mem_dyadicChainAux_iff v r k t).mp ht' with ⟨m, hm, rfl⟩
              by_cases hm1 : m + 1 = k
              · exact Or.inl (by dsimp only; rw [hm1, hv_int]; push_cast; ring)
              · exact Or.inr (Or.inr ⟨((v - 2 ^ (m + 1) * r : ℤ), (v - 2 ^ (m + 2) * r : ℤ), v),
                  List.mem_cons_of_mem _ ((mem_dyadicChainAux_iff v r k _).mpr
                    ⟨m + 1, by omega, rfl⟩), rfl⟩)
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inr (Or.inl rfl)
            · rcases (mem_dyadicChainAux_iff v r k t).mp ht' with ⟨m, hm, rfl⟩
              exact Or.inr (Or.inr ⟨(v, v - r, u), List.mem_cons_self, rfl⟩)
          · simp only [List.length_cons, length_dyadicChainAux]
            have hv2k : v = 2 ^ k := by simpa [hr1] using hv_eq
            have hueq : u = 2 ^ k + 1 := by omega
            rw [hueq]
            push_cast
            have hlt := real_quad_log_two_pow_add_one k hk
            push_cast at hlt
            linarith
        · rw [ite_eq_right hveq]
          have h2r_le_v : 2 * r ≤ v := splitTwo_two_mul_le hv0 h2v
          have hur_even : (u + r - v) % 2 = 0 := by
            have : r % 2 = 1 := Nat.odd_iff.mp hrodd; omega
          have hvu_even : (v - r + u) % 2 = 0 := by
            have : r % 2 = 1 := Nat.odd_iff.mp hrodd; omega
          have h2k_lt : 2 ^ k < u := by
            calc
              2 ^ k ≤ 2 ^ k * r := Nat.le_mul_of_pos_right _ hrpos
              _ = v := hv_eq.symm
              _ < u := hvu
          by_cases hvlt : v < u - r
          · rw [ite_eq_left hvlt]
            let u' := (u + r - v) / 2
            have hru' : r < u' := by omega
            have h2u'_lt : 2 * u' < u := by omega
            have hcop' : Nat.Coprime u' r := by
              rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
              let d := Nat.gcd u' r
              have hd_u' : d ∣ u' := Nat.gcd_dvd_left _ _
              have hd_r : d ∣ r := Nat.gcd_dvd_right _ _
              have hd_v : d ∣ v := by rw [hv_eq]; exact dvd_mul_of_dvd_right hd_r _
              have h₂ := dvd_add (dvd_mul_of_dvd_right hd_u' 2) hd_v
              have hd_u : d ∣ u := by
                have : u + r = 2 * u' + v := by omega
                exact (Nat.dvd_add_left hd_r).mp (this ▸ h₂)
              have := Nat.dvd_gcd hd_u hd_v
              rw [hcop.gcd_eq_one] at this
              exact hne (Nat.eq_one_of_dvd_one this)
            obtain ⟨ihMed, ⟨t₀, ht₀, ht₀eq⟩, ihLen⟩ := ih u' (by omega) r hrpos hru' hcop'
            have hshift := isMedTripleList_map_shift (r := (v - r : ℤ)) ihMed
            have hbr := isMedTripleList_dyadic_branch hk hrpos hv_eq hvu hvu_even
              (by omega) (by omega) hshift (Or.inl (by omega)) (Or.inl (by omega))
              (List.mem_map_of_mem ht₀) (by simp only [shiftTriple]; omega)
            refine ⟨hbr.1, hbr.2, ?_⟩
            simp only [List.length_cons, List.length_append, length_dyadicChainAux, List.length_map]
            have hstep := real_quad_log_step (u' := u') (u := u) (k := k)
              (by omega) (by omega) h2k_lt ihLen
            push_cast; linarith
          · rw [ite_eq_right hvlt]
            let u' := (u + r - v) / 2
            let v' := (v + r - u) / 2
            have hvru_even : (v + r - u) % 2 = 0 := by
              have : r % 2 = 1 := Nat.odd_iff.mp hrodd; omega
            have hv'_pos : 0 < v' := by omega
            have hv'u' : v' < u' := by omega
            have h2u'_lt : 2 * u' < u := by omega
            have hcop' : Nat.Coprime u' v' := by
              rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
              let d := Nat.gcd u' v'
              have hd_u' : d ∣ u' := Nat.gcd_dvd_left _ _
              have hd_v' : d ∣ v' := Nat.gcd_dvd_right _ _
              have hd_r : d ∣ r := by
                have : r = u' + v' := by omega
                exact this ▸ dvd_add hd_u' hd_v'
              have hd_v : d ∣ v := by rw [hv_eq]; exact dvd_mul_of_dvd_right hd_r _
              have h₂ := dvd_add (dvd_mul_of_dvd_right hd_u' 2) hd_v
              have hd_u : d ∣ u := by
                have : u + r = 2 * u' + v := by omega
                exact (Nat.dvd_add_left hd_r).mp (this ▸ h₂)
              have := Nat.dvd_gcd hd_u hd_v
              rw [hcop.gcd_eq_one] at this
              exact hne (Nat.eq_one_of_dvd_one this)
            obtain ⟨ihMed, ⟨t₀, ht₀, ht₀eq⟩, ihLen⟩ :=
              ih u' (by omega) v' hv'_pos hv'u' hcop'
            let mid := (v - r + u) / 2
            have hshift := isMedTripleList_map_shift (r := (mid : ℤ)) ihMed
            have hbr := isMedTripleList_dyadic_branch hk hrpos hv_eq hvu hvu_even
              (by omega) (by omega) hshift (Or.inr (by omega)) (Or.inr (by omega))
              (List.mem_map_of_mem ht₀) (by simp only [shiftTriple]; omega)
            refine ⟨hbr.1, hbr.2, ?_⟩
            simp only [List.length_cons, List.length_append, length_dyadicChainAux, List.length_map]
            have hstep := real_quad_log_step (u' := u') (u := u) (k := k)
              (by omega) (by omega) h2k_lt ihLen
            push_cast; linarith
    intro v hv0 hvu hcop
    by_cases hu2 : u % 2 = 0
    · exact h_even v hv0 hvu hcop (Or.inl hu2)
    · by_cases hv2 : v % 2 = 0
      · exact h_even v hv0 hvu hcop (Or.inr hv2)
      · have huv_even : (u - v) % 2 = 0 := by omega
        have hcop' : Nat.Coprime u (u - v) := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          let d := Nat.gcd u (u - v)
          have hd_u : d ∣ u := Nat.gcd_dvd_left _ _
          have hd_v : d ∣ v := by
            have : v = u - (u - v) := by omega
            exact this ▸ Nat.dvd_sub hd_u (Nat.gcd_dvd_right _ _)
          have := Nat.dvd_gcd hd_u hd_v
          rw [hcop.gcd_eq_one] at this
          exact hne (Nat.eq_one_of_dvd_one this)
        obtain ⟨ihMed, ⟨t₀, ht₀, ht₀eq⟩, ihLen⟩ :=
          h_even (u - v) (by omega) (by omega) hcop' (Or.inr huv_even)
        rw [medSeqAux, ite_eq_left ⟨hv0, hvu⟩, ite_eq_right hu2, ite_eq_right hv2]
        refine ⟨isMedTripleList_map_reflect ihMed,
          ⟨reflectTriple u t₀, List.mem_map_of_mem ht₀, by simp only [reflectTriple]; omega⟩, ?_⟩
        simpa using ihLen

private lemma medSeqAux_gcd_spec {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    let g := Nat.gcd p q
    0 < g ∧ g ∣ p ∧ g ∣ q ∧
      IsMedTripleList 0 ((p / g : ℕ) : ℤ) (medSeqAux (p / g) (q / g)) ∧
      (∃ t ∈ medSeqAux (p / g) (q / g), t.1 = ((q / g : ℕ) : ℤ)) ∧
      ((medSeqAux (p / g) (q / g)).length : ℝ) + 2 <
        (1 / 2 : ℝ) * (Real.logb 2 (p / g : ℕ) + 3 / 2) ^ 2 := by
  let g := Nat.gcd p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hq
  have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p q
  have hcop : Nat.Coprime (p / g) (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hqp' : q / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_dvd_p hqp
  obtain ⟨hmed, hmem, hlen⟩ := medSeqAux_spec (p / g) (q / g) hq'_pos hqp' hcop
  exact ⟨hg_pos, hg_dvd_p, hg_dvd_q, hmed, hmem, hlen⟩

theorem medSeq_isMedTripleList {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    IsMedTripleList 0 p (medSeq p q) := by
  obtain ⟨hg_pos, hg_dvd_p, _, hmed, _, _⟩ := medSeqAux_gcd_spec hq hqp
  rw [medSeq, ite_eq_right hg_pos.ne']
  have hsc := isMedTripleList_map_scale (g := (Nat.gcd p q : ℤ)) (by positivity) hmed
  have hgp : (Nat.gcd p q : ℤ) * (p / Nat.gcd p q : ℕ) = p := by
    exact_mod_cast Nat.mul_div_cancel' hg_dvd_p
  rw [mul_zero, hgp] at hsc
  exact hsc

theorem mem_map_fst_medSeq {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    ∃ t ∈ medSeq p q, t.1 = (q : ℤ) := by
  obtain ⟨hg_pos, _, hg_dvd_q, _, ⟨t, ht, hteq⟩, _⟩ := medSeqAux_gcd_spec hq hqp
  rw [medSeq, ite_eq_right hg_pos.ne']
  refine ⟨scaleTriple (Nat.gcd p q) t, List.mem_map_of_mem ht, ?_⟩
  simp only [scaleTriple, hteq]
  exact_mod_cast Nat.mul_div_cancel' hg_dvd_q

theorem medSeq_length_add_two_lt {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    ((medSeq p q).length : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 p + 3 / 2) ^ 2 := by
  obtain ⟨hg_pos, _, _, _, _, hlen⟩ := medSeqAux_gcd_spec hq hqp
  rw [medSeq, ite_eq_right hg_pos.ne', List.length_map]
  set g := Nat.gcd p q
  have hup : p / g ≤ p := Nat.div_le_self p g
  have hu2 : 2 ≤ p / g := by
    have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left p q
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p q
    have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
    have hqp' : q / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_dvd_p hqp
    omega
  have hlog_u : 1 ≤ Real.logb 2 (p / g : ℕ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hu2)
  have hlog_le : Real.logb 2 (p / g : ℕ) ≤ Real.logb 2 p :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hup)
  have hsq : (Real.logb 2 (p / g : ℕ) + 3 / 2) ^ 2 ≤ (Real.logb 2 p + 3 / 2) ^ 2 := by
    nlinarith
  nlinarith

/-- For integers `0 < q < p`, `medSeq p q` yields a `(0, p)`-mediated sequence containing `q` of
cardinality strictly less than `(1 / 2) * (Real.logb 2 p + 3 / 2) ^ 2`. -/
theorem exists_isMediatedSeq_card_lt {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    ∃ A : Finset ℤ, IsMediatedSeq 0 p A ∧ (q : ℤ) ∈ A ∧
      (A.card : ℝ) < (1 / 2 : ℝ) * (Real.logb 2 p + 3 / 2) ^ 2 := by
  let A : Finset ℤ := insert 0 (insert (p : ℤ) ((medSeq p q).map Prod.fst).toFinset)
  refine ⟨A, isMediatedSeq_toFinset_of_isMedTripleList (medSeq_isMedTripleList hq hqp), ?_, ?_⟩
  · obtain ⟨t, ht, hteq⟩ := mem_map_fst_medSeq hq hqp
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, hteq⟩)))
  · have hcard : (A.card : ℝ) ≤ (medSeq p q).length + 2 := by
      exact_mod_cast card_toFinset_of_isMedTripleList_le 0 p (medSeq p q)
    exact lt_of_le_of_lt hcard (medSeq_length_add_two_lt hq hqp)

end Optimization.SONC
