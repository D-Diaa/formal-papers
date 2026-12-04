/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech
public import PaperLib.NumberTheory.Padics.BinomialPowerSeries

import Mathlib.FieldTheory.Finite.Basic

/-!
# Skolem Zero Sets: Shifts, Chabauty Coset Traces, and Explicit $p$-Adic Interpolation

This module extends `PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech` with structural
closure properties of Skolem zero sets (`LinearRecurrence.IsSkolemZeroSet`), Chabauty's cyclic
subgroup coset trace (`LinearRecurrence.intCosetTrace`), the Strassmann zero-set dichotomy for
sequences interpolated by restricted power series over complete ultrametric characteristic-zero
fields, explicit $p$-adic unit congruences (including the sharp $p = 2$ case), and explicit
restricted power-series interpolation (`LinearRecurrence.expPolySliceSeries`) for $p$-adic
exponential polynomials and linear recurrences over $\mathbb{Q}_p$.

## Main declarations

* `LinearRecurrence.self_mem_arithProg`, `LinearRecurrence.arithProg_zero`,
  `LinearRecurrence.arithProg_zero_one`, `LinearRecurrence.infinite_arithProg_of_pos`:
  arithmetic-progression helper API.
* `LinearRecurrence.isSkolemZeroSet_empty`, `LinearRecurrence.isSkolemZeroSet_univ`,
  `LinearRecurrence.IsSkolemZeroSet.image_add`,
  `LinearRecurrence.isSkolemZeroSet_preimage_add_iff`,
  `LinearRecurrence.isSkolemZeroSet_of_forall_mod_finite_or_univ`,
  `LinearRecurrence.IsSkolemZeroSet.exists_pos_arithProg_subset_of_infinite`,
  `LinearRecurrence.IsSkolemZeroSet.exists_arithProg_subset_of_infinite`:
  closure under shifts and residue-class decompositions, and arithmetic-progression extraction.
* `LinearRecurrence.intCosetTrace`, `LinearRecurrence.intCosetTrace_def`,
  `LinearRecurrence.mem_intCosetTrace_iff`,
  `LinearRecurrence.mem_intCosetTrace_iff_neg_add`,
  `LinearRecurrence.intCosetTrace_eq_empty_or_arithProg`,
  `LinearRecurrence.isSkolemZeroSet_intCosetTrace`,
  `LinearRecurrence.isSkolemZeroSet_biUnion_intCosetTrace`:
  Chabauty's return-time trace of a cyclic semigroup in a coset of an additive subgroup.
* `LinearRecurrence.finite_or_univ_zeroSet_of_isRestricted_evalAt`,
  `LinearRecurrence.isSkolemZeroSet_zeroSet_of_piecewise_isRestricted`:
  Strassmann dichotomy and piecewise restricted-series criterion over any complete ultrametric
  normed field of characteristic zero.
* `LinearRecurrence.norm_pow_sub_one_le_inv_of_norm_eq_one`,
  `LinearRecurrence.norm_sq_sub_one_le_inv_four_of_norm_eq_one`,
  `LinearRecurrence.isLogExpConvergent_pow_sub_one_of_norm_eq_one`:
  $p$-adic unit congruences into the sharp logarithm-exponential convergence disc.
* `LinearRecurrence.expPolySliceSeries`, `LinearRecurrence.expPolySliceSeries_def`,
  `LinearRecurrence.isRestricted_one_expPolySliceSeries`,
  `LinearRecurrence.evalAt_expPolySliceSeries_natCast`,
  `LinearRecurrence.isSkolemZeroSet_zeroSet_expPoly_padic`,
  `LinearRecurrence.IsSolution.isSkolemZeroSet_zeroSet_padic`,
  `LinearRecurrence.IsSolution.exists_arithProg_zero_of_infinite_padic`,
  `LinearRecurrence.IsSolution.isSkolemZeroSet_zeroSet_of_injective_padic`:
  explicit $p$-adic exponential-polynomial interpolation and Skolem–Mahler–Lech transfer along
  injective ring homomorphisms into $\mathbb{Q}_p$.
* `LinearRecurrence.not_isSkolemZeroSet_squares`,
  `LinearRecurrence.norm_three_sub_one_padicTwo`,
  `LinearRecurrence.not_isLogExpConvergent_three_sub_one_padicTwo`,
  `LinearRecurrence.isLogExpConvergent_three_sq_sub_one_padicTwo`:
  negative example and $p = 2$ sharpness results.
-/

public section

open Finset Polynomial

namespace LinearRecurrence

/-! ### 1. Structural closure properties of Skolem zero sets -/

section SkolemZeroSetClosure

theorem self_mem_arithProg (a d : ℕ) : a ∈ arithProg a d :=
  ⟨0, by simp⟩

@[simp]
theorem arithProg_zero (a : ℕ) : arithProg a 0 = {a} := by
  ext n
  simp [mem_arithProg_iff]

@[simp]
theorem arithProg_zero_one : arithProg 0 1 = Set.univ := by
  ext n
  simp [mem_arithProg_iff]

/-- Every arithmetic progression with positive step `0 < d` is infinite. -/
theorem infinite_arithProg_of_pos (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (arithProg a d).Infinite := by
  have hrange : arithProg a d = Set.range (fun k : ℕ ↦ a + d * k) := by
    ext n
    simp [mem_arithProg_iff, eq_comm]
  rw [hrange]
  refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

@[simp]
theorem isSkolemZeroSet_empty : IsSkolemZeroSet (∅ : Set ℕ) :=
  isSkolemZeroSet_finite Set.finite_empty

@[simp]
theorem isSkolemZeroSet_univ : IsSkolemZeroSet (Set.univ : Set ℕ) := by
  rw [← arithProg_zero_one]
  exact isSkolemZeroSet_arithProg 0 one_pos

private lemma image_add_arithProg (a d k : ℕ) :
    (· + k) '' arithProg a d = arithProg (a + k) d := by
  ext n
  simp only [Set.mem_image, mem_arithProg_iff]
  constructor
  · rintro ⟨m, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, by ring⟩
  · rintro ⟨j, rfl⟩
    exact ⟨a + d * j, ⟨j, rfl⟩, by ring⟩

/-- Translating a Skolem zero set forward by `k` produces a Skolem zero set. -/
theorem IsSkolemZeroSet.image_add {S : Set ℕ} (hS : IsSkolemZeroSet S) (k : ℕ) :
    IsSkolemZeroSet ((· + k) '' S) := by
  classical
  obtain ⟨F, P, hP, rfl⟩ := hS
  refine ⟨F.image (· + k), P.image (fun ad ↦ (ad.1 + k, ad.2)), ?_, ?_⟩
  · intro ad had
    obtain ⟨ad', had', rfl⟩ := Finset.mem_image.mp had
    exact hP ad' had'
  · rw [Set.image_union, Set.image_iUnion₂, Finset.coe_image]
    congr 1
    ext n
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, image_add_arithProg]
    constructor
    · rintro ⟨ad, had, hn⟩
      exact ⟨(ad.1 + k, ad.2), ⟨ad, had, rfl⟩, hn⟩
    · rintro ⟨_, ⟨ad, had, rfl⟩, hn⟩
      exact ⟨ad, had, hn⟩

private lemma preimage_add_arithProg (a : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∃ a' : ℕ, {m : ℕ | m + k ∈ arithProg a d} = arithProg a' d := by
  by_cases hka : k ≤ a
  · refine ⟨a - k, ?_⟩
    ext m
    simp only [Set.mem_ofPred_eq, mem_arithProg_iff]
    refine exists_congr fun j ↦ ?_
    omega
  · set q := (k - a + d - 1) / d
    have hdiv : d * q + (k - a + d - 1) % d = k - a + d - 1 := Nat.div_add_mod _ d
    have hmod : (k - a + d - 1) % d < d := Nat.mod_lt _ hd
    have hq_ge : k ≤ a + d * q := by omega
    have hq_min : ∀ j : ℕ, k ≤ a + d * j → q ≤ j := by
      intro j hj
      by_contra hlt
      push Not at hlt
      have h1 : d * (j + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
      rw [mul_add, mul_one] at h1
      omega
    refine ⟨a + d * q - k, ?_⟩
    ext m
    simp only [Set.mem_ofPred_eq, mem_arithProg_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hqj : q ≤ j := hq_min j (by omega)
      refine ⟨j - q, ?_⟩
      have hmul : d * q + d * (j - q) = d * j := by
        rw [← mul_add, Nat.add_sub_cancel' hqj]
      omega
    · rintro ⟨j, rfl⟩
      refine ⟨q + j, ?_⟩
      rw [mul_add]
      omega

/-- Shifting indices by `k` preserves and reflects Skolem zero sets: `{n | n + k ∈ S}` is a
Skolem zero set if and only if `S` is a Skolem zero set. -/
theorem isSkolemZeroSet_preimage_add_iff (S : Set ℕ) (k : ℕ) :
    IsSkolemZeroSet {n : ℕ | n + k ∈ S} ↔ IsSkolemZeroSet S := by
  constructor
  · intro hshift
    have hsplit : S = (S ∩ Set.Iio k) ∪ (· + k) '' {n : ℕ | n + k ∈ S} := by
      ext n
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hn
        by_cases hnk : n < k
        · exact Or.inl ⟨hn, hnk⟩
        · exact Or.inr ⟨n - k, by simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hnk)] using hn,
            Nat.sub_add_cancel (Nat.le_of_not_lt hnk)⟩
      · rintro (⟨hn, _⟩ | ⟨m, hm, rfl⟩)
        · exact hn
        · exact hm
    rw [hsplit]
    exact (isSkolemZeroSet_finite ((Set.finite_Iio k).subset Set.inter_subset_right)).union
      (hshift.image_add k)
  · intro hS
    obtain ⟨F, P, hP, rfl⟩ := hS
    have hEq : {n : ℕ | n + k ∈ (F : Set ℕ) ∪ ⋃ ad ∈ P, arithProg ad.1 ad.2} =
        ((· + k) ⁻¹' (F : Set ℕ)) ∪ ⋃ ad ∈ P, {n : ℕ | n + k ∈ arithProg ad.1 ad.2} := by
      ext n
      simp
    rw [hEq]
    refine (isSkolemZeroSet_finite
      (F.finite_toSet.preimage (add_left_injective k).injOn)).union ?_
    refine isSkolemZeroSet_biUnion P fun ad had ↦ ?_
    obtain ⟨a', ha'⟩ := preimage_add_arithProg ad.1 (hP ad had) k
    rw [ha']
    exact isSkolemZeroSet_arithProg a' (hP ad had)

/-- **Congruence-class decomposition criterion**: if `0 < N` and for every residue `r < N` the
slice `{k | N * k + r ∈ S}` is either finite or all of `ℕ`, then `S` is a Skolem zero set. -/
theorem isSkolemZeroSet_of_forall_mod_finite_or_univ {S : Set ℕ} {N : ℕ} (hN : 0 < N)
    (h : ∀ r < N, {k : ℕ | N * k + r ∈ S}.Finite ∨ {k : ℕ | N * k + r ∈ S} = Set.univ) :
    IsSkolemZeroSet S := by
  have hdecomp : S = ⋃ r ∈ Finset.range N,
      (fun k : ℕ ↦ N * k + r) '' {k : ℕ | N * k + r ∈ S} := by
    ext n
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hn
      refine ⟨n % N, Nat.mod_lt n hN, n / N, ?_, ?_⟩
      · rwa [Nat.div_add_mod n N]
      · exact Nat.div_add_mod n N
    · rintro ⟨r, _, k, hk, rfl⟩
      exact hk
  rw [hdecomp]
  refine isSkolemZeroSet_biUnion (Finset.range N) fun r hr ↦ ?_
  rcases h r (Finset.mem_range.mp hr) with hfin | huniv
  · exact isSkolemZeroSet_finite (hfin.image _)
  · rw [huniv]
    have himg : (fun k : ℕ ↦ N * k + r) '' Set.univ = arithProg r N := by
      ext n
      simp [mem_arithProg_iff, add_comm, eq_comm]
    rw [himg]
    exact isSkolemZeroSet_arithProg r hN

/-- Every infinite Skolem zero set contains an infinite arithmetic progression with positive
step. -/
theorem IsSkolemZeroSet.exists_pos_arithProg_subset_of_infinite {S : Set ℕ}
    (hS : IsSkolemZeroSet S) (hinf : S.Infinite) :
    ∃ l d : ℕ, 0 < d ∧ arithProg l d ⊆ S := by
  obtain ⟨F, P, hP, rfl⟩ := hS
  have hPne : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hinf
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty] at hinf
    exact hinf F.finite_toSet
  obtain ⟨⟨l, d⟩, hld⟩ := hPne
  refine ⟨l, d, hP (l, d) hld, fun n hn ↦ ?_⟩
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨(l, d), hld, hn⟩)

/-- Every infinite Skolem zero set contains all terms `l + d * k` for some `l : ℕ` and `0 < d`. -/
theorem IsSkolemZeroSet.exists_arithProg_subset_of_infinite {S : Set ℕ}
    (hS : IsSkolemZeroSet S) (hinf : S.Infinite) :
    ∃ l d : ℕ, 0 < d ∧ ∀ k : ℕ, l + d * k ∈ S := by
  obtain ⟨l, d, hd, hsub⟩ := hS.exists_pos_arithProg_subset_of_infinite hinf
  exact ⟨l, d, hd, fun k ↦ hsub ⟨k, rfl⟩⟩

end SkolemZeroSetClosure

/-! ### 2. Chabauty's cyclic subgroup coset trace -/

section CosetTrace

variable {G : Type*} [AddGroup G]

/-- The return-time set `{n : ℕ | n • g ∈ x + H}` of the cyclic semigroup generated by `g` in the
left coset `x + H` of an additive subgroup `H ≤ G`. -/
@[expose]
def intCosetTrace (g x : G) (H : AddSubgroup G) : Set ℕ :=
  {n : ℕ | n • g ∈ (x + ·) '' (H : Set G)}

/-- Definitional unfolding of `LinearRecurrence.intCosetTrace`. -/
theorem intCosetTrace_def (g x : G) (H : AddSubgroup G) :
    intCosetTrace g x H = {n : ℕ | n • g ∈ (x + ·) '' (H : Set G)} :=
  rfl

@[simp, grind =]
theorem mem_intCosetTrace_iff {g x : G} {H : AddSubgroup G} {n : ℕ} :
    n ∈ intCosetTrace g x H ↔ n • g ∈ (x + ·) '' (H : Set G) :=
  Iff.rfl

/-- Membership in `intCosetTrace g x H` rewritten as `-x + n • g ∈ H`. -/
theorem mem_intCosetTrace_iff_neg_add {g x : G} {H : AddSubgroup G} {n : ℕ} :
    n ∈ intCosetTrace g x H ↔ -x + n • g ∈ H := by
  simp only [mem_intCosetTrace_iff, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, hEq⟩
    simpa [← hEq] using hh
  · intro h
    exact ⟨-x + n • g, h, by simp⟩

/-- **Chabauty's coset trace structure**: for any `g, x : G` and `H : AddSubgroup G`, the return
set `intCosetTrace g x H` is either empty or an arithmetic progression `arithProg a d` (with
`d = 0` for a singleton when no positive multiple of `g` lies in `H`). -/
theorem intCosetTrace_eq_empty_or_arithProg (g x : G) (H : AddSubgroup G) :
    intCosetTrace g x H = ∅ ∨ ∃ a d : ℕ, intCosetTrace g x H = arithProg a d := by
  classical
  by_cases hne : (intCosetTrace g x H).Nonempty
  · right
    set a := Nat.find hne
    have ha : a ∈ intCosetTrace g x H := Nat.find_spec hne
    have ha_min : ∀ m : ℕ, m ∈ intCosetTrace g x H → a ≤ m := fun _ hm ↦ Nat.find_min' hne hm
    have hdiff : ∀ m : ℕ, m ∈ intCosetTrace g x H → (m - a) • g ∈ H := by
      intro m hm
      have hma : a ≤ m := ha_min m hm
      have h1 : -x + a • g ∈ H := mem_intCosetTrace_iff_neg_add.mp ha
      have h2 : -x + m • g ∈ H := mem_intCosetTrace_iff_neg_add.mp hm
      have hsub : -(-x + a • g) + (-x + m • g) ∈ H := H.add_mem (H.neg_mem h1) h2
      have hsimp : -(-x + a • g) + (-x + m • g) = (m - a) • g := by
        rw [neg_add_rev, neg_neg, add_assoc, ← add_assoc x, add_neg_cancel, zero_add]
        have hadd : a • g + (m - a) • g = m • g := by
          rw [← add_nsmul, Nat.add_sub_cancel' hma]
        rw [← hadd, neg_add_cancel_left]
      rwa [hsimp] at hsub
    by_cases hper : ∃ d : ℕ, 0 < d ∧ d • g ∈ H
    · set d := Nat.find hper
      have hd_spec : 0 < d ∧ d • g ∈ H := Nat.find_spec hper
      have hd_pos : 0 < d := hd_spec.1
      have hd_mem : d • g ∈ H := hd_spec.2
      refine ⟨a, d, ?_⟩
      ext m
      rw [mem_intCosetTrace_iff_neg_add, mem_arithProg_iff]
      constructor
      · intro hm
        have hm' : m ∈ intCosetTrace g x H := mem_intCosetTrace_iff_neg_add.mpr hm
        have hma : a ≤ m := ha_min m hm'
        have hr_mem : (m - a) • g ∈ H := hdiff m hm'
        set r := (m - a) % d
        have hr_lt : r < d := Nat.mod_lt (m - a) hd_pos
        have hr_in : r • g ∈ H := by
          have hq_mem : (d * ((m - a) / d)) • g ∈ H := by
            rw [mul_nsmul]
            exact H.nsmul_mem hd_mem ((m - a) / d)
          have hdecomp : (d * ((m - a) / d)) • g + r • g = (m - a) • g := by
            rw [← add_nsmul, Nat.div_add_mod (m - a) d]
          have hneg : -((d * ((m - a) / d)) • g) + (m - a) • g ∈ H :=
            H.add_mem (H.neg_mem hq_mem) hr_mem
          rwa [← hdecomp, neg_add_cancel_left] at hneg
        have hr0 : r = 0 := by
          by_contra hr_ne
          exact Nat.find_min hper hr_lt ⟨Nat.pos_of_ne_zero hr_ne, hr_in⟩
        refine ⟨(m - a) / d, ?_⟩
        have hdm := Nat.div_add_mod (m - a) d
        omega
      · rintro ⟨k, rfl⟩
        have ha' : -x + a • g ∈ H := mem_intCosetTrace_iff_neg_add.mp ha
        have hk : (d * k) • g ∈ H := by
          rw [mul_nsmul]
          exact H.nsmul_mem hd_mem k
        have hadd : (-x + a • g) + (d * k) • g ∈ H := H.add_mem ha' hk
        rwa [add_assoc, ← add_nsmul] at hadd
    · refine ⟨a, 0, ?_⟩
      rw [arithProg_zero]
      ext m
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hm
        have hma : a ≤ m := ha_min m hm
        by_contra hne_ma
        have hpos : 0 < m - a := by omega
        exact hper ⟨m - a, hpos, hdiff m hm⟩
      · rintro rfl
        exact ha
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- The cyclic subgroup coset trace `intCosetTrace g x H` is always a Skolem zero set. -/
theorem isSkolemZeroSet_intCosetTrace (g x : G) (H : AddSubgroup G) :
    IsSkolemZeroSet (intCosetTrace g x H) := by
  rcases intCosetTrace_eq_empty_or_arithProg g x H with hempty | ⟨a, d, hEq⟩
  · rw [hempty]
    exact isSkolemZeroSet_empty
  · rw [hEq]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [arithProg_zero]
      exact isSkolemZeroSet_finite (Set.finite_singleton a)
    · exact isSkolemZeroSet_arithProg a hd

/-- Every finite union of cyclic subgroup coset traces is a Skolem zero set. -/
theorem isSkolemZeroSet_biUnion_intCosetTrace {ι : Type*} (s : Finset ι) (g : G)
    (x : ι → G) (H : ι → AddSubgroup G) :
    IsSkolemZeroSet (⋃ i ∈ s, intCosetTrace g (x i) (H i)) :=
  isSkolemZeroSet_biUnion s fun i _ ↦ isSkolemZeroSet_intCosetTrace g (x i) (H i)

end CosetTrace

/-! ### 3. Strassmann zero-set dichotomy for restricted power series -/

section StrassmannDichotomy

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- **Strassmann zero-set dichotomy**: if `f : PowerSeries K` is restricted at radius `1` over a
complete ultrametric normed field of characteristic zero and `u k = f.evalAt (k : K)` for all
`k : ℕ`, then the zero set `{k : ℕ | u k = 0}` is either finite or all of `ℕ`. -/
theorem finite_or_univ_zeroSet_of_isRestricted_evalAt {f : PowerSeries K}
    (hf : f.IsRestricted 1) {u : ℕ → K} (hu : ∀ k : ℕ, u k = f.evalAt (k : K)) :
    {k : ℕ | u k = 0}.Finite ∨ {k : ℕ | u k = 0} = Set.univ := by
  rcases Set.finite_or_infinite {k : ℕ | u k = 0} with hfin | hinf
  · exact Or.inl hfin
  · right
    have hS : ((Nat.cast : ℕ → K) '' {k : ℕ | u k = 0}).Infinite :=
      hinf.image Nat.cast_injective.injOn
    have hf0 : f = 0 := by
      refine hf.eq_zero_of_infinite_of_evalAt_eq_zero hS ?_ ?_
      · rintro _ ⟨k, _, rfl⟩
        exact IsUltrametricDist.norm_natCast_le_one K k
      · rintro _ ⟨k, hk, rfl⟩
        rw [← hu k]
        exact hk
    ext k
    simp [hu k, hf0]

/-- **Piecewise restricted-series criterion**: if `0 < N` and every residue slice
`k ↦ u (N * k + r)` (`r < N`) is interpolated on `ℕ` by a power series restricted at radius `1`
over a complete ultrametric characteristic-zero field, then `{n | u n = 0}` is a Skolem zero
set. -/
theorem isSkolemZeroSet_zeroSet_of_piecewise_isRestricted {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (h : ∀ r < N, ∃ f : PowerSeries K, f.IsRestricted 1 ∧
      ∀ k : ℕ, u (N * k + r) = f.evalAt (k : K)) :
    IsSkolemZeroSet {n : ℕ | u n = 0} := by
  refine isSkolemZeroSet_of_forall_mod_finite_or_univ hN fun r hr ↦ ?_
  obtain ⟨f, hf, hfu⟩ := h r hr
  exact finite_or_univ_zeroSet_of_isRestricted_evalAt hf hfu

end StrassmannDichotomy

/-! ### 4. $p$-adic unit congruences, interpolation, and Skolem--Mahler--Lech -/

section PadicSML

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Fermat congruence in `ℚ_[p]`**: every $p$-adic unit `z : ℚ_[p]` (`‖z‖ = 1`) satisfies
`‖z ^ (p - 1) - 1‖ ≤ p⁻¹`. -/
theorem norm_pow_sub_one_le_inv_of_norm_eq_one {z : ℚ_[p]} (hz : ‖z‖ = 1) :
    ‖z ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  let y : ℤ_[p] := ⟨z, hz.le⟩
  have hy_unit : IsUnit y := PadicInt.isUnit_iff.mpr hz
  have htoZMod_ne : PadicInt.toZMod y ≠ 0 := by
    have hu : IsUnit (PadicInt.toZMod y) := hy_unit.map PadicInt.toZMod
    exact hu.ne_zero
  have hker : y ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one,
      ZMod.pow_card_sub_one_eq_one htoZMod_ne, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hker
  have hnorm : ‖y ^ (p - 1) - 1‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one]
    exact hker
  have hcoe : ((y ^ (p - 1) - 1 : ℤ_[p]) : ℚ_[p]) = z ^ (p - 1) - 1 := by
    rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one]
  rw [PadicInt.norm_def, hcoe] at hnorm
  simpa using hnorm

/-- **Unit square congruence in `ℚ_[2]`**: every $2$-adic unit `z : ℚ_[2]` (`‖z‖ = 1`) satisfies
`‖z ^ 2 - 1‖ ≤ 4⁻¹`, placing `z ^ 2 - 1` inside the $2$-adic logarithm-exponential disc. -/
theorem norm_sq_sub_one_le_inv_four_of_norm_eq_one {z : ℚ_[2]} (hz : ‖z‖ = 1) :
    ‖z ^ 2 - 1‖ ≤ (4 : ℝ)⁻¹ := by
  let y : ℤ_[2] := ⟨z, hz.le⟩
  have hy_unit : IsUnit y := PadicInt.isUnit_iff.mpr hz
  have hu_unit : IsUnit (PadicInt.toZModPow 2 y) := hy_unit.map (PadicInt.toZModPow 2)
  have hu_sq : (PadicInt.toZModPow 2 y) ^ 2 = 1 := by
    obtain ⟨v, hv⟩ := hu_unit
    have hv_sq : ∀ w : (ZMod (2 ^ 2))ˣ, (w : ZMod (2 ^ 2)) ^ 2 = 1 := by decide
    rw [← hv]
    exact hv_sq v
  have hker : y ^ 2 - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 2) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, hu_sq, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  have hnorm : ‖y ^ 2 - 1‖ ≤ (2 : ℝ) ^ (-(2 : ℕ) : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ 2).mpr hker
  have hcoe : ((y ^ 2 - 1 : ℤ_[2]) : ℚ_[2]) = z ^ 2 - 1 := by
    rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one]
  have hpow : (2 : ℝ) ^ (-(2 : ℕ) : ℤ) = (4 : ℝ)⁻¹ := by norm_num
  rw [PadicInt.norm_def, hcoe, hpow] at hnorm
  exact hnorm

/-- **Unified $p$-adic unit congruence**: for every prime `p` and every unit `z : ℚ_[p]` with
`‖z‖ = 1`, setting `N = if p = 2 then 2 else p - 1` places `z ^ N - 1` inside the sharp
$p$-adic logarithm-exponential convergence disc `Padic.IsLogExpConvergent`. -/
theorem isLogExpConvergent_pow_sub_one_of_norm_eq_one {z : ℚ_[p]} (hz : ‖z‖ = 1) :
    Padic.IsLogExpConvergent (z ^ (if p = 2 then 2 else p - 1) - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl, Padic.isLogExpConvergent_two_iff]
    exact norm_sq_sub_one_le_inv_four_of_norm_eq_one hz
  · rw [ite_eq_right hp2]
    exact Padic.isLogExpConvergent_of_norm_le_inv hp2
      (norm_pow_sub_one_le_inv_of_norm_eq_one hz)

/-- The formal power series over `ℚ_[p]` interpolating the residue-class slice
`k ↦ ∑ i ∈ s, (f i).eval (N * k + r) * (z i) ^ (N * k + r)` via Cassels' binomial series
`Padic.oneAddPowSeries`. -/
@[expose]
noncomputable def expPolySliceSeries {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ_[p])
    (z : ι → ℚ_[p]) (N r : ℕ) : PowerSeries ℚ_[p] :=
  ∑ i ∈ s,
    (((f i).comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
        Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) *
      PowerSeries.C ((z i) ^ r) * Padic.oneAddPowSeries ((z i) ^ N - 1)

/-- Definitional unfolding of `LinearRecurrence.expPolySliceSeries`. -/
theorem expPolySliceSeries_def {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ_[p])
    (z : ι → ℚ_[p]) (N r : ℕ) :
    expPolySliceSeries s f z N r =
      ∑ i ∈ s,
        (((f i).comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
            Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) *
          PowerSeries.C ((z i) ^ r) * Padic.oneAddPowSeries ((z i) ^ N - 1) :=
  rfl

private lemma isRestricted_one_expPolySliceTerm {f : Polynomial ℚ_[p]} {z : ℚ_[p]} {N r : ℕ}
    (hconv : Padic.IsLogExpConvergent (z ^ N - 1)) :
    ((((f.comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
        Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) *
      PowerSeries.C (z ^ r) * Padic.oneAddPowSeries (z ^ N - 1))).IsRestricted 1 := by
  have hpoly : ((f.comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
      Polynomial ℚ_[p]) : PowerSeries ℚ_[p]).IsRestricted 1 :=
    TauCeti.PowerSeries.isRestricted_polynomial _
  have hconst : (PowerSeries.C (z ^ r) : PowerSeries ℚ_[p]).IsRestricted 1 :=
    PowerSeries.isRestricted_C 1 _
  have hbin : (Padic.oneAddPowSeries (z ^ N - 1)).IsRestricted 1 :=
    Padic.isRestricted_one_oneAddPowSeries hconv
  exact (hpoly.mul hconst).mul hbin

/-- Whenever every `(z i) ^ N - 1` lies in `Padic.IsLogExpConvergent`, the interpolating series
`expPolySliceSeries s f z N r` is restricted at radius `1`. -/
theorem isRestricted_one_expPolySliceSeries {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ_[p]) (z : ι → ℚ_[p]) {N : ℕ} (r : ℕ)
    (hconv : ∀ i ∈ s, Padic.IsLogExpConvergent ((z i) ^ N - 1)) :
    (expPolySliceSeries s f z N r).IsRestricted 1 := by
  rw [expPolySliceSeries_def]
  change (∑ i ∈ s, _) ∈ PowerSeries.IsRestricted.subring (R := ℚ_[p]) 1
  exact sum_mem fun i hi ↦ isRestricted_one_expPolySliceTerm (hconv i hi)

/-- **Interpolation of $p$-adic exponential polynomials**: when every `(z i) ^ N - 1` lies in
`Padic.IsLogExpConvergent`, `expPolySliceSeries s f z N r` evaluates at every `k : ℕ` to
`∑ i ∈ s, (f i).eval (N * k + r) * (z i) ^ (N * k + r)`. -/
theorem evalAt_expPolySliceSeries_natCast {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ_[p]) (z : ι → ℚ_[p]) {N : ℕ} (r k : ℕ)
    (hconv : ∀ i ∈ s, Padic.IsLogExpConvergent ((z i) ^ N - 1)) :
    (expPolySliceSeries s f z N r).evalAt (k : ℚ_[p]) =
      ∑ i ∈ s, (f i).eval ((N * k + r : ℕ) : ℚ_[p]) * (z i) ^ (N * k + r) := by
  have hk : ‖(k : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] k
  rw [expPolySliceSeries_def,
    PowerSeries.IsRestricted.evalAt_sum s
      (fun i hi ↦ isRestricted_one_expPolySliceTerm (hconv i hi)) hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpoly : (((f i).comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
      Polynomial ℚ_[p]) : PowerSeries ℚ_[p]).IsRestricted 1 :=
    TauCeti.PowerSeries.isRestricted_polynomial _
  have hconst : (PowerSeries.C ((z i) ^ r) : PowerSeries ℚ_[p]).IsRestricted 1 :=
    PowerSeries.isRestricted_C 1 _
  have hpc : ((((f i).comp (Polynomial.C (N : ℚ_[p]) * Polynomial.X + Polynomial.C (r : ℚ_[p])) :
      Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) * PowerSeries.C ((z i) ^ r)).IsRestricted 1 :=
    hpoly.mul hconst
  have hbin : (Padic.oneAddPowSeries ((z i) ^ N - 1)).IsRestricted 1 :=
    Padic.isRestricted_one_oneAddPowSeries (hconv i hi)
  rw [hpc.evalAt_mul hbin hk, hpoly.evalAt_mul hconst hk,
    PowerSeries.evalAt_coe, PowerSeries.evalAt_C, Algebra.algebraMap_self_apply,
    Polynomial.coe_aeval_eq_eval, Polynomial.eval_comp,
    Padic.evalAt_oneAddPowSeries_natCast (hconv i hi) k]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    add_sub_cancel, ← pow_mul, Nat.cast_add, Nat.cast_mul]
  rw [mul_assoc, ← pow_add, add_comm r (N * k)]

/-- **Skolem--Mahler--Lech theorem for $p$-adic exponential polynomials**: if every base `z i`
(`i ∈ s`) is a $p$-adic unit (`‖z i‖ = 1`), then the zero set of the exponential polynomial
`n ↦ ∑ i ∈ s, (f i).eval n * (z i) ^ n` is a Skolem zero set. -/
theorem isSkolemZeroSet_zeroSet_expPoly_padic {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ_[p]) (z : ι → ℚ_[p]) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    IsSkolemZeroSet {n : ℕ | ∑ i ∈ s, (f i).eval (n : ℚ_[p]) * (z i) ^ n = 0} := by
  set N := if p = 2 then 2 else p - 1
  have hN : 0 < N := by
    have hp2 : 2 ≤ p := hp.out.two_le
    dsimp only [N]
    split_ifs <;> omega
  have hconv : ∀ i ∈ s, Padic.IsLogExpConvergent ((z i) ^ N - 1) :=
    fun i hi ↦ isLogExpConvergent_pow_sub_one_of_norm_eq_one (hz i hi)
  refine isSkolemZeroSet_zeroSet_of_piecewise_isRestricted hN fun r _ ↦ ?_
  exact ⟨expPolySliceSeries s f z N r,
    isRestricted_one_expPolySliceSeries s f z r hconv,
    fun k ↦ (evalAt_expPolySliceSeries_natCast s f z r k hconv).symm⟩

/-- **Skolem--Mahler--Lech theorem for linear recurrences over `ℚ_[p]`**: if `E.charPoly` splits
over `ℚ_[p]` and every nonzero characteristic root has $p$-adic norm `1`, then the zero set of
every solution `u` of `E` is a Skolem zero set (allowing arbitrary zero-root transients). -/
theorem IsSolution.isSkolemZeroSet_zeroSet_padic {E : LinearRecurrence ℚ_[p]}
    (hsplit : E.charPoly.Splits)
    (hunit : ∀ θ ∈ E.charPoly.roots, θ ≠ 0 → ‖θ‖ = 1)
    {u : ℕ → ℚ_[p]} (hu : E.IsSolution u) :
    IsSkolemZeroSet {n : ℕ | u n = 0} := by
  classical
  obtain ⟨P, _, hPeq⟩ :=
    (isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero E hsplit).mp hu
  set k := E.charPoly.rootMultiplicity 0
  have hexp : IsSkolemZeroSet
      {n : ℕ | ∑ θ ∈ E.charPoly.roots.toFinset.erase 0, (P θ).eval (n : ℚ_[p]) * θ ^ n = 0} :=
    isSkolemZeroSet_zeroSet_expPoly_padic (E.charPoly.roots.toFinset.erase 0) P id fun θ hθ ↦ by
      obtain ⟨hθ0, hθr⟩ := Finset.mem_erase.mp hθ
      exact hunit θ (Multiset.mem_toFinset.mp hθr) hθ0
  have hshift : IsSkolemZeroSet {m : ℕ | u (m + k) = 0} := by
    have hEq : {m : ℕ | u (m + k) = 0} =
        {m : ℕ | m + k ∈
          {n : ℕ | ∑ θ ∈ E.charPoly.roots.toFinset.erase 0,
            (P θ).eval (n : ℚ_[p]) * θ ^ n = 0}} := by
      ext m
      simp only [Set.mem_ofPred_eq, hPeq (m + k) (Nat.le_add_left k m)]
    rw [hEq]
    exact (isSkolemZeroSet_preimage_add_iff _ k).mpr hexp
  exact (isSkolemZeroSet_preimage_add_iff {n : ℕ | u n = 0} k).mp hshift

/-- Every solution of a splitting unit-nonzero-root linear recurrence over `ℚ_[p]` with infinitely
many zeros vanishes along an infinite arithmetic progression `l + d * k` (`0 < d`). -/
theorem IsSolution.exists_arithProg_zero_of_infinite_padic {E : LinearRecurrence ℚ_[p]}
    (hsplit : E.charPoly.Splits)
    (hunit : ∀ θ ∈ E.charPoly.roots, θ ≠ 0 → ‖θ‖ = 1)
    {u : ℕ → ℚ_[p]} (hu : E.IsSolution u) (hinf : {n : ℕ | u n = 0}.Infinite) :
    ∃ l d : ℕ, 0 < d ∧ ∀ k : ℕ, u (l + d * k) = 0 :=
  (hu.isSkolemZeroSet_zeroSet_padic hsplit hunit).exists_arithProg_subset_of_infinite hinf

/-- **Transfer along an injective ring homomorphism into `ℚ_[p]`**: if `φ : R →+* ℚ_[p]` is
injective and `(E.map φ).charPoly` splits with all nonzero roots of $p$-adic norm `1`, then every
solution `u` of `E` over `R` has a Skolem zero set. -/
theorem IsSolution.isSkolemZeroSet_zeroSet_of_injective_padic {R : Type*} [CommSemiring R]
    (φ : R →+* ℚ_[p]) (hφ : Function.Injective φ) {E : LinearRecurrence R}
    (hsplit : (E.map φ).charPoly.Splits)
    (hunit : ∀ θ ∈ (E.map φ).charPoly.roots, θ ≠ 0 → ‖θ‖ = 1)
    {u : ℕ → R} (hu : E.IsSolution u) :
    IsSkolemZeroSet {n : ℕ | u n = 0} := by
  have hEq : {n : ℕ | u n = 0} = {n : ℕ | (φ ∘ u) n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Function.comp_apply, map_eq_zero_iff φ hφ]
  rw [hEq]
  exact (hu.map φ).isSkolemZeroSet_zeroSet_padic hsplit hunit

end PadicSML

/-! ### 5. Nontrivial negative and $p = 2$ sharpness witnesses -/

section Witnesses

/-- The set of perfect squares `{n : ℕ | ∃ k, n = k ^ 2}` is infinite and is not a Skolem zero
set (since consecutive squares have unbounded gaps). -/
theorem not_isSkolemZeroSet_squares :
    {n : ℕ | ∃ k : ℕ, n = k ^ 2}.Infinite ∧
      ¬ IsSkolemZeroSet {n : ℕ | ∃ k : ℕ, n = k ^ 2} := by
  have hinf : {n : ℕ | ∃ k : ℕ, n = k ^ 2}.Infinite := by
    have hrange : {n : ℕ | ∃ k : ℕ, n = k ^ 2} = Set.range (fun k : ℕ ↦ k ^ 2) := by
      ext n
      simp [eq_comm]
    rw [hrange]
    refine Set.infinite_range_of_injective fun a b hab ↦ ?_
    nlinarith
  refine ⟨hinf, fun hsk ↦ ?_⟩
  obtain ⟨l, d, hd, hap⟩ := hsk.exists_arithProg_subset_of_infinite hinf
  obtain ⟨k₀, hk₀⟩ := hap d
  obtain ⟨k₁, hk₁⟩ := hap (d + 1)
  have hdk₀ : d ≤ k₀ := by nlinarith
  have hklt : k₀ < k₁ := by nlinarith
  nlinarith

/-- Sharpness witness at `p = 2`: `3 ∈ ℚ_[2]` is a unit with `‖3 - 1‖ = 2⁻¹`. -/
theorem norm_three_sub_one_padicTwo : ‖(3 : ℚ_[2]) - 1‖ = (2 : ℝ)⁻¹ := by
  rw [show (3 : ℚ_[2]) - 1 = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- Sharpness witness at `p = 2`: although `‖(3 : ℚ_[2])‖ = 1` and `3 ^ (2 - 1) - 1 = 2` has
norm `2⁻¹`, it fails `Padic.IsLogExpConvergent`, showing that modulus `p - 1 = 1` is insufficient
at `p = 2`. -/
theorem not_isLogExpConvergent_three_sub_one_padicTwo :
    ¬ Padic.IsLogExpConvergent ((3 : ℚ_[2]) - 1) := by
  rw [show (3 : ℚ_[2]) - 1 = 2 by norm_num]
  exact Padic.not_isLogExpConvergent_two

/-- Sharpness witness at `p = 2`: passing to `N = 2` places `3 ^ 2 - 1 = 8` in
`Padic.IsLogExpConvergent` over `ℚ_[2]`. -/
theorem isLogExpConvergent_three_sq_sub_one_padicTwo :
    Padic.IsLogExpConvergent ((3 : ℚ_[2]) ^ 2 - 1) := by
  rw [Padic.isLogExpConvergent_two_iff,
    show (3 : ℚ_[2]) ^ 2 - 1 = ((2 : ℕ) : ℚ_[2]) ^ 3 by norm_num, norm_pow, Padic.norm_p]
  norm_num

end Witnesses

end LinearRecurrence
