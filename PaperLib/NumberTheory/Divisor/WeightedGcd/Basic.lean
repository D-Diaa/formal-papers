module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Weighted Greatest Common Divisors

This module develops the foundational theory of weighted greatest common divisors
(`PaperLib.Nat.wgcd` and `PaperLib.Int.wgcd`) and weighted normalization
(`PaperLib.Nat.IsWeightedNormalized` and `PaperLib.Int.IsWeightedNormalized`) for finite families
indexed by `[Fintype ι]` with weight vector `w : ι → ℕ`:

* **Natural-number weighted GCD (`PaperLib.Nat.wgcd`)**: defined computably as `0` when the
  auxiliary greatest common divisor `Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)`
  vanishes, and otherwise as the largest divisor `d` of `m` satisfying `d ^ w i ∣ x i` for all `i`.
* **Universal divisibility and order properties**: unconditional characterization
  `d ∣ PaperLib.Nat.wgcd w x ↔ ∀ i, d ^ w i ∣ x i` (`PaperLib.Nat.dvd_wgcd_iff`), vanishing
  criterion (`PaperLib.Nat.wgcd_eq_zero_iff`), positivity (`PaperLib.Nat.wgcd_pos_iff`,
  `PaperLib.Nat.wgcd_pos_of_ne_zero`), greatest-element property (`PaperLib.Nat.isGreatest_wgcd`),
  prime-maximality criterion (`PaperLib.Nat.wgcd_eq_of_pow_dvd_of_not_pow_dvd`), unit-weight
  specialization (`PaperLib.Nat.wgcd_ones`), and equivalence invariance
  (`PaperLib.Nat.wgcd_comp_equiv`).
* **Prime-valuation and prime-factorization formulas**: exact formulas for
  `padicValNat p (wgcd w x)` (`PaperLib.Nat.padicValNat_wgcd`,
  `PaperLib.Nat.padicValNat_wgcd_of_ne_zero`), `(wgcd w x).factorization p`
  (`PaperLib.Nat.factorization_wgcd`), and the prime-power product representations
  (`PaperLib.Nat.wgcd_eq_prod_of_primeFactors_subset`, `PaperLib.Nat.wgcd_eq_prod_primeFactors`).
* **LCM-power reduction**: reduction of weighted divisibility and weighted GCDs to ordinary GCDs
  via `m = \mathrm{lcm}_i w_i` (`PaperLib.Nat.dvd_wgcd_iff_pow_lcm_dvd_gcd`,
  `PaperLib.Nat.wgcd_pow_lcm_dvd_gcd`, `PaperLib.Nat.padicValNat_wgcd_eq_div_lcm`).
* **Weighted homogeneity and normalization**: `PaperLib.Nat.wgcd_mul_pow`,
  `PaperLib.Nat.isWeightedNormalized_div_wgcd`,
  `PaperLib.Nat.eq_wgcd_of_eq_mul_pow_of_isWeightedNormalized`, and the integer extension
  `PaperLib.Int.wgcd`, `PaperLib.Int.IsWeightedNormalized`, `PaperLib.Int.weightedSmul`,
  `PaperLib.Int.dvd_wgcd_iff`, `PaperLib.Int.wgcd_pos_iff`, `PaperLib.Int.isGreatest_wgcd`,
  `PaperLib.Int.wgcd_weightedSmul`, `PaperLib.Int.isWeightedNormalized_ediv_wgcd`, and
  `PaperLib.Int.eq_wgcd_of_eq_weightedSmul_of_isWeightedNormalized`.

## Main definitions

- `PaperLib.Nat.wgcd`, `PaperLib.Nat.IsWeightedNormalized`: computable weighted GCD and weighted
  normalization predicate on `ℕ`
- `PaperLib.Int.wgcd`, `PaperLib.Int.IsWeightedNormalized`, `PaperLib.Int.weightedSmul`:
  integer weighted GCD, weighted normalization predicate, and weighted scalar action on `ℤ`

## Main results

- `PaperLib.Nat.wgcd_def`, `PaperLib.Nat.isWeightedNormalized_iff`: equational and equivalence
  characterizations of `PaperLib.Nat.wgcd` and `PaperLib.Nat.IsWeightedNormalized`
- `PaperLib.Nat.wgcd_zero_right`, `PaperLib.Nat.wgcd_zero_left`, `PaperLib.Nat.wgcd_of_isEmpty`,
  `PaperLib.Nat.dvd_wgcd_iff`, `PaperLib.Nat.pow_dvd_of_dvd_wgcd`, `PaperLib.Nat.wgcd_pow_dvd`,
  `PaperLib.Nat.wgcd_eq_zero_iff`, `PaperLib.Nat.wgcd_pos_iff`,
  `PaperLib.Nat.wgcd_pos_of_ne_zero`, `PaperLib.Nat.isGreatest_wgcd`, `PaperLib.Nat.wgcd_eq_iff`,
  `PaperLib.Nat.wgcd_eq_iff_of_pos`, `PaperLib.Nat.wgcd_eq_of_pow_dvd_of_not_pow_dvd`,
  `PaperLib.Nat.wgcd_ones`, `PaperLib.Nat.wgcd_comp_equiv`, `PaperLib.Nat.wgcd_dvd_gcd`,
  `PaperLib.Nat.wgcd_eq_one_iff`: universal divisibility, order, and invariance properties on `ℕ`
- `PaperLib.Nat.padicValNat_wgcd`, `PaperLib.Nat.padicValNat_wgcd_of_ne_zero`,
  `PaperLib.Nat.factorization_wgcd`, `PaperLib.Nat.wgcd_eq_prod_of_primeFactors_subset`,
  `PaperLib.Nat.wgcd_eq_prod_primeFactors`: $p$-adic valuation and prime-factorization formulas
- `PaperLib.Nat.dvd_wgcd_iff_pow_lcm_dvd_gcd`, `PaperLib.Nat.wgcd_pow_lcm_dvd_gcd`,
  `PaperLib.Nat.padicValNat_wgcd_eq_div_lcm`: $\mathrm{lcm}$-exponent reduction to ordinary
  `Finset.gcd`
- `PaperLib.Nat.wgcd_mul_pow`, `PaperLib.Nat.isWeightedNormalized_div_wgcd`,
  `PaperLib.Nat.eq_wgcd_of_eq_mul_pow_of_isWeightedNormalized`: weighted homogeneity, normalization,
  and uniqueness on `ℕ`
- `PaperLib.Int.wgcd_def`, `PaperLib.Int.wgcd_natAbs`, `PaperLib.Int.wgcd_natCast`,
  `PaperLib.Int.wgcd_neg`, `PaperLib.Int.isWeightedNormalized_iff`,
  `PaperLib.Int.weightedSmul_apply`, `PaperLib.Int.weightedSmul_one`,
  `PaperLib.Int.weightedSmul_mul`, `PaperLib.Int.wgcd_zero_right`, `PaperLib.Int.dvd_wgcd_iff`,
  `PaperLib.Int.natCast_dvd_wgcd_iff`, `PaperLib.Int.pow_dvd_wgcd`, `PaperLib.Int.wgcd_pos_iff`,
  `PaperLib.Int.wgcd_pos_of_ne_zero`, `PaperLib.Int.isGreatest_wgcd`, `PaperLib.Int.wgcd_ones`,
  `PaperLib.Int.wgcd_comp_equiv`, `PaperLib.Int.wgcd_weightedSmul`,
  `PaperLib.Int.weightedSmul_wgcd_ediv`, `PaperLib.Int.isWeightedNormalized_ediv_wgcd`,
  `PaperLib.Int.eq_wgcd_of_eq_weightedSmul_of_isWeightedNormalized`: integer weighted GCD, weighted
  scalar action, and unique primitive normalization

## References

* Igor Dolgachev, *Weighted projective varieties*, in *Group Actions and Vector Fields*,
  Lecture Notes in Mathematics, Springer Berlin Heidelberg, 1982, pp. 34–71,
  DOI `10.1007/bfb0101508`.
* L. Beshaj, J. Gutierrez, and T. Shaska, *Weighted greatest common divisors and weighted
  heights*, Journal of Number Theory **213** (2020), 319–346, DOI `10.1016/j.jnt.2019.12.012`.
* G. H. Hardy and E. M. Wright (revised by D. R. Heath-Brown and J. H. Silverman),
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008,
  ISBN `9780199219865`, DOI `10.1093/oso/9780199219858.001.0001`.
* Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics **84**, Springer-Verlag, New York, 1990, ISBN `038797329X`,
  DOI `10.1007/978-1-4757-2103-4`.
-/

public section

namespace PaperLib

/-! ### Weighted GCD on Natural Numbers -/

namespace Nat

section Definitions

/-- The weighted greatest common divisor of a finite family `x : ι → ℕ` with weights `w : ι → ℕ`.
When the auxiliary GCD `m := Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)` is nonzero,
it is the largest divisor `d` of `m` satisfying `d ^ w i ∣ x i` for every `i : ι`; when `m = 0`,
it returns `0`. -/
@[expose]
def wgcd {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℕ) : ℕ :=
  let m := Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)
  if hm : m = 0 then 0
  else
    (m.divisors.filter (fun d ↦ ∀ i, d ^ w i ∣ x i)).max'
      ⟨1, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩, fun i ↦ by simp⟩⟩

/-- Equational definition of `PaperLib.Nat.wgcd`. -/
theorem wgcd_def {ι : Type*} [Fintype ι] (w x : ι → ℕ) :
    wgcd w x =
      let m := Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)
      if hm : m = 0 then 0
      else
        (m.divisors.filter (fun d ↦ ∀ i, d ^ w i ∣ x i)).max'
          ⟨1, Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩, fun i ↦ by simp⟩⟩ :=
  rfl

/-- A family `x : ι → ℕ` is *weighted-normalized* (primitive) with respect to weights `w : ι → ℕ`
when `wgcd w x = 1`. -/
@[expose]
def IsWeightedNormalized {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℕ) : Prop :=
  wgcd w x = 1

/-- Equivalence characterization of `PaperLib.Nat.IsWeightedNormalized`. -/
@[simp]
theorem isWeightedNormalized_iff {ι : Type*} [Fintype ι] {w x : ι → ℕ} :
    IsWeightedNormalized w x ↔ wgcd w x = 1 :=
  Iff.rfl

end Definitions

section UniversalProperties

private theorem nat_lcm_pow (a b k : ℕ) : Nat.lcm a b ^ k = Nat.lcm (a ^ k) (b ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp [zero_pow hk]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [zero_pow hk]
  refine Nat.eq_of_factorization_eq (pow_ne_zero k (Nat.lcm_ne_zero ha hb))
    (Nat.lcm_ne_zero (pow_ne_zero k ha) (pow_ne_zero k hb)) fun p ↦ ?_
  simp only [Nat.factorization_pow, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero k ha) (pow_ne_zero k hb),
    Finsupp.coe_smul, Finsupp.sup_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left k h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left k h)]

private theorem dvd_aux_gcd_of_pow_dvd {ι : Type*} [Fintype ι] {w x : ι → ℕ} {d : ℕ}
    (hd : ∀ i, d ^ w i ∣ x i) :
    d ∣ Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i) := by
  refine Finset.dvd_gcd fun i _ ↦ ?_
  split_ifs with hwi
  · exact dvd_zero d
  · exact (dvd_pow_self d hwi).trans (hd i)

/-- The weighted GCD of the zero family `0 : ι → ℕ` is `0`. -/
@[simp]
theorem wgcd_zero_right {ι : Type*} [Fintype ι] (w : ι → ℕ) : wgcd w 0 = 0 := by
  rw [wgcd_def]
  have hm : Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else (0 : ℕ)) = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro i _
    split_ifs <;> rfl
  exact dite_eq_left hm

/-- The weighted GCD with identically zero weights `0 : ι → ℕ` is `0`. -/
@[simp]
theorem wgcd_zero_left {ι : Type*} [Fintype ι] (x : ι → ℕ) : wgcd 0 x = 0 := by
  rw [wgcd_def]
  have hm : Finset.univ.gcd (fun i : ι ↦ if (0 : ℕ) = 0 then 0 else x i) = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro i _
    simp
  exact dite_eq_left hm

/-- The weighted GCD over an empty index type is `0`. -/
@[simp]
theorem wgcd_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (w x : ι → ℕ) : wgcd w x = 0 := by
  rw [wgcd_def]
  have hm : Finset.univ.gcd (fun i : ι ↦ if w i = 0 then 0 else x i) = 0 := by
    rw [Finset.univ_eq_empty, Finset.gcd_empty]
  exact dite_eq_left hm

/-- Universal divisibility property of `PaperLib.Nat.wgcd`: `d ∣ wgcd w x` if and only if
`d ^ w i ∣ x i` for every index `i : ι`. Holds unconditionally for all weights and values. -/
theorem dvd_wgcd_iff {ι : Type*} [Fintype ι] {w x : ι → ℕ} (d : ℕ) :
    d ∣ wgcd w x ↔ ∀ i, d ^ w i ∣ x i := by
  rw [wgcd_def]
  dsimp only
  split_ifs with hm
  · rw [Finset.gcd_eq_zero_iff] at hm
    refine ⟨fun _ i ↦ ?_, fun _ ↦ dvd_zero d⟩
    rcases eq_or_ne (w i) 0 with hwi | hwi
    · simp [hwi]
    · have hxi : x i = 0 := by simpa [hwi] using hm i (Finset.mem_univ i)
      simp [hxi]
  · set m := Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)
    set S := m.divisors.filter (fun e ↦ ∀ i, e ^ w i ∣ x i)
    have hS : S.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩, fun i ↦ by simp⟩⟩
    set g := S.max' hS
    have hg_mem : g ∈ S := Finset.max'_mem S hS
    have hg_pow : ∀ i, g ^ w i ∣ x i := (Finset.mem_filter.mp hg_mem).2
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg_mem).1
    refine ⟨fun hd i ↦ (pow_dvd_pow_of_dvd hd (w i)).trans (hg_pow i), fun hd ↦ ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · exfalso
      have hm_dvd : 0 ∣ m := dvd_aux_gcd_of_pow_dvd hd
      exact hm (zero_dvd_iff.mp hm_dvd)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    set L := Nat.lcm d g
    have hL_pow : ∀ i, L ^ w i ∣ x i := fun i ↦ by
      rw [nat_lcm_pow]
      exact Nat.lcm_dvd (hd i) (hg_pow i)
    have hL_mem : L ∈ S :=
      Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_aux_gcd_of_pow_dvd hL_pow, hm⟩, hL_pow⟩
    have hL_le : L ≤ g := Finset.le_max' S L hL_mem
    have hg_le : g ≤ L := Nat.le_of_dvd (Nat.lcm_pos hd_pos hg_pos) (Nat.dvd_lcm_right d g)
    have hL_eq : L = g := le_antisymm hL_le hg_le
    rw [← hL_eq]
    exact Nat.dvd_lcm_left d g

/-- If `d ∣ wgcd w x`, then `d ^ w i ∣ x i` for every `i : ι`. -/
theorem pow_dvd_of_dvd_wgcd {ι : Type*} [Fintype ι] {w x : ι → ℕ} {d : ℕ}
    (hd : d ∣ wgcd w x) (i : ι) : d ^ w i ∣ x i :=
  (dvd_wgcd_iff d).mp hd i

/-- For every `i : ι`, `wgcd w x ^ w i` divides `x i`. -/
theorem wgcd_pow_dvd {ι : Type*} [Fintype ι] (w x : ι → ℕ) (i : ι) :
    wgcd w x ^ w i ∣ x i :=
  (dvd_wgcd_iff (wgcd w x)).mp dvd_rfl i

/-- Characterization of when `PaperLib.Nat.wgcd w x = 0`: every coordinate `i` has either
`w i = 0` or `x i = 0`. -/
theorem wgcd_eq_zero_iff {ι : Type*} [Fintype ι] (w x : ι → ℕ) :
    wgcd w x = 0 ↔ ∀ i, w i = 0 ∨ x i = 0 := by
  rw [wgcd_def]
  dsimp only
  split_ifs with hm
  · rw [Finset.gcd_eq_zero_iff] at hm
    refine ⟨fun _ i ↦ ?_, fun _ ↦ rfl⟩
    have hi := hm i (Finset.mem_univ i)
    split_ifs at hi with hwi
    · exact Or.inl hwi
    · exact Or.inr hi
  · set m := Finset.univ.gcd (fun i ↦ if w i = 0 then 0 else x i)
    set S := m.divisors.filter (fun e ↦ ∀ i, e ^ w i ∣ x i)
    have hS : S.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩, fun i ↦ by simp⟩⟩
    have hpos : 0 < S.max' hS :=
      Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.max'_mem S hS)).1
    refine ⟨fun h ↦ False.elim (hpos.ne' h), fun h ↦ False.elim (hm ?_)⟩
    rw [Finset.gcd_eq_zero_iff]
    intro i _
    rcases h i with hwi | hxi
    · simp [hwi]
    · simp [hxi]

/-- Positivity characterization of `PaperLib.Nat.wgcd`: `0 < wgcd w x` if and only if some
coordinate `i` satisfies both `0 < w i` and `0 < x i`. -/
theorem wgcd_pos_iff {ι : Type*} [Fintype ι] (w x : ι → ℕ) :
    0 < wgcd w x ↔ ∃ i, 0 < w i ∧ 0 < x i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wgcd_eq_zero_iff]
  push Not
  simp only [Nat.pos_iff_ne_zero]

/-- If all weights are positive and `x` is not identically zero, then `0 < wgcd w x`. -/
theorem wgcd_pos_of_ne_zero {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) : 0 < wgcd w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (wgcd_pos_iff w x).mpr ⟨i, hw i, Nat.pos_of_ne_zero hi⟩

/-- Greatest-element characterization of `PaperLib.Nat.wgcd`: whenever `0 < wgcd w x`,
`wgcd w x` is the greatest natural number `d` satisfying `∀ i, d ^ w i ∣ x i`. -/
theorem isGreatest_wgcd {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hg : 0 < wgcd w x) :
    IsGreatest {d : ℕ | ∀ i, d ^ w i ∣ x i} (wgcd w x) :=
  ⟨wgcd_pow_dvd w x, fun d hd ↦ Nat.le_of_dvd hg ((dvd_wgcd_iff d).mpr hd)⟩

/-- Divisibility universal characterization of equality `wgcd w x = d`. -/
theorem wgcd_eq_iff {ι : Type*} [Fintype ι] {w x : ι → ℕ} {d : ℕ} :
    wgcd w x = d ↔ (∀ i, d ^ w i ∣ x i) ∧ ∀ e, (∀ i, e ^ w i ∣ x i) → e ∣ d := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ Nat.dvd_antisymm (h2 (wgcd w x) (wgcd_pow_dvd w x))
    ((dvd_wgcd_iff d).mpr h1)⟩
  rintro rfl
  exact ⟨wgcd_pow_dvd w x, fun e he ↦ (dvd_wgcd_iff e).mpr he⟩

/-- Order-based universal characterization of `wgcd w x = d` when `0 < d`. -/
theorem wgcd_eq_iff_of_pos {ι : Type*} [Fintype ι] {w x : ι → ℕ} {d : ℕ} (hd : 0 < d) :
    wgcd w x = d ↔ (∀ i, d ^ w i ∣ x i) ∧ ∀ e, (∀ i, e ^ w i ∣ x i) → e ≤ d := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨wgcd_pow_dvd w x, fun e he ↦ Nat.le_of_dvd hd ((dvd_wgcd_iff e).mpr he)⟩
  · have hg_ne : wgcd w x ≠ 0 := by
      intro hg0
      rw [wgcd_eq_zero_iff] at hg0
      have hsucc : ∀ i, (d + 1) ^ w i ∣ x i := fun i ↦ by
        rcases hg0 i with hwi | hxi
        · simp [hwi]
        · simp [hxi]
      have hle := h2 (d + 1) hsucc
      omega
    exact le_antisymm (h2 (wgcd w x) (wgcd_pow_dvd w x))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) ((dvd_wgcd_iff d).mpr h1))

/-- Prime-maximality criterion for `PaperLib.Nat.wgcd`: if `0 < d`, `d ^ w i ∣ x i` for all `i`,
and no prime multiple `p * d` satisfies `(p * d) ^ w i ∣ x i` for all `i`, then
`wgcd w x = d`. -/
theorem wgcd_eq_of_pow_dvd_of_not_pow_dvd {ι : Type*} [Fintype ι] {w x : ι → ℕ} {d : ℕ}
    (hd : 0 < d) (hdvd : ∀ i, d ^ w i ∣ x i)
    (hmax : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p * d) ^ w i ∣ x i) :
    wgcd w x = d := by
  have hg_pos : 0 < wgcd w x := by
    rw [Nat.pos_iff_ne_zero, ne_eq, wgcd_eq_zero_iff]
    intro hg0
    obtain ⟨i, hi⟩ := hmax 2 Nat.prime_two
    rcases hg0 i with hwi | hxi
    · exact hi (by simp [hwi])
    · exact hi (by simp [hxi])
  have hdvd_g : d ∣ wgcd w x := (dvd_wgcd_iff d).mpr hdvd
  have hk_pos : 0 < wgcd w x / d := Nat.div_pos (Nat.le_of_dvd hg_pos hdvd_g) hd
  have hk_eq : wgcd w x / d = 1 := by
    by_contra hk_ne_one
    have hk_gt : 1 < wgcd w x / d := lt_of_le_of_ne hk_pos (Ne.symm hk_ne_one)
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk_gt.ne'
    have hpd_dvd : p * d ∣ wgcd w x := by
      rw [← Nat.mul_div_cancel' hdvd_g, mul_comm p d]
      exact mul_dvd_mul_left d hpk
    obtain ⟨i, hi⟩ := hmax p hp
    exact hi (pow_dvd_of_dvd_wgcd hpd_dvd i)
  rw [← Nat.mul_div_cancel' hdvd_g, hk_eq, mul_one]

/-- When all weights equal `1`, `PaperLib.Nat.wgcd` reduces to `Finset.univ.gcd`. -/
@[simp]
theorem wgcd_ones {ι : Type*} [Fintype ι] (x : ι → ℕ) :
    wgcd (fun _ ↦ 1) x = Finset.univ.gcd x := by
  rw [wgcd_eq_iff]
  refine ⟨fun i ↦ ?_, fun e he ↦ Finset.dvd_gcd fun i _ ↦ ?_⟩
  · rw [pow_one]
    exact Finset.gcd_dvd (Finset.mem_univ i)
  · simpa only [pow_one] using he i

/-- Reindexing along an equivalence `e : ι ≃ ι'` leaves `PaperLib.Nat.wgcd` unchanged. -/
theorem wgcd_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (w : ι' → ℕ) (x : ι' → ℕ) : wgcd (w ∘ e) (x ∘ e) = wgcd w x := by
  rw [wgcd_eq_iff]
  refine ⟨fun i ↦ wgcd_pow_dvd w x (e i), fun d hd ↦ (dvd_wgcd_iff d).mpr fun j ↦ ?_⟩
  have h := hd (e.symm j)
  simpa only [Function.comp_apply, e.apply_symm_apply] using h

/-- When all weights are positive, `PaperLib.Nat.wgcd w x` divides the ordinary GCD
`Finset.univ.gcd x`. -/
theorem wgcd_dvd_gcd {ι : Type*} [Fintype ι] {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (x : ι → ℕ) : wgcd w x ∣ Finset.univ.gcd x :=
  Finset.dvd_gcd fun i _ ↦ (dvd_pow_self (wgcd w x) (hw i).ne').trans (wgcd_pow_dvd w x i)

/-- Unconditional prime characterization of `wgcd w x = 1`: `wgcd w x = 1` if and only if no
prime `p` satisfies `p ^ w i ∣ x i` for all `i : ι`. -/
theorem wgcd_eq_one_iff {ι : Type*} [Fintype ι] (w x : ι → ℕ) :
    wgcd w x = 1 ↔ ∀ p : ℕ, p.Prime → ∃ i, ¬ p ^ w i ∣ x i := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hall
    exact hp.ne_one (Nat.dvd_one.mp (h ▸ (dvd_wgcd_iff p).mpr hall))
  · by_contra hg1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
    obtain ⟨i, hi⟩ := h p hp
    exact hi (pow_dvd_of_dvd_wgcd hpg i)

end UniversalProperties

section PrimeAndLcm

/-- $p$-adic valuation formula for `PaperLib.Nat.wgcd`: when all weights are positive, `x ≠ 0`, and
`p` is prime, `padicValNat p (wgcd w x)` is the minimum of `padicValNat p (x i) / w i` over
indices `i` with `x i ≠ 0`. -/
theorem padicValNat_wgcd {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) (p : ℕ) (hp : p.Prime) :
    padicValNat p (wgcd w x) =
      (Finset.univ.filter (fun i ↦ x i ≠ 0)).inf'
        (let ⟨i, hi⟩ := Function.ne_iff.mp hx
         ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ padicValNat p (x i) / w i) := by
  set s := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hs : s.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hx
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hg_ne : wgcd w x ≠ 0 := (wgcd_pos_of_ne_zero hw hx).ne'
  have hiff : ∀ k : ℕ,
      k ≤ padicValNat p (wgcd w x) ↔ k ≤ s.inf' hs (fun i ↦ padicValNat p (x i) / w i) := by
    intro k
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hg_ne,
      dvd_wgcd_iff (p ^ k), Finset.le_inf'_iff]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [Nat.le_div_iff_mul_le (hw i), Nat.padicValNat_def,
        ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hxi, pow_mul]
      exact h i
    · rcases eq_or_ne (x i) 0 with hxi | hxi
      · simp [hxi]
      · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        rw [← pow_mul, Nat.pow_dvd_iff_le_multiplicity hp.ne_one hxi, ← Nat.padicValNat_def,
          ← Nat.le_div_iff_mul_le (hw i)]
        exact h i hi
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Specialization of `PaperLib.Nat.padicValNat_wgcd` when every coordinate `x i` is nonzero. -/
theorem padicValNat_wgcd_of_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ≠ 0) (p : ℕ) (hp : p.Prime) :
    padicValNat p (wgcd w x) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ padicValNat p (x i) / w i) := by
  have hx_ne : x ≠ 0 := fun h ↦ hx (Classical.arbitrary ι) (congrFun h _)
  rw [padicValNat_wgcd hw hx_ne p hp]
  have hs_eq : Finset.univ.filter (fun i ↦ x i ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ hx i
  congr 1

/-- Prime-factorization exponent formula for `PaperLib.Nat.wgcd`: for every `p : ℕ`,
`(wgcd w x).factorization p` equals the minimum of `(x i).factorization p / w i` over indices
`i` with `x i ≠ 0`. -/
theorem factorization_wgcd {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) (p : ℕ) :
    (wgcd w x).factorization p =
      (Finset.univ.filter (fun i ↦ x i ≠ 0)).inf'
        (let ⟨i, hi⟩ := Function.ne_iff.mp hx
         ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ (x i).factorization p / w i) := by
  set s := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hs : s.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hx
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  by_cases hp : p.Prime
  · rw [Nat.factorization_def (wgcd w x) hp, ← Nat.padicValNat_def,
      padicValNat_wgcd hw hx p hp]
    refine Finset.inf'_congr hs rfl fun i _ ↦ ?_
    rw [Nat.factorization_def (x i) hp, ← Nat.padicValNat_def]
  · rw [Nat.factorization_eq_zero_of_not_prime (wgcd w x) hp]
    symm
    refine Finset.inf'_eq_of_forall hs _ fun i _ ↦ ?_
    simp [Nat.factorization_eq_zero_of_not_prime (x i) hp]

/-- Prime-power product representation of `PaperLib.Nat.wgcd` over any finite set of primes `P`
containing `(wgcd w x).primeFactors`: when all weights are positive and `x ≠ 0`, `wgcd w x` equals
the product over `p ∈ P` of `p ^ \min_{x_i ≠ 0} ⌊v_p(x_i) / w_i⌋`. -/
theorem wgcd_eq_prod_of_primeFactors_subset {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) (P : Finset ℕ)
    (hP : (wgcd w x).primeFactors ⊆ P) (hP_prime : ∀ p ∈ P, p.Prime) :
    wgcd w x = ∏ p ∈ P,
      p ^ ((Finset.univ.filter (fun i ↦ x i ≠ 0)).inf'
        (let ⟨i, hi⟩ := Function.ne_iff.mp hx
         ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ padicValNat p (x i) / w i)) := by
  set g := wgcd w x
  set s := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hs : s.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hx
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hg_ne : g ≠ 0 := (wgcd_pos_of_ne_zero hw hx).ne'
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hg_ne]
  have hcongr :
      ∏ p ∈ g.primeFactors, p ^ g.factorization p =
        ∏ p ∈ g.primeFactors, p ^ s.inf' hs (fun i ↦ padicValNat p (x i) / w i) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def g hp_prime, ← Nat.padicValNat_def,
      padicValNat_wgcd hw hx p hp_prime]
  rw [hcongr]
  refine Finset.prod_subset hP fun p hpP hp_not ↦ ?_
  have hp_prime : p.Prime := hP_prime p hpP
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_not
  have hexp : s.inf' hs (fun i ↦ padicValNat p (x i) / w i) = 0 := by
    rw [← padicValNat_wgcd hw hx p hp_prime, Nat.padicValNat_def,
      Nat.multiplicity_eq_factorization hp_prime]
    exact hp_not
  rw [hexp, pow_zero]

/-- Prime-power product representation of `PaperLib.Nat.wgcd`: when all weights are positive and
`x ≠ 0`, `wgcd w x` equals the product over `p ∈ (Finset.univ.gcd x).primeFactors` of
`p ^ \min_{x_i ≠ 0} ⌊v_p(x_i) / w_i⌋`. -/
theorem wgcd_eq_prod_primeFactors {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) :
    wgcd w x = ∏ p ∈ (Finset.univ.gcd x).primeFactors,
      p ^ ((Finset.univ.filter (fun i ↦ x i ≠ 0)).inf'
        (let ⟨i, hi⟩ := Function.ne_iff.mp hx
         ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ padicValNat p (x i) / w i)) := by
  have hG_ne : Finset.univ.gcd x ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    intro hG
    have hdvd : Finset.univ.gcd x ∣ x i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hG, zero_dvd_iff] at hdvd
    exact hi₀ hdvd
  exact wgcd_eq_prod_of_primeFactors_subset hw hx (Finset.univ.gcd x).primeFactors
    (Nat.primeFactors_mono (wgcd_dvd_gcd hw x) hG_ne)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)

/-- LCM-power characterization of divisibility by `PaperLib.Nat.wgcd`: when all weights are
positive and `m = \mathrm{lcm}_i w_i`, `k ∣ wgcd w x` if and only if
`k ^ m ∣ \mathrm{gcd}_i (x_i ^ (m / w_i))`. -/
theorem dvd_wgcd_iff_pow_lcm_dvd_gcd {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (k : ℕ) :
    k ∣ wgcd w x ↔
      k ^ Finset.univ.lcm w ∣ Finset.univ.gcd (fun i ↦ x i ^ (Finset.univ.lcm w / w i)) := by
  set m := Finset.univ.lcm w
  have hm_ne : m ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hw i).ne'
  rw [dvd_wgcd_iff k, Finset.dvd_gcd_iff]
  refine ⟨fun h i _ ↦ ?_, fun h i ↦ ?_⟩
  · have hwi : w i ∣ m := Finset.dvd_lcm (Finset.mem_univ i)
    conv_lhs => rw [← Nat.mul_div_cancel' hwi, pow_mul]
    exact pow_dvd_pow_of_dvd (h i) (m / w i)
  · have hwi : w i ∣ m := Finset.dvd_lcm (Finset.mem_univ i)
    have hq_ne : m / w i ≠ 0 := fun hq ↦ hm_ne (by simpa [hq] using (Nat.mul_div_cancel' hwi).symm)
    rw [← Nat.pow_dvd_pow_iff hq_ne, ← pow_mul, Nat.mul_div_cancel' hwi]
    exact h i (Finset.mem_univ i)

/-- The `m`-th power of `wgcd w x`, where `m = \mathrm{lcm}_i w_i`, divides
`\mathrm{gcd}_i (x_i ^ (m / w_i))`. -/
theorem wgcd_pow_lcm_dvd_gcd {ι : Type*} [Fintype ι] {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (x : ι → ℕ) :
    wgcd w x ^ Finset.univ.lcm w ∣
      Finset.univ.gcd (fun i ↦ x i ^ (Finset.univ.lcm w / w i)) :=
  (dvd_wgcd_iff_pow_lcm_dvd_gcd hw (wgcd w x)).mp dvd_rfl

/-- Valuation-division formula via `m = \mathrm{lcm}_i w_i`: when `x ≠ 0` and all weights are
positive, `padicValNat p (wgcd w x)` equals
`padicValNat p (\mathrm{gcd}_i (x_i ^ (m / w_i))) / m`. -/
theorem padicValNat_wgcd_eq_div_lcm {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) (p : ℕ) :
    padicValNat p (wgcd w x) =
      padicValNat p (Finset.univ.gcd (fun i ↦ x i ^ (Finset.univ.lcm w / w i))) /
        Finset.univ.lcm w := by
  set m := Finset.univ.lcm w
  set G := Finset.univ.gcd (fun i ↦ x i ^ (m / w i))
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Nat.padicValNat_def]
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [Nat.padicValNat_def]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hw i).ne')
  have hg_ne : wgcd w x ≠ 0 := (wgcd_pos_of_ne_zero hw hx).ne'
  have hG_ne : G ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    intro hG
    have hdvd : G ∣ x i₀ ^ (m / w i₀) := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hG, zero_dvd_iff] at hdvd
    exact pow_ne_zero _ hi₀ hdvd
  have hiff : ∀ e : ℕ, e ≤ padicValNat p (wgcd w x) ↔ e ≤ padicValNat p G / m := by
    intro e
    rw [Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity hp1 hg_ne,
      dvd_wgcd_iff_pow_lcm_dvd_gcd hw (p ^ e), ← pow_mul,
      Nat.pow_dvd_iff_le_multiplicity hp1 hG_ne]
    exact (Nat.le_div_iff_mul_le hm_pos).symm
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

end PrimeAndLcm

section HomogeneityAndNormalization

/-- Weighted homogeneity of `PaperLib.Nat.wgcd`: for arbitrary weights `w : ι → ℕ`, scaling
coordinate `i` by `c ^ w i` multiplies `wgcd w x` by `c` (including for `c = 0`). -/
theorem wgcd_mul_pow {ι : Type*} [Fintype ι] (w : ι → ℕ) (c : ℕ) {x : ι → ℕ} :
    wgcd w (fun i ↦ c ^ w i * x i) = c * wgcd w x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_mul, wgcd_eq_zero_iff]
    intro i
    rcases eq_or_ne (w i) 0 with hwi | hwi
    · exact Or.inl hwi
    · exact Or.inr (by simp [zero_pow hwi])
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
  set g := wgcd w x
  set L := wgcd w (fun i ↦ c ^ w i * x i)
  have hcg_dvd : c * g ∣ L := by
    rw [dvd_wgcd_iff (c * g)]
    intro i
    rw [mul_pow]
    exact mul_dvd_mul_left (c ^ w i) (wgcd_pow_dvd w x i)
  have hc_dvd_L : c ∣ L := by
    rw [dvd_wgcd_iff c]
    intro i
    exact dvd_mul_right (c ^ w i) (x i)
  obtain ⟨k, hk⟩ := hc_dvd_L
  have hk_dvd_g : k ∣ g := by
    rw [dvd_wgcd_iff k]
    intro i
    have hL_pow : (c * k) ^ w i ∣ c ^ w i * x i := by
      rw [← hk]
      exact wgcd_pow_dvd w (fun j ↦ c ^ w j * x j) i
    rw [mul_pow] at hL_pow
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hc_pos (w i))).mp hL_pow
  have hL_dvd : L ∣ c * g := by
    rw [hk]
    exact mul_dvd_mul_left c hk_dvd_g
  exact Nat.dvd_antisymm hL_dvd hcg_dvd

/-- Dividing each coordinate `x i` by `wgcd w x ^ w i` produces a weighted-normalized family
whenever `0 < wgcd w x`. -/
theorem isWeightedNormalized_div_wgcd {ι : Type*} [Fintype ι] {w x : ι → ℕ}
    (hg : 0 < wgcd w x) :
    IsWeightedNormalized w (fun i ↦ x i / wgcd w x ^ w i) := by
  rw [isWeightedNormalized_iff]
  set g := wgcd w x
  have hmul : g * wgcd w (fun i ↦ x i / g ^ w i) = g * 1 := by
    rw [← wgcd_mul_pow w g, mul_one]
    congr 1
    ext i
    exact Nat.mul_div_cancel' (wgcd_pow_dvd w x i)
  exact Nat.mul_left_cancel hg hmul

/-- Uniqueness of weighted normalization on `ℕ`: if `0 < c`, `y` is weighted-normalized, and
`x i = c ^ w i * y i` for all `i`, then `c = wgcd w x` and `y i = x i / wgcd w x ^ w i`. -/
theorem eq_wgcd_of_eq_mul_pow_of_isWeightedNormalized {ι : Type*} [Fintype ι] {w x y : ι → ℕ}
    {c : ℕ} (hc : 0 < c) (hy : IsWeightedNormalized w y) (hx : x = fun i ↦ c ^ w i * y i) :
    c = wgcd w x ∧ y = fun i ↦ x i / wgcd w x ^ w i := by
  have hcg : c = wgcd w x := by
    rw [hx, wgcd_mul_pow w c, isWeightedNormalized_iff.mp hy, mul_one]
  refine ⟨hcg, ?_⟩
  ext i
  rw [← hcg, hx]
  exact (Nat.mul_div_cancel_left (y i) (pow_pos hc (w i))).symm

end HomogeneityAndNormalization

end Nat

/-! ### Weighted GCD on Integers -/

namespace Int

section Definitions

/-- The weighted greatest common divisor of a finite family `x : ι → ℤ` with weights `w : ι → ℕ`,
defined as `PaperLib.Nat.wgcd w (fun i ↦ (x i).natAbs)`. -/
@[expose]
def wgcd {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) : ℕ :=
  Nat.wgcd w (fun i ↦ (x i).natAbs)

/-- Equational definition of `PaperLib.Int.wgcd`. -/
theorem wgcd_def {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    wgcd w x = Nat.wgcd w (fun i ↦ (x i).natAbs) :=
  rfl

/-- Taking coordinatewise absolute values leaves `PaperLib.Int.wgcd` unchanged. -/
@[simp]
theorem wgcd_natAbs {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    wgcd w (fun i ↦ |x i|) = wgcd w x := by
  simp only [wgcd_def, Int.natAbs_abs]

/-- Coercing a family `x : ι → ℕ` to `ℤ` preserves `wgcd`. -/
@[simp]
theorem wgcd_natCast {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℕ) :
    wgcd w (fun i ↦ (x i : ℤ)) = Nat.wgcd w x := by
  simp [wgcd_def]

/-- Negating an integer family preserves `PaperLib.Int.wgcd`. -/
@[simp]
theorem wgcd_neg {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    wgcd w (-x) = wgcd w x := by
  simp [wgcd_def]

/-- An integer family `x : ι → ℤ` is *weighted-normalized* (primitive) with respect to weights
`w : ι → ℕ` when `wgcd w x = 1`. -/
@[expose]
def IsWeightedNormalized {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) : Prop :=
  wgcd w x = 1

/-- Equivalence characterization of `PaperLib.Int.IsWeightedNormalized`. -/
@[simp]
theorem isWeightedNormalized_iff {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ} :
    IsWeightedNormalized w x ↔ wgcd w x = 1 :=
  Iff.rfl

/-- Weighted scalar action `(c •_w x)_i = c ^ w_i * x_i` on integer families `x : ι → ℤ`. -/
@[expose]
def weightedSmul {ι : Type*} (w : ι → ℕ) (c : ℤ) (x : ι → ℤ) : ι → ℤ :=
  fun i ↦ c ^ w i * x i

/-- Coordinatewise evaluation of `PaperLib.Int.weightedSmul`. -/
@[simp]
theorem weightedSmul_apply {ι : Type*} (w : ι → ℕ) (c : ℤ) (x : ι → ℤ) (i : ι) :
    weightedSmul w c x i = c ^ w i * x i :=
  rfl

/-- Weighted scalar multiplication by `1` is the identity. -/
@[simp]
theorem weightedSmul_one {ι : Type*} (w : ι → ℕ) (x : ι → ℤ) :
    weightedSmul w 1 x = x := by
  ext i
  simp

/-- Associativity law for `PaperLib.Int.weightedSmul` under multiplication of scalars. -/
theorem weightedSmul_mul {ι : Type*} (w : ι → ℕ) (a b : ℤ) (x : ι → ℤ) :
    weightedSmul w (a * b) x = weightedSmul w a (weightedSmul w b x) := by
  ext i
  simp [mul_pow, mul_assoc]

end Definitions

section Properties

private theorem natAbs_finset_gcd {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    (s.gcd x).natAbs = s.gcd (fun i ↦ (x i).natAbs) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, Int.natAbs_gcd, Int.gcd_def, ih]
    rfl

/-- The weighted GCD of the zero family `0 : ι → ℤ` is `0`. -/
@[simp]
theorem wgcd_zero_right {ι : Type*} [Fintype ι] (w : ι → ℕ) : wgcd w 0 = 0 := by
  rw [wgcd_def]
  exact Nat.wgcd_zero_right w

/-- Universal divisibility property of `PaperLib.Int.wgcd`: `d.natAbs ∣ wgcd w x` if and only if
`d ^ w i ∣ x i` for all `i : ι`. -/
theorem dvd_wgcd_iff {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ} (d : ℤ) :
    d.natAbs ∣ wgcd w x ↔ ∀ i, d ^ w i ∣ x i := by
  rw [wgcd_def, Nat.dvd_wgcd_iff d.natAbs]
  refine forall_congr' fun i ↦ ?_
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]

/-- Integer-cast divisibility form of `PaperLib.Int.dvd_wgcd_iff`: `(d : ℤ) ∣ (wgcd w x : ℤ)` if
and only if `(d : ℤ) ^ w i ∣ x i` for all `i : ι`. -/
theorem natCast_dvd_wgcd_iff {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ} (d : ℕ) :
    (d : ℤ) ∣ (wgcd w x : ℤ) ↔ ∀ i, (d : ℤ) ^ w i ∣ x i := by
  rw [Int.natCast_dvd]
  simpa using dvd_wgcd_iff (d : ℤ)

/-- For every `i : ι`, `(wgcd w x : ℤ) ^ w i` divides `x i`. -/
theorem pow_dvd_wgcd {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) (i : ι) :
    (wgcd w x : ℤ) ^ w i ∣ x i :=
  (dvd_wgcd_iff (wgcd w x : ℤ)).mp (by simp) i

/-- Positivity characterization of `PaperLib.Int.wgcd`: `0 < wgcd w x` if and only if some
coordinate `i` satisfies both `0 < w i` and `x i ≠ 0`. -/
theorem wgcd_pos_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    0 < wgcd w x ↔ ∃ i, 0 < w i ∧ x i ≠ 0 := by
  rw [wgcd_def, Nat.wgcd_pos_iff]
  simp only [Int.natAbs_pos]

/-- If all weights are positive and `x : ι → ℤ` is not identically zero, then `0 < wgcd w x`. -/
theorem wgcd_pos_of_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ}
    (hw : ∀ i, 0 < w i) (hx : x ≠ 0) : 0 < wgcd w x := by
  rw [wgcd_def]
  refine Nat.wgcd_pos_of_ne_zero hw fun h ↦ hx ?_
  ext i
  exact Int.natAbs_eq_zero.mp (congrFun h i)

/-- Greatest-element characterization of `PaperLib.Int.wgcd`: whenever `0 < wgcd w x`,
`(wgcd w x : ℤ)` is the greatest integer `d` satisfying `∀ i, d ^ w i ∣ x i`. -/
theorem isGreatest_wgcd {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ}
    (hg : 0 < wgcd w x) :
    IsGreatest {d : ℤ | ∀ i, d ^ w i ∣ x i} (wgcd w x : ℤ) := by
  refine ⟨pow_dvd_wgcd w x, fun d hd ↦ ?_⟩
  have hdvd : d.natAbs ∣ wgcd w x := (dvd_wgcd_iff d).mpr hd
  have hle : d.natAbs ≤ wgcd w x := Nat.le_of_dvd hg hdvd
  exact le_trans Int.le_natAbs (Int.ofNat_le.mpr hle)

/-- When all weights equal `1`, `PaperLib.Int.wgcd` reduces to `(Finset.univ.gcd x).natAbs`. -/
@[simp]
theorem wgcd_ones {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    wgcd (fun _ ↦ 1) x = (Finset.univ.gcd x).natAbs := by
  rw [wgcd_def, Nat.wgcd_ones, natAbs_finset_gcd]

/-- Reindexing along an equivalence `e : ι ≃ ι'` leaves `PaperLib.Int.wgcd` unchanged. -/
theorem wgcd_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (w : ι' → ℕ) (x : ι' → ℤ) : wgcd (w ∘ e) (x ∘ e) = wgcd w x := by
  simp only [wgcd_def]
  exact Nat.wgcd_comp_equiv e w (fun i ↦ (x i).natAbs)

/-- Weighted homogeneity of `PaperLib.Int.wgcd` under `PaperLib.Int.weightedSmul`: for arbitrary
weights `w : ι → ℕ`, `wgcd w (weightedSmul w c x) = c.natAbs * wgcd w x`. -/
theorem wgcd_weightedSmul {ι : Type*} [Fintype ι] (w : ι → ℕ) (c : ℤ) (x : ι → ℤ) :
    wgcd w (weightedSmul w c x) = c.natAbs * wgcd w x := by
  simp only [wgcd_def, weightedSmul_apply, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.wgcd_mul_pow w c.natAbs

/-- Exact division identity reconstructing `x` from its weighted primitive part via
`PaperLib.Int.weightedSmul`. -/
theorem weightedSmul_wgcd_ediv {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    weightedSmul w (wgcd w x : ℤ) (fun i ↦ x i / (wgcd w x : ℤ) ^ w i) = x := by
  ext i
  rw [weightedSmul_apply]
  exact Int.mul_ediv_cancel' (pow_dvd_wgcd w x i)

/-- Dividing each coordinate `x i` by `(wgcd w x : ℤ) ^ w i` produces a weighted-normalized
integer family whenever `0 < wgcd w x`. -/
theorem isWeightedNormalized_ediv_wgcd {ι : Type*} [Fintype ι] {w : ι → ℕ} {x : ι → ℤ}
    (hg : 0 < wgcd w x) :
    IsWeightedNormalized w (fun i ↦ x i / (wgcd w x : ℤ) ^ w i) := by
  rw [isWeightedNormalized_iff]
  set g := wgcd w x
  have hmul : g * wgcd w (fun i ↦ x i / (g : ℤ) ^ w i) = g * 1 := by
    rw [← Int.natAbs_natCast g, ← wgcd_weightedSmul w (g : ℤ), mul_one]
    congr 1
    ext i
    rw [weightedSmul_apply]
    exact Int.mul_ediv_cancel' (pow_dvd_wgcd w x i)
  exact Nat.mul_left_cancel hg hmul

/-- Uniqueness of weighted normalization on `ℤ`: if `0 < c`, `y` is weighted-normalized, and
`x = weightedSmul w c y`, then `c = (wgcd w x : ℤ)` and
`y i = x i / (wgcd w x : ℤ) ^ w i`. -/
theorem eq_wgcd_of_eq_weightedSmul_of_isWeightedNormalized {ι : Type*} [Fintype ι]
    {w : ι → ℕ} {x y : ι → ℤ} {c : ℤ} (hc : 0 < c) (hy : IsWeightedNormalized w y)
    (hx : x = weightedSmul w c y) :
    c = (wgcd w x : ℤ) ∧ y = fun i ↦ x i / (wgcd w x : ℤ) ^ w i := by
  have hcg : c = (wgcd w x : ℤ) := by
    rw [hx, wgcd_weightedSmul w c y, isWeightedNormalized_iff.mp hy, mul_one,
      Int.natAbs_of_nonneg hc.le]
  refine ⟨hcg, ?_⟩
  ext i
  rw [← hcg, hx, weightedSmul_apply]
  exact (Int.mul_ediv_cancel_left (y i) (pow_ne_zero (w i) hc.ne')).symm

end Properties

end Int

end PaperLib

end

/-! ### Intended-Domain Witnesses -/

namespace PaperLib

namespace Nat

example : wgcd ![2, 3] ![2, 2] = 1 ∧ Nat.gcd (2 ^ 3) (2 ^ 2) = 4 := by
  decide

example : wgcd ![2, 3] ![2 ^ 2 * 3, 2 ^ 3 * 3 ^ 2] = 2 := by
  decide

example : IsWeightedNormalized ![2, 3] ![3, 9] := by
  rw [isWeightedNormalized_iff]
  decide

end Nat

namespace Int

example : wgcd ![2, 3] ![-(2 ^ 2 * 3), 2 ^ 3 * 3 ^ 2] = 2 := by
  decide

example : IsWeightedNormalized ![2, 3] ![-3, 9] := by
  rw [isWeightedNormalized_iff]
  decide

example : IsGreatest {d : ℤ | ∀ i : Fin 2, d ^ (![2, 3] i) ∣ (![-12, 72] i)} (2 : ℤ) := by
  have hg : 0 < wgcd ![2, 3] ![-12, 72] := by decide
  have h := isGreatest_wgcd hg
  have hval : (wgcd ![2, 3] ![-12, 72] : ℤ) = 2 := by decide
  rwa [hval] at h

end Int

end PaperLib
