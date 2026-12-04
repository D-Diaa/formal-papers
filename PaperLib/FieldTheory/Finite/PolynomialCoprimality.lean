module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Tactic

/-!
# Polynomial Coprimality and Prescribed GCD Degree Enumeration over Finite Fields

Over a finite field `F` of cardinality `q = Fintype.card F`, the Benjamin--Bennett polynomial
coprimality theorem asserts that for all positive degrees `s ≥ 1` and `u ≥ 1`, a uniformly random
pair `(f, g)` of polynomials over `F` of exact degrees `deg f = s` and `deg g = u` is coprime
with probability `1 - 1 / q`, and more generally has greatest common divisor of degree at most
`j < min s u` with probability `1 - q ^ (-(j + 1))`.

## Main declarations

* `Polynomial.monicPolysOfDegree`, `Polynomial.polysOfExactDegree`: finite sets of monic and
  arbitrary polynomials of exact degree `d` over a finite field `F`, with exact cardinalities
  `q ^ d` and `(q - 1) * q ^ d`, disjointness across distinct degrees, and decomposition of
  `Polynomial.degreeLT F k`.
* `Polynomial.coprimeMonicPairs`: finite set of coprime pairs of monic polynomials of degrees `s`
  and `u`, with exact cardinality `(q - 1) * q ^ (s + u - 1)` for `1 ≤ s` and `1 ≤ u`.
* `Polynomial.coprimePairsOfExactDegree`, `Polynomial.nonCoprimePairsOfExactDegree`: finite sets
  of coprime and non-coprime pairs of exact degrees `(s, u)`, with exact counts
  `(q - 1) ^ 3 * q ^ (s + u - 1)` and `(q - 1) ^ 2 * q ^ (s + u - 1)` for `1 ≤ s, u`, rational
  and real coprimality probabilities `1 - 1 / q`, and boundary counts at `s = 0` or `u = 0`.
* `Polynomial.gcdDegreeEqPairs`, `Polynomial.gcdDegreeLePairs`: finite sets of pairs of exact
  degrees `(s, u)` whose Euclidean GCD has degree `= i` or `≤ j`, with exact counts and
  probabilities `1 - q ^ (-(j + 1))` for `j < min s u`, together with the boundary identities and
  `q / (q - 1)` discrepancy at `i = min s u` and the probability-`1` regime `min s u ≤ j`.
-/

public section

namespace Polynomial

section ExactDegree

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The finite set of monic polynomials of exact natural degree `d` over `F`, built from
`Polynomial.monicEquivDegreeLT` and `Polynomial.degreeLTEquiv`. -/
noncomputable def monicPolysOfDegree (d : ℕ) : Finset F[X] :=
  Finset.univ.image fun v : Fin d → F ↦
    ((monicEquivDegreeLT d).symm ((degreeLTEquiv F d).symm v) : F[X])

/-- Unfolding identity for `Polynomial.monicPolysOfDegree`. -/
theorem monicPolysOfDegree_def (d : ℕ) :
    monicPolysOfDegree F d =
      Finset.univ.image fun v : Fin d → F ↦
        ((monicEquivDegreeLT d).symm ((degreeLTEquiv F d).symm v) : F[X]) := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.monicPolysOfDegree`. -/
@[simp]
theorem mem_monicPolysOfDegree {d : ℕ} {f : F[X]} :
    f ∈ monicPolysOfDegree F d ↔ f.Monic ∧ f.natDegree = d := by
  rw [monicPolysOfDegree_def]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ((monicEquivDegreeLT d).symm ((degreeLTEquiv F d).symm v)).2
  · rintro ⟨hmon, hdeg⟩
    refine ⟨degreeLTEquiv F d (monicEquivDegreeLT d ⟨f, hmon, hdeg⟩), ?_⟩
    rw [(degreeLTEquiv F d).symm_apply_apply, (monicEquivDegreeLT d).symm_apply_apply]

/-- Over a finite field `F` of cardinality `q`, there are `q ^ d` monic polynomials of degree
`d`. -/
@[simp]
theorem card_monicPolysOfDegree (d : ℕ) :
    (monicPolysOfDegree F d).card = Fintype.card F ^ d := by
  rw [monicPolysOfDegree_def, Finset.card_image_of_injective]
  · simp
  · intro v₁ v₂ hv
    have hv' : ((monicEquivDegreeLT d).symm ((degreeLTEquiv F d).symm v₁) :
        { p : F[X] // p.Monic ∧ p.natDegree = d }) =
        (monicEquivDegreeLT d).symm ((degreeLTEquiv F d).symm v₂) := Subtype.ext hv
    exact (degreeLTEquiv F d).symm.injective ((monicEquivDegreeLT d).symm.injective hv')

/-- The finite set of polynomials over `F` of exact degree `d` (`f.degree = d`, equivalently
`f ≠ 0 ∧ f.natDegree = d`). -/
noncomputable def polysOfExactDegree (d : ℕ) : Finset F[X] :=
  (Finset.univ ×ˢ monicPolysOfDegree F d).image fun p : Fˣ × F[X] ↦ C (p.1 : F) * p.2

/-- Unfolding identity for `Polynomial.polysOfExactDegree`. -/
theorem polysOfExactDegree_def (d : ℕ) :
    polysOfExactDegree F d =
      (Finset.univ ×ˢ monicPolysOfDegree F d).image fun p : Fˣ × F[X] ↦
        C (p.1 : F) * p.2 := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.polysOfExactDegree`. -/
@[simp]
theorem mem_polysOfExactDegree {d : ℕ} {f : F[X]} :
    f ∈ polysOfExactDegree F d ↔ f ≠ 0 ∧ f.natDegree = d := by
  rw [polysOfExactDegree_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    mem_monicPolysOfDegree, Prod.exists]
  constructor
  · rintro ⟨u, m, ⟨hm, rfl⟩, rfl⟩
    have hu : C (u : F) ≠ 0 := C_ne_zero.mpr u.ne_zero
    refine ⟨mul_ne_zero hu hm.ne_zero, ?_⟩
    rw [natDegree_C_mul u.ne_zero]
  · rintro ⟨hf0, rfl⟩
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    refine ⟨Units.mk0 f.leadingCoeff hlc, C f.leadingCoeff⁻¹ * f, ⟨?_, ?_⟩, ?_⟩
    · rw [mul_comm]
      exact monic_mul_leadingCoeff_inv hf0
    · rw [natDegree_C_mul (inv_ne_zero hlc)]
    · rw [Units.val_mk0, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, map_one, one_mul]

variable {F} in
/-- Membership in `polysOfExactDegree F d` in terms of `WithBot ℕ` polynomial degree. -/
theorem mem_polysOfExactDegree_iff_degree_eq {d : ℕ} {f : F[X]} :
    f ∈ polysOfExactDegree F d ↔ f.degree = (d : WithBot ℕ) := by
  rw [mem_polysOfExactDegree]
  constructor
  · rintro ⟨hf0, rfl⟩
    exact degree_eq_natDegree hf0
  · intro hdeg
    have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdeg
    exact ⟨hf0, (degree_eq_iff_natDegree_eq hf0).mp hdeg⟩

/-- Over a finite field `F` of cardinality `q`, there are `(q - 1) * q ^ d` polynomials of exact
degree `d`. -/
@[simp]
theorem card_polysOfExactDegree (d : ℕ) :
    (polysOfExactDegree F d).card = (Fintype.card F - 1) * Fintype.card F ^ d := by
  rw [polysOfExactDegree_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_units, card_monicPolysOfDegree]
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.coe_product, Finset.coe_univ, Set.univ_prod, Set.mem_preimage,
      Finset.mem_coe, mem_monicPolysOfDegree] at hp₁ hp₂
    dsimp only at h
    have hm₁ : p₁.2.Monic := hp₁.1
    have hm₂ : p₂.2.Monic := hp₂.1
    have hlc : (C (p₁.1 : F) * p₁.2).leadingCoeff = (C (p₂.1 : F) * p₂.2).leadingCoeff :=
      congrArg leadingCoeff h
    rw [hm₁.leadingCoeff_C_mul, hm₂.leadingCoeff_C_mul] at hlc
    have hu : p₁.1 = p₂.1 := Units.ext hlc
    have hm : p₁.2 = p₂.2 := by
      rw [hu] at h
      exact mul_left_cancel₀ (C_ne_zero.mpr p₂.1.ne_zero) h
    exact Prod.ext hu hm

variable {F} in
/-- Every polynomial in `Polynomial.degreeLT F k` is either `0` or lies in
`polysOfExactDegree F d` for some `d < k`. -/
theorem mem_degreeLT_iff_zero_or_exists_exactDegree {k : ℕ} {f : F[X]} :
    f ∈ degreeLT F k ↔ f = 0 ∨ ∃ d < k, f ∈ polysOfExactDegree F d := by
  rw [mem_degreeLT]
  constructor
  · intro hlt
    rcases eq_or_ne f 0 with rfl | hf0
    · exact Or.inl rfl
    · refine Or.inr ⟨f.natDegree, ?_, mem_polysOfExactDegree.mpr ⟨hf0, rfl⟩⟩
      exact (natDegree_lt_iff_degree_lt hf0).mpr hlt
  · rintro (rfl | ⟨d, hdk, hmem⟩)
    · simp
    · rw [mem_polysOfExactDegree_iff_degree_eq.mp hmem]
      exact WithBot.coe_lt_coe.mpr hdk

variable {F} in
/-- Exact-degree polynomial finsets for distinct degrees are disjoint. -/
theorem disjoint_polysOfExactDegree {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (polysOfExactDegree F d₁) (polysOfExactDegree F d₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_polysOfExactDegree.mp h₁).2.symm.trans (mem_polysOfExactDegree.mp h₂).2)

/-- Summing the counts of exact-degree polynomials below `k` plus `1` for `0` recovers `q ^ k`. -/
theorem sum_card_polysOfExactDegree_range (k : ℕ) :
    (∑ d ∈ Finset.range k, (polysOfExactDegree F d).card) + 1 = Fintype.card F ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Finset.sum_range_succ, add_right_comm, ih, card_polysOfExactDegree]
    zify [hq]
    ring

end ExactDegree

section CoprimeDefs

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The finite set of coprime pairs `(f, g)` of monic polynomials over `F` of degrees `s` and
`u`. -/
noncomputable def coprimeMonicPairs (s u : ℕ) : Finset (F[X] × F[X]) :=
  @Finset.filter _ (fun fg : F[X] × F[X] ↦ IsCoprime fg.1 fg.2) (Classical.decPred _)
    (monicPolysOfDegree F s ×ˢ monicPolysOfDegree F u)

/-- Unfolding identity for `Polynomial.coprimeMonicPairs`. -/
theorem coprimeMonicPairs_def (s u : ℕ) :
    coprimeMonicPairs F s u =
      @Finset.filter _ (fun fg : F[X] × F[X] ↦ IsCoprime fg.1 fg.2) (Classical.decPred _)
        (monicPolysOfDegree F s ×ˢ monicPolysOfDegree F u) := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.coprimeMonicPairs`. -/
@[simp]
theorem mem_coprimeMonicPairs {s u : ℕ} {fg : F[X] × F[X]} :
    fg ∈ coprimeMonicPairs F s u ↔
      fg.1.Monic ∧ fg.1.natDegree = s ∧ fg.2.Monic ∧ fg.2.natDegree = u ∧
        IsCoprime fg.1 fg.2 := by
  classical
  rw [coprimeMonicPairs_def, Finset.mem_filter, Finset.mem_product, mem_monicPolysOfDegree,
    mem_monicPolysOfDegree]
  tauto

/-- The finite set of coprime pairs `(f, g)` of polynomials over `F` of exact degrees `s` and
`u`. -/
noncomputable def coprimePairsOfExactDegree (s u : ℕ) : Finset (F[X] × F[X]) :=
  @Finset.filter _ (fun fg : F[X] × F[X] ↦ IsCoprime fg.1 fg.2) (Classical.decPred _)
    (polysOfExactDegree F s ×ˢ polysOfExactDegree F u)

/-- Unfolding identity for `Polynomial.coprimePairsOfExactDegree`. -/
theorem coprimePairsOfExactDegree_def (s u : ℕ) :
    coprimePairsOfExactDegree F s u =
      @Finset.filter _ (fun fg : F[X] × F[X] ↦ IsCoprime fg.1 fg.2) (Classical.decPred _)
        (polysOfExactDegree F s ×ˢ polysOfExactDegree F u) := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.coprimePairsOfExactDegree`. -/
@[simp]
theorem mem_coprimePairsOfExactDegree {s u : ℕ} {fg : F[X] × F[X]} :
    fg ∈ coprimePairsOfExactDegree F s u ↔
      fg.1 ≠ 0 ∧ fg.1.natDegree = s ∧ fg.2 ≠ 0 ∧ fg.2.natDegree = u ∧
        IsCoprime fg.1 fg.2 := by
  classical
  rw [coprimePairsOfExactDegree_def, Finset.mem_filter, Finset.mem_product,
    mem_polysOfExactDegree, mem_polysOfExactDegree]
  tauto

/-- The finite set of non-coprime pairs `(f, g)` of polynomials over `F` of exact degrees `s`
and `u`. -/
noncomputable def nonCoprimePairsOfExactDegree (s u : ℕ) : Finset (F[X] × F[X]) :=
  @Finset.filter _ (fun fg : F[X] × F[X] ↦ ¬IsCoprime fg.1 fg.2) (Classical.decPred _)
    (polysOfExactDegree F s ×ˢ polysOfExactDegree F u)

/-- Unfolding identity for `Polynomial.nonCoprimePairsOfExactDegree`. -/
theorem nonCoprimePairsOfExactDegree_def (s u : ℕ) :
    nonCoprimePairsOfExactDegree F s u =
      @Finset.filter _ (fun fg : F[X] × F[X] ↦ ¬IsCoprime fg.1 fg.2) (Classical.decPred _)
        (polysOfExactDegree F s ×ˢ polysOfExactDegree F u) := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.nonCoprimePairsOfExactDegree`. -/
@[simp]
theorem mem_nonCoprimePairsOfExactDegree {s u : ℕ} {fg : F[X] × F[X]} :
    fg ∈ nonCoprimePairsOfExactDegree F s u ↔
      fg.1 ≠ 0 ∧ fg.1.natDegree = s ∧ fg.2 ≠ 0 ∧ fg.2.natDegree = u ∧
        ¬IsCoprime fg.1 fg.2 := by
  rw [nonCoprimePairsOfExactDegree_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_product, mem_polysOfExactDegree, mem_polysOfExactDegree]
  tauto

/-- The finite set of pairs `(f, g)` of polynomials over `F` of exact degrees `s` and `u`
whose Euclidean GCD has natural degree `i`. -/
noncomputable def gcdDegreeEqPairs (s u i : ℕ) : Finset (F[X] × F[X]) :=
  (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).filter fun fg ↦
    (EuclideanDomain.gcd fg.1 fg.2).natDegree = i

/-- Unfolding identity for `Polynomial.gcdDegreeEqPairs`. -/
theorem gcdDegreeEqPairs_def (s u i : ℕ) :
    gcdDegreeEqPairs F s u i =
      (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).filter fun fg ↦
        (EuclideanDomain.gcd fg.1 fg.2).natDegree = i := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.gcdDegreeEqPairs`. -/
@[simp]
theorem mem_gcdDegreeEqPairs {s u i : ℕ} {fg : F[X] × F[X]} :
    fg ∈ gcdDegreeEqPairs F s u i ↔
      fg.1 ≠ 0 ∧ fg.1.natDegree = s ∧ fg.2 ≠ 0 ∧ fg.2.natDegree = u ∧
        (EuclideanDomain.gcd fg.1 fg.2).natDegree = i := by
  rw [gcdDegreeEqPairs_def, Finset.mem_filter, Finset.mem_product,
    mem_polysOfExactDegree, mem_polysOfExactDegree]
  tauto

/-- The finite set of pairs `(f, g)` of polynomials over `F` of exact degrees `s` and `u`
whose Euclidean GCD has natural degree at most `j`. -/
noncomputable def gcdDegreeLePairs (s u j : ℕ) : Finset (F[X] × F[X]) :=
  (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).filter fun fg ↦
    (EuclideanDomain.gcd fg.1 fg.2).natDegree ≤ j

/-- Unfolding identity for `Polynomial.gcdDegreeLePairs`. -/
theorem gcdDegreeLePairs_def (s u j : ℕ) :
    gcdDegreeLePairs F s u j =
      (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).filter fun fg ↦
        (EuclideanDomain.gcd fg.1 fg.2).natDegree ≤ j := by
  rfl

variable {F} in
/-- Membership characterization for `Polynomial.gcdDegreeLePairs`. -/
@[simp]
theorem mem_gcdDegreeLePairs {s u j : ℕ} {fg : F[X] × F[X]} :
    fg ∈ gcdDegreeLePairs F s u j ↔
      fg.1 ≠ 0 ∧ fg.1.natDegree = s ∧ fg.2 ≠ 0 ∧ fg.2.natDegree = u ∧
        (EuclideanDomain.gcd fg.1 fg.2).natDegree ≤ j := by
  rw [gcdDegreeLePairs_def, Finset.mem_filter, Finset.mem_product,
    mem_polysOfExactDegree, mem_polysOfExactDegree]
  tauto

end CoprimeDefs

section FieldHelpers

private lemma monic_divByMonic_of_le {F : Type*} [Field F] {f g : F[X]} {s u : ℕ}
    (hf : f.Monic) (hfs : f.natDegree = s)
    (hg : g.Monic) (hgu : g.natDegree = u) (hsu : s ≤ u) :
    (g /ₘ f).Monic ∧ (g /ₘ f).natDegree = u - s := by
  have hdeg : f.degree ≤ g.degree := by
    rw [degree_eq_natDegree hf.ne_zero, degree_eq_natDegree hg.ne_zero, hfs, hgu]
    exact WithBot.coe_le_coe.mpr hsu
  have hdiv0 : g /ₘ f ≠ 0 := by
    rw [Ne, divByMonic_eq_zero_iff hf]
    exact not_lt.mpr hdeg
  have hlc : (g /ₘ f).leadingCoeff = 1 := by
    have hmodlt : (g %ₘ f).degree < (f * (g /ₘ f)).degree := by
      refine lt_of_lt_of_le (degree_modByMonic_lt g hf) ?_
      have hlc_mul : f.leadingCoeff * (g /ₘ f).leadingCoeff ≠ 0 := by
        rw [hf.leadingCoeff, one_mul]
        exact leadingCoeff_ne_zero.mpr hdiv0
      rw [degree_mul' hlc_mul, degree_eq_natDegree hf.ne_zero,
        degree_eq_natDegree hdiv0, ← Nat.cast_add, Nat.cast_le]
      exact Nat.le_add_right _ _
    have hadd := modByMonic_add_div g f
    have hlc_eq : (f * (g /ₘ f)).leadingCoeff = g.leadingCoeff := by
      conv_rhs => rw [← hadd]
      rw [leadingCoeff_add_of_degree_lt hmodlt]
    rw [leadingCoeff_mul, hf.leadingCoeff, one_mul, hg.leadingCoeff] at hlc_eq
    exact hlc_eq
  refine ⟨hlc, ?_⟩
  rw [natDegree_divByMonic g hf, hfs, hgu]

private lemma monic_mul_add_of_degree_lt {F : Type*} [Field F] {f h r : F[X]} {s u : ℕ}
    (hf : f.Monic) (hfs : f.natDegree = s)
    (hh : h.Monic) (hhu : h.natDegree = u - s) (hsu : s ≤ u)
    (hr : r.degree < (s : WithBot ℕ)) :
    (f * h + r).Monic ∧ (f * h + r).natDegree = u := by
  have hrdeg : r.degree < (f * h).degree := by
    have hmul : (f * h).Monic := hf.mul hh
    have hdeg_mul : (f * h).natDegree = u := by
      rw [hf.natDegree_mul' hh.ne_zero, hfs, hhu, Nat.add_sub_of_le hsu]
    rw [degree_eq_natDegree hmul.ne_zero, hdeg_mul]
    exact lt_of_lt_of_le hr (WithBot.coe_le_coe.mpr hsu)
  refine ⟨?_, ?_⟩
  · exact (hf.mul hh).add_of_left hrdeg
  · rw [add_comm, natDegree_add_eq_right_of_degree_lt hrdeg,
      hf.natDegree_mul' hh.ne_zero, hfs, hhu, Nat.add_sub_of_le hsu]

private lemma divByMonic_mul_add_eq {F : Type*} [Field F] {f h r : F[X]}
    (hf : f.Monic) (hr : r.degree < f.degree) :
    (f * h + r) /ₘ f = h ∧ (f * h + r) %ₘ f = r := by
  have hm := div_modByMonic_unique h r hf ⟨by rw [add_comm], hr⟩
  exact ⟨hm.1, hm.2⟩

private lemma isCoprime_C_right {F : Type*} [Field F] (f : F[X]) {c : F} (hc : c ≠ 0) :
    IsCoprime f (C c) :=
  ⟨0, C c⁻¹, by simp [← C_mul, hc]⟩

private lemma associated_gcd_mul_of_isCoprime {F : Type*} [Field F] [DecidableEq F]
    {h f g : F[X]} (hcp : IsCoprime f g) :
    Associated (EuclideanDomain.gcd (h * f) (h * g)) h := by
  refine associated_of_dvd_dvd ?_ (EuclideanDomain.dvd_gcd (dvd_mul_right h f) (dvd_mul_right h g))
  obtain ⟨a, b, hab⟩ := hcp
  have h1 : h = a * (h * f) + b * (h * g) := by
    calc
      h = h * (a * f + b * g) := by rw [hab, mul_one]
      _ = a * (h * f) + b * (h * g) := by ring
  conv_rhs => rw [h1]
  exact dvd_add ((EuclideanDomain.gcd_dvd_left _ _).mul_left a)
    ((EuclideanDomain.gcd_dvd_right _ _).mul_left b)

private lemma natDegree_gcd_mul_of_isCoprime {F : Type*} [Field F] [DecidableEq F]
    {h f g : F[X]} (hh : h ≠ 0) (hcp : IsCoprime f g) :
    (EuclideanDomain.gcd (h * f) (h * g)).natDegree = h.natDegree := by
  have hassoc : Associated (EuclideanDomain.gcd (h * f) (h * g)) h :=
    associated_gcd_mul_of_isCoprime hcp
  have hne : EuclideanDomain.gcd (h * f) (h * g) ≠ 0 := fun h0 ↦
    hh (zero_dvd_iff.mp (h0 ▸ hassoc.dvd))
  exact le_antisymm
    (natDegree_le_of_dvd hassoc.dvd hh)
    (natDegree_le_of_dvd hassoc.dvd' hne)

end FieldHelpers

section CoprimeCount

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

private noncomputable def degreeLTFinset (s : ℕ) : Finset F[X] :=
  Finset.univ.image fun v : Fin s → F ↦ ((degreeLTEquiv F s).symm v : F[X])

private lemma mem_degreeLTFinset {s : ℕ} {r : F[X]} :
    r ∈ degreeLTFinset F s ↔ r.degree < (s : WithBot ℕ) := by
  rw [degreeLTFinset, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact mem_degreeLT.mp ((degreeLTEquiv F s).symm v).2
  · intro hr
    refine ⟨degreeLTEquiv F s ⟨r, mem_degreeLT.mpr hr⟩, ?_⟩
    rw [(degreeLTEquiv F s).symm_apply_apply]

private lemma card_coprimeMonicPairs_symm (s u : ℕ) :
    (coprimeMonicPairs F s u).card = (coprimeMonicPairs F u s).card := by
  refine Finset.card_bij (fun fg _ ↦ (fg.2, fg.1)) ?_ ?_ ?_
  · intro ⟨f, g⟩ hfg
    simp only [mem_coprimeMonicPairs] at hfg ⊢
    exact ⟨hfg.2.2.1, hfg.2.2.2.1, hfg.1, hfg.2.1, hfg.2.2.2.2.symm⟩
  · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro ⟨g, f⟩ hgf
    refine ⟨(f, g), ?_, rfl⟩
    simp only [mem_coprimeMonicPairs] at hgf ⊢
    exact ⟨hgf.2.2.1, hgf.2.2.2.1, hgf.1, hgf.2.1, hgf.2.2.2.2.symm⟩

private lemma card_coprimeMonicPairs_fiber {f : F[X]} {s u : ℕ}
    (hf : f ∈ monicPolysOfDegree F s) (hsu : s ≤ u) :
    (@Finset.filter _ (fun g : F[X] ↦ IsCoprime f g) (Classical.decPred _)
        (monicPolysOfDegree F u)).card =
      (monicPolysOfDegree F (u - s)).card *
        (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
          (degreeLTFinset F s)).card := by
  classical
  rw [mem_monicPolysOfDegree] at hf
  rcases hf with ⟨hfmon, rfl⟩
  have hcard :
      (@Finset.filter _ (fun g : F[X] ↦ IsCoprime f g) (Classical.decPred _)
          (monicPolysOfDegree F u)).card =
        (monicPolysOfDegree F (u - f.natDegree) ×ˢ
          @Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
            (degreeLTFinset F f.natDegree)).card := by
    refine Finset.card_bij (fun g _ ↦ (g /ₘ f, g %ₘ f)) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter, mem_monicPolysOfDegree] at hg
      rw [Finset.mem_product, mem_monicPolysOfDegree, Finset.mem_filter, mem_degreeLTFinset]
      have hdiv := monic_divByMonic_of_le hfmon rfl hg.1.1 hg.1.2 hsu
      have hmodlt : (g %ₘ f).degree < (f.natDegree : WithBot ℕ) := by
        rw [← degree_eq_natDegree hfmon.ne_zero]
        exact degree_modByMonic_lt g hfmon
      have hcop : IsCoprime f (g %ₘ f) := by
        have hdecomp : f * (g /ₘ f) + g %ₘ f = g := by
          rw [add_comm]
          exact modByMonic_add_div g f
        rw [← IsCoprime.mul_add_left_right_iff (z := g /ₘ f), hdecomp]
        exact hg.2
      exact ⟨hdiv, hmodlt, hcop⟩
    · intro g₁ _ g₂ _ h
      have hdiv : g₁ /ₘ f = g₂ /ₘ f := congrArg Prod.fst h
      have hmod : g₁ %ₘ f = g₂ %ₘ f := congrArg Prod.snd h
      rw [← modByMonic_add_div g₁ f, ← modByMonic_add_div g₂ f, hdiv, hmod]
    · rintro ⟨h, r⟩ hhr
      rw [Finset.mem_product, mem_monicPolysOfDegree, Finset.mem_filter, mem_degreeLTFinset] at hhr
      have hrdeg : r.degree < f.degree := by
        rw [degree_eq_natDegree hfmon.ne_zero]
        exact hhr.2.1
      have hdivmod := divByMonic_mul_add_eq (h := h) hfmon hrdeg
      refine ⟨f * h + r, ?_, Prod.ext hdivmod.1 hdivmod.2⟩
      rw [Finset.mem_filter, mem_monicPolysOfDegree]
      refine ⟨monic_mul_add_of_degree_lt hfmon rfl hhr.1.1 hhr.1.2 hsu hhr.2.1, ?_⟩
      exact IsCoprime.mul_add_left_right_iff.mpr hhr.2.2
  rw [hcard, Finset.card_product]

private lemma card_filter_monic_exact_isCoprime (s k : ℕ) :
    (@Finset.filter _ (fun fp : F[X] × F[X] ↦ IsCoprime fp.1 fp.2) (Classical.decPred _)
        (monicPolysOfDegree F s ×ˢ polysOfExactDegree F k)).card =
      (Fintype.card F - 1) * (coprimeMonicPairs F s k).card := by
  classical
  have hcard :
      (@Finset.filter _ (fun fp : F[X] × F[X] ↦ IsCoprime fp.1 fp.2) (Classical.decPred _)
          (monicPolysOfDegree F s ×ˢ polysOfExactDegree F k)).card =
        ((Finset.univ : Finset Fˣ) ×ˢ coprimeMonicPairs F s k).card := by
    refine Finset.card_bij
      (fun fp hfp ↦ (Units.mk0 fp.2.leadingCoeff (leadingCoeff_ne_zero.mpr (by
        rw [Finset.mem_filter, Finset.mem_product, mem_polysOfExactDegree] at hfp
        exact hfp.1.2.1)), (fp.1, C fp.2.leadingCoeff⁻¹ * fp.2))) ?_ ?_ ?_
    · intro fp hfp
      rw [Finset.mem_filter, Finset.mem_product, mem_monicPolysOfDegree,
        mem_polysOfExactDegree] at hfp
      rcases hfp with ⟨⟨hf, ⟨hg0, hgdeg⟩⟩, hcp⟩
      have hlc : fp.2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      rw [Finset.mem_product, mem_coprimeMonicPairs]
      dsimp only
      refine ⟨Finset.mem_univ _, hf.1, hf.2, ?_, ?_, ?_⟩
      · rw [mul_comm]
        exact monic_mul_leadingCoeff_inv hg0
      · rw [natDegree_C_mul (inv_ne_zero hlc), hgdeg]
      · exact (isCoprime_mul_unit_left_right (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc)))
          fp.1 fp.2).mpr hcp
    · intro fp₁ hfp₁ fp₂ hfp₂ h
      rw [Finset.mem_filter, Finset.mem_product, mem_polysOfExactDegree] at hfp₁ hfp₂
      have hu : fp₁.2.leadingCoeff = fp₂.2.leadingCoeff := by
        simpa [Units.ext_iff] using congrArg Prod.fst h
      have h1 : fp₁.1 = fp₂.1 := congrArg (fun x ↦ x.2.1) h
      have h2' : C fp₁.2.leadingCoeff⁻¹ * fp₁.2 = C fp₂.2.leadingCoeff⁻¹ * fp₂.2 :=
        congrArg (fun x ↦ x.2.2) h
      rw [hu] at h2'
      have hc : C fp₂.2.leadingCoeff⁻¹ ≠ 0 :=
        C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hfp₂.1.2.1))
      exact Prod.ext h1 (mul_left_cancel₀ hc h2')
    · rintro ⟨u, ⟨f, m⟩⟩ hmem
      rw [Finset.mem_product, mem_coprimeMonicPairs] at hmem
      rcases hmem with ⟨_, hfmon, hfdeg, hmmon, hmdeg, hcp⟩
      have hu : C (u : F) ≠ 0 := C_ne_zero.mpr u.ne_zero
      refine ⟨(f, C (u : F) * m), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, mem_monicPolysOfDegree,
          mem_polysOfExactDegree]
        dsimp only
        refine ⟨⟨⟨hfmon, hfdeg⟩, mul_ne_zero hu hmmon.ne_zero, ?_⟩, ?_⟩
        · rw [natDegree_C_mul u.ne_zero, hmdeg]
        · exact (isCoprime_mul_unit_left_right (isUnit_C.mpr u.isUnit) f m).mpr hcp
      · have hlc : (C (u : F) * m).leadingCoeff = (u : F) := hmmon.leadingCoeff_C_mul (u : F)
        apply Prod.ext
        · exact Units.ext (by simpa using hlc)
        · exact Prod.ext rfl (by simp [hlc, ← mul_assoc, ← C_mul])
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_units]

private lemma card_coprimePairsOfExactDegree_eq_mul_monic (s u : ℕ) :
    (coprimePairsOfExactDegree F s u).card =
      (Fintype.card F - 1) ^ 2 * (coprimeMonicPairs F s u).card := by
  have hcard :
      (coprimePairsOfExactDegree F s u).card =
        (((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)) ×ˢ
          coprimeMonicPairs F s u).card := by
    refine Finset.card_bij
      (fun fg hfg ↦
        ((Units.mk0 fg.1.leadingCoeff (leadingCoeff_ne_zero.mpr (by
          rw [mem_coprimePairsOfExactDegree] at hfg
          exact hfg.1)),
         Units.mk0 fg.2.leadingCoeff (leadingCoeff_ne_zero.mpr (by
          rw [mem_coprimePairsOfExactDegree] at hfg
          exact hfg.2.2.1))),
         (C fg.1.leadingCoeff⁻¹ * fg.1, C fg.2.leadingCoeff⁻¹ * fg.2))) ?_ ?_ ?_
    · intro fg hfg
      rw [mem_coprimePairsOfExactDegree] at hfg
      rcases hfg with ⟨hf0, hfs, hg0, hgu, hcp⟩
      have hlc₁ : fg.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      have hlc₂ : fg.2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      rw [Finset.mem_product, mem_coprimeMonicPairs]
      dsimp only
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · show (C fg.1.leadingCoeff⁻¹ * fg.1).Monic
        rw [mul_comm]
        exact monic_mul_leadingCoeff_inv hf0
      · rw [natDegree_C_mul (inv_ne_zero hlc₁), hfs]
      · show (C fg.2.leadingCoeff⁻¹ * fg.2).Monic
        rw [mul_comm]
        exact monic_mul_leadingCoeff_inv hg0
      · rw [natDegree_C_mul (inv_ne_zero hlc₂), hgu]
      · exact (isCoprime_mul_units_left (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc₁)))
          (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc₂))) fg.1 fg.2).mpr hcp
    · intro fg₁ hfg₁ fg₂ hfg₂ h
      rw [mem_coprimePairsOfExactDegree] at hfg₁ hfg₂
      have hu₁ : fg₁.1.leadingCoeff = fg₂.1.leadingCoeff := by
        simpa [Units.ext_iff] using congrArg (fun x ↦ x.1.1) h
      have hu₂ : fg₁.2.leadingCoeff = fg₂.2.leadingCoeff := by
        simpa [Units.ext_iff] using congrArg (fun x ↦ x.1.2) h
      have hf' : C fg₁.1.leadingCoeff⁻¹ * fg₁.1 = C fg₂.1.leadingCoeff⁻¹ * fg₂.1 :=
        congrArg (fun x ↦ x.2.1) h
      have hg' : C fg₁.2.leadingCoeff⁻¹ * fg₁.2 = C fg₂.2.leadingCoeff⁻¹ * fg₂.2 :=
        congrArg (fun x ↦ x.2.2) h
      rw [hu₁] at hf'
      rw [hu₂] at hg'
      have hc₁ : C fg₂.1.leadingCoeff⁻¹ ≠ 0 :=
        C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hfg₂.1))
      have hc₂ : C fg₂.2.leadingCoeff⁻¹ ≠ 0 :=
        C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hfg₂.2.2.1))
      exact Prod.ext (mul_left_cancel₀ hc₁ hf') (mul_left_cancel₀ hc₂ hg')
    · rintro ⟨⟨u₁, u₂⟩, ⟨m₁, m₂⟩⟩ hmem
      rw [Finset.mem_product, mem_coprimeMonicPairs] at hmem
      rcases hmem with ⟨_, hm₁, hd₁, hm₂, hd₂, hcp⟩
      have hu₁ : C (u₁ : F) ≠ 0 := C_ne_zero.mpr u₁.ne_zero
      have hu₂ : C (u₂ : F) ≠ 0 := C_ne_zero.mpr u₂.ne_zero
      refine ⟨(C (u₁ : F) * m₁, C (u₂ : F) * m₂), ?_, ?_⟩
      · rw [mem_coprimePairsOfExactDegree]
        dsimp only
        refine ⟨mul_ne_zero hu₁ hm₁.ne_zero, ?_, mul_ne_zero hu₂ hm₂.ne_zero, ?_, ?_⟩
        · rw [natDegree_C_mul u₁.ne_zero, hd₁]
        · rw [natDegree_C_mul u₂.ne_zero, hd₂]
        · exact (isCoprime_mul_units_left (isUnit_C.mpr u₁.isUnit) (isUnit_C.mpr u₂.isUnit)
            m₁ m₂).mpr hcp
      · have hlc₁ : (C (u₁ : F) * m₁).leadingCoeff = (u₁ : F) := hm₁.leadingCoeff_C_mul (u₁ : F)
        have hlc₂ : (C (u₂ : F) * m₂).leadingCoeff = (u₂ : F) := hm₂.leadingCoeff_C_mul (u₂ : F)
        apply Prod.ext
        · exact Prod.ext (Units.ext (by simpa using hlc₁)) (Units.ext (by simpa using hlc₂))
        · exact Prod.ext
            (by simp [hlc₁, ← mul_assoc, ← C_mul])
            (by simp [hlc₂, ← mul_assoc, ← C_mul])
  rw [hcard, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_units, sq]

private lemma card_filter_degreeLT_isCoprime_eq_sum {f : F[X]} {s : ℕ}
    (hf : f ∈ monicPolysOfDegree F s) (hs : 1 ≤ s) :
    (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
        (degreeLTFinset F s)).card =
      (Fintype.card F - 1) +
        ∑ k ∈ Finset.Ico 1 s,
          (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
            (polysOfExactDegree F k)).card := by
  classical
  rw [mem_monicPolysOfDegree] at hf
  have hnotunit : ¬IsUnit f := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  have hpart :
      @Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
          (degreeLTFinset F s) =
        (Finset.range s).biUnion fun k ↦
          @Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
            (polysOfExactDegree F k) := by
    ext r
    simp only [Finset.mem_filter, mem_degreeLTFinset, Finset.mem_biUnion, Finset.mem_range,
      mem_polysOfExactDegree]
    constructor
    · rintro ⟨hrdeg, hcp⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hnotunit (isCoprime_zero_right.mp hcp)
      exact ⟨r.natDegree, (natDegree_lt_iff_degree_lt hr0).mpr hrdeg, ⟨hr0, rfl⟩, hcp⟩
    · rintro ⟨k, hks, ⟨hr0, rfl⟩, hcp⟩
      exact ⟨(natDegree_lt_iff_degree_lt hr0).mp hks, hcp⟩
  rw [hpart, Finset.card_biUnion]
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hs]
    congr 1
    have h0 :
        @Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
            (polysOfExactDegree F 0) =
          polysOfExactDegree F 0 := by
      ext r
      simp only [Finset.mem_filter, mem_polysOfExactDegree, and_iff_left_iff_imp]
      rintro ⟨hr0, hrdeg⟩
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hrdeg
      exact isCoprime_C_right f fun hc ↦ hr0 (by simp [hc])
    rw [h0, card_polysOfExactDegree, pow_zero, mul_one]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun r h₁ h₂ ↦
      Finset.disjoint_left.mp (disjoint_polysOfExactDegree (F := F) hne)
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1

private lemma telescoping_coprimeMonic_sum (q s : ℕ) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    q ^ s * (q - 1) + ∑ k ∈ Finset.Ico 1 s, (q - 1) * ((q - 1) * q ^ (s + k - 1)) =
      (q - 1) * q ^ (2 * s - 1) := by
  have hreindex :
      ∑ k ∈ Finset.Ico 1 s, (q - 1) * ((q - 1) * q ^ (s + k - 1)) =
        ∑ j ∈ Finset.range (s - 1), (q - 1) * ((q - 1) * q ^ (s + j)) := by
    have hico : Finset.Ico 1 s = (Finset.range (s - 1)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk1, hks⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hjs, rfl⟩
        omega
    rw [hico, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · intro a _ b _ hab
      exact Nat.succ.inj hab
  rw [hreindex]
  zify [hq]
  have htele :
      ∑ j ∈ Finset.range (s - 1), ((q : ℤ) - 1) * (((q : ℤ) - 1) * (q : ℤ) ^ (s + j)) =
        ((q : ℤ) - 1) * ((q : ℤ) ^ (s + (s - 1)) - (q : ℤ) ^ s) := by
    rw [← Finset.mul_sum]
    congr 1
    have hstep :
        ∑ j ∈ Finset.range (s - 1), ((q : ℤ) - 1) * (q : ℤ) ^ (s + j) =
          ∑ j ∈ Finset.range (s - 1), ((q : ℤ) ^ (s + (j + 1)) - (q : ℤ) ^ (s + j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show s + (j + 1) = s + j + 1 by omega, pow_succ']
      ring
    rw [hstep, Finset.sum_range_sub (fun j ↦ (q : ℤ) ^ (s + j)) (s - 1), add_zero]
  rw [htele, show s + (s - 1) = 2 * s - 1 by omega]
  ring

private lemma card_coprimeMonicPairs_aux :
    ∀ n s u : ℕ, s + u = n → 1 ≤ s → 1 ≤ u →
      (coprimeMonicPairs F s u).card = (Fintype.card F - 1) * Fintype.card F ^ (s + u - 1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    suffices hle : ∀ s u : ℕ, s + u = n → 1 ≤ s → 1 ≤ u → s ≤ u →
        (coprimeMonicPairs F s u).card = (Fintype.card F - 1) * Fintype.card F ^ (s + u - 1) by
      intro s u hsu_eq hs hu
      rcases le_total s u with hsu | hus
      · exact hle s u hsu_eq hs hu hsu
      · rw [card_coprimeMonicPairs_symm, add_comm s u]
        exact hle u s (by omega) hu hs hus
    intro s u hsu_eq hs hu hsu
    have hsum :
        (coprimeMonicPairs F s u).card =
          ∑ f ∈ monicPolysOfDegree F s,
            (@Finset.filter _ (fun g : F[X] ↦ IsCoprime f g) (Classical.decPred _)
              (monicPolysOfDegree F u)).card := by
      rw [coprimeMonicPairs_def, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.card_filter]
    have hfiber :
        ∑ f ∈ monicPolysOfDegree F s,
            (@Finset.filter _ (fun g : F[X] ↦ IsCoprime f g) (Classical.decPred _)
              (monicPolysOfDegree F u)).card =
          Fintype.card F ^ (u - s) *
            ∑ f ∈ monicPolysOfDegree F s,
              (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
                (degreeLTFinset F s)).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [card_coprimeMonicPairs_fiber F hf hsu, card_monicPolysOfDegree]
    have hdegsum :
        ∑ f ∈ monicPolysOfDegree F s,
            (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
              (degreeLTFinset F s)).card =
          Fintype.card F ^ s * (Fintype.card F - 1) +
            ∑ k ∈ Finset.Ico 1 s,
              (@Finset.filter _ (fun fp : F[X] × F[X] ↦ IsCoprime fp.1 fp.2) (Classical.decPred _)
                (monicPolysOfDegree F s ×ˢ polysOfExactDegree F k)).card := by
      have h1 :
          ∑ f ∈ monicPolysOfDegree F s,
              (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
                (degreeLTFinset F s)).card =
            ∑ f ∈ monicPolysOfDegree F s,
              ((Fintype.card F - 1) +
                ∑ k ∈ Finset.Ico 1 s,
                  (@Finset.filter _ (fun r : F[X] ↦ IsCoprime f r) (Classical.decPred _)
                    (polysOfExactDegree F k)).card) :=
        Finset.sum_congr rfl fun f hf ↦ card_filter_degreeLT_isCoprime_eq_sum F hf hs
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_monicPolysOfDegree,
        Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.card_filter]
    have hinner :
        ∑ k ∈ Finset.Ico 1 s,
            (@Finset.filter _ (fun fp : F[X] × F[X] ↦ IsCoprime fp.1 fp.2) (Classical.decPred _)
              (monicPolysOfDegree F s ×ˢ polysOfExactDegree F k)).card =
          ∑ k ∈ Finset.Ico 1 s,
            (Fintype.card F - 1) * ((Fintype.card F - 1) * Fintype.card F ^ (s + k - 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [card_filter_monic_exact_isCoprime]
      congr 1
      exact ih (s + k) (by omega) s k rfl hs hk.1
    rw [hsum, hfiber, hdegsum, hinner,
      telescoping_coprimeMonic_sum (Fintype.card F) s Fintype.card_pos hs,
      mul_left_comm, ← pow_add, show (u - s) + (2 * s - 1) = s + u - 1 by omega]

/-- Over a finite field `F` of cardinality `q`, for all `1 ≤ s` and `1 ≤ u`, the number of
coprime pairs of monic polynomials of degrees `s` and `u` equals `(q - 1) * q ^ (s + u - 1)`. -/
theorem card_coprimeMonicPairs {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (coprimeMonicPairs F s u).card = (Fintype.card F - 1) * Fintype.card F ^ (s + u - 1) :=
  card_coprimeMonicPairs_aux F (s + u) s u rfl hs hu

/-- **Benjamin--Bennett polynomial coprimality count**: over a finite field `F` of cardinality
`q`, for all `1 ≤ s` and `1 ≤ u`, the number of coprime pairs `(f, g)` of polynomials of exact
degrees `s` and `u` equals `(q - 1) ^ 3 * q ^ (s + u - 1)`. -/
theorem card_coprimePairsOfExactDegree {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (coprimePairsOfExactDegree F s u).card =
      (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - 1) := by
  rw [card_coprimePairsOfExactDegree_eq_mul_monic, card_coprimeMonicPairs F hs hu]
  ring

/-- Over a finite field `F` of cardinality `q`, for all `1 ≤ s` and `1 ≤ u`, the number of
non-coprime pairs `(f, g)` of polynomials of exact degrees `s` and `u` equals
`(q - 1) ^ 2 * q ^ (s + u - 1)`. -/
theorem card_nonCoprimePairsOfExactDegree {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (nonCoprimePairsOfExactDegree F s u).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (s + u - 1) := by
  have hdisj :
      Disjoint (coprimePairsOfExactDegree F s u) (nonCoprimePairsOfExactDegree F s u) := by
    rw [Finset.disjoint_left]
    intro fg h₁ h₂
    exact (mem_nonCoprimePairsOfExactDegree.mp h₂).2.2.2.2
      (mem_coprimePairsOfExactDegree.mp h₁).2.2.2.2
  have hunion :
      coprimePairsOfExactDegree F s u ∪ nonCoprimePairsOfExactDegree F s u =
        polysOfExactDegree F s ×ˢ polysOfExactDegree F u := by
    ext ⟨f, g⟩
    simp only [Finset.mem_union, mem_coprimePairsOfExactDegree, mem_nonCoprimePairsOfExactDegree,
      Finset.mem_product, mem_polysOfExactDegree]
    tauto
  have hsplit :
      (coprimePairsOfExactDegree F s u).card + (nonCoprimePairsOfExactDegree F s u).card =
        (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [Finset.card_product, card_polysOfExactDegree, card_polysOfExactDegree,
    card_coprimePairsOfExactDegree F hs hu] at hsplit
  have hpow : Fintype.card F ^ s * Fintype.card F ^ u =
      Fintype.card F * Fintype.card F ^ (s + u - 1) := by
    rw [← pow_add, ← pow_succ', show s + u - 1 + 1 = s + u by omega]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [mul_mul_mul_comm, hpow] at hsplit
  zify [hq] at hsplit ⊢
  linarith

/-- Rational coprimality probability for exact-degree pairs `(f, g)` with `1 ≤ s` and
`1 ≤ u`. -/
theorem prob_isCoprime_polysOfExactDegree_rat {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    ((coprimePairsOfExactDegree F s u).card : ℚ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℚ) =
      1 - (Fintype.card F : ℚ)⁻¹ := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by positivity
  have hqm1 : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < Fintype.card F := by exact_mod_cast hq1
    linarith
  rw [card_coprimePairsOfExactDegree F hs hu, Finset.card_product, card_polysOfExactDegree,
    card_polysOfExactDegree]
  push_cast [hq1.le]
  have hpow : (Fintype.card F : ℚ) ^ s * (Fintype.card F : ℚ) ^ u =
      (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (s + u - 1) := by
    rw [← pow_add, ← pow_succ', show s + u - 1 + 1 = s + u by omega]
  rw [mul_mul_mul_comm, hpow]
  field_simp [hq0, hqm1]

/-- Real coprimality probability for exact-degree pairs `(f, g)` with `1 ≤ s` and `1 ≤ u`:
`P(IsCoprime f g) = 1 - 1 / q`. -/
theorem prob_isCoprime_polysOfExactDegree {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    ((coprimePairsOfExactDegree F s u).card : ℝ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℝ) =
      1 - (Fintype.card F : ℝ)⁻¹ := by
  have h := congrArg ((↑) : ℚ → ℝ) (prob_isCoprime_polysOfExactDegree_rat F hs hu)
  simpa using h

/-- Boundary count at `s = 0`: every polynomial of exact degree `0` is a nonzero constant unit,
so `(coprimePairsOfExactDegree F 0 u).card = (q - 1) ^ 2 * q ^ u`. -/
theorem card_coprimePairsOfExactDegree_zero_left (u : ℕ) :
    (coprimePairsOfExactDegree F 0 u).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ u := by
  have hset :
      coprimePairsOfExactDegree F 0 u = polysOfExactDegree F 0 ×ˢ polysOfExactDegree F u := by
    ext ⟨f, g⟩
    simp only [mem_coprimePairsOfExactDegree, Finset.mem_product, mem_polysOfExactDegree]
    constructor
    · rintro ⟨hf0, hfdeg, hg0, hgdeg, _⟩
      exact ⟨⟨hf0, hfdeg⟩, ⟨hg0, hgdeg⟩⟩
    · rintro ⟨⟨hf0, hfdeg⟩, ⟨hg0, hgdeg⟩⟩
      refine ⟨hf0, hfdeg, hg0, hgdeg, ?_⟩
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hfdeg
      exact (isCoprime_C_right g fun hc ↦ hf0 (by simp [hc])).symm
  rw [hset, Finset.card_product, card_polysOfExactDegree, card_polysOfExactDegree, pow_zero,
    mul_one, sq, mul_assoc]

/-- Boundary count at `u = 0`: `(coprimePairsOfExactDegree F s 0).card = (q - 1) ^ 2 * q ^ s`. -/
theorem card_coprimePairsOfExactDegree_zero_right (s : ℕ) :
    (coprimePairsOfExactDegree F s 0).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ s := by
  have hsym : (coprimePairsOfExactDegree F s 0).card = (coprimePairsOfExactDegree F 0 s).card := by
    refine Finset.card_bij (fun fg _ ↦ (fg.2, fg.1)) ?_ ?_ ?_
    · intro ⟨f, g⟩ hfg
      simp only [mem_coprimePairsOfExactDegree] at hfg ⊢
      exact ⟨hfg.2.2.1, hfg.2.2.2.1, hfg.1, hfg.2.1, hfg.2.2.2.2.symm⟩
    · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨g, f⟩ hgf
      refine ⟨(f, g), ?_, rfl⟩
      simp only [mem_coprimePairsOfExactDegree] at hgf ⊢
      exact ⟨hgf.2.2.1, hgf.2.2.2.1, hgf.1, hgf.2.1, hgf.2.2.2.2.symm⟩
  rw [hsym, card_coprimePairsOfExactDegree_zero_left]

/-- Sharpness at `s = 0`: the coprimality probability at degree `(0, u)` is `1 ≠ 1 - 1 / q`,
confirming that `1 ≤ s` and `1 ≤ u` cannot be omitted in
`Polynomial.prob_isCoprime_polysOfExactDegree`. -/
theorem prob_isCoprime_polysOfExactDegree_zero_left (u : ℕ) :
    ((coprimePairsOfExactDegree F 0 u).card : ℝ) /
        ((polysOfExactDegree F 0 ×ˢ polysOfExactDegree F u).card : ℝ) = 1 ∧
      (1 : ℝ) ≠ 1 - (Fintype.card F : ℝ)⁻¹ := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hqm1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq1
    linarith
  have hdiv :
      ((coprimePairsOfExactDegree F 0 u).card : ℝ) /
          ((polysOfExactDegree F 0 ×ˢ polysOfExactDegree F u).card : ℝ) = 1 := by
    rw [card_coprimePairsOfExactDegree_zero_left, Finset.card_product,
      card_polysOfExactDegree, card_polysOfExactDegree, pow_zero, mul_one]
    push_cast [hq1.le]
    field_simp [hq0, hqm1]
  refine ⟨hdiv, ?_⟩
  intro heq
  have hinv : (Fintype.card F : ℝ)⁻¹ = 0 := by linarith
  exact absurd (inv_eq_zero.mp hinv) hq0

end CoprimeCount

section PrescribedGcd

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

private lemma card_gcdDegreeEqPairs_of_le {s u i : ℕ} (his : i ≤ s) (hiu : i ≤ u) :
    (gcdDegreeEqPairs F s u i).card =
      Fintype.card F ^ i * (coprimePairsOfExactDegree F (s - i) (u - i)).card := by
  have hbij :
      (gcdDegreeEqPairs F s u i).card =
        (monicPolysOfDegree F i ×ˢ coprimePairsOfExactDegree F (s - i) (u - i)).card := by
    refine Finset.card_bij
      (fun fg hfg ↦
        (normalize (EuclideanDomain.gcd fg.1 fg.2),
          (fg.1 /ₘ normalize (EuclideanDomain.gcd fg.1 fg.2),
           fg.2 /ₘ normalize (EuclideanDomain.gcd fg.1 fg.2)))) ?_ ?_ ?_
    · intro ⟨f, g⟩ hfg
      rw [mem_gcdDegreeEqPairs] at hfg
      rcases hfg with ⟨hf0, hfs, hg0, hgu, hgcd_deg⟩
      set d : F[X] := EuclideanDomain.gcd f g
      have hd0 : d ≠ 0 := fun hd ↦ by
        have hdvd := EuclideanDomain.gcd_dvd_left f g
        rw [show EuclideanDomain.gcd f g = d from rfl, hd, zero_dvd_iff] at hdvd
        exact hf0 hdvd
      set h : F[X] := normalize d
      have hhmon : h.Monic := monic_normalize hd0
      have hhdeg : h.natDegree = i := by
        rw [show h = normalize d from rfl, natDegree_normalize, hgcd_deg]
      have hdvd_f : h ∣ f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f g)
      have hdvd_g : h ∣ g := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f g)
      have hmul_f : h * (f /ₘ h) = f := by
        have hmod := modByMonic_eq_zero_iff_dvd hhmon |>.mpr hdvd_f
        have hadd := modByMonic_add_div f h
        rwa [hmod, zero_add] at hadd
      have hmul_g : h * (g /ₘ h) = g := by
        have hmod := modByMonic_eq_zero_iff_dvd hhmon |>.mpr hdvd_g
        have hadd := modByMonic_add_div g h
        rwa [hmod, zero_add] at hadd
      have hf'0 : f /ₘ h ≠ 0 := fun hz ↦ hf0 (by rw [← hmul_f, hz, mul_zero])
      have hg'0 : g /ₘ h ≠ 0 := fun hz ↦ hg0 (by rw [← hmul_g, hz, mul_zero])
      have hcop : IsCoprime (f /ₘ h) (g /ₘ h) := by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
        have hdl_assoc : d = C d.leadingCoeff * h := by
          rw [show h = normalize d from rfl, normalize_apply, coe_normUnit_of_ne_zero hd0,
            mul_left_comm, ← C_mul,
            mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hd0), map_one, mul_one]
        have hbez' : h * C d.leadingCoeff =
            h * ((f /ₘ h) * EuclideanDomain.gcdA f g +
              (g /ₘ h) * EuclideanDomain.gcdB f g) := by
          calc
            h * C d.leadingCoeff = d := by rw [mul_comm, ← hdl_assoc]
            _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := hbez
            _ = (h * (f /ₘ h)) * EuclideanDomain.gcdA f g +
                (h * (g /ₘ h)) * EuclideanDomain.gcdB f g := by rw [hmul_f, hmul_g]
            _ = h * ((f /ₘ h) * EuclideanDomain.gcdA f g +
                (g /ₘ h) * EuclideanDomain.gcdB f g) := by ring
        have hcancel := mul_left_cancel₀ hhmon.ne_zero hbez'
        have hdlc0 : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
        refine ⟨C d.leadingCoeff⁻¹ * EuclideanDomain.gcdA f g,
          C d.leadingCoeff⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
        calc
          (C d.leadingCoeff⁻¹ * EuclideanDomain.gcdA f g) * (f /ₘ h) +
              (C d.leadingCoeff⁻¹ * EuclideanDomain.gcdB f g) * (g /ₘ h)
            = C d.leadingCoeff⁻¹ * ((f /ₘ h) * EuclideanDomain.gcdA f g +
                (g /ₘ h) * EuclideanDomain.gcdB f g) := by ring
          _ = C d.leadingCoeff⁻¹ * C d.leadingCoeff := by rw [← hcancel]
          _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hdlc0, map_one]
      rw [Finset.mem_product, mem_monicPolysOfDegree, mem_coprimePairsOfExactDegree]
      refine ⟨⟨hhmon, hhdeg⟩, hf'0, ?_, hg'0, ?_, hcop⟩
      · rw [natDegree_divByMonic f hhmon, hfs, hhdeg]
      · rw [natDegree_divByMonic g hhmon, hgu, hhdeg]
    · intro ⟨f₁, g₁⟩ h₁ ⟨f₂, g₂⟩ h₂ heq
      rw [mem_gcdDegreeEqPairs] at h₁ h₂
      set h₁m := normalize (EuclideanDomain.gcd f₁ g₁)
      set h₂m := normalize (EuclideanDomain.gcd f₂ g₂)
      have hh₁ : h₁m = h₂m := congrArg Prod.fst heq
      have hf' : f₁ /ₘ h₁m = f₂ /ₘ h₂m := congrArg (fun x ↦ x.2.1) heq
      have hg' : g₁ /ₘ h₁m = g₂ /ₘ h₂m := congrArg (fun x ↦ x.2.2) heq
      have hd₁0 : EuclideanDomain.gcd f₁ g₁ ≠ 0 := fun hd ↦ by
        have hdvd := EuclideanDomain.gcd_dvd_left f₁ g₁
        rw [hd, zero_dvd_iff] at hdvd
        exact h₁.1 hdvd
      have hd₂0 : EuclideanDomain.gcd f₂ g₂ ≠ 0 := fun hd ↦ by
        have hdvd := EuclideanDomain.gcd_dvd_left f₂ g₂
        rw [hd, zero_dvd_iff] at hdvd
        exact h₂.1 hdvd
      have hm₁ : h₁m.Monic := monic_normalize hd₁0
      have hm₂ : h₂m.Monic := monic_normalize hd₂0
      have hdvd_f₁ : h₁m ∣ f₁ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f₁ g₁)
      have hdvd_g₁ : h₁m ∣ g₁ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f₁ g₁)
      have hdvd_f₂ : h₂m ∣ f₂ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f₂ g₂)
      have hdvd_g₂ : h₂m ∣ g₂ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f₂ g₂)
      have hmul_f₁ : h₁m * (f₁ /ₘ h₁m) = f₁ := by
        have hadd := modByMonic_add_div f₁ h₁m
        rwa [(modByMonic_eq_zero_iff_dvd hm₁).mpr hdvd_f₁, zero_add] at hadd
      have hmul_g₁ : h₁m * (g₁ /ₘ h₁m) = g₁ := by
        have hadd := modByMonic_add_div g₁ h₁m
        rwa [(modByMonic_eq_zero_iff_dvd hm₁).mpr hdvd_g₁, zero_add] at hadd
      have hmul_f₂ : h₂m * (f₂ /ₘ h₂m) = f₂ := by
        have hadd := modByMonic_add_div f₂ h₂m
        rwa [(modByMonic_eq_zero_iff_dvd hm₂).mpr hdvd_f₂, zero_add] at hadd
      have hmul_g₂ : h₂m * (g₂ /ₘ h₂m) = g₂ := by
        have hadd := modByMonic_add_div g₂ h₂m
        rwa [(modByMonic_eq_zero_iff_dvd hm₂).mpr hdvd_g₂, zero_add] at hadd
      rw [hh₁] at hf' hg'
      exact Prod.ext (by rw [← hmul_f₁, ← hmul_f₂, hh₁, hf'])
        (by rw [← hmul_g₁, ← hmul_g₂, hh₁, hg'])
    · rintro ⟨h, ⟨f', g'⟩⟩ hmem
      rw [Finset.mem_product, mem_monicPolysOfDegree, mem_coprimePairsOfExactDegree] at hmem
      rcases hmem with ⟨⟨hhmon, hhdeg⟩, hf'0, hf'deg, hg'0, hg'deg, hcp⟩
      refine ⟨(h * f', h * g'), ?_, ?_⟩
      · rw [mem_gcdDegreeEqPairs]
        refine ⟨mul_ne_zero hhmon.ne_zero hf'0, ?_, mul_ne_zero hhmon.ne_zero hg'0, ?_, ?_⟩
        · rw [hhmon.natDegree_mul' hf'0, hhdeg, hf'deg, Nat.add_sub_of_le his]
        · rw [hhmon.natDegree_mul' hg'0, hhdeg, hg'deg, Nat.add_sub_of_le hiu]
        · rw [natDegree_gcd_mul_of_isCoprime hhmon.ne_zero hcp, hhdeg]
      · have hassoc : Associated (EuclideanDomain.gcd (h * f') (h * g')) h :=
          associated_gcd_mul_of_isCoprime hcp
        have hg0 : EuclideanDomain.gcd (h * f') (h * g') ≠ 0 := fun h0 ↦
          hhmon.ne_zero (zero_dvd_iff.mp (h0 ▸ hassoc.dvd))
        have hnorm_assoc :
            Associated (normalize (EuclideanDomain.gcd (h * f') (h * g')))
              (EuclideanDomain.gcd (h * f') (h * g')) :=
          associated_of_dvd_dvd (normalize_dvd_iff.mpr dvd_rfl) (dvd_normalize_iff.mpr dvd_rfl)
        have hnorm : normalize (EuclideanDomain.gcd (h * f') (h * g')) = h :=
          eq_of_monic_of_associated (monic_normalize hg0) hhmon (hnorm_assoc.trans hassoc)
        rw [hnorm]
        have hbot : (0 : F[X]).degree < h.degree :=
          bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hhmon.ne_zero)
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · exact (div_modByMonic_unique f' 0 hhmon ⟨by rw [zero_add], hbot⟩).1
        · exact (div_modByMonic_unique g' 0 hhmon ⟨by rw [zero_add], hbot⟩).1
  rw [hbij, Finset.card_product, card_monicPolysOfDegree]

/-- For `i < min s u`, the number of exact-degree pairs `(f, g)` over `F` of degrees `(s, u)`
whose Euclidean GCD has degree `i` equals `(q - 1) ^ 3 * q ^ (s + u - i - 1)`. -/
theorem card_gcdDegreeEqPairs_of_lt {s u i : ℕ} (hi : i < min s u) :
    (gcdDegreeEqPairs F s u i).card =
      (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - i - 1) := by
  have his : i ≤ s := le_trans hi.le (min_le_left s u)
  have hiu : i ≤ u := le_trans hi.le (min_le_right s u)
  have hs1 : 1 ≤ s - i := by omega
  have hu1 : 1 ≤ u - i := by omega
  rw [card_gcdDegreeEqPairs_of_le F his hiu, card_coprimePairsOfExactDegree F hs1 hu1]
  rw [mul_left_comm, ← pow_add, show i + (s - i + (u - i) - 1) = s + u - i - 1 by omega]

/-- Boundary GCD degree count at `i = min s u`: `(gcdDegreeEqPairs F s u (min s u)).card`
equals `(q - 1) ^ 2 * q ^ max s u` (differing from the `i < min s u` formula by a factor of
`q / (q - 1)` whenever `1 ≤ max s u`). -/
theorem card_gcdDegreeEqPairs_min (s u : ℕ) :
    (gcdDegreeEqPairs F s u (min s u)).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ max s u := by
  rw [card_gcdDegreeEqPairs_of_le F (min_le_left s u) (min_le_right s u)]
  rcases le_total s u with hsu | hus
  · rw [min_eq_left hsu, max_eq_right hsu, Nat.sub_self,
      card_coprimePairsOfExactDegree_zero_left, mul_left_comm, ← pow_add,
      show s + (u - s) = u by omega]
  · rw [min_eq_right hus, max_eq_left hus, Nat.sub_self,
      card_coprimePairsOfExactDegree_zero_right, mul_left_comm, ← pow_add,
      show u + (s - u) = s by omega]

/-- For `1 ≤ max s u`, the boundary count at `i = min s u` strictly differs from the interior
`i < min s u` formula `(q - 1) ^ 3 * q ^ (s + u - min s u - 1)`. -/
theorem card_gcdDegreeEqPairs_min_ne {s u : ℕ} (hmax : 1 ≤ max s u) :
    (gcdDegreeEqPairs F s u (min s u)).card ≠
      (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - min s u - 1) := by
  rw [card_gcdDegreeEqPairs_min]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hpow_max : Fintype.card F ^ max s u =
      Fintype.card F * Fintype.card F ^ (max s u - 1) := by
    rw [← pow_succ', show max s u - 1 + 1 = max s u by omega]
  have hsum_min : s + u - min s u - 1 = max s u - 1 := by omega
  intro heq
  rw [hpow_max, hsum_min] at heq
  have hpos1 : 0 < (Fintype.card F - 1) ^ 2 := pow_pos (by omega) 2
  have hpos2 : 0 < Fintype.card F ^ (max s u - 1) := pow_pos Fintype.card_pos _
  have hcancel : Fintype.card F = Fintype.card F - 1 := by
    have h1 : (Fintype.card F - 1) ^ 2 * (Fintype.card F * Fintype.card F ^ (max s u - 1)) =
        ((Fintype.card F - 1) ^ 2 * Fintype.card F ^ (max s u - 1)) * Fintype.card F := by ring
    have h2 : (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (max s u - 1) =
        ((Fintype.card F - 1) ^ 2 * Fintype.card F ^ (max s u - 1)) * (Fintype.card F - 1) := by
      ring
    rw [h1, h2] at heq
    exact Nat.eq_of_mul_eq_mul_left (mul_pos hpos1 hpos2) heq
  omega

/-- Ratio witness at the boundary `i = min s u`: for `1 ≤ max s u`, the boundary count equals
`q / (q - 1)` times the `i < min s u` formula evaluated at `i = min s u`. -/
theorem card_gcdDegreeEqPairs_min_ratio {s u : ℕ} (hmax : 1 ≤ max s u) :
    ((gcdDegreeEqPairs F s u (min s u)).card : ℝ) =
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
        (((Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - min s u - 1) : ℕ) : ℝ) := by
  rw [card_gcdDegreeEqPairs_min]
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq1
    linarith
  have hpow : (Fintype.card F : ℝ) ^ max s u =
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (s + u - min s u - 1) := by
    rw [← pow_succ', show s + u - min s u - 1 + 1 = max s u by omega]
  push_cast [hq1.le]
  rw [hpow]
  field_simp [hqm1]

/-- For `j < min s u`, the number of exact-degree pairs `(f, g)` over `F` of degrees `(s, u)`
whose Euclidean GCD has degree at most `j` equals
`(q - 1) ^ 2 * q ^ (s + u - j - 1) * (q ^ (j + 1) - 1)`. -/
theorem card_gcdDegreeLePairs_of_lt {s u j : ℕ} (hj : j < min s u) :
    (gcdDegreeLePairs F s u j).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (s + u - j - 1) *
        (Fintype.card F ^ (j + 1) - 1) := by
  have hpart :
      gcdDegreeLePairs F s u j =
        (Finset.range (j + 1)).biUnion fun i ↦ gcdDegreeEqPairs F s u i := by
    ext ⟨f, g⟩
    simp only [mem_gcdDegreeLePairs, Finset.mem_biUnion, Finset.mem_range, mem_gcdDegreeEqPairs]
    constructor
    · rintro ⟨hf0, hfs, hg0, hgu, hle⟩
      exact ⟨(EuclideanDomain.gcd f g).natDegree, Nat.lt_succ_of_le hle,
        hf0, hfs, hg0, hgu, rfl⟩
    · rintro ⟨i, hi, hf0, hfs, hg0, hgu, hdeg⟩
      exact ⟨hf0, hfs, hg0, hgu, hdeg ▸ Nat.lt_succ_iff.mp hi⟩
  have hcard :
      (gcdDegreeLePairs F s u j).card =
        ∑ i ∈ Finset.range (j + 1), (gcdDegreeEqPairs F s u i).card := by
    rw [hpart, Finset.card_biUnion]
    intro i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun fg h₁ h₂ ↦
      hne (((mem_gcdDegreeEqPairs.mp h₁).2.2.2.2).symm.trans (mem_gcdDegreeEqPairs.mp h₂).2.2.2.2)
  have hsum :
      ∑ i ∈ Finset.range (j + 1), (gcdDegreeEqPairs F s u i).card =
        ∑ i ∈ Finset.range (j + 1),
          (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - i - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact card_gcdDegreeEqPairs_of_lt F
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj)
  rw [hcard, hsum]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqp : 1 ≤ Fintype.card F ^ (j + 1) := Nat.one_le_pow _ _ hq
  zify [hq, hqp]
  have htele :
      ∑ i ∈ Finset.range (j + 1),
          ((Fintype.card F : ℤ) - 1) ^ 3 * (Fintype.card F : ℤ) ^ (s + u - i - 1) =
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          ((Fintype.card F : ℤ) ^ (s + u) - (Fintype.card F : ℤ) ^ (s + u - (j + 1))) := by
    have hstep :
        ∑ i ∈ Finset.range (j + 1),
            ((Fintype.card F : ℤ) - 1) ^ 3 * (Fintype.card F : ℤ) ^ (s + u - i - 1) =
          ((Fintype.card F : ℤ) - 1) ^ 2 *
            ∑ i ∈ Finset.range (j + 1),
              ((Fintype.card F : ℤ) ^ (s + u - i) - (Fintype.card F : ℤ) ^ (s + u - (i + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i < min s u :=
        lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
      have hexp : s + u - i = s + u - (i + 1) + 1 := by omega
      have hexp' : s + u - i - 1 = s + u - (i + 1) := by omega
      rw [hexp', hexp, pow_succ']
      ring
    rw [hstep, Finset.sum_range_sub' (fun i ↦ (Fintype.card F : ℤ) ^ (s + u - i)) (j + 1),
      Nat.sub_zero]
  rw [htele, show s + u - (j + 1) = s + u - j - 1 by omega]
  nth_rw 1 [show s + u = (s + u - j - 1) + (j + 1) by omega]
  rw [pow_add]
  ring

/-- For `j < min s u`, the rational probability that an exact-degree pair `(f, g)` of degrees
`(s, u)` has Euclidean GCD of degree at most `j` equals `1 - q⁻¹ ^ (j + 1)`. -/
theorem prob_gcdDegreeLePairs_of_lt_rat {s u j : ℕ} (hj : j < min s u) :
    ((gcdDegreeLePairs F s u j).card : ℚ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℚ) =
      1 - ((Fintype.card F : ℚ)⁻¹) ^ (j + 1) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by positivity
  have hqm1 : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < Fintype.card F := by exact_mod_cast hq1
    linarith
  have hqp : 1 ≤ Fintype.card F ^ (j + 1) := Nat.one_le_pow _ _ Fintype.card_pos
  rw [card_gcdDegreeLePairs_of_lt F hj, Finset.card_product, card_polysOfExactDegree,
    card_polysOfExactDegree]
  push_cast [hq1.le, hqp]
  have hpow : (Fintype.card F : ℚ) ^ s * (Fintype.card F : ℚ) ^ u =
      (Fintype.card F : ℚ) ^ (s + u - j - 1) * (Fintype.card F : ℚ) ^ (j + 1) := by
    rw [← pow_add, ← pow_add, show s + u - j - 1 + (j + 1) = s + u by omega]
  rw [mul_mul_mul_comm, hpow, inv_pow]
  field_simp [hq0, hqm1]

/-- For `j < min s u`, the real probability that an exact-degree pair `(f, g)` of degrees
`(s, u)` has Euclidean GCD of degree at most `j` equals `1 - (q⁻¹) ^ (j + 1)`. -/
theorem prob_gcdDegreeLePairs_of_lt {s u j : ℕ} (hj : j < min s u) :
    ((gcdDegreeLePairs F s u j).card : ℝ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℝ) =
      1 - ((Fintype.card F : ℝ)⁻¹) ^ (j + 1) := by
  have h := congrArg ((↑) : ℚ → ℝ) (prob_gcdDegreeLePairs_of_lt_rat F hj)
  simpa using h

/-- For `min s u ≤ j`, every exact-degree pair `(f, g)` of degrees `(s, u)` satisfies
`deg(gcd f g) ≤ j`, so `gcdDegreeLePairs F s u j` equals the entire product set. -/
theorem gcdDegreeLePairs_of_min_le {s u j : ℕ} (hj : min s u ≤ j) :
    gcdDegreeLePairs F s u j = polysOfExactDegree F s ×ˢ polysOfExactDegree F u := by
  ext ⟨f, g⟩
  simp only [mem_gcdDegreeLePairs, Finset.mem_product, mem_polysOfExactDegree]
  constructor
  · rintro ⟨hf0, hfs, hg0, hgu, _⟩
    exact ⟨⟨hf0, hfs⟩, ⟨hg0, hgu⟩⟩
  · rintro ⟨⟨hf0, hfs⟩, ⟨hg0, hgu⟩⟩
    refine ⟨hf0, hfs, hg0, hgu, le_trans (le_min_iff.mpr ⟨?_, ?_⟩) hj⟩
    · exact hfs ▸ natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf0
    · exact hgu ▸ natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg0

/-- Boundary probability at `min s u ≤ j`: the rational probability that `deg(gcd f g) ≤ j`
equals `1`. -/
theorem prob_gcdDegreeLePairs_of_min_le_rat {s u j : ℕ} (hj : min s u ≤ j) :
    ((gcdDegreeLePairs F s u j).card : ℚ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℚ) = 1 := by
  rw [gcdDegreeLePairs_of_min_le F hj]
  have hpos : 0 < (polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card := by
    rw [Finset.card_product, card_polysOfExactDegree, card_polysOfExactDegree]
    have hqsub : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    positivity
  have hne : ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact div_self hne

/-- Boundary probability at `min s u ≤ j`: the real probability that `deg(gcd f g) ≤ j`
equals `1`. -/
theorem prob_gcdDegreeLePairs_of_min_le {s u j : ℕ} (hj : min s u ≤ j) :
    ((gcdDegreeLePairs F s u j).card : ℝ) /
        ((polysOfExactDegree F s ×ˢ polysOfExactDegree F u).card : ℝ) = 1 := by
  have h := congrArg ((↑) : ℚ → ℝ) (prob_gcdDegreeLePairs_of_min_le_rat F hj)
  simpa using h

end PrescribedGcd

section Witnesses

/-- Concrete non-vacuity witness over `ZMod 2`: there are exactly `2` coprime pairs of degree-`1`
polynomials over `ZMod 2`. -/
theorem card_coprimePairsOfExactDegree_zmod_two_one_one :
    (coprimePairsOfExactDegree (ZMod 2) 1 1).card = 2 := by
  rw [card_coprimePairsOfExactDegree (ZMod 2) le_rfl le_rfl]
  simp

/-- Concrete probability witness over `ZMod 2`: coprimality probability in degrees `(1, 1)` over
`ZMod 2` equals `1 / 2`. -/
theorem prob_isCoprime_polysOfExactDegree_zmod_two :
    ((coprimePairsOfExactDegree (ZMod 2) 1 1).card : ℝ) /
        ((polysOfExactDegree (ZMod 2) 1 ×ˢ polysOfExactDegree (ZMod 2) 1).card : ℝ) = 1 / 2 := by
  rw [prob_isCoprime_polysOfExactDegree (ZMod 2) le_rfl le_rfl]
  norm_num

/-- Concrete boundary witness over `ZMod 2`: at `s = u = 1` and `i = min 1 1 = 1`, there are `2`
pairs with `deg(gcd f g) = 1`, matching `2 / 1` times the interior formula `1`. -/
theorem card_gcdDegreeEqPairs_zmod_two_one_one_one :
    (gcdDegreeEqPairs (ZMod 2) 1 1 1).card = 2 ∧
      (gcdDegreeEqPairs (ZMod 2) 1 1 (min 1 1)).card ≠
        (Fintype.card (ZMod 2) - 1) ^ 3 * Fintype.card (ZMod 2) ^ (1 + 1 - min 1 1 - 1) := by
  refine ⟨?_, card_gcdDegreeEqPairs_min_ne (ZMod 2) (by decide)⟩
  simpa using card_gcdDegreeEqPairs_min (ZMod 2) 1 1

end Witnesses

end Polynomial
