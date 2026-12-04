module

public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Ideals
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norm Ideals and Divisibility Transfer for Scale-One Integral Lattices

Let `L` be an integral symmetric lattice in a rational vector space `V` whose scale ideal
`L.scaleIdeal` is `⊤` (so `L` has scale `1`, i.e., its integral pairings have greatest common
divisor `1`). Polarization `Ideal.span {(2 : ℤ)} * L.scaleIdeal ≤ L.normIdeal` forces
`(2 : ℤ) ∈ L.normIdeal`, so `L.normIdeal` is either `Ideal.span {(2 : ℤ)}` (precisely when
`L.IsEven`) or `⊤` (precisely when `¬ L.IsEven`).

Consequently, any integer dividing `L.integralNorm x` for all `x : L` must divide `2` (and is a
unit when `¬ L.IsEven`), no lattice of scale `1` has all norms divisible by `4`, and every
integer power divisibility condition `∀ x : L, d ∣ a * (L.integralNorm x) ^ i` transfers to
`d ∣ a * 2 ^ i` (and to `d ∣ a` when `¬ L.IsEven`). Equivalently, if a rational scalar `r : ℚ`
satisfies `r * (L.integralNorm x : ℚ) ^ i * (C : ℚ) ∈ ℤ` for all `x : L`, then
`r * (2 : ℚ) ^ i * (C : ℚ) ∈ ℤ` (and `r * (C : ℚ) ∈ ℤ` when `¬ L.IsEven`).

Concrete witnesses verify the three regimes on standard lattices: `hyperbolicPlane` (scale `⊤`,
even, norm ideal `2ℤ`), `unitLattice ι` for `Nonempty ι` (scale `⊤`, odd, norm ideal `⊤`), and
`a1` (even with `scaleIdeal = 2ℤ ≠ ⊤`).

## Main declarations

* `TauCeti.IntegralLattice.two_mem_normIdeal_of_scaleIdeal_eq_top`,
  `TauCeti.IntegralLattice.normIdeal_eq_span_two_of_scaleIdeal_eq_top_of_isEven`,
  `TauCeti.IntegralLattice.normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven`,
  `TauCeti.IntegralLattice.isEven_iff_normIdeal_eq_span_two_of_scaleIdeal_eq_top`,
  `TauCeti.IntegralLattice.not_isEven_iff_normIdeal_eq_top_of_scaleIdeal_eq_top`:
  dichotomy for the norm ideal of a scale-`⊤` integral lattice.
* `TauCeti.IntegralLattice.scaleIdeal_eq_top_of_integralForm_eq_one`,
  `TauCeti.IntegralLattice.scaleIdeal_eq_top_of_isUnimodular`,
  `TauCeti.IntegralLattice.scaleIdeal_eq_top_iff_forall_dvd`,
  `TauCeti.IntegralLattice.normIdeal_eq_top_iff_forall_dvd`:
  unimodular and GCD characterizations of `scaleIdeal = ⊤` and `normIdeal = ⊤`.
* `TauCeti.IntegralLattice.dvd_two_of_forall_dvd_integralNorm`,
  `TauCeti.IntegralLattice.isUnit_of_forall_dvd_integralNorm_of_not_isEven`,
  `TauCeti.IntegralLattice.isEven_of_forall_two_dvd_integralNorm`,
  `TauCeti.IntegralLattice.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top`,
  `TauCeti.IntegralLattice.exists_not_dvd_integralNorm_of_prime_ne_two`,
  `TauCeti.IntegralLattice.exists_two_dvd_not_four_dvd_or_odd`:
  Bezout divisor bounds and prime-by-prime non-divisibility witnesses.
* `TauCeti.IntegralLattice.dvd_mul_two_pow_of_forall_integralNorm_pow`,
  `TauCeti.IntegralLattice.dvd_of_forall_integralNorm_pow_of_not_isEven`,
  `TauCeti.IntegralLattice.rat_mul_two_pow_mul_int_of_forall_integralNorm`,
  `TauCeti.IntegralLattice.rat_mul_int_of_forall_integralNorm_of_not_isEven`:
  integer and rational power divisibility transfer.
* `TauCeti.IntegralLattice.scaleIdeal_hyperbolicPlane`,
  `TauCeti.IntegralLattice.normIdeal_hyperbolicPlane`,
  `TauCeti.IntegralLattice.scaleIdeal_unitLattice_fin_one`,
  `TauCeti.IntegralLattice.normIdeal_unitLattice_fin_one`,
  `TauCeti.IntegralLattice.scaleIdeal_a1`, `TauCeti.IntegralLattice.normIdeal_a1`:
  concrete base and sharpness witnesses.
-/

public section

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private theorem ideal_eq_top_of_one_mem {I : Ideal ℤ} (h : (1 : ℤ) ∈ I) : I = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ by
    simpa only [smul_eq_mul, mul_one] using I.mul_mem_left y h

/-! ## Norm ideal dichotomy for scale-one lattices -/

section NormIdealDichotomy

/-- For an integral lattice with `L.scaleIdeal = ⊤`, the integer `2` belongs to `L.normIdeal`. -/
theorem two_mem_normIdeal_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) : (2 : ℤ) ∈ L.normIdeal := by
  have hle := L.span_singleton_two_mul_scaleIdeal_le_normIdeal
  rw [hscale, Ideal.mul_top] at hle
  exact hle (Ideal.subset_span rfl)

/-- For an integral lattice with `L.scaleIdeal = ⊤`, `Ideal.span {(2 : ℤ)} ≤ L.normIdeal`. -/
theorem span_two_le_normIdeal_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) : Ideal.span {(2 : ℤ)} ≤ L.normIdeal :=
  Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (L.two_mem_normIdeal_of_scaleIdeal_eq_top hscale))

/-- The norm ideal of an even integral lattice with `L.scaleIdeal = ⊤` is `Ideal.span {(2 : ℤ)}`.
-/
theorem normIdeal_eq_span_two_of_scaleIdeal_eq_top_of_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (heven : L.IsEven) :
    L.normIdeal = Ideal.span {(2 : ℤ)} :=
  le_antisymm ((L.isEven_iff_normIdeal_le_span_singleton_two).mp heven)
    (L.span_two_le_normIdeal_of_scaleIdeal_eq_top hscale)

/-- The norm ideal of an odd integral lattice with `L.scaleIdeal = ⊤` is `⊤`. -/
theorem normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) : L.normIdeal = ⊤ := by
  have hnotle : ¬ L.normIdeal ≤ Ideal.span {(2 : ℤ)} := by
    rwa [← L.isEven_iff_normIdeal_le_span_singleton_two]
  rw [L.normIdeal_le_iff] at hnotle
  push Not at hnotle
  obtain ⟨x, hx⟩ := hnotle
  rw [Ideal.mem_span_singleton] at hx
  have htwo : (2 : ℤ) ∈ L.normIdeal := L.two_mem_normIdeal_of_scaleIdeal_eq_top hscale
  have hxmem : L.integralNorm x ∈ L.normIdeal := L.integralNorm_mem_normIdeal x
  have hmod : L.integralNorm x % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (L.integralNorm x) with h0 | h1
    · exact False.elim (hx (Int.dvd_of_emod_eq_zero h0))
    · exact h1
  have hone : (1 : ℤ) = L.integralNorm x - (L.integralNorm x / 2) * 2 := by omega
  refine ideal_eq_top_of_one_mem ?_
  rw [hone]
  exact L.normIdeal.sub_mem hxmem (L.normIdeal.mul_mem_left _ htwo)

/-- An integral lattice of scale `⊤` is even if and only if its norm ideal equals
`Ideal.span {(2 : ℤ)}`. -/
theorem isEven_iff_normIdeal_eq_span_two_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) :
    L.IsEven ↔ L.normIdeal = Ideal.span {(2 : ℤ)} :=
  ⟨fun h ↦ L.normIdeal_eq_span_two_of_scaleIdeal_eq_top_of_isEven hscale h,
    fun h ↦ (L.isEven_iff_normIdeal_le_span_singleton_two).mpr h.le⟩

/-- An integral lattice of scale `⊤` is odd if and only if its norm ideal equals `⊤`. -/
theorem not_isEven_iff_normIdeal_eq_top_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) : ¬ L.IsEven ↔ L.normIdeal = ⊤ := by
  refine ⟨fun h ↦ L.normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven hscale h,
    fun h hev ↦ ?_⟩
  have hle : (⊤ : Ideal ℤ) ≤ Ideal.span {(2 : ℤ)} := by
    rw [← h]
    exact (L.isEven_iff_normIdeal_le_span_singleton_two).mp hev
  have hdvd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (hle trivial)
  norm_num at hdvd

/-- The norm ideal of any scale-`⊤` integral lattice is either `Ideal.span {(2 : ℤ)}` or `⊤`. -/
theorem normIdeal_eq_span_two_or_top_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) :
    L.normIdeal = Ideal.span {(2 : ℤ)} ∨ L.normIdeal = ⊤ := by
  by_cases hev : L.IsEven
  · exact Or.inl (L.normIdeal_eq_span_two_of_scaleIdeal_eq_top_of_isEven hscale hev)
  · exact Or.inr (L.normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven hscale hev)

/-- If two lattice vectors pair to `1`, then `L.scaleIdeal = ⊤`. -/
theorem scaleIdeal_eq_top_of_integralForm_eq_one (L : IntegralLattice V) {x y : L}
    (h : L.integralForm x y = 1) : L.scaleIdeal = ⊤ :=
  ideal_eq_top_of_one_mem (h ▸ L.integralForm.apply_mem_scaleIdeal x y)

/-- Every nontrivial unimodular integral lattice has scale ideal `⊤`. -/
theorem scaleIdeal_eq_top_of_isUnimodular (L : IntegralLattice V) [Nontrivial V]
    (hL : L.IsUnimodular) : L.scaleIdeal = ⊤ := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hnonempty : Nonempty (Module.Free.ChooseBasisIndex ℤ L) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hfin : Module.finrank ℤ L = 0 := by
      rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ L), Fintype.card_eq_zero]
    have : Subsingleton V := L.subsingleton_of_finrank_eq_zero hfin
    exact false_of_nontrivial_of_subsingleton V
  obtain ⟨i⟩ := hnonempty
  let b := Module.Free.chooseBasis ℤ L
  let v : L := (L.integralPairingEquiv hL).symm (b.coord i)
  refine L.scaleIdeal_eq_top_of_integralForm_eq_one (x := v) (y := b i) ?_
  have hv : L.integralForm v = L.integralPairingEquiv hL v := by
    rw [← L.integralPairingEquiv_toLinearMap hL]
    rfl
  rw [hv]
  change (L.integralPairingEquiv hL ((L.integralPairingEquiv hL).symm (b.coord i))) (b i) = 1
  simp [LinearEquiv.apply_symm_apply]

/-- An integral lattice has `L.scaleIdeal = ⊤` if and only if only units of `ℤ` divide every
integral pairing `L.integralForm x y`. -/
theorem scaleIdeal_eq_top_iff_forall_dvd (L : IntegralLattice V) :
    L.scaleIdeal = ⊤ ↔ ∀ d : ℤ, (∀ x y : L, d ∣ L.integralForm x y) → IsUnit d := by
  refine ⟨fun hscale d hd ↦ ?_, fun hd ↦ ?_⟩
  · have hle : L.scaleIdeal ≤ Ideal.span {d} :=
      (L.integralForm.scaleIdeal_le_iff _).mpr fun x y ↦ Ideal.mem_span_singleton.mpr (hd x y)
    rw [hscale, top_le_iff] at hle
    exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp (hle ▸ trivial))
  · let d := Submodule.IsPrincipal.generator L.scaleIdeal
    have hdgen : Ideal.span {d} = L.scaleIdeal :=
      Submodule.IsPrincipal.span_singleton_generator L.scaleIdeal
    have hall : ∀ x y : L, d ∣ L.integralForm x y := fun x y ↦ by
      have hx : L.integralForm x y ∈ L.scaleIdeal := L.integralForm.apply_mem_scaleIdeal x y
      rw [← hdgen] at hx
      exact Ideal.mem_span_singleton.mp hx
    rw [← hdgen, Ideal.span_singleton_eq_top]
    exact hd d hall

/-- An integral lattice has `L.normIdeal = ⊤` if and only if only units of `ℤ` divide every
integral norm `L.integralNorm x`. -/
theorem normIdeal_eq_top_iff_forall_dvd (L : IntegralLattice V) :
    L.normIdeal = ⊤ ↔ ∀ d : ℤ, (∀ x : L, d ∣ L.integralNorm x) → IsUnit d := by
  refine ⟨fun hnorm d hd ↦ ?_, fun hd ↦ ?_⟩
  · have hle : L.normIdeal ≤ Ideal.span {d} :=
      (L.normIdeal_le_iff _).mpr fun x ↦ Ideal.mem_span_singleton.mpr (hd x)
    rw [hnorm, top_le_iff] at hle
    exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp (hle ▸ trivial))
  · let d := Submodule.IsPrincipal.generator L.normIdeal
    have hdgen : Ideal.span {d} = L.normIdeal :=
      Submodule.IsPrincipal.span_singleton_generator L.normIdeal
    have hall : ∀ x : L, d ∣ L.integralNorm x := fun x ↦ by
      have hx : L.integralNorm x ∈ L.normIdeal := L.integralNorm_mem_normIdeal x
      rw [← hdgen] at hx
      exact Ideal.mem_span_singleton.mp hx
    rw [← hdgen, Ideal.span_singleton_eq_top]
    exact hd d hall

end NormIdealDichotomy

/-! ## GCD divisor bounds and power divisibility transfer -/

section DivisibilityTransfer

/-- If `d : ℤ` divides `L.integralNorm x` for every `x : L` and `L.scaleIdeal = ⊤`, then
`d ∣ 2`. -/
theorem dvd_two_of_forall_dvd_integralNorm (L : IntegralLattice V) (hscale : L.scaleIdeal = ⊤)
    {d : ℤ} (hd : ∀ x : L, d ∣ L.integralNorm x) : d ∣ 2 := by
  have hle : L.normIdeal ≤ Ideal.span {d} :=
    (L.normIdeal_le_iff _).mpr fun x ↦ Ideal.mem_span_singleton.mpr (hd x)
  exact Ideal.mem_span_singleton.mp (hle (L.two_mem_normIdeal_of_scaleIdeal_eq_top hscale))

/-- If `d : ℤ` divides `L.integralNorm x` for every `x : L` in an odd lattice with
`L.scaleIdeal = ⊤`, then `IsUnit d`. -/
theorem isUnit_of_forall_dvd_integralNorm_of_not_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) {d : ℤ}
    (hd : ∀ x : L, d ∣ L.integralNorm x) : IsUnit d :=
  (L.normIdeal_eq_top_iff_forall_dvd).mp
    (L.normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven hscale hodd) d hd

/-- An integral lattice whose integral norms are all divisible by `2` is even. -/
theorem isEven_of_forall_two_dvd_integralNorm (L : IntegralLattice V)
    (h : ∀ x : L, (2 : ℤ) ∣ L.integralNorm x) : L.IsEven :=
  (L.isEven_iff_normIdeal_le_span_singleton_two).mpr
    ((L.normIdeal_le_iff _).mpr fun x ↦ Ideal.mem_span_singleton.mpr (h x))

/-- In a scale-`⊤` lattice, every integer `d` not dividing `2` fails to divide some integral
norm. -/
theorem exists_not_dvd_integralNorm_of_not_dvd_two (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) {d : ℤ} (hd : ¬ d ∣ 2) :
    ∃ x : L, ¬ d ∣ L.integralNorm x := by
  by_contra h
  push Not at h
  exact hd (L.dvd_two_of_forall_dvd_integralNorm hscale h)

/-- In a scale-`⊤` lattice, for every odd prime `p` there exists a lattice vector whose integral
norm is not divisible by `p`. -/
theorem exists_not_dvd_integralNorm_of_prime_ne_two (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ x : L, ¬ (p : ℤ) ∣ L.integralNorm x := by
  refine L.exists_not_dvd_integralNorm_of_not_dvd_two hscale fun hdvd ↦ ?_
  have hdvdNat : p ∣ 2 := Int.natCast_dvd.mp hdvd
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvdNat) hp.two_le)

/-- In an odd scale-`⊤` lattice, every non-unit integer fails to divide some integral norm. -/
theorem exists_not_dvd_integralNorm_of_not_isUnit (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) {d : ℤ} (hd : ¬ IsUnit d) :
    ∃ x : L, ¬ d ∣ L.integralNorm x := by
  by_contra h
  push Not at h
  exact hd (L.isUnit_of_forall_dvd_integralNorm_of_not_isEven hscale hodd h)

/-- No integral lattice with `L.scaleIdeal = ⊤` has all integral norms divisible by `4`. -/
theorem not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) : ¬ ∀ x : L, (4 : ℤ) ∣ L.integralNorm x := fun h ↦ by
  have hdvd : (4 : ℤ) ∣ 2 := L.dvd_two_of_forall_dvd_integralNorm hscale h
  norm_num at hdvd

/-- An even scale-`⊤` integral lattice contains a vector whose integral norm is divisible by `2`
but not by `4`. -/
theorem exists_two_dvd_not_four_dvd_of_scaleIdeal_eq_top_of_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (heven : L.IsEven) :
    ∃ x : L, (2 : ℤ) ∣ L.integralNorm x ∧ ¬ (4 : ℤ) ∣ L.integralNorm x := by
  obtain ⟨x, hx⟩ :=
    L.exists_not_dvd_integralNorm_of_not_dvd_two hscale (by norm_num : ¬ (4 : ℤ) ∣ 2)
  have h2 : (2 : ℤ) ∣ L.integralNorm x :=
    Ideal.mem_span_singleton.mp
      ((L.isEven_iff_normIdeal_le_span_singleton_two).mp heven (L.integralNorm_mem_normIdeal x))
  exact ⟨x, h2, hx⟩

/-- A scale-`⊤` integral lattice contains a vector whose integral norm is either odd or
divisible by `2` but not by `4`. -/
theorem exists_two_dvd_not_four_dvd_or_odd (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) :
    ∃ x : L, ¬ (2 : ℤ) ∣ L.integralNorm x ∨
      ((2 : ℤ) ∣ L.integralNorm x ∧ ¬ (4 : ℤ) ∣ L.integralNorm x) := by
  obtain ⟨x, hx⟩ :=
    L.exists_not_dvd_integralNorm_of_not_dvd_two hscale (by norm_num : ¬ (4 : ℤ) ∣ 2)
  by_cases h2 : (2 : ℤ) ∣ L.integralNorm x
  · exact ⟨x, Or.inr ⟨h2, hx⟩⟩
  · exact ⟨x, Or.inl h2⟩

private theorem nat_dvd_mul_two_pow_of_prime_pow_dvd
    {a d : ℕ} (i : ℕ)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ m : ℕ, ¬ p ∣ m ∧ d ∣ a * m ^ i)
    (htwo : ∃ m : ℕ, ¬ 4 ∣ m ∧ d ∣ a * m ^ i) :
    d ∣ a * 2 ^ i := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨m, hm4, hdm⟩ := htwo
    have hpkm : 2 ^ k ∣ a * m ^ i := hpk.trans hdm
    by_cases hm2 : 2 ∣ m
    · obtain ⟨q, rfl⟩ := hm2
      have hq2 : ¬ 2 ∣ q := fun hq ↦ hm4 (by
        obtain ⟨r, rfl⟩ := hq
        exact ⟨r, by ring⟩)
      have hcop : Nat.Coprime (2 ^ k) (q ^ i) :=
        (((Nat.prime_two.coprime_iff_not_dvd).mpr hq2).pow_left k).pow_right i
      have hmul : 2 ^ k ∣ (a * 2 ^ i) * q ^ i := by
        simpa only [mul_pow, mul_assoc] using hpkm
      exact hcop.dvd_of_dvd_mul_right hmul
    · have hcop : Nat.Coprime (2 ^ k) (m ^ i) :=
        (((Nat.prime_two.coprime_iff_not_dvd).mpr hm2).pow_left k).pow_right i
      exact (hcop.dvd_of_dvd_mul_right hpkm).trans (dvd_mul_right a (2 ^ i))
  · obtain ⟨m, hpm, hdm⟩ := hodd p hp hp2
    have hcop : Nat.Coprime (p ^ k) (m ^ i) :=
      (((hp.coprime_iff_not_dvd).mpr hpm).pow_left k).pow_right i
    exact (hcop.dvd_of_dvd_mul_right (hpk.trans hdm)).trans (dvd_mul_right a (2 ^ i))

/-- Power divisibility transfer for scale-`⊤` integral lattices: if `d` divides
`a * (L.integralNorm x) ^ i` for every `x : L`, then `d ∣ a * 2 ^ i`. -/
theorem dvd_mul_two_pow_of_forall_integralNorm_pow (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (i : ℕ) {a d : ℤ}
    (h : ∀ x : L, d ∣ a * (L.integralNorm x) ^ i) : d ∣ a * 2 ^ i := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨x, hx⟩ :=
      L.exists_not_dvd_integralNorm_of_not_dvd_two hscale (by norm_num : ¬ (4 : ℤ) ∣ 2)
    have hx0 : L.integralNorm x ≠ 0 := fun h0 ↦ hx (h0 ▸ dvd_zero 4)
    have hmul0 : a * (L.integralNorm x) ^ i = 0 := zero_dvd_iff.mp (h x)
    have ha0 : a = 0 := (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero i hx0)
    simp [ha0]
  rw [← Int.natAbs_dvd_natAbs]
  have hnat : ∀ x : L, d.natAbs ∣ a.natAbs * (L.integralNorm x).natAbs ^ i := fun x ↦ by
    have hx := Int.natAbs_dvd_natAbs.mpr (h x)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hx
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ m : ℕ, ¬ p ∣ m ∧ d.natAbs ∣ a.natAbs * m ^ i := by
    intro p hp hp2
    obtain ⟨x, hx⟩ := L.exists_not_dvd_integralNorm_of_prime_ne_two hscale hp hp2
    refine ⟨(L.integralNorm x).natAbs, ?_, hnat x⟩
    rwa [← Int.natCast_dvd]
  have htwo : ∃ m : ℕ, ¬ 4 ∣ m ∧ d.natAbs ∣ a.natAbs * m ^ i := by
    obtain ⟨x, hx⟩ :=
      L.exists_not_dvd_integralNorm_of_not_dvd_two hscale (by norm_num : ¬ (4 : ℤ) ∣ 2)
    refine ⟨(L.integralNorm x).natAbs, ?_, hnat x⟩
    have hx' : ¬ ((4 : ℕ) : ℤ) ∣ L.integralNorm x := by simpa using hx
    rwa [← Int.natCast_dvd]
  simpa [Int.natAbs_mul, Int.natAbs_pow] using
    nat_dvd_mul_two_pow_of_prime_pow_dvd i hodd htwo

/-- Power divisibility transfer for odd scale-`⊤` integral lattices: if `d` divides
`a * (L.integralNorm x) ^ i` for every `x : L` and `¬ L.IsEven`, then `d ∣ a`. -/
theorem dvd_of_forall_integralNorm_pow_of_not_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) (i : ℕ) {a d : ℤ}
    (h : ∀ x : L, d ∣ a * (L.integralNorm x) ^ i) : d ∣ a := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hnotunit : ¬ IsUnit (p : ℤ) := by
    rw [Int.isUnit_iff_natAbs_eq]
    exact hp.ne_one
  obtain ⟨x, hx⟩ := L.exists_not_dvd_integralNorm_of_not_isUnit hscale hodd hnotunit
  have hpm : ¬ p ∣ (L.integralNorm x).natAbs := by
    rwa [← Int.natCast_dvd]
  have hcop : Nat.Coprime (p ^ k) ((L.integralNorm x).natAbs ^ i) :=
    (((hp.coprime_iff_not_dvd).mpr hpm).pow_left k).pow_right i
  have hnat : d.natAbs ∣ a.natAbs * (L.integralNorm x).natAbs ^ i := by
    have hdx := Int.natAbs_dvd_natAbs.mpr (h x)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hdx
  exact hcop.dvd_of_dvd_mul_right (hpk.trans hnat)

private theorem rat_mul_pow_int_of_dvd (r : ℚ) (C : ℕ) (k : ℤ)
    (h : (r.den : ℤ) ∣ (r.num * (C : ℤ)) * k) : ∃ m : ℤ, r * (k : ℚ) * (C : ℚ) = m := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hnum]
  have hmQ : ((r.num * (C : ℤ) * k : ℤ) : ℚ) = ((r.den * m : ℤ) : ℚ) := congrArg Int.cast hm
  push_cast at hmQ
  field_simp [hden]
  linarith

private theorem dvd_of_forall_rat_mul_integralNorm_pow (L : IntegralLattice V) (i : ℕ)
    (r : ℚ) (C : ℕ)
    (h : ∀ x : L, ∃ m : ℤ, r * (L.integralNorm x : ℚ) ^ i * (C : ℚ) = m) :
    ∀ x : L, (r.den : ℤ) ∣ (r.num * (C : ℤ)) * (L.integralNorm x) ^ i := by
  intro x
  obtain ⟨m, hm⟩ := h x
  refine ⟨m, ?_⟩
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hnum] at hm
  have hm' : (r.num : ℚ) * (L.integralNorm x : ℚ) ^ i * (C : ℚ) = (m : ℚ) * (r.den : ℚ) := by
    field_simp [hden] at hm
    linarith
  have hmQ : ((r.num * (C : ℤ) * (L.integralNorm x) ^ i : ℤ) : ℚ) = ((r.den * m : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hmQ

/-- Rational power divisibility transfer for scale-`⊤` lattices: if
`r * (L.integralNorm x : ℚ) ^ i * (C : ℚ)` is an integer for every `x : L`, then
`r * (2 : ℚ) ^ i * (C : ℚ)` is an integer. -/
theorem rat_mul_two_pow_mul_int_of_forall_integralNorm (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (i : ℕ) {r : ℚ} {C : ℕ}
    (h : ∀ x : L, ∃ m : ℤ, r * (L.integralNorm x : ℚ) ^ i * (C : ℚ) = m) :
    ∃ m : ℤ, r * (2 : ℚ) ^ i * (C : ℚ) = m := by
  have hdvd := L.dvd_mul_two_pow_of_forall_integralNorm_pow hscale i
    (dvd_of_forall_rat_mul_integralNorm_pow L i r C h)
  simpa using rat_mul_pow_int_of_dvd r C ((2 : ℤ) ^ i) hdvd

/-- Rational power divisibility transfer for odd scale-`⊤` lattices: if
`r * (L.integralNorm x : ℚ) ^ i * (C : ℚ)` is an integer for every `x : L` and `¬ L.IsEven`,
then `r * (C : ℚ)` is an integer. -/
theorem rat_mul_int_of_forall_integralNorm_of_not_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) (i : ℕ) {r : ℚ} {C : ℕ}
    (h : ∀ x : L, ∃ m : ℤ, r * (L.integralNorm x : ℚ) ^ i * (C : ℚ) = m) :
    ∃ m : ℤ, r * (C : ℚ) = m := by
  have hdvd : (r.den : ℤ) ∣ (r.num * (C : ℤ)) * 1 := by
    simpa only [mul_one] using L.dvd_of_forall_integralNorm_pow_of_not_isEven hscale hodd i
      (dvd_of_forall_rat_mul_integralNorm_pow L i r C h)
  simpa using rat_mul_pow_int_of_dvd r C 1 hdvd

/-- Rational power divisibility transfer without multiplier: if `r * (L.integralNorm x : ℚ) ^ i`
is an integer for every `x : L`, then `r * (2 : ℚ) ^ i` is an integer. -/
theorem rat_mul_two_pow_of_forall_integralNorm (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (i : ℕ) {r : ℚ}
    (h : ∀ x : L, ∃ m : ℤ, r * (L.integralNorm x : ℚ) ^ i = m) :
    ∃ m : ℤ, r * (2 : ℚ) ^ i = m := by
  simpa using L.rat_mul_two_pow_mul_int_of_forall_integralNorm hscale i (C := 1)
    (by simpa using h)

/-- Rational power divisibility transfer without multiplier for odd scale-`⊤` lattices: if
`r * (L.integralNorm x : ℚ) ^ i` is an integer for every `x : L` and `¬ L.IsEven`, then `r` is an
integer. -/
theorem rat_int_of_forall_integralNorm_of_not_isEven (L : IntegralLattice V)
    (hscale : L.scaleIdeal = ⊤) (hodd : ¬ L.IsEven) (i : ℕ) {r : ℚ}
    (h : ∀ x : L, ∃ m : ℤ, r * (L.integralNorm x : ℚ) ^ i = m) :
    ∃ m : ℤ, r = m := by
  simpa using L.rat_mul_int_of_forall_integralNorm_of_not_isEven hscale hodd i (C := 1)
    (by simpa using h)

end DivisibilityTransfer

/-! ## Concrete base and sharpness witnesses -/

section ConcreteWitnesses

/-- The hyperbolic plane has scale ideal `⊤`. -/
theorem scaleIdeal_hyperbolicPlane : hyperbolicPlane.scaleIdeal = ⊤ := by
  refine hyperbolicPlane.scaleIdeal_eq_top_of_integralForm_eq_one
    (x := hyperbolicPlaneBasis 0) (y := hyperbolicPlaneBasis 1) ?_
  have h := hyperbolicPlane.gramMatrix_apply hyperbolicPlaneBasis 0 1
  rw [gramMatrix_hyperbolicPlaneBasis] at h
  simpa using h.symm

/-- The hyperbolic plane has norm ideal `Ideal.span {(2 : ℤ)}`. -/
theorem normIdeal_hyperbolicPlane : hyperbolicPlane.normIdeal = Ideal.span {(2 : ℤ)} :=
  hyperbolicPlane.normIdeal_eq_span_two_of_scaleIdeal_eq_top_of_isEven
    scaleIdeal_hyperbolicPlane isEven_hyperbolicPlane

/-- Every nonempty unit lattice `unitLattice ι` has scale ideal `⊤`. -/
theorem scaleIdeal_unitLattice {ι : Type*} [Fintype ι] [Nonempty ι] :
    (unitLattice ι).scaleIdeal = ⊤ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (unitLattice ι).scaleIdeal_eq_top_of_integralForm_eq_one
    (x := unitLatticeBasis ι i) (y := unitLatticeBasis ι i) ?_
  have h := (unitLattice ι).gramMatrix_apply (unitLatticeBasis ι) i i
  rw [gramMatrix_unitLatticeBasis] at h
  simpa using h.symm

/-- Every nonempty unit lattice `unitLattice ι` has norm ideal `⊤`. -/
theorem normIdeal_unitLattice {ι : Type*} [Fintype ι] [Nonempty ι] :
    (unitLattice ι).normIdeal = ⊤ :=
  (unitLattice ι).normIdeal_eq_top_of_scaleIdeal_eq_top_of_not_isEven
    scaleIdeal_unitLattice (not_isEven_unitLattice ι)

/-- The rank-one unit lattice `unitLattice (Fin 1)` has scale ideal `⊤`. -/
theorem scaleIdeal_unitLattice_fin_one : (unitLattice (Fin 1)).scaleIdeal = ⊤ :=
  scaleIdeal_unitLattice

/-- The rank-one unit lattice `unitLattice (Fin 1)` has norm ideal `⊤`. -/
theorem normIdeal_unitLattice_fin_one : (unitLattice (Fin 1)).normIdeal = ⊤ :=
  normIdeal_unitLattice

/-- The root lattice `a1` has scale ideal `Ideal.span {(2 : ℤ)}`. -/
theorem scaleIdeal_a1 : a1.scaleIdeal = Ideal.span {(2 : ℤ)} := by
  refine le_antisymm ?_ ?_
  · refine (a1.integralForm.scaleIdeal_le_iff _).mpr fun x y ↦ ?_
    obtain ⟨mx, hmx⟩ := (mem_a1_carrier_iff (x : ℚ)).mp x.2
    obtain ⟨my, hmy⟩ := (mem_a1_carrier_iff (y : ℚ)).mp y.2
    have hform : a1.integralForm x y = 2 * mx * my := by
      have hcast : (a1.integralForm x y : ℚ) = ((2 * mx * my : ℤ) : ℚ) := by
        rw [a1.integralForm_cast, a1_form_apply, ← hmx, ← hmy]
        push_cast
        ring
      exact_mod_cast hcast
    rw [hform, Ideal.mem_span_singleton]
    exact ⟨mx * my, by ring⟩
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    let one : a1 := ⟨1, (mem_a1_carrier_iff 1).mpr ⟨1, rfl⟩⟩
    have hform : a1.integralForm one one = 2 := by
      have hcast : (a1.integralForm one one : ℚ) = ((2 : ℤ) : ℚ) := by
        rw [a1.integralForm_cast, a1_form_apply]
        norm_num [one]
      exact_mod_cast hcast
    rw [← hform]
    exact a1.integralForm.apply_mem_scaleIdeal one one

/-- The root lattice `a1` has norm ideal `Ideal.span {(2 : ℤ)}`. -/
theorem normIdeal_a1 : a1.normIdeal = Ideal.span {(2 : ℤ)} := by
  refine le_antisymm ((a1.isEven_iff_normIdeal_le_span_singleton_two).mp isEven_a1) ?_
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  let one : a1 := ⟨1, (mem_a1_carrier_iff 1).mpr ⟨1, rfl⟩⟩
  have hnorm : a1.integralNorm one = 2 := by
    have hcast : (a1.integralNorm one : ℚ) = ((2 : ℤ) : ℚ) := by
      rw [a1.integralNorm_cast, a1_norm_apply]
      norm_num [one]
    exact_mod_cast hcast
  rw [← hnorm]
  exact a1.integralNorm_mem_normIdeal one

/-- Sharpness witness: `a1` is an even integral lattice whose scale ideal is not `⊤`. -/
theorem scaleIdeal_a1_ne_top : a1.scaleIdeal ≠ ⊤ := by
  rw [scaleIdeal_a1]
  intro h
  have hdvd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (h ▸ trivial)
  norm_num at hdvd

end ConcreteWitnesses

end TauCeti.IntegralLattice
