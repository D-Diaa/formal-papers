module

public import Mathlib.NumberTheory.Ostrowski

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimeField

/-!
# Discrete Valuation Subfields for Non-Archimedean Absolute Values

This module introduces discrete real-valued absolute values on fields and proves that every
nontrivial non-archimedean real-valued absolute value on an arbitrary field admits a subfield on
which its restriction is discrete:

1. **Discrete real-valued absolute values (`AbsoluteValue.IsDiscrete`)**: an absolute value
   `v : AbsoluteValue F ℝ` on a field `F` is *discrete* if it is nontrivial (`v.IsNontrivial`) and
   there exists `r ∈ Set.Ioo (0 : ℝ) 1` such that every nonzero `x : F` satisfies `v x = r ^ n`
   for some `n : ℤ`. Equivalently, `v.IsDiscrete` holds if and only if `v.IsNontrivial` and there
   exists `r : ℝ` with `1 < r` such that every nonzero `x : F` satisfies `v x = r ^ n` for some
   `n : ℤ` (`AbsoluteValue.isDiscrete_iff_exists_one_lt`). Discreteness is invariant under
   equivalence of absolute values (`AbsoluteValue.IsEquiv.isDiscrete_congr`), under positive real
   power scaling (`AbsoluteValue.isDiscrete_iff_of_forall_rpow_eq`), and under composition with
   ring isomorphisms (`AbsoluteValue.isDiscrete_comp_ringEquiv_iff`).
2. **Trivial ultrametric extension to algebraic elements**: if `v : AbsoluteValue F ℝ` is
   non-archimedean (`IsNonarchimedean v`) and trivial on a subfield `E : Subfield F`, then every
   nonzero element `a : F` that is algebraic over `E` (`IsAlgebraic E a`, or equivalently
   `IsIntegral E a`) satisfies `v a = 1`
   (`AbsoluteValue.apply_eq_one_of_isAlgebraic_of_trivial_on`,
   `AbsoluteValue.apply_eq_one_of_isIntegral_of_trivial_on`). Contrapositively, any nonzero `a : F`
   with `v a ≠ 1` is transcendental over `E`
   (`AbsoluteValue.transcendental_of_apply_ne_one_of_trivial_on`).
3. **Ultrametric norm of polynomial evaluations and discrete rational function subfields**: under
   the same hypotheses, if `a : F` satisfies `a ≠ 0` and `v a ≠ 1`, then for every nonzero
   polynomial `p : Polynomial E`, `v (Polynomial.aeval a p)` equals `v a ^ p.natDegree` when
   `1 < v a` (`AbsoluteValue.apply_aeval_eq_pow_natDegree_of_one_lt`) and
   `v a ^ p.natTrailingDegree` when `v a < 1`
   (`AbsoluteValue.apply_aeval_eq_pow_natTrailingDegree_of_lt_one`). In particular, on
   `E := Subfield.closure {a}` (when `v` is trivial on `⊥ : Subfield F`), every nonzero element `x`
   has `v x = v a ^ n` for some `n : ℤ`, so `v.comp (Subfield.closure {a}).subtype_injective` is
   discrete (`AbsoluteValue.isDiscrete_comp_closure_singleton`).
4. **Existence of a discrete valuation subfield (`AbsoluteValue.exists_subfield_isDiscrete`)**: for
   every field `F` and every nontrivial non-archimedean absolute value `v : AbsoluteValue F ℝ`,
   there exists a subfield `E : Subfield F` such that `(v.comp E.subtype_injective).IsDiscrete`:
   either `v` is nontrivial on the prime subfield `⊥ : Subfield F` (which forces `CharZero F` and
   yields a `p`-adic restriction by Ostrowski's theorem), or `v` is trivial on `⊥` and
   `E = Subfield.closure {a}` is discrete for any `a ≠ 0` with `v a ≠ 1`.
5. **Non-vacuity and separation witnesses on `ℚ`**: every `p`-adic absolute value
   `Rat.AbsoluteValue.padic p` is discrete (in particular `Rat.AbsoluteValue.padic 2`), while
   `AbsoluteValue.trivial` and the archimedean absolute value `Rat.AbsoluteValue.real` are not
   discrete.

## Main declarations

* `AbsoluteValue.IsDiscrete`, `AbsoluteValue.isDiscrete_def`, `AbsoluteValue.isDiscrete_iff`,
  `AbsoluteValue.isDiscrete_iff_exists_one_lt`: definition and equivalent characterizations of
  discrete real-valued absolute values on fields.
* `AbsoluteValue.IsDiscrete.isNontrivial`, `AbsoluteValue.IsEquiv.isDiscrete_congr`,
  `AbsoluteValue.IsEquiv.isDiscrete`, `AbsoluteValue.isDiscrete_iff_of_forall_rpow_eq`,
  `AbsoluteValue.isDiscrete_comp_ringEquiv_iff`: invariance of discreteness under equivalence,
  positive power scaling, and field isomorphisms.
* `AbsoluteValue.apply_aeval_eq_pow_natDegree_of_one_lt`,
  `AbsoluteValue.apply_aeval_eq_pow_natTrailingDegree_of_lt_one`,
  `AbsoluteValue.exists_apply_aeval_eq_pow`,
  `AbsoluteValue.apply_eq_one_of_isAlgebraic_of_trivial_on`,
  `AbsoluteValue.apply_eq_one_of_isIntegral_of_trivial_on`,
  `AbsoluteValue.transcendental_of_apply_ne_one_of_trivial_on`: ultrametric polynomial evaluation
  and triviality on algebraic elements over a trivially valued subfield.
* `AbsoluteValue.isDiscrete_comp_closure_singleton`,
  `AbsoluteValue.isDiscrete_comp_bot_of_isNontrivial`,
  `AbsoluteValue.exists_subfield_isDiscrete`: existence of a discrete valuation subfield for any
  nontrivial non-archimedean real-valued absolute value.
* `AbsoluteValue.isDiscrete_ratPadic`, `AbsoluteValue.isDiscrete_ratPadic_two`,
  `AbsoluteValue.not_isDiscrete_trivial`, `AbsoluteValue.not_isDiscrete_ratReal`,
  `AbsoluteValue.exists_isDiscrete_rat`, `AbsoluteValue.exists_not_isDiscrete_rat`: non-vacuity
  and separation witnesses on `ℚ`.
-/

public section

open scoped Polynomial

namespace AbsoluteValue

/-! ### Discrete real-valued absolute values -/

section Discrete

variable {F : Type*} [Field F]

/-- A real-valued absolute value `v : AbsoluteValue F ℝ` on a field `F` is *discrete* if it is
nontrivial and there exists `r ∈ Set.Ioo (0 : ℝ) 1` such that every nonzero element `x : F` has
`v x = r ^ n` for some `n : ℤ`. -/
@[expose] def IsDiscrete (v : AbsoluteValue F ℝ) : Prop :=
  v.IsNontrivial ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = r ^ n

/-- Definitional equality for `AbsoluteValue.IsDiscrete`. -/
theorem isDiscrete_def (v : AbsoluteValue F ℝ) :
    v.IsDiscrete =
      (v.IsNontrivial ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = r ^ n) :=
  rfl

/-- Characterization of `AbsoluteValue.IsDiscrete`. -/
@[simp, grind =]
theorem isDiscrete_iff {v : AbsoluteValue F ℝ} :
    v.IsDiscrete ↔
      v.IsNontrivial ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = r ^ n :=
  Iff.rfl

/-- Every discrete absolute value is nontrivial. -/
theorem IsDiscrete.isNontrivial {v : AbsoluteValue F ℝ} (hv : v.IsDiscrete) : v.IsNontrivial :=
  hv.1

/-- An absolute value `v : AbsoluteValue F ℝ` is discrete if and only if it is nontrivial and its
nonzero values are integer powers of a real number `r > 1`. -/
theorem isDiscrete_iff_exists_one_lt {v : AbsoluteValue F ℝ} :
    v.IsDiscrete ↔
      v.IsNontrivial ∧ ∃ r : ℝ, 1 < r ∧ ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = r ^ n := by
  rw [isDiscrete_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, hr⟩
    refine ⟨r⁻¹, (one_lt_inv₀ hr0).mpr hr1, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hr x hx
    exact ⟨-n, by rw [hn, inv_zpow', neg_neg]⟩
  · rintro ⟨r, hr1, hr⟩
    have hr0 : 0 < r := zero_lt_one.trans hr1
    refine ⟨r⁻¹, ⟨inv_pos.mpr hr0, (inv_lt_one₀ hr0).mpr hr1⟩, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hr x hx
    exact ⟨-n, by rw [hn, inv_zpow', neg_neg]⟩

/-- Discreteness is preserved under positive real power scaling: if `w x = v x ^ s` for all `x`
with `0 < s`, then `v.IsDiscrete ↔ w.IsDiscrete`. -/
theorem isDiscrete_iff_of_forall_rpow_eq {v w : AbsoluteValue F ℝ} {s : ℝ} (hs : 0 < s)
    (hvw : ∀ x : F, v x ^ s = w x) :
    v.IsDiscrete ↔ w.IsDiscrete := by
  have heq : v.IsEquiv w :=
    isEquiv_iff_exists_rpow_eq.mpr ⟨s, hs, funext hvw⟩
  rw [isDiscrete_iff, isDiscrete_iff, heq.isNontrivial_congr]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, hr⟩
    refine ⟨r ^ s, ⟨Real.rpow_pos_of_pos hr0 s, Real.rpow_lt_one hr0.le hr1 hs⟩, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hr x hx
    refine ⟨n, ?_⟩
    rw [← hvw x, hn, ← Real.rpow_intCast, ← Real.rpow_mul hr0.le, mul_comm,
      Real.rpow_mul hr0.le, Real.rpow_intCast]
  · rintro ⟨r, ⟨hr0, hr1⟩, hr⟩
    have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
    refine ⟨r ^ s⁻¹, ⟨Real.rpow_pos_of_pos hr0 s⁻¹, Real.rpow_lt_one hr0.le hr1 hs_inv⟩,
      fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hr x hx
    refine ⟨n, ?_⟩
    have hxv : v x = w x ^ s⁻¹ := by
      rw [← hvw x, ← Real.rpow_mul (v.nonneg x), mul_inv_cancel₀ hs.ne', Real.rpow_one]
    rw [hxv, hn, ← Real.rpow_intCast, ← Real.rpow_mul hr0.le, mul_comm,
      Real.rpow_mul hr0.le, Real.rpow_intCast]

/-- Equivalent real-valued absolute values on a field are simultaneously discrete or
non-discrete. -/
theorem IsEquiv.isDiscrete_congr {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w) :
    v.IsDiscrete ↔ w.IsDiscrete := by
  obtain ⟨c, hc, hcw⟩ := isEquiv_iff_exists_rpow_eq.mp h
  exact isDiscrete_iff_of_forall_rpow_eq hc (congrFun hcw)

/-- Forward transfer of `AbsoluteValue.IsDiscrete` across equivalence of absolute values. -/
theorem IsEquiv.isDiscrete {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w) (hv : v.IsDiscrete) :
    w.IsDiscrete :=
  h.isDiscrete_congr.mp hv

/-- Discreteness is invariant under composition with a ring isomorphism between fields. -/
theorem isDiscrete_comp_ringEquiv_iff {K : Type*} [Field K] (v : AbsoluteValue F ℝ)
    (e : K ≃+* F) :
    (v.comp (f := e.toRingHom) e.injective).IsDiscrete ↔ v.IsDiscrete := by
  rw [isDiscrete_iff, isDiscrete_iff]
  have hnontriv : (v.comp (f := e.toRingHom) e.injective).IsNontrivial ↔ v.IsNontrivial := by
    constructor
    · rintro ⟨x, hx0, hx1⟩
      exact ⟨e x, by simpa using hx0, by simpa using hx1⟩
    · rintro ⟨y, hy0, hy1⟩
      exact ⟨e.symm y, by simpa using hy0, by simpa using hy1⟩
  refine and_congr hnontriv (exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · intro h y hy
    obtain ⟨n, hn⟩ := h (e.symm y) (by simpa using hy)
    exact ⟨n, by simpa using hn⟩
  · intro h x hx
    obtain ⟨n, hn⟩ := h (e x) (by simpa using hx)
    exact ⟨n, by simpa using hn⟩

end Discrete

/-! ### Polynomial evaluation and algebraic elements over a trivially valued subfield -/

section UltrametricAlgebraic

variable {F : Type*} [Field F] {v : AbsoluteValue F ℝ} {E : Subfield F}

/-- If `v` is non-archimedean and trivial on a subfield `E`, and `1 < v a`, then for every nonzero
polynomial `p : Polynomial E`, `v (Polynomial.aeval a p) = v a ^ p.natDegree`. -/
theorem apply_aeval_eq_pow_natDegree_of_one_lt (hv : IsNonarchimedean v)
    (hE : ∀ x ∈ E, x ≠ 0 → v x = 1) {a : F} (ha1 : 1 < v a) {p : E[X]} (hp : p ≠ 0) :
    v (Polynomial.aeval a p) = v a ^ p.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hk : p.natDegree ∈ p.support := Polynomial.natDegree_mem_support_of_ne_zero hp
  have hterm : ∀ i ∈ p.support, v (algebraMap E F (p.coeff i) * a ^ i) = v a ^ i := by
    intro i hi
    have hci_val : (p.coeff i : F) ≠ 0 := by
      simpa using Polynomial.mem_support_iff.mp hi
    change v ((p.coeff i : F) * a ^ i) = v a ^ i
    rw [map_mul, map_pow, hE (p.coeff i : F) (p.coeff i).2 hci_val, one_mul]
  have hmax : ∀ j ∈ p.support, j ≠ p.natDegree →
      v (algebraMap E F (p.coeff j) * a ^ j) <
        v (algebraMap E F (p.coeff p.natDegree) * a ^ p.natDegree) := by
    intro j hj hne
    rw [hterm j hj, hterm p.natDegree hk]
    have hlt : j < p.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp j hj) hne
    exact pow_lt_pow_right₀ ha1 hlt
  have hsum := hv.apply_sum_eq_of_lt (g := fun i ↦ algebraMap E F (p.coeff i) * a ^ i)
    v.map_neg hk hmax
  simpa only [hterm p.natDegree hk] using hsum

/-- If `v` is non-archimedean and trivial on a subfield `E`, and `a ≠ 0` satisfies `v a < 1`, then
for every nonzero polynomial `p : Polynomial E`,
`v (Polynomial.aeval a p) = v a ^ p.natTrailingDegree`. -/
theorem apply_aeval_eq_pow_natTrailingDegree_of_lt_one (hv : IsNonarchimedean v)
    (hE : ∀ x ∈ E, x ≠ 0 → v x = 1) {a : F} (ha0 : a ≠ 0) (ha1 : v a < 1) {p : E[X]}
    (hp : p ≠ 0) :
    v (Polynomial.aeval a p) = v a ^ p.natTrailingDegree := by
  have hva0 : 0 < v a := v.pos ha0
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hk : p.natTrailingDegree ∈ p.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp)
  have hterm : ∀ i ∈ p.support, v (algebraMap E F (p.coeff i) * a ^ i) = v a ^ i := by
    intro i hi
    have hci_val : (p.coeff i : F) ≠ 0 := by
      simpa using Polynomial.mem_support_iff.mp hi
    change v ((p.coeff i : F) * a ^ i) = v a ^ i
    rw [map_mul, map_pow, hE (p.coeff i : F) (p.coeff i).2 hci_val, one_mul]
  have hmax : ∀ j ∈ p.support, j ≠ p.natTrailingDegree →
      v (algebraMap E F (p.coeff j) * a ^ j) <
        v (algebraMap E F (p.coeff p.natTrailingDegree) * a ^ p.natTrailingDegree) := by
    intro j hj hne
    rw [hterm j hj, hterm p.natTrailingDegree hk]
    have hlt : p.natTrailingDegree < j :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj))
        hne.symm
    exact pow_lt_pow_right_of_lt_one₀ hva0 ha1 hlt
  have hsum := hv.apply_sum_eq_of_lt (g := fun i ↦ algebraMap E F (p.coeff i) * a ^ i)
    v.map_neg hk hmax
  simpa only [hterm p.natTrailingDegree hk] using hsum

/-- If `v` is non-archimedean and trivial on a subfield `E`, and `a ≠ 0` has `v a ≠ 1`, then for
every nonzero polynomial `p : Polynomial E`, there exists `k : ℕ` with
`v (Polynomial.aeval a p) = v a ^ k`. -/
theorem exists_apply_aeval_eq_pow (hv : IsNonarchimedean v) (hE : ∀ x ∈ E, x ≠ 0 → v x = 1)
    {a : F} (ha0 : a ≠ 0) (ha1 : v a ≠ 1) {p : E[X]} (hp : p ≠ 0) :
    ∃ k : ℕ, v (Polynomial.aeval a p) = v a ^ k := by
  rcases ha1.lt_or_gt with hlt | hgt
  · exact ⟨p.natTrailingDegree, apply_aeval_eq_pow_natTrailingDegree_of_lt_one hv hE ha0 hlt hp⟩
  · exact ⟨p.natDegree, apply_aeval_eq_pow_natDegree_of_one_lt hv hE hgt hp⟩

/-- If `v : AbsoluteValue F ℝ` is non-archimedean and trivial on a subfield `E`, then every
nonzero element `a : F` that is algebraic over `E` satisfies `v a = 1`. -/
theorem apply_eq_one_of_isAlgebraic_of_trivial_on (hv : IsNonarchimedean v)
    (hE : ∀ x ∈ E, x ≠ 0 → v x = 1) {a : F} (ha0 : a ≠ 0) (halg : IsAlgebraic E a) :
    v a = 1 := by
  by_contra ha1
  obtain ⟨p, hp0, hp_eval⟩ := halg
  obtain ⟨k, hk⟩ := exists_apply_aeval_eq_pow hv hE ha0 ha1 hp0
  rw [hp_eval, map_zero] at hk
  exact (pow_pos (v.pos ha0) k).ne' hk.symm

/-- If `v : AbsoluteValue F ℝ` is non-archimedean and trivial on a subfield `E`, then every
nonzero element `a : F` that is integral over `E` satisfies `v a = 1`. -/
theorem apply_eq_one_of_isIntegral_of_trivial_on (hv : IsNonarchimedean v)
    (hE : ∀ x ∈ E, x ≠ 0 → v x = 1) {a : F} (ha0 : a ≠ 0) (hint : IsIntegral E a) :
    v a = 1 :=
  apply_eq_one_of_isAlgebraic_of_trivial_on hv hE ha0 (isAlgebraic_iff_isIntegral.mpr hint)

/-- If `v : AbsoluteValue F ℝ` is non-archimedean and trivial on a subfield `E`, then any nonzero
element `a : F` with `v a ≠ 1` is transcendental over `E`. -/
theorem transcendental_of_apply_ne_one_of_trivial_on (hv : IsNonarchimedean v)
    (hE : ∀ x ∈ E, x ≠ 0 → v x = 1) {a : F} (ha0 : a ≠ 0) (ha1 : v a ≠ 1) :
    Transcendental E a := fun halg ↦
  ha1 (apply_eq_one_of_isAlgebraic_of_trivial_on hv hE ha0 halg)

end UltrametricAlgebraic

/-! ### Existence of a discrete valuation subfield -/

section DiscreteSubfield

variable {F : Type*} [Field F]

/-- Every element of `Subfield.closure {a}` is a quotient
`Polynomial.aeval a p / Polynomial.aeval a q` for polynomials `p q : (⊥ : Subfield F)[X]`. -/
private theorem mem_closure_singleton_iff_exists_aeval_div {a x : F} :
    x ∈ Subfield.closure ({a} : Set F) ↔
      ∃ p q : (⊥ : Subfield F)[X], x = Polynomial.aeval a p / Polynomial.aeval a q := by
  have hEq :
      (IntermediateField.adjoin (⊥ : Subfield F) ({a} : Set F)).toSubfield =
        Subfield.closure ({a} : Set F) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_eq_of_le (Set.union_subset ?_ Subfield.subset_closure) ?_
    · rintro y ⟨z, rfl⟩
      exact (bot_le : (⊥ : Subfield F) ≤ Subfield.closure ({a} : Set F)) z.2
    · exact Subfield.closure_mono Set.subset_union_right
  rw [← hEq]
  exact IntermediateField.mem_adjoin_simple_iff (F := (⊥ : Subfield F)) x

/-- If `v : AbsoluteValue F ℝ` is non-archimedean and trivial on the prime subfield
`⊥ : Subfield F`, and `a : F` satisfies `a ≠ 0` and `v a ≠ 1`, then the restriction of `v` to
`Subfield.closure {a}` is discrete. -/
theorem isDiscrete_comp_closure_singleton {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    (hbot : ∀ x ∈ (⊥ : Subfield F), x ≠ 0 → v x = 1) {a : F} (ha0 : a ≠ 0) (ha1 : v a ≠ 1) :
    (v.comp (Subfield.closure ({a} : Set F)).subtype_injective).IsDiscrete := by
  have hnontriv : (v.comp (Subfield.closure ({a} : Set F)).subtype_injective).IsNontrivial := by
    refine ⟨⟨a, Subfield.mem_closure_of_mem (Set.mem_singleton a)⟩, ?_, ?_⟩
    · intro h
      exact ha0 (congrArg Subtype.val h)
    · simpa using ha1
  have hval : ∀ x : Subfield.closure ({a} : Set F), x ≠ 0 → ∃ n : ℤ, v x = v a ^ n := by
    intro x hx0
    have hxval : (x : F) ≠ 0 := by
      intro h
      exact hx0 (Subtype.ext h)
    obtain ⟨p, q, hpq⟩ := mem_closure_singleton_iff_exists_aeval_div.mp x.2
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp [hxval] at hpq
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp [hxval] at hpq
    obtain ⟨kp, hkp⟩ := exists_apply_aeval_eq_pow hv hbot ha0 ha1 hp0
    obtain ⟨kq, hkq⟩ := exists_apply_aeval_eq_pow hv hbot ha0 ha1 hq0
    refine ⟨(kp : ℤ) - (kq : ℤ), ?_⟩
    rw [hpq, map_div₀, hkp, hkq, zpow_sub₀ (v.pos ha0).ne', zpow_natCast, zpow_natCast]
  rcases ha1.lt_or_gt with hlt | hgt
  · exact isDiscrete_iff.mpr ⟨hnontriv, v a, ⟨v.pos ha0, hlt⟩, fun x hx ↦ hval x hx⟩
  · exact isDiscrete_iff_exists_one_lt.mpr ⟨hnontriv, v a, hgt, fun x hx ↦ hval x hx⟩

/-- Every `p`-adic absolute value on `ℚ` is discrete. -/
theorem isDiscrete_ratPadic (p : ℕ) [hp : Fact p.Prime] :
    (Rat.AbsoluteValue.padic p).IsDiscrete := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  refine isDiscrete_iff.mpr ⟨?_, (p : ℝ)⁻¹, ⟨inv_pos.mpr hp0, (inv_lt_one₀ hp0).mpr hp1⟩, ?_⟩
  · refine ⟨p, Nat.cast_ne_zero.mpr hp.out.ne_zero, ?_⟩
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    exact (inv_lt_one_of_one_lt₀ hp1).ne
  · intro x hx
    obtain ⟨z, hz⟩ := padicNorm.values_discrete (p := p) hx
    refine ⟨z, ?_⟩
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, hz, inv_zpow', Rat.cast_zpow, Rat.cast_natCast]

/-- If `v : AbsoluteValue F ℝ` is non-archimedean and nontrivial on the prime subfield
`⊥ : Subfield F`, then its restriction to `⊥ : Subfield F` is discrete. -/
theorem isDiscrete_comp_bot_of_isNontrivial {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    (hbot : (v.comp (⊥ : Subfield F).subtype_injective).IsNontrivial) :
    (v.comp (⊥ : Subfield F).subtype_injective).IsDiscrete := by
  have hchar : CharZero F := by
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · exfalso
      have : Fact (ringChar F).Prime := ⟨hp⟩
      obtain ⟨x, hx0, hx1⟩ := hbot
      let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
      set y : ZMod (ringChar F) := Subfield.botEquivZMod F (ringChar F) x
      have hy0 : y ≠ 0 := by
        intro hy
        apply hx0
        exact (Subfield.botEquivZMod F (ringChar F)).injective (by simpa [y] using hy)
      have hpow : y ^ (ringChar F - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
      have hxpow : (x : F) ^ (ringChar F - 1) = 1 := by
        have hcoe : (x : F) = algebraMap (ZMod (ringChar F)) F y := by
          have hsymm := Subfield.coe_botEquivZMod_symm_apply (K := F) (ringChar F) y
          simpa [y] using hsymm
        rw [hcoe, ← map_pow, hpow, map_one]
      have hpos : 0 < ringChar F - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hvpow : v x ^ (ringChar F - 1) = 1 := by
        rw [← map_pow, hxpow, map_one]
      have hv1 : v x = 1 := by
        have hpow_eq : v x ^ (ringChar F - 1) = (1 : ℝ) ^ (ringChar F - 1) := by
          simpa using hvpow
        exact (pow_left_inj₀ (v.nonneg _) zero_le_one hpos.ne').mp hpow_eq
      exact hx1 hv1
    · have : CharP F 0 := h0 ▸ ringChar.charP F
      exact CharP.charP_to_charZero F
  let e : ℚ ≃+* (⊥ : Subfield F) := (Subfield.botEquivRat F).symm
  let w : AbsoluteValue ℚ ℝ := (v.comp (⊥ : Subfield F).subtype_injective).comp (f := e.toRingHom)
    e.injective
  have hw_nontriv : w.IsNontrivial := by
    obtain ⟨x, hx0, hx1⟩ := hbot
    refine ⟨e.symm x, by simpa using hx0, ?_⟩
    change v ((e (e.symm x) : (⊥ : Subfield F)) : F) ≠ 1
    simpa [e.apply_symm_apply] using hx1
  have hw_na : IsNonarchimedean w := fun a b ↦ by
    simpa [w, map_add] using hv ((e a : F)) ((e b : F))
  have hw_bdd : ∀ n : ℕ, w n ≤ 1 := fun n ↦
    hw_na.apply_natCast_le_one (by simp) (map_one w)
  obtain ⟨p, ⟨hp, hweq⟩, _⟩ := Rat.AbsoluteValue.equiv_padic_of_bounded hw_nontriv hw_bdd
  have hw_disc : w.IsDiscrete := hweq.symm.isDiscrete (isDiscrete_ratPadic p)
  exact (isDiscrete_comp_ringEquiv_iff (v.comp (⊥ : Subfield F).subtype_injective) e).mp hw_disc

/-- **Existence of a discrete valuation subfield**: every nontrivial non-archimedean real-valued
absolute value `v` on a field `F` admits a subfield `E : Subfield F` such that the restriction of
`v` to `E` is discrete. -/
theorem exists_subfield_isDiscrete {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    (hnontriv : v.IsNontrivial) :
    ∃ E : Subfield F, (v.comp E.subtype_injective).IsDiscrete := by
  by_cases hbot : (v.comp (⊥ : Subfield F).subtype_injective).IsNontrivial
  · exact ⟨⊥, isDiscrete_comp_bot_of_isNontrivial hv hbot⟩
  · have htriv : ∀ x ∈ (⊥ : Subfield F), x ≠ 0 → v x = 1 := by
      intro x hx hx0
      have hsub : (⟨x, hx⟩ : (⊥ : Subfield F)) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
      exact (v.comp (⊥ : Subfield F).subtype_injective).not_isNontrivial_apply hbot hsub
    obtain ⟨a, ha0, ha1⟩ := hnontriv
    exact ⟨Subfield.closure {a}, isDiscrete_comp_closure_singleton hv htriv ha0 ha1⟩

end DiscreteSubfield

/-! ### Non-vacuity and separation witnesses on `ℚ` -/

section Witnesses

/-- The `2`-adic absolute value on `ℚ` is discrete. -/
theorem isDiscrete_ratPadic_two : (Rat.AbsoluteValue.padic 2).IsDiscrete :=
  isDiscrete_ratPadic 2

/-- The trivial absolute value on any field `F` is not discrete. -/
theorem not_isDiscrete_trivial {F : Type*} [Field F] [DecidablePred fun x : F ↦ x = 0] :
    ¬ (AbsoluteValue.trivial (R := F) (S := ℝ)).IsDiscrete := fun h ↦
  (isNontrivial_iff_ne_trivial _).mp h.isNontrivial rfl

/-- The standard archimedean absolute value on `ℚ` is not discrete. -/
theorem not_isDiscrete_ratReal : ¬ Rat.AbsoluteValue.real.IsDiscrete := by
  rintro ⟨_, r, ⟨hr0, hr1⟩, hr⟩
  obtain ⟨m, hm⟩ := hr 2 two_ne_zero
  obtain ⟨n, hn⟩ := hr 3 three_ne_zero
  have hm2 : (2 : ℝ) = r ^ m := by
    have h := hm
    rw [Rat.AbsoluteValue.real_eq_abs] at h
    norm_num at h
    exact h
  have hn3 : (3 : ℝ) = r ^ n := by
    have h := hn
    rw [Rat.AbsoluteValue.real_eq_abs] at h
    norm_num at h
    exact h
  have hm_neg : m < 0 := by
    by_contra! hm0
    have hle : r ^ m ≤ 1 := zpow_le_one₀ hr0 hr1.le hm0
    linarith
  have hn_neg : n < 0 := by
    by_contra! hn0
    have hle : r ^ n ≤ 1 := zpow_le_one₀ hr0 hr1.le hn0
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, m = -(a : ℤ) := ⟨(-m).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, n = -(b : ℤ) := ⟨(-n).toNat, by omega⟩
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have h2b : (2 : ℝ) ^ b = (3 : ℝ) ^ a := by
    have hpow2 : (2 : ℝ) ^ b = (r ^ (-(a : ℤ))) ^ b := by rw [← ha, ← hm2]
    have hpow3 : (3 : ℝ) ^ a = (r ^ (-(b : ℤ))) ^ a := by rw [← hb, ← hn3]
    rw [hpow2, hpow3, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have hnat : 2 ^ b = 3 ^ a := by exact_mod_cast h2b
  have hdvd : 2 ∣ 3 ^ a := by
    rw [← hnat]
    exact dvd_pow_self 2 hb0.ne'
  have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

/-- Non-vacuity witness: there exists a discrete absolute value on `ℚ`. -/
theorem exists_isDiscrete_rat : ∃ v : AbsoluteValue ℚ ℝ, v.IsDiscrete :=
  ⟨Rat.AbsoluteValue.padic 2, isDiscrete_ratPadic_two⟩

/-- Separation witness: there exists a non-discrete (indeed nontrivial archimedean) absolute value
on `ℚ`. -/
theorem exists_not_isDiscrete_rat : ∃ v : AbsoluteValue ℚ ℝ, ¬ v.IsDiscrete :=
  ⟨Rat.AbsoluteValue.real, not_isDiscrete_ratReal⟩

end Witnesses

end AbsoluteValue
