module

public import PaperLib.NumberTheory.ExponentialSum.KonyaginBound
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Trace Additive Characters, Parseval Moment Bounds, and Subfield Intersections of Unit Subgroups

This module develops the canonical complex additive character on `ZMod p`, trace-parametrized
complex additive characters on finite fields over `ZMod p`, complete character orthogonality,
Parseval second-moment identities and punctured pigeonhole lower bounds over multiplicative
subgroups, and proper-subfield intersection cardinalities together with the quantitative
subfield-avoidance exponent `η = log 2 / log #H` for `ZMod p`-spanning subgroups.

## Main definitions

- `PaperLib.GaloisField.instFintypeGaloisField`: scoped `Fintype` instance on `GaloisField p n`.
- `PaperLib.ZMod.stdComplexAddChar`: canonical complex additive character
  `x ↦ exp(2πi x.val / p)` on `ZMod p`.
- `PaperLib.AddChar.traceComplexAddChar`: trace-parametrized complex additive character
  `t ↦ exp(2πi (Tr_{F / ZMod p} (a * t)).val / p)` on a field `F` over `ZMod p`.
- `PaperLib.Subgroup.subfieldInterFinset`: finite intersection `H ∩ S` of a unit subgroup
  `H ≤ Fˣ` with a subfield `S : Subfield F`.

## Main results

- `PaperLib.GaloisField.fintypeCard_eq_pow`: cardinality formula
  `Fintype.card (GaloisField p n) = p ^ n` for `n ≠ 0`.
- `PaperLib.ZMod.stdComplexAddChar_apply`, `PaperLib.ZMod.norm_stdComplexAddChar_apply`,
  `PaperLib.ZMod.stdComplexAddChar_eq_one_iff`, `PaperLib.ZMod.stdComplexAddChar_ne_one`,
  `PaperLib.ZMod.isPrimitive_stdComplexAddChar`: evaluation, unimodularity, and primitivity of
  the canonical additive character on `ZMod p`.
- `PaperLib.AddChar.traceComplexAddChar_apply`, `PaperLib.AddChar.traceComplexAddChar_zero`,
  `PaperLib.AddChar.norm_traceComplexAddChar_apply`,
  `PaperLib.AddChar.star_traceComplexAddChar_apply`, `PaperLib.AddChar.traceComplexAddChar_add`,
  `PaperLib.AddChar.traceComplexAddChar_mul_eq`, `PaperLib.AddChar.traceComplexAddChar_eq_one_iff`,
  `PaperLib.AddChar.traceComplexAddChar_ne_one_iff`,
  `PaperLib.AddChar.sum_traceComplexAddChar_eq_zero`,
  `PaperLib.AddChar.sum_unitsFinset_top_eq_neg_one`: trace-character nondegeneracy over finite
  fields, complete character orthogonality, and full unit-group character sums.
- `PaperLib.AddChar.sum_norm_sum_traceComplexAddChar_sq`,
  `PaperLib.AddChar.sum_norm_sum_unitsFinset_traceComplexAddChar_sq`,
  `PaperLib.AddChar.sum_erase_zero_norm_sum_unitsFinset_traceComplexAddChar_sq`,
  `PaperLib.AddChar.exists_ne_zero_le_norm_sum_unitsFinset_traceComplexAddChar_sq`: Parseval
  second-moment identities and the punctured Parseval pigeonhole lower bound.
- `PaperLib.Subgroup.mem_subfieldInterFinset_iff`, `PaperLib.Subgroup.card_subfieldInterFinset_le`,
  `PaperLib.Subgroup.card_subfieldInterFinset_eq_natCard_comap`,
  `PaperLib.Subgroup.card_subfieldInterFinset_dvd_card_unitsFinset`,
  `PaperLib.Subgroup.card_subfieldInterFinset_dvd_natCard_sub_one`,
  `PaperLib.Subgroup.two_mul_card_subfieldInterFinset_le_of_not_subset`,
  `PaperLib.Subgroup.not_unitsFinset_subset_of_span_eq_top`,
  `PaperLib.Subgroup.two_mul_card_subfieldInterFinset_le_of_span_eq_top`,
  `PaperLib.Subgroup.card_subfieldInterFinset_le_rpow_of_forall_not_subset`,
  `PaperLib.Subgroup.card_subfieldInterFinset_le_rpow_of_span_eq_top`: preimage cardinality,
  Lagrange divisibility, index-`2` bounds, and quantitative subfield-avoidance exponents.

## References

- R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  DOI:10.1017/cbo9780511525926.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI:10.1017/cbo9780511755149.
- J. Bourgain, A. A. Glibichuk, and S. V. Konyagin, *Estimates for the number of sums and
  products and for exponential sums in fields of prime order*, J. London Math. Soc. 73 (2006),
  380–398, DOI:10.1112/s0024610706022721.
- J. Bourgain and A. A. Glibichuk, *Exponential sum estimates over a subgroup in an arbitrary
  finite field*, J. Anal. Math. 115 (2011), 51–70, DOI:10.1007/s11854-011-0023-x.
-/

public section

open scoped Finset

namespace PaperLib

namespace GaloisField

/-- Every `GaloisField p n` carries a scoped `Fintype` structure induced by its `Finite`
instance. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] :
    Fintype (_root_.GaloisField p n) :=
  Fintype.ofFinite (_root_.GaloisField p n)

/-- For `n ≠ 0`, `Fintype.card (GaloisField p n) = p ^ n`. -/
lemma fintypeCard_eq_pow (p : ℕ) [Fact p.Prime] {n : ℕ} [Fintype (_root_.GaloisField p n)]
    (hn : n ≠ 0) :
    Fintype.card (_root_.GaloisField p n) = p ^ n := by
  rw [Fintype.card_eq_nat_card, _root_.GaloisField.card p n hn]

end GaloisField

namespace ZMod

/-- The canonical complex-valued additive character on `ZMod p` for a prime `p`, sending
`x : ZMod p` to `exp(2πi x.val / p)`. -/
noncomputable def stdComplexAddChar (p : ℕ) [Fact p.Prime] : _root_.AddChar (_root_.ZMod p) ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← Complex.exp_add, _root_.ZMod.val_add]
    set s : ℕ := x.val + y.val
    have hmod : ((s % p : ℕ) : ℂ) + (p : ℂ) * ((s / p : ℕ) : ℂ) = (s : ℂ) := by
      exact_mod_cast Nat.mod_add_div s p
    have hexp :
        2 * Real.pi * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (p : ℂ) =
          2 * Real.pi * Complex.I * ((s % p : ℕ) : ℂ) / (p : ℂ) +
            ((s / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hs : (x.val : ℂ) + (y.val : ℂ) = (s : ℂ) := by simp [s]
      rw [hs, ← hmod]
      field_simp [hp_ne]
    have hadd :
        2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ) =
          2 * Real.pi * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (p : ℂ) := by
      ring
    rw [hadd, hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Definitional unfolding of `PaperLib.ZMod.stdComplexAddChar`. -/
lemma stdComplexAddChar_def (p : ℕ) [Fact p.Prime] :
    (stdComplexAddChar p : _root_.ZMod p → ℂ) =
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
  rfl

/-- Evaluation formula for `PaperLib.ZMod.stdComplexAddChar p` at `x : ZMod p`. -/
@[grind =]
theorem stdComplexAddChar_apply (p : ℕ) [Fact p.Prime] (x : _root_.ZMod p) :
    stdComplexAddChar p x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
  rfl

/-- Every value of `PaperLib.ZMod.stdComplexAddChar p` has complex norm `1`. -/
@[grind =]
theorem norm_stdComplexAddChar_apply (p : ℕ) [Fact p.Prime] (x : _root_.ZMod p) :
    ‖stdComplexAddChar p x‖ = 1 := by
  rw [stdComplexAddChar_apply]
  have harg :
      2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `PaperLib.ZMod.stdComplexAddChar p x = 1` if and only if `x = 0`. -/
@[simp, grind =]
theorem stdComplexAddChar_eq_one_iff (p : ℕ) [Fact p.Prime] (x : _root_.ZMod p) :
    stdComplexAddChar p x = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ _root_.AddChar.map_zero_eq_one _⟩
  rw [stdComplexAddChar_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((x.val : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((x.val : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hval_c : (x.val : ℂ) = (k : ℂ) * (p : ℂ) := by
    have h1 := mul_right_cancel₀ h2pi hdiv
    exact (div_eq_iff hp_ne).mp h1
  have hval_z : (x.val : ℤ) = k * (p : ℤ) := by exact_mod_cast hval_c
  have hlt : (x.val : ℤ) < (p : ℤ) := by exact_mod_cast _root_.ZMod.val_lt x
  have hnn : (0 : ℤ) ≤ (x.val : ℤ) := Int.natCast_nonneg x.val
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hval_z
  exact (_root_.ZMod.val_eq_zero x).mp (Int.ofNat.inj hval_z)

/-- The standard complex additive character `PaperLib.ZMod.stdComplexAddChar p` on `ZMod p` is
nontrivial. -/
theorem stdComplexAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    stdComplexAddChar p ≠ 1 := by
  rw [_root_.AddChar.ne_one_iff]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨hp⟩
  exact ⟨1, by rw [Ne, stdComplexAddChar_eq_one_iff]; exact one_ne_zero⟩

/-- The standard complex additive character `PaperLib.ZMod.stdComplexAddChar p` on `ZMod p` is
primitive. -/
theorem isPrimitive_stdComplexAddChar (p : ℕ) [Fact p.Prime] :
    (stdComplexAddChar p).IsPrimitive :=
  _root_.AddChar.IsPrimitive.of_ne_one (stdComplexAddChar_ne_one p)

end ZMod

namespace AddChar

/-- For a prime `p`, a field `F` over `ZMod p`, and a multiplier `a : F`,
`PaperLib.AddChar.traceComplexAddChar p F a` is the complex additive character sending `t : F` to
`PaperLib.ZMod.stdComplexAddChar p (Algebra.trace (ZMod p) F (a * t))`. -/
noncomputable def traceComplexAddChar (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a : F) : _root_.AddChar F ℂ where
  toFun t := ZMod.stdComplexAddChar p (Algebra.trace (_root_.ZMod p) F (a * t))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, map_add, _root_.AddChar.map_add_eq_mul]

/-- Explicit unfolding of `PaperLib.AddChar.traceComplexAddChar` in terms of
`PaperLib.ZMod.stdComplexAddChar` and `Algebra.trace`. -/
lemma traceComplexAddChar_def (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a t : F) :
    traceComplexAddChar p F a t =
      ZMod.stdComplexAddChar p (Algebra.trace (_root_.ZMod p) F (a * t)) := by
  rfl

/-- Explicit exponential formula for `PaperLib.AddChar.traceComplexAddChar p F a t`. -/
@[grind =]
theorem traceComplexAddChar_apply (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a t : F) :
    traceComplexAddChar p F a t =
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((Algebra.trace (_root_.ZMod p) F (a * t)).val : ℂ) / (p : ℂ)) := by
  rfl

/-- At `a = 0`, `PaperLib.AddChar.traceComplexAddChar p F 0` is the trivial character `1`. -/
@[simp, grind =]
theorem traceComplexAddChar_zero (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] :
    traceComplexAddChar p F 0 = 1 := by
  ext t
  simp [traceComplexAddChar_def]

/-- Every value of `PaperLib.AddChar.traceComplexAddChar p F a` has complex norm `1`. -/
@[simp, grind =]
theorem norm_traceComplexAddChar_apply (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a t : F) :
    ‖traceComplexAddChar p F a t‖ = 1 :=
  ZMod.norm_stdComplexAddChar_apply p _

/-- Complex conjugation sends `traceComplexAddChar p F a t` to `traceComplexAddChar p F a (-t)`. -/
@[grind =]
theorem star_traceComplexAddChar_apply (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a t : F) :
    star (traceComplexAddChar p F a t) = traceComplexAddChar p F a (-t) := by
  have hnorm : ‖traceComplexAddChar p F a t‖ = 1 := norm_traceComplexAddChar_apply p F a t
  rw [RCLike.star_def, ← Complex.inv_eq_conj hnorm, ← _root_.AddChar.map_neg_eq_inv]

/-- Linearity of `traceComplexAddChar` in the multiplier:
`traceComplexAddChar p F (a + b) = traceComplexAddChar p F a * traceComplexAddChar p F b`. -/
theorem traceComplexAddChar_add (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a b : F) :
    traceComplexAddChar p F (a + b) =
      traceComplexAddChar p F a * traceComplexAddChar p F b := by
  ext t
  rw [mul_apply, traceComplexAddChar_def, traceComplexAddChar_def,
    traceComplexAddChar_def, add_mul, map_add, _root_.AddChar.map_add_eq_mul]

/-- Symmetry of the trace pairing:
`traceComplexAddChar p F a t = traceComplexAddChar p F 1 (a * t)`. -/
theorem traceComplexAddChar_mul_eq (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra (_root_.ZMod p) F] (a t : F) :
    traceComplexAddChar p F a t = traceComplexAddChar p F 1 (a * t) := by
  rw [traceComplexAddChar_def, traceComplexAddChar_def, one_mul]

/-- Over a finite field `F` of characteristic `p`, `traceComplexAddChar p F a = 1` if and only if
`a = 0`. -/
@[simp, grind =]
theorem traceComplexAddChar_eq_one_iff (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Finite F] [Algebra (_root_.ZMod p) F] (a : F) :
    traceComplexAddChar p F a = 1 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha ▸ traceComplexAddChar_zero p F⟩
  have htr := (traceForm_nondegenerate (_root_.ZMod p) F).1 a
  simp_rw [Algebra.traceForm_apply] at htr
  refine htr fun t ↦ ?_
  have ht : traceComplexAddChar p F a t = 1 := DFunLike.congr_fun h t
  rwa [traceComplexAddChar_def, ZMod.stdComplexAddChar_eq_one_iff] at ht

/-- Over a finite field `F` of characteristic `p`, `traceComplexAddChar p F a ≠ 1` if and only if
`a ≠ 0`. -/
theorem traceComplexAddChar_ne_one_iff (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Finite F] [Algebra (_root_.ZMod p) F] (a : F) :
    traceComplexAddChar p F a ≠ 1 ↔ a ≠ 0 :=
  (traceComplexAddChar_eq_one_iff p F a).not

/-- Complete orthogonality for nonzero trace additive characters: for `a ≠ 0` in a finite field `F`
over `ZMod p`, `∑ t : F, traceComplexAddChar p F a t = 0`. -/
theorem sum_traceComplexAddChar_eq_zero (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (_root_.ZMod p) F] {a : F} (ha : a ≠ 0) :
    ∑ t : F, traceComplexAddChar p F a t = 0 :=
  _root_.AddChar.sum_eq_zero_of_ne_one ((traceComplexAddChar_ne_one_iff p F a).mpr ha)

/-- Over a finite field `F`, summing any nontrivial complex additive character `ψ ≠ 1` over the
full multiplicative subgroup `(⊤ : Subgroup Fˣ).unitsFinset` yields `-1`. -/
theorem sum_unitsFinset_top_eq_neg_one {F : Type*} [Field F] [Finite F]
    {ψ : _root_.AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x ∈ (⊤ : _root_.Subgroup Fˣ).unitsFinset, ψ x = -1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [_root_.Subgroup.unitsFinset_top]
  have hfull : ∑ x : F, ψ x = 0 := _root_.AddChar.sum_eq_zero_of_ne_one hψ
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F) ψ (Finset.mem_univ (0 : F))
  rw [_root_.AddChar.map_zero_eq_one, hfull] at hsplit
  linear_combination hsplit

/-- Parseval second-moment identity for any finite subset `G : Finset F` of a finite field `F` over
`ZMod p`:
`∑ a : F, ‖∑ x ∈ G, traceComplexAddChar p F a x‖ ^ 2 = (Fintype.card F : ℝ) * (#G : ℝ)`. -/
theorem sum_norm_sum_traceComplexAddChar_sq (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (_root_.ZMod p) F] (G : Finset F) :
    ∑ a : F, ‖∑ x ∈ G, traceComplexAddChar p F a x‖ ^ 2 =
      (Fintype.card F : ℝ) * (#G : ℝ) := by
  classical
  have hprim : (traceComplexAddChar p F 1).IsPrimitive :=
    _root_.AddChar.IsPrimitive.of_ne_one ((traceComplexAddChar_ne_one_iff p F 1).mpr one_ne_zero)
  have hsq : ∀ a : F,
      (‖∑ x ∈ G, traceComplexAddChar p F a x‖ : ℂ) ^ 2 =
        ∑ q ∈ G ×ˢ G, traceComplexAddChar p F 1 (a * (q.1 - q.2)) := by
    intro a
    have hconj :
        star (∑ x ∈ G, traceComplexAddChar p F a x) =
          ∑ y ∈ G, traceComplexAddChar p F a (-y) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun y _ ↦ star_traceComplexAddChar_apply p F a y
    calc (‖∑ x ∈ G, traceComplexAddChar p F a x‖ : ℂ) ^ 2
        = ((‖∑ x ∈ G, traceComplexAddChar p F a x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (Complex.normSq (∑ x ∈ G, traceComplexAddChar p F a x) : ℂ) := by
          rw [Complex.normSq_eq_norm_sq]
      _ = (∑ x ∈ G, traceComplexAddChar p F a x) *
            star (∑ x ∈ G, traceComplexAddChar p F a x) := (Complex.mul_conj _).symm
      _ = (∑ x ∈ G, traceComplexAddChar p F a x) *
            ∑ y ∈ G, traceComplexAddChar p F a (-y) := by rw [hconj]
      _ = ∑ q ∈ G ×ˢ G, traceComplexAddChar p F 1 (a * (q.1 - q.2)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← _root_.AddChar.map_add_eq_mul, ← sub_eq_add_neg, traceComplexAddChar_mul_eq]
  have hsum_c :
      ((∑ a : F, ‖∑ x ∈ G, traceComplexAddChar p F a x‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card F : ℝ) * (#G : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl fun a _ ↦ hsq a, Finset.sum_comm]
    have hinner : ∀ q ∈ G ×ˢ G,
        ∑ a : F, traceComplexAddChar p F 1 (a * (q.1 - q.2)) =
          if q.1 = q.2 then (Fintype.card F : ℂ) else 0 := by
      intro q _
      have hms := _root_.AddChar.sum_mulShift (q.1 - q.2) hprim
      rw [hms, sub_eq_zero]
      split_ifs <;> simp
    have hdiag : #{q ∈ G ×ˢ G | q.1 = q.2} = #G := by
      refine Finset.card_bij (fun q _ ↦ q.1)
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      exact Prod.ext heq (((Finset.mem_filter.mp hq₁).2).symm.trans (heq.trans
        (Finset.mem_filter.mp hq₂).2))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, hdiag, nsmul_eq_mul,
      mul_comm]
  exact Complex.ofReal_injective hsum_c

/-- Parseval second-moment identity for any multiplicative subgroup `H ≤ Fˣ` of a finite field `F`
over `ZMod p`:
`∑ a : F, ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 = |F| * #H.unitsFinset`. -/
theorem sum_norm_sum_unitsFinset_traceComplexAddChar_sq (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (_root_.ZMod p) F] (H : _root_.Subgroup Fˣ) :
    ∑ a : F, ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 =
      (Fintype.card F : ℝ) * (#H.unitsFinset : ℝ) :=
  sum_norm_sum_traceComplexAddChar_sq p H.unitsFinset

/-- Punctured Parseval second-moment identity over `Finset.univ.erase 0` for any subgroup `H ≤ Fˣ`
of a finite field `F` over `ZMod p`:
`∑ a ∈ univ.erase 0, ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 =
#H.unitsFinset * (|F| - #H.unitsFinset)`. -/
theorem sum_erase_zero_norm_sum_unitsFinset_traceComplexAddChar_sq (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (_root_.ZMod p) F]
    (H : _root_.Subgroup Fˣ) :
    ∑ a ∈ Finset.univ.erase (0 : F),
        ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 =
      (#H.unitsFinset : ℝ) * ((Fintype.card F : ℝ) - (#H.unitsFinset : ℝ)) := by
  have hfull := sum_norm_sum_unitsFinset_traceComplexAddChar_sq p H
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun a : F ↦ ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2)
    (Finset.mem_univ (0 : F))
  have hzero : ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F 0 x‖ ^ 2 =
      (#H.unitsFinset : ℝ) ^ 2 := by
    simp [traceComplexAddChar_zero]
  rw [hzero, hfull] at hsplit
  linear_combination hsplit

/-- Punctured Parseval pigeonhole lower bound: for any multiplicative subgroup `H ≤ Fˣ` of a finite
field `F` over `ZMod p`, there exists `a : F` with `a ≠ 0` such that
`(#H.unitsFinset : ℝ) * (|F| - #H.unitsFinset) / (|F| - 1) ≤
‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2`. -/
theorem exists_ne_zero_le_norm_sum_unitsFinset_traceComplexAddChar_sq (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (_root_.ZMod p) F] (H : _root_.Subgroup Fˣ) :
    ∃ a : F, a ≠ 0 ∧
      (#H.unitsFinset : ℝ) * ((Fintype.card F : ℝ) - (#H.unitsFinset : ℝ)) /
          ((Fintype.card F : ℝ) - 1) ≤
        ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 := by
  classical
  set s : Finset F := Finset.univ.erase 0
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩⟩
  have hcard_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard_sub_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hcard_gt
    linarith
  have hs_card : (#s : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
      Nat.cast_sub hcard_gt.le, Nat.cast_one]
  set c : ℝ :=
    (#H.unitsFinset : ℝ) * ((Fintype.card F : ℝ) - (#H.unitsFinset : ℝ)) /
      ((Fintype.card F : ℝ) - 1)
  have hsum_eq :
      ∑ _ ∈ s, c = ∑ a ∈ s, ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hs_card,
      sum_erase_zero_norm_sum_unitsFinset_traceComplexAddChar_sq p H]
    exact mul_div_cancel₀ _ hcard_sub_pos.ne'
  obtain ⟨a, ha_mem, ha_le⟩ := Finset.exists_le_of_sum_le hs_ne hsum_eq.le
  exact ⟨a, (Finset.mem_erase.mp ha_mem).1, ha_le⟩

end AddChar

namespace Subgroup

section SubfieldInter

variable {F : Type*} [Field F] [Finite F]

/-- Given a subgroup `H ≤ Fˣ` of a finite field `F` and a subfield `S : Subfield F`,
`PaperLib.Subgroup.subfieldInterFinset H S` is the finite subset `{x ∈ H.unitsFinset | x ∈ S}` of
elements of `H.unitsFinset` belonging to `S`. -/
noncomputable def subfieldInterFinset (H : _root_.Subgroup Fˣ) (S : Subfield F) : Finset F :=
  let _ := Classical.propDecidable
  H.unitsFinset.filter (· ∈ S)

/-- Explicit unfolding of `PaperLib.Subgroup.subfieldInterFinset` as
`H.unitsFinset.filter (· ∈ S)`. -/
lemma subfieldInterFinset_def (H : _root_.Subgroup Fˣ) (S : Subfield F) [DecidablePred (· ∈ S)] :
    subfieldInterFinset H S = H.unitsFinset.filter (· ∈ S) := by
  ext x
  simp [subfieldInterFinset]

/-- Membership in `subfieldInterFinset H S` is equivalent to belonging to both `H.unitsFinset` and
`S`. -/
@[simp, grind =]
lemma mem_subfieldInterFinset_iff (H : _root_.Subgroup Fˣ) (S : Subfield F) {x : F} :
    x ∈ subfieldInterFinset H S ↔ x ∈ H.unitsFinset ∧ x ∈ S := by
  simp [subfieldInterFinset]

/-- The multiplicative identity `1 : F` belongs to `subfieldInterFinset H S` for every `H ≤ Fˣ`
and `S : Subfield F`. -/
lemma one_mem_subfieldInterFinset (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    (1 : F) ∈ subfieldInterFinset H S :=
  (mem_subfieldInterFinset_iff H S).mpr ⟨H.one_mem_unitsFinset, S.one_mem⟩

/-- `subfieldInterFinset H S` is nonempty for every `H ≤ Fˣ` and `S : Subfield F`. -/
lemma subfieldInterFinset_nonempty (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    (subfieldInterFinset H S).Nonempty :=
  ⟨1, one_mem_subfieldInterFinset H S⟩

/-- `subfieldInterFinset H S` has positive cardinality for every `H ≤ Fˣ` and
`S : Subfield F`. -/
lemma card_subfieldInterFinset_pos (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    0 < #(subfieldInterFinset H S) :=
  (subfieldInterFinset_nonempty H S).card_pos

/-- `#(subfieldInterFinset H S) ≤ #H.unitsFinset` for every `H ≤ Fˣ` and `S : Subfield F`. -/
lemma card_subfieldInterFinset_le (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    #(subfieldInterFinset H S) ≤ #H.unitsFinset := by
  classical
  rw [subfieldInterFinset_def H S]
  exact Finset.card_filter_le _ _

/-- The cardinality `#(subfieldInterFinset H S)` equals the cardinality of the preimage subgroup
`H.comap (Units.map S.subtype.toMonoidHom) ≤ Sˣ`. -/
theorem card_subfieldInterFinset_eq_natCard_comap (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    #(subfieldInterFinset H S) = Nat.card ↥(H.comap (Units.map S.subtype.toMonoidHom)) := by
  let φ : Sˣ →* Fˣ := Units.map S.subtype.toMonoidHom
  let e : ↥(H.comap φ) ≃ ↥(subfieldInterFinset H S) :=
    { toFun := fun u ↦ ⟨((u.1 : S) : F), (mem_subfieldInterFinset_iff H S).mpr
        ⟨(H.coe_mem_unitsFinset_iff (φ u.1)).mpr u.2, (u.1 : S).2⟩⟩
      invFun := fun x ↦
        let hx := (mem_subfieldInterFinset_iff H S).mp x.2
        have hx0 : x.1 ≠ 0 := fun h0 ↦ H.zero_notMem_unitsFinset (h0 ▸ hx.1)
        have hs0 : (⟨x.1, hx.2⟩ : S) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
        ⟨Units.mk0 ⟨x.1, hx.2⟩ hs0, by
          obtain ⟨v, hv, hvx⟩ := (H.mem_unitsFinset_iff).mp hx.1
          have hφv : φ (Units.mk0 ⟨x.1, hx.2⟩ hs0) = v := Units.ext hvx.symm
          change φ (Units.mk0 ⟨x.1, hx.2⟩ hs0) ∈ H
          rw [hφv]
          exact hv⟩
      left_inv := fun u ↦ by
        ext1
        exact Units.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e.symm

/-- `#(subfieldInterFinset H S)` divides `#H.unitsFinset` for every `H ≤ Fˣ` and
`S : Subfield F`. -/
theorem card_subfieldInterFinset_dvd_card_unitsFinset (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    #(subfieldInterFinset H S) ∣ #H.unitsFinset := by
  let φ : Sˣ →* Fˣ := Units.map S.subtype.toMonoidHom
  have hφ_inj : Function.Injective φ := Units.map_injective S.subtype_injective
  let ψ : ↥(H.comap φ) →* H :=
    { toFun := fun u ↦ ⟨φ u.1, u.2⟩
      map_one' := Subtype.ext φ.map_one
      map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x.1 y.1) }
  have hψ_inj : Function.Injective ψ := fun x y h ↦
    Subtype.ext (hφ_inj (congrArg Subtype.val h))
  rw [card_subfieldInterFinset_eq_natCard_comap H S, H.card_unitsFinset,
    Nat.card_congr (Equiv.ofInjective ψ hψ_inj)]
  exact _root_.Subgroup.card_subgroup_dvd_card ψ.range

/-- `#(subfieldInterFinset H S)` divides `Nat.card S - 1` for every `H ≤ Fˣ` and
`S : Subfield F`. -/
theorem card_subfieldInterFinset_dvd_natCard_sub_one (H : _root_.Subgroup Fˣ) (S : Subfield F) :
    #(subfieldInterFinset H S) ∣ Nat.card S - 1 := by
  rw [card_subfieldInterFinset_eq_natCard_comap H S, ← Nat.card_units]
  exact _root_.Subgroup.card_subgroup_dvd_card (H.comap (Units.map S.subtype.toMonoidHom))

/-- Lagrange index-`2` bound: if `H.unitsFinset` is not contained in `S`, then
`2 * #(subfieldInterFinset H S) ≤ #H.unitsFinset`. -/
theorem two_mul_card_subfieldInterFinset_le_of_not_subset (H : _root_.Subgroup Fˣ) {S : Subfield F}
    (hS : ¬ ((H.unitsFinset : Set F) ⊆ (S : Set F))) :
    2 * #(subfieldInterFinset H S) ≤ #H.unitsFinset := by
  obtain ⟨k, hk⟩ := card_subfieldInterFinset_dvd_card_unitsFinset H S
  have hpos : 0 < #H.unitsFinset := H.card_unitsFinset_pos
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    classical
    have hsub : subfieldInterFinset H S ⊆ H.unitsFinset := by
      rw [subfieldInterFinset_def H S]
      exact Finset.filter_subset _ _
    have heq : subfieldInterFinset H S = H.unitsFinset :=
      Finset.eq_of_subset_of_card_le hsub hk.le
    refine hS fun x hx ↦ ?_
    have hx' : x ∈ subfieldInterFinset H S := heq ▸ hx
    exact ((mem_subfieldInterFinset_iff H S).mp hx').2
  have hk2 : 2 ≤ k := by omega
  calc 2 * #(subfieldInterFinset H S)
      ≤ k * #(subfieldInterFinset H S) := Nat.mul_le_mul_right _ hk2
    _ = #H.unitsFinset := by rw [mul_comm, ← hk]

/-- If the `ZMod p`-linear span of `H.unitsFinset` equals `⊤`, then `H.unitsFinset` is not
contained in any proper subfield `S ≠ ⊤` of `F`. -/
theorem not_unitsFinset_subset_of_span_eq_top (p : ℕ) [Algebra (_root_.ZMod p) F]
    (H : _root_.Subgroup Fˣ)
    (hspan : Submodule.span (_root_.ZMod p) (H.unitsFinset : Set F) = ⊤)
    {S : Subfield F} (hS : S ≠ ⊤) :
    ¬ ((H.unitsFinset : Set F) ⊆ (S : Set F)) := by
  intro hsub
  let M : Submodule (_root_.ZMod p) F :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun c x hx ↦ by
        rw [Algebra.smul_def]
        have hc : algebraMap (_root_.ZMod p) F c ∈ S := by
          obtain ⟨z, rfl⟩ := _root_.ZMod.intCast_surjective c
          rw [map_intCast]
          exact S.intCast_mem z
        exact S.mul_mem hc hx }
  have hle : Submodule.span (_root_.ZMod p) (H.unitsFinset : Set F) ≤ M :=
    Submodule.span_le.mpr hsub
  rw [hspan, top_le_iff] at hle
  refine hS ?_
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ show x ∈ M from hle ▸ trivial⟩

/-- Lagrange index-`2` bound for `ZMod p`-spanning subgroups: if
`Submodule.span (ZMod p) (H.unitsFinset : Set F) = ⊤`, then
`2 * #(subfieldInterFinset H S) ≤ #H.unitsFinset` for every proper subfield `S ≠ ⊤`. -/
theorem two_mul_card_subfieldInterFinset_le_of_span_eq_top (p : ℕ) [Algebra (_root_.ZMod p) F]
    (H : _root_.Subgroup Fˣ)
    (hspan : Submodule.span (_root_.ZMod p) (H.unitsFinset : Set F) = ⊤)
    {S : Subfield F} (hS : S ≠ ⊤) :
    2 * #(subfieldInterFinset H S) ≤ #H.unitsFinset :=
  two_mul_card_subfieldInterFinset_le_of_not_subset H
    (not_unitsFinset_subset_of_span_eq_top p H hspan hS)

/-- For any subgroup `H ≤ Fˣ` with `2 ≤ #H.unitsFinset`, the subfield-avoidance exponent
`Real.log 2 / Real.log (#H.unitsFinset : ℝ)` is strictly positive. -/
lemma div_log_unitsFinset_pos {H : _root_.Subgroup Fˣ} (hH : 2 ≤ #H.unitsFinset) :
    0 < Real.log 2 / Real.log (#H.unitsFinset : ℝ) := by
  have hH_gt : (1 : ℝ) < (#H.unitsFinset : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le one_lt_two hH)
  exact div_pos (Real.log_pos one_lt_two) (Real.log_pos hH_gt)

/-- For any subgroup `H ≤ Fˣ` with `2 ≤ #H.unitsFinset`, the subfield-avoidance exponent
`Real.log 2 / Real.log (#H.unitsFinset : ℝ)` is at most `1`. -/
lemma div_log_unitsFinset_le_one {H : _root_.Subgroup Fˣ} (hH : 2 ≤ #H.unitsFinset) :
    Real.log 2 / Real.log (#H.unitsFinset : ℝ) ≤ 1 := by
  have hH_ge : (2 : ℝ) ≤ (#H.unitsFinset : ℝ) := by exact_mod_cast hH
  have hH_gt : (1 : ℝ) < (#H.unitsFinset : ℝ) := lt_of_lt_of_le one_lt_two hH_ge
  exact (div_le_one (Real.log_pos hH_gt)).mpr (Real.log_le_log zero_lt_two hH_ge)

/-- Quantitative subfield-avoidance exponent bound: if `2 ≤ #H.unitsFinset` and `H.unitsFinset` is
not contained in any proper subfield `S ≠ ⊤` of `F`, then
`η := Real.log 2 / Real.log (#H.unitsFinset : ℝ)` satisfies `0 < η`, `η ≤ 1`, and
`(#(subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - η)` for every `S ≠ ⊤`. -/
theorem card_subfieldInterFinset_le_rpow_of_forall_not_subset {H : _root_.Subgroup Fˣ}
    (hH : 2 ≤ #H.unitsFinset)
    (hnot : ∀ S : Subfield F, S ≠ ⊤ → ¬ ((H.unitsFinset : Set F) ⊆ (S : Set F))) :
    let η : ℝ := Real.log 2 / Real.log (#H.unitsFinset : ℝ)
    0 < η ∧ η ≤ 1 ∧
      ∀ S : Subfield F, S ≠ ⊤ →
        (#(subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - η) := by
  dsimp only
  refine ⟨div_log_unitsFinset_pos hH, div_log_unitsFinset_le_one hH, fun S hS ↦ ?_⟩
  have hM_ge : (2 : ℝ) ≤ (#H.unitsFinset : ℝ) := Nat.ofNat_le_cast.mpr hH
  have h2le : 2 * (#(subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) := by
    exact_mod_cast two_mul_card_subfieldInterFinset_le_of_not_subset H (hnot S hS)
  set M : ℝ := (#H.unitsFinset : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_two hM_ge
  have hlogM_ne : Real.log M ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two hM_ge)).ne'
  have hrpow : M ^ (1 - Real.log 2 / Real.log M) = M / 2 := by
    rw [Real.rpow_def_of_pos hM_pos]
    have hexp : Real.log M * (1 - Real.log 2 / Real.log M) = Real.log (M / 2) := by
      rw [Real.log_div hM_pos.ne' two_ne_zero]
      field_simp [hlogM_ne]
    rw [hexp, Real.exp_log (div_pos hM_pos zero_lt_two)]
  rw [hrpow]
  linarith

/-- Quantitative subfield-avoidance exponent bound for `ZMod p`-spanning subgroups: if
`2 ≤ #H.unitsFinset` and `Submodule.span (ZMod p) (H.unitsFinset : Set F) = ⊤`, then
`η := Real.log 2 / Real.log (#H.unitsFinset : ℝ)` satisfies `0 < η`, `η ≤ 1`, and
`(#(subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - η)` for every `S ≠ ⊤`. -/
theorem card_subfieldInterFinset_le_rpow_of_span_eq_top (p : ℕ) [Algebra (_root_.ZMod p) F]
    {H : _root_.Subgroup Fˣ} (hH : 2 ≤ #H.unitsFinset)
    (hspan : Submodule.span (_root_.ZMod p) (H.unitsFinset : Set F) = ⊤) :
    let η : ℝ := Real.log 2 / Real.log (#H.unitsFinset : ℝ)
    0 < η ∧ η ≤ 1 ∧
      ∀ S : Subfield F, S ≠ ⊤ →
        (#(subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - η) :=
  card_subfieldInterFinset_le_rpow_of_forall_not_subset hH fun _ hS ↦
    not_unitsFinset_subset_of_span_eq_top p H hspan hS

end SubfieldInter

end Subgroup

end PaperLib
