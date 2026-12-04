module

public import PaperLib.RingTheory.WittVector.GaloisRing.Categoricity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.Complex

import PaperLib.RingTheory.WittVector.StrictRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Additive and Multiplicative Characters and Gauss Sums over Galois Rings

This module develops the character theory and Gauss sum modulus evaluations for truncated Witt
rings `TruncatedWittVector p n k` over a finite field `k` of characteristic `p`, and in particular
for canonical Galois rings `PaperLib.GaloisRing p n s = W_n(GF(p ^ s))`.

## Main declarations

* `PaperLib.TruncatedWittVector.canonicalAddChar`,
  `PaperLib.TruncatedWittVector.canonicalAddChar_apply_exp`,
  `PaperLib.TruncatedWittVector.canonicalAddChar_isPrimitive`,
  `PaperLib.TruncatedWittVector.addEquivAddChar`,
  `PaperLib.TruncatedWittVector.sum_mulShift_canonicalAddChar`,
  `PaperLib.TruncatedWittVector.canonicalAddChar_mulShift_pow_p`: canonical additive character
  `ψ₁(x) = exp(2πi Tr(x) / p ^ n)`, primitivity, Pontryagin self-duality
  `W_n(k) ≃+ Additive (AddChar (W_n(k)) ℂ)`, orthogonality, and compatibility with Witt truncation.
* `PaperLib.TruncatedWittVector.IsTrivialOnPrincipalUnit`,
  `PaperLib.TruncatedWittVector.IsExactTrivialLevel`,
  `PaperLib.TruncatedWittVector.IsPrimitiveMulChar`,
  `PaperLib.TruncatedWittVector.existsUnique_isExactTrivialLevel`: principal-unit triviality
  filtration, exact `t`-triviality level `t ∈ {0, ..., n}`, and primitive multiplicative characters.
* `PaperLib.TruncatedWittVector.inflateMulChar`, `PaperLib.TruncatedWittVector.deflateMulChar`,
  `PaperLib.TruncatedWittVector.topPrincipalUnitHom`,
  `PaperLib.TruncatedWittVector.topPrincipalExtension`,
  `PaperLib.TruncatedWittVector.mulCharEquivProdTop`: inflation, deflation, and top-layer
  decomposition `MulChar (W_n(k)) ℂ ≃ MulChar (W_{n-1}(k)) ℂ × k` (`2 ≤ n`).
* `PaperLib.TruncatedWittVector.gaussSum_one_mulShift`,
  `PaperLib.TruncatedWittVector.norm_gaussSum_of_primitive`,
  `PaperLib.TruncatedWittVector.gaussSum_mulShift_pow_p_of_not_trivial`,
  `PaperLib.TruncatedWittVector.gaussSum_mulShift_pow_p_of_trivial`,
  `PaperLib.TruncatedWittVector.norm_gaussSum_mulShift_pow_p_mul_unit`: complete evaluation of
  Galois-ring Gauss sum moduli `‖G(χ, ψ_a)‖` for all multiplicative characters `χ` and `a ∈ W_n(k)`.
-/

public section

namespace PaperLib.TruncatedWittVector

open _root_.TruncatedWittVector

/-! ### 1. Canonical Additive Character and Pontryagin Self-Duality -/

section AdditiveCharacters

variable {p n : ℕ} [hp : Fact p.Prime] {k : Type*}

variable (p n) in
private theorem pow_char_pow_eq_one :
    (Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ))) ^ (p ^ n) = 1 :=
  (Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero n hp.out.ne_zero)).pow_eq_one

private theorem galoisTrace_congr_fintype [Field k] [CharP k p] (inst1 inst2 : Fintype k)
    (x : TruncatedWittVector p n k) :
    @galoisTrace p n hp k _ inst1 _ x = @galoisTrace p n hp k _ inst2 _ x := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  apply primeWittHom_injective p n k
  rw [@primeWittHom_galoisTrace p n hp k _ inst1 _ _ x,
    @primeWittHom_galoisTrace p n hp k _ inst2 _ _ x]

variable (p n k) in
/-- The canonical complex additive character `ψ₁(x) = exp(2πi Tr(x) / p ^ n)` on
`TruncatedWittVector p n k` over a finite field `k` of characteristic `p`. -/
noncomputable def canonicalAddChar [Field k] [Finite k] [CharP k p] :
    AddChar (TruncatedWittVector p n k) ℂ :=
  let _ : Fintype k := Fintype.ofFinite k
  (AddChar.zmodChar (p ^ n) (pow_char_pow_eq_one p n)).compAddMonoidHom
    (galoisTrace (p := p) (n := n) (k := k))

/-- Evaluation of `PaperLib.TruncatedWittVector.canonicalAddChar` via `exp(2πi / p ^ n)`. -/
theorem canonicalAddChar_apply [Field k] [Fintype k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    canonicalAddChar p n k x =
      Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ)) ^ (galoisTrace x).val := by
  dsimp only [canonicalAddChar]
  rw [AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply,
    galoisTrace_congr_fintype (Fintype.ofFinite k) ‹Fintype k› x]

/-- Evaluation of `PaperLib.TruncatedWittVector.canonicalAddChar` as a complex exponential. -/
theorem canonicalAddChar_apply_exp [Field k] [Fintype k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    canonicalAddChar p n k x =
      Complex.exp (2 * Real.pi * Complex.I * ((galoisTrace x).val : ℂ) / (p ^ n : ℕ)) := by
  rw [canonicalAddChar_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Every value of `PaperLib.TruncatedWittVector.canonicalAddChar` has complex norm `1`. -/
@[simp, grind =] theorem norm_canonicalAddChar [Field k] [Finite k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    ‖canonicalAddChar p n k x‖ = 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [canonicalAddChar_apply_exp]
  have harg : (2 * Real.pi * Complex.I * ((galoisTrace x).val : ℂ) / (p ^ n : ℕ)) =
      ((2 * Real.pi * ((galoisTrace x).val : ℝ) / (p ^ n : ℕ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem exists_pow_p_mul_unit_of_ne_zero [Field k] [CharP k p] [PerfectRing k p]
    {a : TruncatedWittVector p n k} (ha : a ≠ 0) :
    ∃ m : ℕ, m < n ∧ ∃ u : (TruncatedWittVector p n k)ˣ,
      a = (p : TruncatedWittVector p n k) ^ m * u := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < n, teichmullerDigit a ⟨i, hi⟩ ≠ 0 := by
    by_contra! hall
    apply ha
    rw [← teichmullerExpand_teichmullerDigit a, teichmullerExpand_def]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i.1 i.2, teichmuller_zero, zero_mul]
  let m := Nat.find hex
  have hm_lt : m < n := (Nat.find_spec hex).1
  have hm_ne : teichmullerDigit a ⟨m, hm_lt⟩ ≠ 0 := (Nat.find_spec hex).2
  have hlt_zero : ∀ i : Fin n, i.1 < m → teichmullerDigit a i = 0 := fun i hi ↦
    not_not.mp fun hne ↦ Nat.find_min hex hi ⟨lt_trans hi hm_lt, hne⟩
  have : NeZero n := ⟨by omega⟩
  let uVal : TruncatedWittVector p n k :=
    ∑ r : Fin (n - m),
      teichmuller (teichmullerDigit a ⟨m + r.1, by omega⟩) *
        (p : TruncatedWittVector p n k) ^ (r : ℕ)
  have hu_coeff : uVal.coeff 0 = teichmullerDigit a ⟨m, hm_lt⟩ := by
    dsimp only [uVal]
    rw [← constantCoeff_apply, map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [pow_zero, mul_one, add_zero, constantCoeff_apply, coeff_teichmuller_zero]
    · intro r _ hr
      have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr (Fin.ext h0)
      rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow (Nat.ne_of_gt hr_pos),
        mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hu_unit : IsUnit uVal :=
    isUnit_iff_isUnit_coeff_zero.mpr (hu_coeff ▸ Ne.isUnit hm_ne)
  refine ⟨m, hm_lt, hu_unit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  conv_lhs => rw [← teichmullerExpand_teichmullerDigit a, teichmullerExpand_def]
  let f : ℕ → TruncatedWittVector p n k := fun i ↦
    if hi : i < n then
      teichmuller (teichmullerDigit a ⟨i, hi⟩) * (p : TruncatedWittVector p n k) ^ i
    else 0
  let g : ℕ → TruncatedWittVector p n k := fun r ↦
    if hr : r < n - m then
      teichmuller (teichmullerDigit a ⟨m + r, by omega⟩) * (p : TruncatedWittVector p n k) ^ r
    else 0
  have hf_sum : (∑ i : Fin n,
      teichmuller (teichmullerDigit a i) * (p : TruncatedWittVector p n k) ^ (i : ℕ)) =
      ∑ i ∈ Finset.range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range f n]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; rw [dite_eq_left i.is_lt]
  have hg_sum : uVal = ∑ r ∈ Finset.range (n - m), g r := by
    dsimp only [uVal]
    rw [← Fin.sum_univ_eq_sum_range g (n - m)]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [g]; rw [dite_eq_left r.is_lt]
  rw [hf_sum, hg_sum, Finset.mul_sum,
    show Finset.range n = Finset.range (m + (n - m)) from congrArg Finset.range (by omega),
    Finset.sum_range_add]
  have hpre : (∑ i ∈ Finset.range m, f i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    dsimp only [f]
    rw [dite_eq_left (lt_trans hi hm_lt), hlt_zero ⟨i, lt_trans hi hm_lt⟩ hi,
      teichmuller_zero, zero_mul]
  rw [hpre, zero_add]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  dsimp only [f, g]
  rw [dite_eq_left (show m + r < n by omega), dite_eq_left hr, pow_add]
  ring

variable (p n k) in
/-- `PaperLib.TruncatedWittVector.canonicalAddChar p n k` is primitive: for every `a ≠ 0`,
`x ↦ ψ₁(a * x)` is nontrivial. -/
theorem canonicalAddChar_isPrimitive [Field k] [Finite k] [CharP k p] :
    (canonicalAddChar p n k).IsPrimitive := by
  let _ : Fintype k := Fintype.ofFinite k
  intro a ha hshift
  obtain ⟨m, hm_lt, u, rfl⟩ := exists_pow_p_mul_unit_of_ne_zero ha
  obtain ⟨z, hz⟩ := galoisTrace_surjective (p := p) (n := n) (k := k) 1
  let x : TruncatedWittVector p n k := (↑u⁻¹ : TruncatedWittVector p n k) * z
  have hval := DFunLike.congr_fun hshift x
  rw [AddChar.mulShift_apply, one_apply] at hval
  have hmul : (p : TruncatedWittVector p n k) ^ m * (u : TruncatedWittVector p n k) * x =
      primeWittHom p n k ((p : ZMod (p ^ n)) ^ m) * z := by
    dsimp only [x]
    rw [mul_assoc, ← mul_assoc (u : TruncatedWittVector p n k), ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul, map_pow, map_natCast]
  have htr :
      galoisTrace ((p : TruncatedWittVector p n k) ^ m * (u : TruncatedWittVector p n k) * x) =
        (p : ZMod (p ^ n)) ^ m := by
    rw [hmul, galoisTrace_primeWittHom_mul, hz, mul_one]
  have hprim_zmod :
      (AddChar.zmodChar (p ^ n) (pow_char_pow_eq_one p n)).IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root (p ^ n)
      (Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero n hp.out.ne_zero))
  have htr0 : (p : ZMod (p ^ n)) ^ m = 0 := by
    rw [← htr]
    exact (hprim_zmod.zmod_char_eq_one_iff (p ^ n) _).mp hval
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at htr0
  have hn_le : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp htr0
  omega

/-- The map `a ↦ (canonicalAddChar p n k).mulShift a` is injective. -/
theorem mulShift_canonicalAddChar_injective [Field k] [Finite k] [CharP k p] :
    Function.Injective (canonicalAddChar p n k).mulShift :=
  AddChar.to_mulShift_inj_of_isPrimitive (canonicalAddChar_isPrimitive p n k)

/-- **Pontryagin self-duality for Galois rings**: `a ↦ (canonicalAddChar p n k).mulShift a` is an
additive isomorphism `W_n(k) ≃+ Additive (AddChar (W_n(k)) ℂ)`. -/
noncomputable def addEquivAddChar [Field k] [Finite k] [CharP k p] :
    TruncatedWittVector p n k ≃+ Additive (AddChar (TruncatedWittVector p n k) ℂ) :=
  let _ : Fintype k := Fintype.ofFinite k
  let φ : TruncatedWittVector p n k →+ Additive (AddChar (TruncatedWittVector p n k) ℂ) :=
    { toFun := fun a ↦ Additive.ofMul ((canonicalAddChar p n k).mulShift a)
      map_zero' := Additive.toMul.injective (by ext x; simp)
      map_add' := fun a b ↦ Additive.toMul.injective
        (by ext x; simp [AddChar.mulShift_apply, add_mul, AddChar.map_add_eq_mul]) }
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ mulShift_canonicalAddChar_injective (Additive.ofMul.injective h), ?_⟩
    rw [← Fintype.card_congr (Additive.ofMul (α := AddChar (TruncatedWittVector p n k) ℂ))]
    exact AddChar.card_eq.symm
  AddEquiv.ofBijective φ hbij

@[simp, grind =] theorem addEquivAddChar_apply [Field k] [Finite k] [CharP k p]
    (a : TruncatedWittVector p n k) :
    (addEquivAddChar a).toMul = (canonicalAddChar p n k).mulShift a := by
  dsimp only [addEquivAddChar]
  rw [AddEquiv.ofBijective_apply]
  rfl

/-- Every complex additive character on `W_n(k)` is of the form `x ↦ ψ₁(a * x)`. -/
theorem mulShift_canonicalAddChar_surjective [Field k] [Finite k] [CharP k p] :
    Function.Surjective (canonicalAddChar p n k).mulShift := fun ψ ↦
  ⟨addEquivAddChar.symm (Additive.ofMul ψ), by
    have h := addEquivAddChar_apply (addEquivAddChar.symm (Additive.ofMul ψ))
    simpa using h.symm⟩

/-- **Additive character orthogonality**: the sum of `ψ_a(x) = ψ₁(a * x)` over `W_n(k)` equals
`(Fintype.card k) ^ n` when `a = 0` and `0` when `a ≠ 0`. -/
theorem sum_mulShift_canonicalAddChar [Field k] [Fintype k] [CharP k p]
    (a : TruncatedWittVector p n k) :
    ∑ x : TruncatedWittVector p n k, (canonicalAddChar p n k).mulShift a x =
      by classical exact if a = 0 then ((Fintype.card k) ^ n : ℂ) else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl, AddChar.mulShift_zero, AddChar.sum_eq_card_of_eq_one rfl,
      Fintype.card_eq_nat_card, natCard_eq, Nat.card_eq_fintype_card, Nat.cast_pow]
  · rw [ite_eq_right ha, AddChar.sum_eq_zero_of_ne_one (canonicalAddChar_isPrimitive p n k ha)]

/-- **Truncation compatibility of `canonicalAddChar`**: shifting `ψ₁` on `W_n(k)` by `p ^ (n - m)`
(`m ≤ n`) factors through `truncate hm : W_n(k) →+* W_m(k)` as the canonical additive character on
`W_m(k)`. -/
theorem canonicalAddChar_mulShift_pow_p [Field k] [Finite k] [CharP k p] {m : ℕ} (hm : m ≤ n)
    (x : TruncatedWittVector p n k) :
    (canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ (n - m)) x =
      canonicalAddChar p m k (truncate hm x) := by
  let _ : Fintype k := Fintype.ofFinite k
  have hpn_ne : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp.out.ne_zero
  have : NeZero (p ^ n) := ⟨hpn_ne⟩
  have : NeZero (p ^ m) := ⟨hpm_ne⟩
  rw [AddChar.mulShift_apply, canonicalAddChar_apply_exp, canonicalAddChar_apply_exp]
  have hprime : (p : TruncatedWittVector p n k) ^ (n - m) =
      primeWittHom p n k ((p : ZMod (p ^ n)) ^ (n - m)) := by
    rw [map_pow, map_natCast]
  rw [hprime, galoisTrace_primeWittHom_mul, ← galoisTrace_truncate hm x]
  let y : ZMod (p ^ n) := galoisTrace x
  have hcast_val : (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) y).val = y.val % p ^ m := by
    change (ZMod.cast y : ZMod (p ^ m)).val = y.val % p ^ m
    rw [← ZMod.natCast_val, ZMod.val_natCast]
  have hmul_val : ((p : ZMod (p ^ n)) ^ (n - m) * y).val = p ^ (n - m) * (y.val % p ^ m) := by
    let z : ℕ := y.val
    have heq : (p : ZMod (p ^ n)) ^ (n - m) * y = ((p ^ (n - m) * z : ℕ) : ZMod (p ^ n)) := by
      rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    have hmod : p ^ (n - m) * z % p ^ n = p ^ (n - m) * (z % p ^ m) := by
      have hpn : p ^ n = p ^ (n - m) * p ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
      conv_lhs => rw [hpn]
      exact Nat.mul_mod_mul_left _ _ _
    rw [heq, ZMod.val_natCast, hmod]
  rw [hmul_val, hcast_val]
  congr 1
  have hsplit_c : ((p ^ n : ℕ) : ℂ) = ((p ^ (n - m) : ℕ) : ℂ) * ((p ^ m : ℕ) : ℂ) := by
    exact_mod_cast (show p ^ n = p ^ (n - m) * p ^ m by rw [← pow_add, Nat.sub_add_cancel hm])
  have hnm_ne : ((p ^ (n - m) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero (n - m) hp.out.ne_zero)
  rw [Nat.cast_mul, hsplit_c]
  field_simp [hnm_ne]

end AdditiveCharacters

/-! ### 2. Multiplicative Character Filtration, `t`-Triviality, and Inflation/Deflation -/

section MultiplicativeCharacters

variable {p n : ℕ} [hp : Fact p.Prime] {k : Type*}

private theorem mem_ideal_pow_p_iff_coeff_zero [CommRing k] [CharP k p] [PerfectRing k p]
    {j : ℕ} (hj : j ≤ n) (x : TruncatedWittVector p n k) :
    x ∈ Ideal.span {(p : TruncatedWittVector p n k) ^ j} ↔
      ∀ i : Fin n, i.1 < j → x.coeff i = 0 := by
  have htrunc_out : WittVector.truncate n x.out = x := truncateFun_out x
  rw [Ideal.mem_span_singleton]
  refine ⟨?_, fun hzero ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i hi
    obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k y
    rw [← map_natCast (WittVector.truncate n), ← map_pow, ← map_mul, mul_comm,
      WittVector.coeff_truncate]
    exact WittVector.mul_pow_charP_coeff_zero w hi
  · have hx_lt : ∀ m < j, x.out.coeff m = 0 := fun m hm ↦ by
      rw [← WittVector.coeff_truncate x.out ⟨m, lt_of_lt_of_le hm hj⟩, htrunc_out]
      exact hzero ⟨m, lt_of_lt_of_le hm hj⟩ hm
    have hx_ver := WittVector.eq_iterate_verschiebung hx_lt
    obtain ⟨v, hv⟩ := (WittVector.frobenius_bijective p k).surjective.iterate j (x.out.shift j)
    rw [← hv, WittVector.iterate_verschiebung_iterate_frobenius] at hx_ver
    refine ⟨WittVector.truncate n v, ?_⟩
    have htr := congrArg (WittVector.truncate n) hx_ver
    rwa [htrunc_out, map_mul, map_pow, map_natCast, mul_comm] at htr

/-- For `j ≤ n`, `u ∈ principalUnitSubgroup p n k j` if and only if `u = 1 + p ^ j * y` for
some `y : TruncatedWittVector p n k`. -/
theorem mem_principalUnitSubgroup_iff_exists_add_pow_p [CommRing k] [CharP k p] [PerfectRing k p]
    {j : ℕ} (hjn : j ≤ n) (u : (TruncatedWittVector p n k)ˣ) :
    u ∈ principalUnitSubgroup p n k j ↔
      ∃ y : TruncatedWittVector p n k,
        (u : TruncatedWittVector p n k) = 1 + (p : TruncatedWittVector p n k) ^ j * y := by
  rw [mem_principalUnitSubgroup_iff_of_le hjn]
  have htr0 : truncate hjn (u : TruncatedWittVector p n k) = 1 ↔
      truncate hjn ((u : TruncatedWittVector p n k) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
  rw [htr0]
  have hcoeff : truncate hjn ((u : TruncatedWittVector p n k) - 1) = 0 ↔
      ∀ i : Fin n, i.1 < j → ((u : TruncatedWittVector p n k) - 1).coeff i = 0 := by
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ext fun i ↦ ?_⟩
    · have hc := congrArg (coeff ⟨i.1, hi⟩) h
      rwa [coeff_truncate, coeff_zero] at hc
    · rw [coeff_truncate, coeff_zero]
      exact h ⟨i.1, lt_of_lt_of_le i.2 hjn⟩ i.2
  rw [hcoeff, ← mem_ideal_pow_p_iff_coeff_zero hjn, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mp hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mpr hy⟩⟩

private theorem coeff_mul_p_succ [Field k] [CharP k p] (z : TruncatedWittVector p n k)
    (r : ℕ) (hr : r + 1 < n) :
    ((p : TruncatedWittVector p n k) * z).coeff ⟨r + 1, hr⟩ = (z.coeff ⟨r, by omega⟩) ^ p := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k z
  rw [← map_natCast (WittVector.truncate n), ← map_mul, mul_comm,
    ← WittVector.verschiebung_frobenius, WittVector.coeff_truncate,
    WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP,
    WittVector.coeff_truncate]

/-- Over a field `k` of characteristic `p`, `p * z = 0` in `W_n(k)` if and only if the first
`n - 1` Witt coordinates of `z` vanish. -/
theorem mul_p_eq_zero_iff [Field k] [CharP k p] (z : TruncatedWittVector p n k) :
    (p : TruncatedWittVector p n k) * z = 0 ↔
      ∀ i : Fin n, i.1 < n - 1 → z.coeff i = 0 := by
  have hpz_zero : ∀ (h0 : 0 < n), ((p : TruncatedWittVector p n k) * z).coeff ⟨0, h0⟩ = 0 := by
    intro h0
    obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k z
    rw [← map_natCast (WittVector.truncate n), ← map_mul, mul_comm,
      ← WittVector.verschiebung_frobenius, WittVector.coeff_truncate,
      WittVector.verschiebung_coeff_zero]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ext fun m ↦ ?_⟩
  · have hc := congrArg (coeff ⟨i.1 + 1, by omega⟩) h
    rw [coeff_mul_p_succ z i.1 (by omega), coeff_zero] at hc
    exact eq_zero_of_pow_eq_zero hc
  · rcases m with ⟨_ | r, hm⟩
    · rw [hpz_zero hm, coeff_zero]
    · rw [coeff_mul_p_succ z r hm, h ⟨r, by omega⟩ (Nat.lt_sub_iff_add_lt.mpr hm),
        zero_pow hp.out.ne_zero, coeff_zero]

/-- Over a field `k` of characteristic `p`, `p ^ j * z = 0` in `W_n(k)` (`j ≤ n`) if and only if
the first `n - j` Witt coordinates of `z` vanish. -/
theorem mul_pow_p_eq_zero_iff [Field k] [CharP k p] {j : ℕ} (hj : j ≤ n)
    (z : TruncatedWittVector p n k) :
    (p : TruncatedWittVector p n k) ^ j * z = 0 ↔
      ∀ i : Fin n, i.1 < n - j → z.coeff i = 0 := by
  induction j generalizing z with
  | zero =>
    rw [pow_zero, one_mul, Nat.sub_zero]
    exact ⟨fun h i _ ↦ by rw [h, coeff_zero], fun h ↦ ext fun i ↦ by rw [h i i.2, coeff_zero]⟩
  | succ j ih =>
    have hj_le : j ≤ n := by omega
    rw [pow_succ, mul_assoc, ih hj_le ((p : TruncatedWittVector p n k) * z)]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hc := h ⟨i.1 + 1, by omega⟩ (by dsimp only; omega)
      rw [coeff_mul_p_succ z i.1 (by omega)] at hc
      exact eq_zero_of_pow_eq_zero hc
    · rcases i with ⟨_ | r, hr⟩
      · obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k z
        rw [← map_natCast (WittVector.truncate n), ← map_mul, mul_comm,
          ← WittVector.verschiebung_frobenius, WittVector.coeff_truncate,
          WittVector.verschiebung_coeff_zero]
      · dsimp only at hi
        rw [coeff_mul_p_succ z r hr, h ⟨r, by omega⟩ (by dsimp only; omega),
          zero_pow hp.out.ne_zero]

private theorem pow_p_ne_zero [Field k] [CharP k p] {r : ℕ} (hr : r < n) :
    (p : TruncatedWittVector p n k) ^ r ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h0
  have h1 : (p : TruncatedWittVector p n k) ^ r * 1 = 0 := by rw [h0, zero_mul]
  have hc := (mul_pow_p_eq_zero_iff hr.le (1 : TruncatedWittVector p n k)).mp h1
    (0 : Fin n) (by simp; omega)
  rw [← constantCoeff_apply, map_one] at hc
  exact one_ne_zero hc

/-- For `j ≤ n` and `u : (TruncatedWittVector p n k)ˣ` over a perfect field `k` of characteristic
`p`, `u ∈ principalUnitSubgroup p n k (n - j)` if and only if `p ^ j * (u - 1) = 0`. -/
theorem mem_principalUnitSubgroup_sub_iff [Field k] [CharP k p] [PerfectRing k p] {j : ℕ}
    (hj : j ≤ n) (u : (TruncatedWittVector p n k)ˣ) :
    u ∈ principalUnitSubgroup p n k (n - j) ↔
      (p : TruncatedWittVector p n k) ^ j * ((u : TruncatedWittVector p n k) - 1) = 0 := by
  rw [mul_pow_p_eq_zero_iff hj, ← mem_ideal_pow_p_iff_coeff_zero (Nat.sub_le n j),
    Ideal.mem_span_singleton, mem_principalUnitSubgroup_iff_exists_add_pow_p (Nat.sub_le n j)]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mpr hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mp hy⟩⟩

/-- For `1 ≤ m ≤ n` and a field `k` of characteristic `p`, truncation `W_n(k) →+* W_m(k)` preserves
and reflects units. -/
theorem isUnit_truncate_iff [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (x : TruncatedWittVector p n k) :
    IsUnit (truncate hmn x) ↔ IsUnit x := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_isUnit_coeff_zero, coeff_truncate]
  rfl

/-- For `1 ≤ m ≤ n` and a field `k` of characteristic `p`, `Units.map (truncate hmn).toMonoidHom`
is surjective. -/
theorem unitsMap_truncate_surjective [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Function.Surjective (Units.map (truncate (p := p) (R := k) hmn).toMonoidHom) := by
  intro v
  obtain ⟨x, hx⟩ := truncate_surjective hmn v.1
  have hx_unit : IsUnit x := (isUnit_truncate_iff hm1 hmn x).mp (hx ▸ v.isUnit)
  exact ⟨hx_unit.unit, Units.ext (by simpa [Units.coe_map] using hx)⟩

/-- A multiplicative character `χ : MulChar (TruncatedWittVector p n k) ℂ` is **trivial on the
`j`-th principal unit subgroup** if `χ u = 1` for every `u ∈ principalUnitSubgroup p n k j`. -/
def IsTrivialOnPrincipalUnit [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ) (j : ℕ) :
    Prop :=
  ∀ u ∈ principalUnitSubgroup p n k j, χ u = 1

/-- Definitional unfolding of `PaperLib.TruncatedWittVector.IsTrivialOnPrincipalUnit`. -/
@[grind =] theorem isTrivialOnPrincipalUnit_iff [CommRing k]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} {j : ℕ} :
    IsTrivialOnPrincipalUnit χ j ↔ ∀ u ∈ principalUnitSubgroup p n k j, χ u = 1 :=
  Iff.rfl

/-- `IsTrivialOnPrincipalUnit χ 0` holds if and only if `χ = 1`. -/
theorem isTrivialOnPrincipalUnit_zero_iff [CommRing k]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} :
    IsTrivialOnPrincipalUnit χ 0 ↔ χ = 1 := by
  rw [isTrivialOnPrincipalUnit_iff, principalUnitSubgroup_zero]
  refine ⟨fun h ↦ MulChar.ext fun u ↦ ?_, fun h u _ ↦ ?_⟩
  · rw [MulChar.one_apply_coe]
    exact h u (Subgroup.mem_top u)
  · rw [h, MulChar.one_apply_coe]

/-- For `j ≥ n`, `IsTrivialOnPrincipalUnit χ j` holds automatically for every `χ`. -/
theorem isTrivialOnPrincipalUnit_of_ge [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ)
    {j : ℕ} (hj : n ≤ j) :
    IsTrivialOnPrincipalUnit χ j := by
  intro u hu
  rw [principalUnitSubgroup_of_ge hj, Subgroup.mem_bot] at hu
  rw [hu, Units.val_one, map_one]

/-- `IsTrivialOnPrincipalUnit χ` is monotone in the filtration level `j`. -/
theorem isTrivialOnPrincipalUnit_mono [CommRing k] {χ : MulChar (TruncatedWittVector p n k) ℂ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (h : IsTrivialOnPrincipalUnit χ j₁) :
    IsTrivialOnPrincipalUnit χ j₂ :=
  fun u hu ↦ h u (principalUnitSubgroup_antitone hle hu)

/-- A multiplicative character `χ : MulChar (TruncatedWittVector p n k) ℂ` is **`t`-trivial**
(`IsExactTrivialLevel χ t`) if `χ = 1` when `t = 0`, and `χ` is trivial on `U_t` (`1 + p ^ t R`)
but nontrivial on `U_{t - 1}` (`1 + p ^ (t - 1) R`) when `t ≥ 1`. -/
def IsExactTrivialLevel [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ) (t : ℕ) : Prop :=
  if t = 0 then χ = 1
  else IsTrivialOnPrincipalUnit χ t ∧ ¬ IsTrivialOnPrincipalUnit χ (t - 1)

/-- Definitional unfolding of `PaperLib.TruncatedWittVector.IsExactTrivialLevel`. -/
theorem isExactTrivialLevel_def [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ) (t : ℕ) :
    IsExactTrivialLevel χ t ↔
      if t = 0 then χ = 1
      else IsTrivialOnPrincipalUnit χ t ∧ ¬ IsTrivialOnPrincipalUnit χ (t - 1) :=
  Iff.rfl

/-- At `t = 0`, `IsExactTrivialLevel χ 0` holds if and only if `χ = 1`. -/
@[simp, grind =] theorem isExactTrivialLevel_zero_iff [CommRing k]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} :
    IsExactTrivialLevel χ 0 ↔ χ = 1 := by
  rw [isExactTrivialLevel_def, ite_eq_left rfl]

/-- For `t ≠ 0`, `IsExactTrivialLevel χ t` holds iff `χ` is trivial on `U_t` and nontrivial on
`U_{t - 1}`. -/
theorem isExactTrivialLevel_iff_of_ne_zero [CommRing k]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} {t : ℕ} (ht : t ≠ 0) :
    IsExactTrivialLevel χ t ↔
      IsTrivialOnPrincipalUnit χ t ∧ ¬ IsTrivialOnPrincipalUnit χ (t - 1) := by
  rw [isExactTrivialLevel_def, ite_eq_right ht]

/-- Every multiplicative character `χ : MulChar (TruncatedWittVector p n k) ℂ` has a unique exact
triviality level `t ≤ n`. -/
theorem existsUnique_isExactTrivialLevel [CommRing k]
    (χ : MulChar (TruncatedWittVector p n k) ℂ) :
    ∃! t : ℕ, t ≤ n ∧ IsExactTrivialLevel χ t := by
  classical
  have hex : ∃ j : ℕ, IsTrivialOnPrincipalUnit χ j := ⟨n, isTrivialOnPrincipalUnit_of_ge χ le_rfl⟩
  let t := Nat.find hex
  have ht_triv : IsTrivialOnPrincipalUnit χ t := Nat.find_spec hex
  have ht_le : t ≤ n := Nat.find_min' hex (isTrivialOnPrincipalUnit_of_ge χ le_rfl)
  refine ⟨t, ⟨ht_le, ?_⟩, ?_⟩
  · by_cases ht0 : t = 0
    · rw [ht0, isExactTrivialLevel_zero_iff]
      exact isTrivialOnPrincipalUnit_zero_iff.mp (ht0 ▸ ht_triv)
    · rw [isExactTrivialLevel_iff_of_ne_zero ht0]
      exact ⟨ht_triv, Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero ht0) zero_lt_one)⟩
  · rintro t' ⟨_, ht'⟩
    by_cases ht'0 : t' = 0
    · subst ht'0
      have hχ1 : χ = 1 := isExactTrivialLevel_zero_iff.mp ht'
      have h0 : IsTrivialOnPrincipalUnit χ 0 := isTrivialOnPrincipalUnit_zero_iff.mpr hχ1
      exact (Nat.le_zero.mp (Nat.find_min' hex h0)).symm
    · obtain ⟨ht'_triv, ht'_not⟩ := (isExactTrivialLevel_iff_of_ne_zero ht'0).mp ht'
      have hle1 : t ≤ t' := Nat.find_min' hex ht'_triv
      have hle2 : t' ≤ t := by
        by_contra! hlt
        exact ht'_not (isTrivialOnPrincipalUnit_mono (by omega) ht_triv)
      omega

/-- For `m ≤ n`, `IsTrivialOnPrincipalUnit χ m` holds if and only if the exact triviality level
`t` of `χ` satisfies `t ≤ m`. -/
theorem isTrivialOnPrincipalUnit_iff_le_of_isExactTrivialLevel [CommRing k]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} {t m : ℕ} (ht : IsExactTrivialLevel χ t) :
    IsTrivialOnPrincipalUnit χ m ↔ t ≤ m := by
  by_cases ht0 : t = 0
  · subst ht0
    have hχ1 : χ = 1 := isExactTrivialLevel_zero_iff.mp ht
    refine ⟨fun _ ↦ Nat.zero_le m, fun _ u _ ↦ ?_⟩
    rw [hχ1, MulChar.one_apply_coe]
  · obtain ⟨ht_triv, ht_not⟩ := (isExactTrivialLevel_iff_of_ne_zero ht0).mp ht
    refine ⟨fun hm ↦ ?_, fun hle ↦ isTrivialOnPrincipalUnit_mono hle ht_triv⟩
    by_contra! hlt
    exact ht_not (isTrivialOnPrincipalUnit_mono (by omega) hm)

/-- A multiplicative character `χ : MulChar (TruncatedWittVector p n k) ℂ` is **primitive** if it is
`n`-trivial (`IsExactTrivialLevel χ n`). -/
def IsPrimitiveMulChar [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ) : Prop :=
  IsExactTrivialLevel χ n

/-- Definitional unfolding of `PaperLib.TruncatedWittVector.IsPrimitiveMulChar`. -/
theorem isPrimitiveMulChar_def [CommRing k] (χ : MulChar (TruncatedWittVector p n k) ℂ) :
    IsPrimitiveMulChar χ ↔ IsExactTrivialLevel χ n :=
  Iff.rfl

/-- For `n ≠ 0`, `χ` is primitive if and only if `χ` is nontrivial on
`principalUnitSubgroup p n k (n - 1)`. -/
theorem isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred [CommRing k] [NeZero n]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} :
    IsPrimitiveMulChar χ ↔ ¬ IsTrivialOnPrincipalUnit χ (n - 1) := by
  rw [isPrimitiveMulChar_def, isExactTrivialLevel_iff_of_ne_zero (NeZero.ne n)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isTrivialOnPrincipalUnit_of_ge χ le_rfl, h⟩⟩

/-- When `n = 1`, `IsPrimitiveMulChar χ` is equivalent to `χ ≠ 1`. -/
theorem isPrimitiveMulChar_one_iff [CommRing k]
    {χ : MulChar (TruncatedWittVector p 1 k) ℂ} :
    IsPrimitiveMulChar χ ↔ χ ≠ 1 := by
  rw [isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred, Nat.sub_self,
    isTrivialOnPrincipalUnit_zero_iff]

/-- Every primitive multiplicative character for `n ≠ 0` is nontrivial. -/
theorem IsPrimitiveMulChar.ne_one [CommRing k] [NeZero n]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} (hχ : IsPrimitiveMulChar χ) :
    χ ≠ 1 := by
  intro h1
  apply isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred.mp hχ
  intro u _
  rw [h1, MulChar.one_apply_coe]

/-- **Inflation of multiplicative characters**: for `1 ≤ m ≤ n` over a field `k` of characteristic
`p`, precomposition with `truncate hmn : W_n(k) →+* W_m(k)` defines a group homomorphism
`MulChar (W_m(k)) ℂ →* MulChar (W_n(k)) ℂ`. -/
noncomputable def inflateMulChar [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    MulChar (TruncatedWittVector p m k) ℂ →* MulChar (TruncatedWittVector p n k) ℂ where
  toFun ψ :=
    { toFun := fun x ↦ ψ (truncate hmn x)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun x y ↦ by rw [map_mul, map_mul]
      map_nonunit' := fun x hx ↦
        ψ.map_nonunit (mt (isUnit_truncate_iff hm1 hmn x).mp hx) }
  map_one' := MulChar.ext fun u ↦ by
    have hu : IsUnit (truncate hmn (u : TruncatedWittVector p n k)) :=
      (isUnit_truncate_iff hm1 hmn (u : TruncatedWittVector p n k)).mpr u.isUnit
    change (1 : MulChar (TruncatedWittVector p m k) ℂ) (truncate hmn u) =
      (1 : MulChar (TruncatedWittVector p n k) ℂ) u
    rw [MulChar.one_apply hu, MulChar.one_apply u.isUnit]
  map_mul' ψ₁ ψ₂ := MulChar.ext fun _ ↦ rfl

@[simp, grind =] theorem inflateMulChar_apply [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (ψ : MulChar (TruncatedWittVector p m k) ℂ) (x : TruncatedWittVector p n k) :
    inflateMulChar hm1 hmn ψ x = ψ (truncate hmn x) := by
  dsimp only [inflateMulChar]
  rfl

/-- `inflateMulChar` is injective. -/
theorem inflateMulChar_injective [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Function.Injective (inflateMulChar (p := p) (n := n) (k := k) hm1 hmn) := by
  intro ψ₁ ψ₂ h
  refine MulChar.ext' fun y ↦ ?_
  obtain ⟨x, rfl⟩ := truncate_surjective hmn y
  exact DFunLike.congr_fun h x

/-- Every inflated character from level `m` is trivial on `principalUnitSubgroup p n k m`. -/
theorem isTrivialOnPrincipalUnit_inflateMulChar [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (ψ : MulChar (TruncatedWittVector p m k) ℂ) :
    IsTrivialOnPrincipalUnit (inflateMulChar hm1 hmn ψ) m := by
  intro u hu
  rw [inflateMulChar_apply, (mem_principalUnitSubgroup_iff_of_le hmn).mp hu, map_one]

/-- **Deflation of multiplicative characters**: if `1 ≤ m ≤ n` and `χ` is trivial on
`principalUnitSubgroup p n k m`, then `χ` descends uniquely to `MulChar (W_m(k)) ℂ`. -/
noncomputable def deflateMulChar [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (χ : MulChar (TruncatedWittVector p n k) ℂ) (hχ : IsTrivialOnPrincipalUnit χ m) :
    MulChar (TruncatedWittVector p m k) ℂ :=
  let proj : (TruncatedWittVector p n k)ˣ →* (TruncatedWittVector p m k)ˣ :=
    Units.map (truncate hmn).toMonoidHom
  have hproj_surj : Function.Surjective proj := unitsMap_truncate_surjective hm1 hmn
  have hker_le : MonoidHom.ker proj ≤ MonoidHom.ker χ.toUnitHom := by
    intro u hu
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, Units.coe_map] at hu
    have hu_mem : u ∈ principalUnitSubgroup p n k m :=
      (mem_principalUnitSubgroup_iff_of_le hmn).mpr hu
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom]
    exact hχ u hu_mem
  MulChar.ofUnitHom (QuotientGroup.lift (MonoidHom.ker proj) χ.toUnitHom hker_le |>.comp
    (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).symm.toMonoidHom)

/-- Inflating `deflateMulChar hm1 hmn χ hχ` recovers `χ` identically. -/
@[simp, grind =] theorem inflateMulChar_deflateMulChar [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (χ : MulChar (TruncatedWittVector p n k) ℂ) (hχ : IsTrivialOnPrincipalUnit χ m) :
    inflateMulChar hm1 hmn (deflateMulChar hm1 hmn χ hχ) = χ := by
  refine MulChar.ext fun u ↦ ?_
  rw [inflateMulChar_apply]
  let proj : (TruncatedWittVector p n k)ˣ →* (TruncatedWittVector p m k)ˣ :=
    Units.map (truncate hmn).toMonoidHom
  have hproj_surj : Function.Surjective proj := unitsMap_truncate_surjective hm1 hmn
  have hval : truncate hmn (u : TruncatedWittVector p n k) =
      ((proj u : (TruncatedWittVector p m k)ˣ) : TruncatedWittVector p m k) := rfl
  rw [hval]
  dsimp only [deflateMulChar]
  rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).symm (proj u) =
      QuotientGroup.mk u := by
    apply (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hq, QuotientGroup.lift_mk, MulChar.coe_toUnitHom]

/-- `deflateMulChar` preserves exact triviality levels `t ≤ m`. -/
theorem isExactTrivialLevel_deflateMulChar_iff [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (χ : MulChar (TruncatedWittVector p n k) ℂ)
    (hχ : IsTrivialOnPrincipalUnit χ m) {t : ℕ} (htm : t ≤ m) :
    IsExactTrivialLevel (deflateMulChar hm1 hmn χ hχ) t ↔ IsExactTrivialLevel χ t := by
  let ψ := deflateMulChar hm1 hmn χ hχ
  have hψ : inflateMulChar hm1 hmn ψ = χ := inflateMulChar_deflateMulChar hm1 hmn χ hχ
  have htriv_iff : ∀ j ≤ m, IsTrivialOnPrincipalUnit ψ j ↔ IsTrivialOnPrincipalUnit χ j := by
    intro j hjm
    refine ⟨fun hj u hu ↦ ?_, fun hj v hv ↦ ?_⟩
    · rw [← hψ, inflateMulChar_apply]
      let proj : (TruncatedWittVector p n k)ˣ →* (TruncatedWittVector p m k)ˣ :=
        Units.map (truncate hmn).toMonoidHom
      have hmem : proj u ∈ principalUnitSubgroup p m k j := by
        rw [mem_principalUnitSubgroup_iff_of_le hjm]
        have hu' := (mem_principalUnitSubgroup_iff_of_le (le_trans hjm hmn)).mp hu
        change truncate hjm (truncate hmn (u : TruncatedWittVector p n k)) = 1
        rwa [truncate_truncate]
      exact hj (proj u) hmem
    · obtain ⟨u, rfl⟩ := unitsMap_truncate_surjective hm1 hmn v
      have hu_mem : u ∈ principalUnitSubgroup p n k j := by
        rw [mem_principalUnitSubgroup_iff_of_le (le_trans hjm hmn)]
        have hv' := (mem_principalUnitSubgroup_iff_of_le hjm).mp hv
        change truncate hjm (truncate hmn (u : TruncatedWittVector p n k)) = 1 at hv'
        rwa [truncate_truncate] at hv'
      have hval := hj u hu_mem
      rw [← hψ, inflateMulChar_apply] at hval
      exact hval
  by_cases ht0 : t = 0
  · subst ht0
    rw [isExactTrivialLevel_zero_iff, isExactTrivialLevel_zero_iff]
    change ψ = 1 ↔ χ = 1
    exact ⟨fun h ↦ by rw [← hψ, h, map_one],
      fun h ↦ inflateMulChar_injective hm1 hmn (by rw [hψ, h, map_one])⟩
  · rw [isExactTrivialLevel_iff_of_ne_zero ht0, isExactTrivialLevel_iff_of_ne_zero ht0,
      htriv_iff t htm, htriv_iff (t - 1) (by omega)]

/-- `deflateMulChar hm1 hmn χ hχ` is primitive at level `m` if and only if `χ` is `m`-trivial. -/
theorem isPrimitiveMulChar_deflateMulChar_iff [Field k] [CharP k p] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (χ : MulChar (TruncatedWittVector p n k) ℂ)
    (hχ : IsTrivialOnPrincipalUnit χ m) :
    IsPrimitiveMulChar (deflateMulChar hm1 hmn χ hχ) ↔ IsExactTrivialLevel χ m :=
  isExactTrivialLevel_deflateMulChar_iff hm1 hmn χ hχ le_rfl

/-! #### Top-Layer Principal Unit Characters (`2 ≤ n`) -/

private instance instHasEnoughRootsOfUnityComplex (m : ℕ) [NeZero m] :
    HasEnoughRootsOfUnity ℂ m :=
  have : NeZero ((m : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  IsSepClosed.hasEnoughRootsOfUnity ℂ m

variable (p) in
private noncomputable def zmodPAddChar : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one

variable (p) in
private noncomputable def fieldTraceAddChar {k : Type*} [Field k]
    [CharP k p] (a : k) : AddChar k ℂ :=
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  (zmodPAddChar p).compAddMonoidHom ((Algebra.trace (ZMod p) k).toAddMonoidHom.comp
    (LinearMap.mulLeft (ZMod p) a).toAddMonoidHom)

variable (p) in
private theorem fieldTraceAddChar_eq_one_iff {k : Type*} [Field k]
    [Finite k] [CharP k p] (a : k) :
    fieldTraceAddChar p a = 1 ↔ a = 0 := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  refine ⟨fun h1 ↦ ?_, fun ha ↦ ?_⟩
  · by_contra ha
    obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod p) k (1 : ZMod p)
    have hval := DFunLike.congr_fun h1 (a⁻¹ * y)
    simp only [fieldTraceAddChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.mulLeft_apply, ← mul_assoc, mul_inv_cancel₀ ha,
      one_mul, hy, one_apply] at hval
    have hprim : (zmodPAddChar p).IsPrimitive :=
      AddChar.zmodChar_primitive_of_primitive_root p
        (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)
    exact one_ne_zero ((hprim.zmod_char_eq_one_iff p 1).mp hval)
  · subst ha
    ext x
    dsimp only [fieldTraceAddChar]
    simp

variable (p n) in
/-- For `2 ≤ n` and `a : k`, the character `φ_a : principalUnitSubgroup p n k (n - 1) →* ℂˣ`
defined by `1 + p ^ (n - 1) * [y] ↦ exp(2πi Tr_{k/𝔽_p}(a * y) / p)`. -/
noncomputable def topPrincipalUnitHom [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) (a : k) :
    principalUnitSubgroup p n k (n - 1) →* ℂˣ where
  toFun u :=
    let y : k := (principalUnitLastMulEquiv (p := p) (n := n) (k := k) hn u).toAdd
    ⟨fieldTraceAddChar p a y, fieldTraceAddChar p a (-y),
      by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
      by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' u₁ u₂ := Units.ext (by
    simp only [map_mul, toAdd_mul, Units.val_mul, AddChar.map_add_eq_mul])

/-- `topPrincipalUnitHom p n hn a` is the trivial homomorphism `1` if and only if `a = 0`. -/
theorem topPrincipalUnitHom_eq_one_iff [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) (a : k) :
    topPrincipalUnitHom p n hn a = 1 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · rw [← fieldTraceAddChar_eq_one_iff p a]
    ext y
    have hy := congrArg Units.val (DFunLike.congr_fun h
      ((principalUnitLastMulEquiv (p := p) (n := n) (k := k) hn).symm (Multiplicative.ofAdd y)))
    change fieldTraceAddChar p a
      (principalUnitLastMulEquiv hn ((principalUnitLastMulEquiv hn).symm
        (Multiplicative.ofAdd y))).toAdd = 1 at hy
    rwa [MulEquiv.apply_symm_apply, toAdd_ofAdd] at hy
  · subst ha
    ext u
    dsimp only [topPrincipalUnitHom]
    simp [(fieldTraceAddChar_eq_one_iff p (0 : k)).mpr rfl]

/-- `topPrincipalUnitHom p n hn` is injective in `a : k`. -/
theorem topPrincipalUnitHom_injective [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) :
    Function.Injective (topPrincipalUnitHom (p := p) (n := n) (k := k) hn) := by
  intro a b h
  have hsub : topPrincipalUnitHom p n hn (a - b) = 1 := by
    ext u
    have hu := congrArg Units.val (DFunLike.congr_fun h u)
    rw [MonoidHom.one_apply, Units.val_one]
    change fieldTraceAddChar p (a - b) (principalUnitLastMulEquiv hn u).toAdd = 1
    change fieldTraceAddChar p a (principalUnitLastMulEquiv hn u).toAdd =
      fieldTraceAddChar p b (principalUnitLastMulEquiv hn u).toAdd at hu
    have hmul : fieldTraceAddChar p (a - b) (principalUnitLastMulEquiv hn u).toAdd *
        fieldTraceAddChar p b (principalUnitLastMulEquiv hn u).toAdd =
        fieldTraceAddChar p a (principalUnitLastMulEquiv hn u).toAdd := by
      let _ : Algebra (ZMod p) k := ZMod.algebra k p
      let y : k := (principalUnitLastMulEquiv hn u).toAdd
      have htr : Algebra.trace (ZMod p) k ((a - b) * y) + Algebra.trace (ZMod p) k (b * y) =
          Algebra.trace (ZMod p) k (a * y) := by
        rw [← map_add, ← add_mul, sub_add_cancel]
      change zmodPAddChar p (Algebra.trace (ZMod p) k ((a - b) * y)) *
          zmodPAddChar p (Algebra.trace (ZMod p) k (b * y)) =
        zmodPAddChar p (Algebra.trace (ZMod p) k (a * y))
      rw [← AddChar.map_add_eq_mul, htr]
    rw [← hu] at hmul
    refine (mul_left_eq_self₀.mp hmul).resolve_right fun h0 ↦ ?_
    have hnorm := congrArg norm h0
    dsimp only [fieldTraceAddChar, zmodPAddChar] at hnorm
    simp [AddChar.zmodChar_apply, Complex.norm_exp] at hnorm
  exact sub_eq_zero.mp ((topPrincipalUnitHom_eq_one_iff hn (a - b)).mp hsub)

/-- Every `topPrincipalUnitHom p n hn a` extends to a multiplicative character of `W_n(k)`. -/
theorem exists_mulChar_domRestrict_topPrincipalUnitHom [Field k] [Finite k] [CharP k p]
    (hn : 2 ≤ n) (a : k) :
    ∃ φ : MulChar (TruncatedWittVector p n k) ℂ,
      φ.toUnitHom.domRestrict (principalUnitSubgroup p n k (n - 1)) =
        topPrincipalUnitHom p n hn a := by
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective
    (G := (TruncatedWittVector p n k)ˣ) (M := ℂ) (principalUnitSubgroup p n k (n - 1))
    (topPrincipalUnitHom p n hn a)
  refine ⟨MulChar.ofUnitHom ψ, MonoidHom.ext fun u ↦ Units.ext ?_⟩
  rw [MonoidHom.domRestrict_apply, MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe]
  exact congrArg Units.val (DFunLike.congr_fun hψ u)

variable (p n) in
/-- A chosen multiplicative character `φ_a : MulChar (W_n(k)) ℂ` extending
`topPrincipalUnitHom p n hn a` on `1 + p ^ (n - 1) R`, normalized so `φ_0 = 1`. -/
noncomputable def topPrincipalExtension [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) (a : k) :
    MulChar (TruncatedWittVector p n k) ℂ := by
  classical
  exact if a = 0 then 1
    else Classical.choose (exists_mulChar_domRestrict_topPrincipalUnitHom (p := p) (n := n)
      (k := k) hn a)

/-- `topPrincipalExtension p n hn 0 = 1`. -/
@[simp, grind =] theorem topPrincipalExtension_zero [Field k] [Finite k] [CharP k p]
    (hn : 2 ≤ n) :
    topPrincipalExtension p n hn (0 : k) = 1 :=
  ite_eq_left rfl

/-- On `principalUnitSubgroup p n k (n - 1)`, `topPrincipalExtension p n hn a` agrees with
`topPrincipalUnitHom p n hn a`. -/
theorem topPrincipalExtension_apply_mem [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) (a : k)
    {u : (TruncatedWittVector p n k)ˣ} (hu : u ∈ principalUnitSubgroup p n k (n - 1)) :
    topPrincipalExtension p n hn a u = (topPrincipalUnitHom p n hn a ⟨u, hu⟩ : ℂ) := by
  classical
  dsimp only [topPrincipalExtension]
  split_ifs with ha
  · subst ha
    rw [MulChar.one_apply_coe, (topPrincipalUnitHom_eq_one_iff hn 0).mpr rfl, MonoidHom.one_apply,
      Units.val_one]
  · have hspec := Classical.choose_spec
      (exists_mulChar_domRestrict_topPrincipalUnitHom (p := p) (n := n) (k := k) hn a)
    exact congrArg Units.val (DFunLike.congr_fun hspec ⟨u, hu⟩)

/-- `topPrincipalExtension p n hn a` is primitive if and only if `a ≠ 0`. -/
theorem isPrimitiveMulChar_topPrincipalExtension_iff [Field k] [Finite k] [CharP k p]
    (hn : 2 ≤ n) (a : k) :
    IsPrimitiveMulChar (topPrincipalExtension p n hn a) ↔ a ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred]
  refine ⟨fun hnot ha ↦ hnot fun u _ ↦ ?_, fun ha htriv ↦ ha ?_⟩
  · rw [ha, topPrincipalExtension_zero hn, MulChar.one_apply_coe]
  · rw [← topPrincipalUnitHom_eq_one_iff hn a]
    ext ⟨u, hu⟩
    have h1 := htriv u hu
    rw [topPrincipalExtension_apply_mem hn a hu] at h1
    exact h1

/-- **Top-layer character factorization**: for `2 ≤ n`, every multiplicative character
`χ : MulChar (W_n(k)) ℂ` decomposes uniquely as `inflateMulChar ψ * topPrincipalExtension a` with
`ψ : MulChar (W_{n-1}(k)) ℂ` and `a : k`. -/
noncomputable def mulCharEquivProdTop [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n) :
    MulChar (TruncatedWittVector p (n - 1) k) ℂ × k ≃
      MulChar (TruncatedWittVector p n k) ℂ :=
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype (TruncatedWittVector p n k)ˣ := Fintype.ofFinite _
  let _ : Fintype (TruncatedWittVector p (n - 1) k)ˣ := Fintype.ofFinite _
  let _ : Fintype (MulChar (TruncatedWittVector p n k) ℂ) := Fintype.ofFinite _
  let _ : Fintype (MulChar (TruncatedWittVector p (n - 1) k) ℂ) := Fintype.ofFinite _
  let _ : Fintype (principalUnitSubgroup p n k (n - 1)) := Fintype.ofFinite _
  let f : MulChar (TruncatedWittVector p (n - 1) k) ℂ × k →
      MulChar (TruncatedWittVector p n k) ℂ :=
    fun p_pair ↦ inflateMulChar (by omega) (Nat.sub_le n 1) p_pair.1 *
      topPrincipalExtension p n hn p_pair.2
  have hinj : Function.Injective f := by
    rintro ⟨ψ₁, a₁⟩ ⟨ψ₂, a₂⟩ heq
    have ha : a₁ = a₂ := by
      apply topPrincipalUnitHom_injective hn
      ext ⟨u, hu⟩
      have h1 := DFunLike.congr_fun heq (u : TruncatedWittVector p n k)
      dsimp only [f] at h1
      rw [MulChar.mul_apply, MulChar.mul_apply,
        isTrivialOnPrincipalUnit_inflateMulChar (by omega) (Nat.sub_le n 1) ψ₁ u hu,
        isTrivialOnPrincipalUnit_inflateMulChar (by omega) (Nat.sub_le n 1) ψ₂ u hu,
        one_mul, one_mul, topPrincipalExtension_apply_mem hn a₁ hu,
        topPrincipalExtension_apply_mem hn a₂ hu] at h1
      exact h1
    subst ha
    have hψ : ψ₁ = ψ₂ := by
      apply inflateMulChar_injective (p := p) (n := n) (k := k) (by omega) (Nat.sub_le n 1)
      ext u
      have h1 := DFunLike.congr_fun heq (u : TruncatedWittVector p n k)
      dsimp only [f] at h1
      rw [MulChar.mul_apply, MulChar.mul_apply] at h1
      have hne : topPrincipalExtension p n hn a₁ u ≠ 0 :=
        (topPrincipalExtension p n hn a₁).apply_ne_zero_iff.mpr u.isUnit
      exact mul_right_cancel₀ hne h1
    exact Prod.ext hψ rfl
  have hbij : Function.Bijective f := by
    have : NeZero n := ⟨by omega⟩
    have : NeZero (n - 1) := ⟨by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (TruncatedWittVector p n k) ℂ,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (TruncatedWittVector p (n - 1) k) ℂ,
      card_units (p := p) (n := n) (k := k),
      card_units (p := p) (n := n - 1) (k := k),
      Nat.card_eq_fintype_card]
    calc ((Fintype.card k) ^ (n - 1) - (Fintype.card k) ^ (n - 1 - 1)) * Fintype.card k
      _ = (Fintype.card k) ^ (n - 1) * Fintype.card k -
            (Fintype.card k) ^ (n - 1 - 1) * Fintype.card k := Nat.sub_mul _ _ _
      _ = (Fintype.card k) ^ n - (Fintype.card k) ^ (n - 1) := by
          rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  Equiv.ofBijective f hbij

@[simp, grind =] theorem mulCharEquivProdTop_apply [Field k] [Finite k] [CharP k p] (hn : 2 ≤ n)
    (ψ : MulChar (TruncatedWittVector p (n - 1) k) ℂ) (a : k) :
    mulCharEquivProdTop hn (ψ, a) =
      inflateMulChar (by omega) (Nat.sub_le n 1) ψ * topPrincipalExtension p n hn a := by
  dsimp only [mulCharEquivProdTop]
  exact Equiv.ofBijective_apply _ _ (ψ, a)

end MultiplicativeCharacters

/-! ### 3. Galois-Ring Gauss Sums and Complete Modulus Evaluation -/

section GaussSums

variable {p n : ℕ} [hp : Fact p.Prime] {k : Type*}

private theorem sum_surjective_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (g : B → ℂ) :
    ∑ a : A, g (f a) = (Nat.card (AddMonoidHom.ker f) : ℂ) * ∑ b : B, g b := by
  classical
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset A) f (fun a ↦ g (f a))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcongr : ∑ x ∈ Finset.univ.filter (fun a ↦ f a = b), g (f x) =
      ∑ _x ∈ Finset.univ.filter (fun a ↦ f a = b), g b :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨a₀, rfl⟩ := hf b
  have hcard : (Finset.univ.filter (fun a ↦ f a = f a₀)).card = Nat.card (AddMonoidHom.ker f) := by
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_bij (fun (z : AddMonoidHom.ker f) _ ↦ a₀ + z.1) ?_ ?_ ?_
    · intro z _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [map_add, AddMonoidHom.mem_ker.mp z.2, add_zero]⟩
    · intro z₁ _ z₂ _ hz
      exact Subtype.ext (add_left_cancel hz)
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact ⟨⟨a - a₀, by rw [AddMonoidHom.mem_ker, map_sub, ha.2, sub_self]⟩,
        Finset.mem_univ _, add_sub_cancel a₀ a⟩
  exact congrArg Nat.cast hcard

/-- Unit-shift scaling of Galois-ring Gauss sums: `G(χ, ψ_{a * u}) = χ⁻¹(u) * G(χ, ψ_a)` for
`u : W_n(k)ˣ`. -/
theorem gaussSum_mulShift_unit [Field k] [Fintype k] [CharP k p]
    (χ : MulChar (TruncatedWittVector p n k) ℂ) (a : TruncatedWittVector p n k)
    (u : (TruncatedWittVector p n k)ˣ) :
    gaussSum χ ((canonicalAddChar p n k).mulShift (a * u)) =
      χ⁻¹ u * gaussSum χ ((canonicalAddChar p n k).mulShift a) := by
  rw [← AddChar.mulShift_mulShift, gaussSum_mulShift_eq]

/-- Unit-shift invariance of Galois-ring Gauss sum norms: `‖G(χ, ψ_{a * u})‖ = ‖G(χ, ψ_a)‖` for
`u : W_n(k)ˣ`. -/
theorem norm_gaussSum_mulShift_unit [Field k] [Fintype k] [CharP k p]
    (χ : MulChar (TruncatedWittVector p n k) ℂ) (a : TruncatedWittVector p n k)
    (u : (TruncatedWittVector p n k)ˣ) :
    ‖gaussSum χ ((canonicalAddChar p n k).mulShift (a * u))‖ =
      ‖gaussSum χ ((canonicalAddChar p n k).mulShift a)‖ := by
  classical
  rw [gaussSum_mulShift_unit, norm_mul, MulChar.inv_apply_eq_inv', norm_inv]
  have hnorm : ‖(χ u : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
  rw [hnorm, inv_one, one_mul]

/-- When `χ` is nontrivial on `principalUnitSubgroup p n k (n - k_exp)` (`k_exp < n`), the Gauss
sum `G(χ, ψ_{p ^ k_exp})` vanishes. -/
theorem gaussSum_mulShift_pow_p_of_not_trivial [Field k] [Fintype k] [CharP k p]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} {k_exp : ℕ} (hk : k_exp < n)
    (hnot : ¬ IsTrivialOnPrincipalUnit χ (n - k_exp)) :
    gaussSum χ
      ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp)) = 0 := by
  classical
  simp only [isTrivialOnPrincipalUnit_iff, not_forall] at hnot
  obtain ⟨w, hw_mem, hw_ne⟩ := hnot
  let m := n - k_exp
  have hm_le : m ≤ n := Nat.sub_le n k_exp
  have hnm : n - m = k_exp := by omega
  have hsum_eq :
      gaussSum χ ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp)) =
        χ w * gaussSum χ
          ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp)) := by
    conv_lhs =>
      rw [gaussSum, ← (Units.mulLeft w).bijective.sum_comp]
    rw [gaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Units.mulLeft_apply]
    rw [map_mul, mul_assoc (χ w)]
    congr 2
    rw [← hnm, canonicalAddChar_mulShift_pow_p hm_le, canonicalAddChar_mulShift_pow_p hm_le,
      map_mul, (mem_principalUnitSubgroup_iff_of_le hm_le).mp hw_mem, one_mul]
  exact eq_zero_of_mul_eq_self_left hw_ne hsum_eq.symm

/-- When `χ` is trivial on `principalUnitSubgroup p n k (n - k_exp)` (`k_exp < n`), the Gauss sum
`G(χ, ψ_{p ^ k_exp})` inflates from level `n - k_exp` by `(Fintype.card k) ^ k_exp`. -/
theorem gaussSum_mulShift_pow_p_of_trivial [Field k] [Fintype k] [CharP k p]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} {k_exp : ℕ} (hk : k_exp < n)
    (htriv : IsTrivialOnPrincipalUnit χ (n - k_exp)) :
    gaussSum χ ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp)) =
      ((Fintype.card k) ^ k_exp : ℂ) *
        gaussSum (deflateMulChar (by omega) (Nat.sub_le n k_exp) χ htriv)
          (canonicalAddChar p (n - k_exp) k) := by
  classical
  let m := n - k_exp
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ n := Nat.sub_le n k_exp
  have hnm : n - m = k_exp := by omega
  let χ' := deflateMulChar hm1 hm_le χ htriv
  let f : TruncatedWittVector p n k →+ TruncatedWittVector p m k :=
    { toFun := truncate hm_le
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hterm : ∀ x : TruncatedWittVector p n k,
      χ x * (canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp) x =
        χ' (f x) * canonicalAddChar p m k (f x) := fun x ↦ by
    have h1 : χ x = χ' (truncate hm_le x) := by
      conv_lhs => rw [← inflateMulChar_deflateMulChar hm1 hm_le χ htriv]
      rfl
    have h2 : (canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp) x =
        canonicalAddChar p m k (truncate hm_le x) := by
      rw [← hnm, canonicalAddChar_mulShift_pow_p hm_le x]
    rw [h1, h2]
    rfl
  rw [gaussSum, gaussSum]
  have hsum : (∑ x : TruncatedWittVector p n k,
      χ x * (canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp) x) =
      ∑ x : TruncatedWittVector p n k,
        (fun y : TruncatedWittVector p m k ↦ χ' y * canonicalAddChar p m k y) (f x) :=
    Finset.sum_congr rfl fun x _ ↦ hterm x
  have hsurj := sum_surjective_addMonoidHom f (truncate_surjective hm_le)
    (fun y : TruncatedWittVector p m k ↦ χ' y * canonicalAddChar p m k y)
  change (∑ x : TruncatedWittVector p n k,
      χ x * (canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp) x) =
    ((Fintype.card k) ^ k_exp : ℂ) *
      ∑ a : TruncatedWittVector p m k, χ' a * canonicalAddChar p m k a
  rw [hsum, hsurj]
  congr 1
  have hker_iff : ∀ x : TruncatedWittVector p n k,
      x ∈ AddMonoidHom.ker f ↔
        x ∈ Ideal.span {(p : TruncatedWittVector p n k) ^ m} := by
    intro x
    rw [AddMonoidHom.mem_ker, mem_ideal_pow_p_iff_coeff_zero hm_le]
    change truncate hm_le x = 0 ↔ _
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ext fun i ↦ ?_⟩
    · have hc := congrArg (coeff ⟨i.1, hi⟩) h
      rwa [coeff_truncate, coeff_zero] at hc
    · rw [coeff_truncate, coeff_zero]
      exact h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ i.2
  have hcard : Nat.card (AddMonoidHom.ker f) = (Fintype.card k) ^ k_exp := by
    rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hker_iff),
      card_ideal_pow_p m hm_le, hnm]
  rw [hcard, Nat.cast_pow]

private theorem sum_ideal_pow_p_canonicalAddChar [Field k] [Fintype k] [CharP k p]
    {m r : ℕ} (hrm : r < m)
    [DecidablePred (· ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ r})] :
    ∑ d ∈ Finset.univ.filter (fun x : TruncatedWittVector p m k ↦
      x ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ r}),
      canonicalAddChar p m k d = 0 := by
  let I : AddSubgroup (TruncatedWittVector p m k) :=
    (Ideal.span {(p : TruncatedWittVector p m k) ^ r}).toAddSubgroup
  let mulP : TruncatedWittVector p m k →+ I :=
    { toFun := fun z ↦ ⟨(p : TruncatedWittVector p m k) ^ r * z,
        Ideal.mem_span_singleton.mpr ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (mul_add _ _ _) }
  have hmul_surj : Function.Surjective mulP := by
    rintro ⟨d, hd⟩
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨z, rfl⟩
  have hsum_all : (∑ z : TruncatedWittVector p m k,
      canonicalAddChar p m k (mulP z).1) = 0 := by
    have heq : (∑ z : TruncatedWittVector p m k, canonicalAddChar p m k (mulP z).1) =
        ∑ z : TruncatedWittVector p m k,
          (canonicalAddChar p m k).mulShift ((p : TruncatedWittVector p m k) ^ r) z := rfl
    rw [heq, sum_mulShift_canonicalAddChar (p := p) (n := m) (k := k),
      ite_eq_right (pow_p_ne_zero (k := k) hrm)]
  rw [sum_surjective_addMonoidHom mulP hmul_surj (fun d : I ↦ canonicalAddChar p m k d.1)]
    at hsum_all
  have hker_iff : ∀ z : TruncatedWittVector p m k,
      z ∈ AddMonoidHom.ker mulP ↔
        z ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ (m - r)} := by
    intro z
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
      mem_ideal_pow_p_iff_coeff_zero (Nat.sub_le m r)]
    exact mul_pow_p_eq_zero_iff hrm.le z
  have hker_card : Nat.card (AddMonoidHom.ker mulP) = (Fintype.card k) ^ r := by
    rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hker_iff),
      card_ideal_pow_p (m - r) (Nat.sub_le m r), Nat.sub_sub_self hrm.le]
  rw [hker_card, Nat.cast_pow] at hsum_all
  have hq_ne : ((Fintype.card k : ℂ) ^ r) ≠ 0 :=
    pow_ne_zero r (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hI_zero : (∑ d : I, canonicalAddChar p m k d.1) = 0 :=
    (mul_eq_zero.mp hsum_all).resolve_left hq_ne
  rwa [← Finset.sum_subtype (Finset.univ.filter (fun x : TruncatedWittVector p m k ↦
    x ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ r})) (fun x ↦ by simp [I])
    (fun x ↦ canonicalAddChar p m k x)] at hI_zero

private theorem gaussSum_one_canonicalAddChar [Field k] [Fintype k] [CharP k p]
    {m : ℕ} (hm : 1 ≤ m) :
    gaussSum (1 : MulChar (TruncatedWittVector p m k) ℂ) (canonicalAddChar p m k) =
      if m = 1 then -1 else 0 := by
  classical
  have : NeZero m := ⟨by omega⟩
  by_cases hm1 : m = 1
  · subst hm1
    rw [ite_eq_left rfl, gaussSum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TruncatedWittVector p 1 k))]
    simp only [MulChar.map_zero, zero_mul, zero_add]
    have herase : ∑ x ∈ Finset.univ.erase (0 : TruncatedWittVector p 1 k),
        (1 : MulChar (TruncatedWittVector p 1 k) ℂ) x * canonicalAddChar p 1 k x =
        ∑ x ∈ Finset.univ.erase (0 : TruncatedWittVector p 1 k), canonicalAddChar p 1 k x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hxu : IsUnit x := by
        rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]
        exact fun hc0 ↦ hx0 (ext fun i ↦ by rw [Fin.eq_zero i, hc0, coeff_zero])
      rw [MulChar.one_apply hxu, one_mul]
    have hall := Finset.add_sum_erase Finset.univ (fun x ↦ canonicalAddChar p 1 k x)
      (Finset.mem_univ (0 : TruncatedWittVector p 1 k))
    have hzero : (∑ x : TruncatedWittVector p 1 k, canonicalAddChar p 1 k x) = 0 := by
      simpa using sum_mulShift_canonicalAddChar (p := p) (n := 1) (k := k) 1
    rw [hzero, AddChar.map_zero_eq_one] at hall
    rw [herase]
    exact eq_neg_of_add_eq_zero_right hall
  · rw [ite_eq_right hm1, gaussSum]
    let P : TruncatedWittVector p m k → Prop :=
      fun x ↦ x ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ 1}
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P
      (fun x ↦ (1 : MulChar (TruncatedWittVector p m k) ℂ) x * canonicalAddChar p m k x)]
    have hP_zero : ∑ x ∈ Finset.univ.filter P,
        (1 : MulChar (TruncatedWittVector p m k) ℂ) x * canonicalAddChar p m k x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hnotu : ¬ IsUnit x := by
        rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero, not_not]
        exact (mem_ideal_pow_p_iff_coeff_zero hm x).mp (Finset.mem_filter.mp hx).2 0 (by simp)
      rw [MulChar.map_nonunit _ hnotu, zero_mul]
    have hnotP : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x),
        (1 : MulChar (TruncatedWittVector p m k) ℂ) x * canonicalAddChar p m k x =
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), canonicalAddChar p m k x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxu : IsUnit x := by
        rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]
        refine fun hc0 ↦ (Finset.mem_filter.mp hx).2 ((mem_ideal_pow_p_iff_coeff_zero hm x).mpr ?_)
        intro i hi
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
        subst hi0; exact hc0
      rw [MulChar.one_apply hxu, one_mul]
    have hall := Finset.sum_filter_add_sum_filter_not Finset.univ P (canonicalAddChar p m k)
    have hzero : (∑ x : TruncatedWittVector p m k, canonicalAddChar p m k x) = 0 := by
      simpa using sum_mulShift_canonicalAddChar (p := p) (n := m) (k := k) 1
    rw [hzero, sum_ideal_pow_p_canonicalAddChar (by omega), zero_add] at hall
    rw [hP_zero, zero_add, hnotP, hall]

/-- **Gauss sum evaluation for the trivial multiplicative character**: for `1 ≤ n` and `a : W_n(k)`,
- `G(1, ψ_0) = q ^ n - q ^ (n - 1)`,
- `G(1, ψ_a) = -q ^ (n - 1)` if `a ≠ 0` and `a ∈ (p ^ (n - 1))`,
- `G(1, ψ_a) = 0` if `a ∉ (p ^ (n - 1))`. -/
theorem gaussSum_one_mulShift [Field k] [Fintype k] [CharP k p] (hn : 1 ≤ n)
    (a : TruncatedWittVector p n k) :
    gaussSum (1 : MulChar (TruncatedWittVector p n k) ℂ) ((canonicalAddChar p n k).mulShift a) =
      by classical exact
        if a = 0 then (((Fintype.card k) ^ n - (Fintype.card k) ^ (n - 1) : ℕ) : ℂ)
        else if a ∈ Ideal.span {(p : TruncatedWittVector p n k) ^ (n - 1)} then
          -((Fintype.card k : ℂ) ^ (n - 1))
        else 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl, AddChar.mulShift_zero, gaussSum_one_one, ← Nat.card_eq_fintype_card,
      card_units, Nat.card_eq_fintype_card]
  · rw [ite_eq_right ha]
    obtain ⟨k_exp, hk_lt, u, rfl⟩ := exists_pow_p_mul_unit_of_ne_zero ha
    have htriv : IsTrivialOnPrincipalUnit (1 : MulChar (TruncatedWittVector p n k) ℂ) (n - k_exp) :=
      fun w _ ↦ MulChar.one_apply_coe w
    have hdef_one : deflateMulChar (by omega) (Nat.sub_le n k_exp)
        (1 : MulChar (TruncatedWittVector p n k) ℂ) htriv = 1 := by
      apply inflateMulChar_injective (by omega) (Nat.sub_le n k_exp)
      rw [inflateMulChar_deflateMulChar, map_one]
    have hgs : gaussSum (1 : MulChar (TruncatedWittVector p n k) ℂ)
        ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp * u)) =
        ((Fintype.card k) ^ k_exp : ℂ) *
          gaussSum (1 : MulChar (TruncatedWittVector p (n - k_exp) k) ℂ)
            (canonicalAddChar p (n - k_exp) k) := by
      rw [gaussSum_mulShift_unit, inv_one, MulChar.one_apply_coe, one_mul,
        gaussSum_mulShift_pow_p_of_trivial hk_lt htriv, hdef_one]
    have hmem_iff : (p : TruncatedWittVector p n k) ^ k_exp * u ∈
        Ideal.span {(p : TruncatedWittVector p n k) ^ (n - 1)} ↔ k_exp = n - 1 := by
      rw [Ideal.mem_span_singleton, Units.dvd_mul_right]
      refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h ▸ dvd_refl _⟩
      by_contra! hne
      have hlt : k_exp < n - 1 := by omega
      have hmul : (p : TruncatedWittVector p n k) ^ (n - 1) =
          (p : TruncatedWittVector p n k) ^ (n + (n - 2 - k_exp)) * z := by
        rw [← show n - 1 - k_exp + k_exp = n - 1 by omega, pow_add, hz, ← mul_assoc, ← pow_add,
          show n - 1 - k_exp + (n - 1) = n + (n - 2 - k_exp) by omega]
      have hp0 : (p : TruncatedWittVector p n k) ^ (n + (n - 2 - k_exp)) = 0 := by
        rw [pow_add, ← Nat.cast_pow p n, natCast_pow_char_eq_zero, zero_mul]
      rw [hp0, zero_mul] at hmul
      exact pow_p_ne_zero (by omega) hmul
    rw [hgs, gaussSum_one_canonicalAddChar (by omega)]
    by_cases hk_eq : k_exp = n - 1
    · rw [ite_eq_left (hmem_iff.mpr hk_eq), ite_eq_left (by omega), hk_eq]
      ring
    · rw [ite_eq_right (mt hmem_iff.mp hk_eq), ite_eq_right (by omega), mul_zero]

/-- **Gauss sum vanishing at zero shift**: for `χ ≠ 1`, `G(χ, ψ_0) = 0`. -/
theorem gaussSum_ne_one_mulShift_zero [Field k] [Fintype k] [CharP k p]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} (hχ : χ ≠ 1) :
    gaussSum χ ((canonicalAddChar p n k).mulShift 0) = 0 := by
  rw [AddChar.mulShift_zero, gaussSum_one_right hχ]

private theorem sum_units_eq_sum {R : Type*} [CommMonoid R] [Fintype R] [Fintype Rˣ]
    (f : R → ℂ) (hf : ∀ x : R, ¬ IsUnit x → f x = 0) :
    ∑ u : Rˣ, f (u : R) = ∑ x : R, f x := by
  classical
  rw [← Finset.sum_image (f := f) (g := (Units.val : Rˣ → R))
    (fun _ _ _ _ h ↦ Units.ext h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hf x ?_
  rintro ⟨u, rfl⟩
  exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ u))

/-- **Squared modulus of a primitive Galois-ring Gauss sum**: if `1 ≤ n` and `χ` is primitive,
then `‖G(χ, ψ₁)‖ ^ 2 = (Fintype.card k) ^ n`. -/
theorem norm_gaussSum_sq_of_primitive [Field k] [Fintype k] [CharP k p] (hn : 1 ≤ n)
    {χ : MulChar (TruncatedWittVector p n k) ℂ} (hχ : IsPrimitiveMulChar χ) :
    ‖gaussSum χ (canonicalAddChar p n k)‖ ^ 2 = ((Fintype.card k : ℝ) ^ n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let ψ₁ := canonicalAddChar p n k
  have hconj : (↑(‖gaussSum χ ψ₁‖ ^ 2) : ℂ) = gaussSum χ ψ₁ * gaussSum χ⁻¹ ψ₁⁻¹ := by
    rw [← star_gaussSum_eq, ← starRingEnd_apply, Complex.ofReal_pow, Complex.mul_conj']
  have hexpand : gaussSum χ ψ₁ * gaussSum χ⁻¹ ψ₁⁻¹ =
      ∑ w : (TruncatedWittVector p n k)ˣ,
        χ w * gaussSum (1 : MulChar (TruncatedWittVector p n k) ℂ) (ψ₁.mulShift ((w : _) - 1)) := by
    rw [gaussSum, gaussSum,
      ← sum_units_eq_sum (fun x ↦ χ x * ψ₁ x)
        (fun x hx ↦ by rw [MulChar.map_nonunit χ hx, zero_mul]),
      ← sum_units_eq_sum (fun y ↦ χ⁻¹ y * ψ₁⁻¹ y)
        (fun y hy ↦ by rw [MulChar.map_nonunit χ⁻¹ hy, zero_mul]),
      Finset.sum_mul_sum, Finset.sum_comm]
    have hreidx : ∀ v : (TruncatedWittVector p n k)ˣ,
        (∑ u : (TruncatedWittVector p n k)ˣ, χ u * ψ₁ u * (χ⁻¹ v * ψ₁⁻¹ v)) =
          ∑ w : (TruncatedWittVector p n k)ˣ, χ (w * v) * ψ₁ (w * v) * (χ⁻¹ v * ψ₁⁻¹ v) :=
      fun v ↦ (Equiv.sum_comp (Equiv.mulRight v)
        (fun w : (TruncatedWittVector p n k)ˣ ↦ χ w * ψ₁ w * (χ⁻¹ v * ψ₁⁻¹ v))).symm
    rw [Finset.sum_congr rfl fun v _ ↦ hreidx v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [gaussSum, ← sum_units_eq_sum
      (fun y ↦ (1 : MulChar (TruncatedWittVector p n k) ℂ) y * ψ₁.mulShift ((w : _) - 1) y)
      (fun y hy ↦ by rw [MulChar.map_nonunit _ hy, zero_mul]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MulChar.one_apply v.isUnit, one_mul, map_mul, mul_mul_mul_comm]
    have hχ_cancel : χ w * χ v * χ⁻¹ v = χ w := by
      rw [mul_assoc, MulChar.inv_apply_eq_inv',
        mul_inv_cancel₀ (χ.apply_ne_zero_iff.mpr v.isUnit), mul_one]
    have hψ_comb : ψ₁ ((w : _) * v) * ψ₁⁻¹ v = ψ₁.mulShift ((w : _) - 1) v := by
      rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, AddChar.mulShift_apply, sub_mul, one_mul,
        sub_eq_add_neg]
    rw [hχ_cancel, hψ_comb]
  have hpoint : ∀ w : (TruncatedWittVector p n k)ˣ,
      χ w * gaussSum (1 : MulChar (TruncatedWittVector p n k) ℂ) (ψ₁.mulShift ((w : _) - 1)) =
        (if w = 1 then ((Fintype.card k : ℂ) ^ n) else 0) +
          (if w ∈ principalUnitSubgroup p n k (n - 1) then
            -((Fintype.card k : ℂ) ^ (n - 1)) * χ w
          else 0) := by
    intro w
    change χ w * gaussSum (1 : MulChar (TruncatedWittVector p n k) ℂ)
      ((canonicalAddChar p n k).mulShift ((w : TruncatedWittVector p n k) - 1)) = _
    rw [gaussSum_one_mulShift hn ((w : TruncatedWittVector p n k) - 1)]
    have hw1 : (w : TruncatedWittVector p n k) - 1 = 0 ↔ w = 1 := by
      rw [sub_eq_zero, ← Units.val_one, Units.ext_iff]
    have hw_mem : (w : TruncatedWittVector p n k) - 1 ∈
        Ideal.span {(p : TruncatedWittVector p n k) ^ (n - 1)} ↔
        w ∈ principalUnitSubgroup p n k (n - 1) := by
      rw [mem_principalUnitSubgroup_iff_exists_add_pow_p (Nat.sub_le n 1),
        Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mp hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, sub_eq_iff_eq_add'.mpr hy⟩⟩
    by_cases h1 : w = 1
    · subst h1
      have hmem1 : (1 : (TruncatedWittVector p n k)ˣ) ∈ principalUnitSubgroup p n k (n - 1) :=
        Subgroup.one_mem _
      rw [ite_eq_left (hw1.mpr rfl), ite_eq_left rfl, ite_eq_left hmem1, Units.val_one, map_one,
        one_mul, Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le n 1)),
        Nat.cast_pow, Nat.cast_pow]
      ring
    · rw [ite_eq_right (mt hw1.mp h1), ite_eq_right h1, zero_add]
      by_cases hm : w ∈ principalUnitSubgroup p n k (n - 1)
      · rw [ite_eq_left (hw_mem.mpr hm), ite_eq_left hm]; ring
      · rw [ite_eq_right (mt hw_mem.mp hm), ite_eq_right hm, mul_zero]
  have hsum_U : ∑ w ∈ Finset.univ.filter (· ∈ principalUnitSubgroup p n k (n - 1)), χ w = 0 := by
    have hnot := isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred.mp hχ
    simp only [isTrivialOnPrincipalUnit_iff, not_forall] at hnot
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hnot
    have hreidx : χ w₀ * ∑ w ∈ Finset.univ.filter (· ∈ principalUnitSubgroup p n k (n - 1)), χ w =
        ∑ w ∈ Finset.univ.filter (· ∈ principalUnitSubgroup p n k (n - 1)), χ w := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w _ ↦ w₀ * w)
        (fun w hw ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Subgroup.mul_mem _ hw₀_mem (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun w hw ↦ ⟨w₀⁻¹ * w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₀_mem)
            (Finset.mem_filter.mp hw).2⟩, mul_inv_cancel_left w₀ w⟩)
        (fun w _ ↦ by rw [Units.val_mul, map_mul])
    exact eq_zero_of_mul_eq_self_left hw₀_ne hreidx
  have htot : (↑(‖gaussSum χ ψ₁‖ ^ 2) : ℂ) = ((Fintype.card k : ℂ) ^ n) := by
    rw [hconj, hexpand]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : (TruncatedWittVector p n k)ˣ)]
    simp only [Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ w : (TruncatedWittVector p n k)ˣ,
        if w ∈ principalUnitSubgroup p n k (n - 1) then -((Fintype.card k : ℂ) ^ (n - 1)) * χ w
        else 0) =
        -((Fintype.card k : ℂ) ^ (n - 1)) *
          ∑ w ∈ Finset.univ.filter (· ∈ principalUnitSubgroup p n k (n - 1)), χ w := by
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [h2, hsum_U, mul_zero, add_zero]
  exact_mod_cast htot

/-- **Modulus of a primitive Galois-ring Gauss sum**: if `1 ≤ n`, `χ` is primitive, and
`u : W_n(k)ˣ`, then `‖G(χ, ψ_u)‖ = √((Fintype.card k) ^ n)`. -/
theorem norm_gaussSum_of_primitive [Field k] [Fintype k] [CharP k p] (hn : 1 ≤ n)
    {χ : MulChar (TruncatedWittVector p n k) ℂ} (hχ : IsPrimitiveMulChar χ)
    (u : (TruncatedWittVector p n k)ˣ) :
    ‖gaussSum χ ((canonicalAddChar p n k).mulShift u)‖ =
      Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
  have h1 : (u : TruncatedWittVector p n k) = 1 * u := (one_mul _).symm
  rw [h1, norm_gaussSum_mulShift_unit, AddChar.mulShift_one,
    ← Real.sqrt_sq (norm_nonneg _), norm_gaussSum_sq_of_primitive hn hχ]

private theorem gaussSum_eq_zero_of_isTrivialOnPrincipalUnit_pred [Field k] [Fintype k] [CharP k p]
    {m : ℕ} (hm : 2 ≤ m) {χ : MulChar (TruncatedWittVector p m k) ℂ}
    (hχ : IsTrivialOnPrincipalUnit χ (m - 1)) :
    gaussSum χ (canonicalAddChar p m k) = 0 := by
  classical
  have hm1_pos : 1 ≤ m - 1 := by omega
  have hm_le : m - 1 ≤ m := Nat.sub_le m 1
  let proj := truncate (p := p) (R := k) hm_le
  let ψ₁ := canonicalAddChar p m k
  have hproj_zero : ∀ d : TruncatedWittVector p m k,
      d ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ (m - 1)} → proj d = 0 := fun d hd ↦ by
    ext i
    rw [coeff_truncate, coeff_zero]
    exact (mem_ideal_pow_p_iff_coeff_zero hm_le d).mp hd ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ i.2
  rw [gaussSum, ← Finset.sum_fiberwise Finset.univ proj (fun x ↦ χ x * ψ₁ x)]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : IsUnit y
  · obtain ⟨x₀, hx₀⟩ := truncate_surjective hm_le y
    have hx₀_unit : IsUnit x₀ := (isUnit_truncate_iff hm1_pos hm_le x₀).mp (hx₀ ▸ hy)
    let I_fin := Finset.univ.filter (fun d : TruncatedWittVector p m k ↦
      d ∈ Ideal.span {(p : TruncatedWittVector p m k) ^ (m - 1)})
    have hbij : ∑ x ∈ Finset.univ.filter (fun x ↦ proj x = y), χ x * ψ₁ x =
        ∑ d ∈ I_fin, χ (x₀ + d) * ψ₁ (x₀ + d) := by
      refine Finset.sum_bij (fun x _ ↦ x - x₀) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun d hd ↦ ⟨x₀ + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [map_add, hx₀, hproj_zero d (Finset.mem_filter.mp hd).2, add_zero]⟩,
          add_sub_cancel_left x₀ d⟩) (fun x _ ↦ by rw [add_sub_cancel])
      intro x hx
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_ideal_pow_p_iff_coeff_zero hm_le _).mpr fun i hi ↦ ?_⟩
      have hc := congrArg (coeff ⟨i.1, hi⟩)
        (show proj (x - x₀) = 0 by rw [map_sub, (Finset.mem_filter.mp hx).2, hx₀, sub_self])
      rwa [coeff_truncate, coeff_zero] at hc
    rw [hbij]
    have hterm : ∀ d ∈ I_fin, χ (x₀ + d) * ψ₁ (x₀ + d) = (χ x₀ * ψ₁ x₀) * ψ₁ d := by
      intro d hd
      have hprojd := hproj_zero d (Finset.mem_filter.mp hd).2
      have hxd_unit : IsUnit (x₀ + d) := (isUnit_truncate_iff hm1_pos hm_le (x₀ + d)).mp
        (by rw [map_add, hx₀, hprojd, add_zero]; exact hy)
      let w : (TruncatedWittVector p m k)ˣ := hx₀_unit.unit⁻¹ * hxd_unit.unit
      have hx_eq : x₀ + d = (hx₀_unit.unit : _) * w := by
        dsimp only [w]
        rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, IsUnit.unit_spec]
      have hw_mem : w ∈ principalUnitSubgroup p m k (m - 1) := by
        rw [mem_principalUnitSubgroup_iff_of_le hm_le]
        have hproj_mul : proj (hx₀_unit.unit : TruncatedWittVector p m k) * proj w =
            proj (hx₀_unit.unit : TruncatedWittVector p m k) * 1 := by
          rw [← map_mul, ← hx_eq, map_add, hx₀, hprojd, add_zero, mul_one, IsUnit.unit_spec, hx₀]
        have hu_proj : IsUnit (proj (hx₀_unit.unit : TruncatedWittVector p m k)) := by
          rwa [IsUnit.unit_spec, hx₀]
        exact hu_proj.mul_left_cancel hproj_mul
      have hχ_eq : χ (x₀ + d) = χ x₀ := by
        rw [hx_eq, map_mul, hχ w hw_mem, mul_one, IsUnit.unit_spec]
      rw [hχ_eq, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_ideal_pow_p_canonicalAddChar (Nat.sub_lt (by omega) zero_lt_one), mul_zero]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot : ¬ IsUnit x :=
      mt (isUnit_truncate_iff hm1_pos hm_le x).mpr ((Finset.mem_filter.mp hx).2 ▸ hy)
    rw [MulChar.map_nonunit χ hnot, zero_mul]

/-- **Complete Gauss sum modulus evaluation**: for nontrivial `χ : MulChar (W_n(k)) ℂ` (`χ ≠ 1`),
`k_exp < n`, and `u : W_n(k)ˣ`,
`‖G(χ, ψ_{p ^ k_exp * u})‖ = √((Fintype.card k) ^ (n + k_exp))` if `χ` is `(n - k_exp)`-trivial,
and `0` otherwise. -/
theorem norm_gaussSum_mulShift_pow_p_mul_unit [Field k] [Fintype k] [CharP k p]
    {χ : MulChar (TruncatedWittVector p n k) ℂ} (hχ : χ ≠ 1) {k_exp : ℕ} (hk : k_exp < n)
    (u : (TruncatedWittVector p n k)ˣ) :
    ‖gaussSum χ ((canonicalAddChar p n k).mulShift ((p : TruncatedWittVector p n k) ^ k_exp * u))‖ =
      by classical exact
        if IsExactTrivialLevel χ (n - k_exp) then
          Real.sqrt ((Fintype.card k : ℝ) ^ (n + k_exp))
        else 0 := by
  classical
  rw [norm_gaussSum_mulShift_unit]
  let m := n - k_exp
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ n := Nat.sub_le n k_exp
  by_cases htriv : IsTrivialOnPrincipalUnit χ m
  · rw [gaussSum_mulShift_pow_p_of_trivial hk htriv]
    let χ' := deflateMulChar hm1 hm_le χ htriv
    by_cases hprim : IsPrimitiveMulChar χ'
    · have hexact : IsExactTrivialLevel χ m :=
        (isPrimitiveMulChar_deflateMulChar_iff hm1 hm_le χ htriv).mp hprim
      have hprim_norm : ‖gaussSum χ' (canonicalAddChar p m k)‖ =
          Real.sqrt ((Fintype.card k : ℝ) ^ m) := by
        simpa [Units.val_one, AddChar.mulShift_one] using norm_gaussSum_of_primitive hm1 hprim 1
      rw [ite_eq_left hexact, norm_mul, norm_pow, Complex.norm_natCast, hprim_norm]
      have hpos : 0 ≤ (Fintype.card k : ℝ) ^ k_exp := pow_nonneg (Nat.cast_nonneg _) k_exp
      rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, ← pow_add]
      congr 2; omega
    · have hexact : ¬ IsExactTrivialLevel χ m :=
        mt (isPrimitiveMulChar_deflateMulChar_iff hm1 hm_le χ htriv).mpr hprim
      rw [ite_eq_right hexact]
      have hm2 : 2 ≤ m := by
        by_contra! hlt
        apply hprim
        have : NeZero m := ⟨by omega⟩
        rw [isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred,
          show m - 1 = 0 by omega, isTrivialOnPrincipalUnit_zero_iff]
        intro h1
        apply hχ
        rw [← inflateMulChar_deflateMulChar hm1 hm_le χ htriv]
        change inflateMulChar hm1 hm_le χ' = 1
        rw [h1, map_one]
      have htriv_pred : IsTrivialOnPrincipalUnit χ' (m - 1) := by
        by_contra hnot
        have : NeZero m := ⟨by omega⟩
        exact hprim (isPrimitiveMulChar_iff_not_isTrivialOnPrincipalUnit_pred.mpr hnot)
      rw [gaussSum_eq_zero_of_isTrivialOnPrincipalUnit_pred hm2 htriv_pred, mul_zero, norm_zero]
  · have hexact : ¬ IsExactTrivialLevel χ m :=
      fun hex ↦ htriv ((isExactTrivialLevel_iff_of_ne_zero (by omega)).mp hex).1
    rw [ite_eq_right hexact, gaussSum_mulShift_pow_p_of_not_trivial hk htriv, norm_zero]

end GaussSums

end PaperLib.TruncatedWittVector
