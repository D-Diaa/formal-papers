module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.FieldTheory.FiniteDirection.Defs
public import PaperLib.FieldTheory.FiniteDirection.PartialRedei

import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel
import PaperLib.NumberTheory.MulChar.WeilPolynomialBound
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Negated-Square Carlitz–McConnel Theorem and Partial Rédei Quotient Factorization

This module formalizes under standard Lean axioms the odd-characteristic negated-square extension
of the Carlitz–McConnel theorem together with Frobenius-descent absolute irreducibility and unique
extension from linear factors for the bivariate partial Rédei quotient:

1. **Carlitz–McConnel theorem for negated-square directions
   (`FiniteField.exists_mul_pow_char_add_const_of_directionSet_subset_neg_sq`)**: over a finite
   field `F` with `ringChar F ≠ 2`, if `directionSet f ⊆ {d : F | IsSquare (-d)}` (allowing
   `0 ∈ directionSet f`), then `f x = s * x ^ (ringChar F ^ h) + t` with `ringChar F ^ h < |F|`
   and `IsSquare (-s)`, proved by combining the BBBSSz–Ball affine-additive theorem, an exact
   quadratic character sum kernel-obstruction ruling out nontrivial kernels, and Carlitz–McConnel.
2. **Frobenius-descent absolute irreducibility and linear-factor extension
   (`FiniteField.isAbsolutelyIrreducible_of_irreducible_dvd_Q`,
   `FiniteField.partialRedei_extension_of_linear_factors`)**: absolute irreducibility over
   `AlgebraicClosure F` for monic irreducible divisors of `Q = (X ^ q - X) /ₘ partialRedeiH S g`
   of `X`-degree `d ≥ 2`, and unique extension of `g|_S` whenever `Q` splits into linear `X`-factors
   and `|F \ D_{S, g}| > |F| - |S|`.

## Main declarations

* `FiniteField.exists_mul_pow_char_add_const_of_directionSet_subset_neg_sq`: generalized
  Carlitz–McConnel theorem for `directionSet f ⊆ {d : F | IsSquare (-d)}` in odd characteristic.
* `FiniteField.isAbsolutelyIrreducible_of_irreducible_dvd_Q`: absolute irreducibility of monic
  irreducible divisors of `(X ^ q - X) /ₘ partialRedeiH S g` of `X`-degree `d ≥ 2`.
* `FiniteField.partialRedei_extension_of_linear_factors`: unique extension of `g|_S` preserving
  `partialDirectionSet S g` when all monic irreducible factors of `Q` have `X`-degree `1`.
-/

@[expose] public section

open scoped Polynomial Polynomial.Bivariate IntermediateField

namespace FiniteField

/-! ### 1. Negated-Square Cardinality and Generalized Carlitz–McConnel Theorem -/

section NegatedSquareCarlitzMcConnel

private lemma odd_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) : Odd (Fintype.card F) := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard]
  exact (hp.eq_two_or_odd'.resolve_left hchar).pow

private lemma neg_sq_set_eq_insert_image_powSet (F : Type*) [Field F] :
    {d : F | IsSquare (-d)} = insert 0 (Neg.neg '' powSet F 2) := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, mem_powSet]
  constructor
  · rintro ⟨r, hr⟩
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hd
        linear_combination -hr
      refine ⟨-d, ⟨r, hr0, by rw [sq]; exact hr.symm⟩, neg_neg d⟩
  · rintro (rfl | ⟨y, ⟨r, _, rfl⟩, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨r, by ring⟩

private lemma ncard_neg_sq_set {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) :
    ({d : F | IsSquare (-d)} : Set F).ncard = (Fintype.card F + 1) / 2 := by
  have hodd : Odd (Fintype.card F) := odd_card_of_ringChar_ne_two hchar
  have hdvd : 2 ∣ Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]
    rcases hodd with ⟨m, hm⟩
    omega
  have h0_not : (0 : F) ∉ Neg.neg '' powSet F 2 := by
    rintro ⟨y, hy, hy0⟩
    exact zero_notMem_powSet ((neg_eq_zero.mp hy0) ▸ hy)
  rw [neg_sq_set_eq_insert_image_powSet, Set.ncard_insert_of_notMem h0_not (Set.toFinite _),
    Set.ncard_image_of_injective _ neg_injective, ncard_powSet zero_lt_two hdvd,
    Nat.card_eq_fintype_card]
  rcases hodd with ⟨m, hm⟩
  omega

/-- **Carlitz–McConnel Theorem for Negated-Square Directions**: over a finite field `F` of odd
characteristic (`ringChar F ≠ 2`), if `directionSet f ⊆ {d : F | IsSquare (-d)}` (allowing `0` to
be a determined direction), then there exist `s, t : F` and `h : ℕ` with
`ringChar F ^ h < Fintype.card F` (equivalently `h < n` whenever `Fintype.card F = ringChar F ^ n`)
and `IsSquare (-s)` such that `f x = s * x ^ (ringChar F ^ h) + t` for all `x : F`. -/
theorem exists_mul_pow_char_add_const_of_directionSet_subset_neg_sq
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {f : F → F}
    (hD : directionSet f ⊆ {d : F | IsSquare (-d)}) :
    ∃ (s t : F) (h : ℕ),
      ringChar F ^ h < Fintype.card F ∧
      (∀ n : ℕ, Fintype.card F = ringChar F ^ n → h < n) ∧
      IsSquare (-s) ∧
      ∀ x : F, f x = s * x ^ (ringChar F ^ h) + t := by
  classical
  set p := ringChar F
  set q := Fintype.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have hodd : Odd q := odd_card_of_ringChar_ne_two hchar
  have hq_ge3 : 3 ≤ q := by
    have hgt1 : 1 < q := Fintype.one_lt_card
    rcases hodd with ⟨m, hm⟩
    omega
  have hD_le : (directionSet f).ncard ≤ (Nat.card F + 1) / 2 := by
    rw [Nat.card_eq_fintype_card, ← ncard_neg_sq_set hchar]
    exact Set.ncard_le_ncard hD (Set.toFinite _)
  obtain ⟨L, t, hf_eq⟩ := exists_addMonoidHom_add_const_of_ncard_directionSet_le_div hD_le
  have hDL_eq : directionSet L = directionSet f := by
    have hfun : f = fun x ↦ 1 * L x + 0 * x + t := funext fun x ↦ by
      rw [one_mul, zero_mul, add_zero, hf_eq x]
    rw [hfun, directionSet_affine 1 0 t L]
    ext d; simp
  have hDL : directionSet L ⊆ {d : F | IsSquare (-d)} := hDL_eq.symm ▸ hD
  by_cases hL0 : ∀ x : F, L x = 0
  · refine ⟨0, t, 0, by simp; omega, fun n hn ↦ ?_, ⟨0, by simp⟩,
      fun x ↦ by simp [hf_eq x, hL0 x]⟩
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rw [pow_zero, ← hn]; omega)
  · push Not at hL0
    obtain ⟨x₁, hx₁⟩ := hL0
    -- Rule out `0 ∈ directionSet L` using `MulChar.sum_quadraticChar_quadratic`.
    have h0_not : (0 : F) ∉ directionSet L := by
      intro h0
      obtain ⟨u₁, u₂, hu_ne, hu_eq⟩ := mem_directionSet_iff_exists_eq.mp h0
      simp only [zero_mul, sub_zero] at hu_eq
      set u₀ : F := u₁ - u₂
      have hu₀_ne : u₀ ≠ 0 := sub_ne_zero.mpr hu_ne
      have hLu₀ : L u₀ = 0 := by
        dsimp only [u₀]
        rw [map_sub, hu_eq, sub_self]
      let Kfin : Finset F := Finset.univ.filter fun x : F ↦ L x = 0
      have h2K : 2 * Kfin.card ≤ q := by
        have hdisj : Disjoint Kfin (Kfin.image fun x ↦ x₁ + x) := by
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₂
          have hyL : L (x₁ + x) = 0 := (Finset.mem_filter.mp hy₁).2
          have hxL : L x = 0 := (Finset.mem_filter.mp hx).2
          rw [map_add, hxL, add_zero] at hyL
          exact hx₁ hyL
        have hcard_img : (Kfin.image fun x ↦ x₁ + x).card = Kfin.card :=
          Finset.card_image_of_injective _ (add_right_injective x₁)
        have hle := Finset.card_le_univ (Kfin ∪ Kfin.image fun x ↦ x₁ + x)
        rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle
        change 2 * Kfin.card ≤ q
        omega
      have hsum_eval := MulChar.sum_quadraticChar_quadratic hchar (one_ne_zero : (1 : F) ≠ 0) u₀ 0
      have hdisc_ne : u₀ ^ 2 - 4 * 1 * 0 ≠ 0 := by simpa using pow_ne_zero 2 hu₀_ne
      rw [ite_eq_right hdisc_ne, map_one] at hsum_eval
      -- Outside `Kfin`, `1 * x ^ 2 + u₀ * x + 0 = x * (x + u₀)` is a nonzero square!
      have hout_one : ∀ x ∈ Kfinᶜ, quadraticChar F (1 * x ^ 2 + u₀ * x + 0) = 1 := by
        intro x hx
        have hLx : L x ≠ 0 := by simpa [Kfin] using hx
        have hx0 : x ≠ 0 := fun h ↦ hLx (by rw [h, map_zero])
        have hxu0 : x + u₀ ≠ 0 := fun h ↦ hLx (by
          have h1 : L (x + u₀) = 0 := by rw [h, map_zero]
          rwa [map_add, hLu₀, add_zero] at h1)
        have hd₁ : L x / x ∈ directionSet L :=
          ⟨x, 0, hx0, by rw [map_zero, sub_zero, sub_zero]⟩
        have hd₂ : L x / (x + u₀) ∈ directionSet L :=
          ⟨x + u₀, 0, hxu0, by rw [map_add, hLu₀, add_zero, map_zero, sub_zero, sub_zero]⟩
        obtain ⟨r₁, hr₁⟩ := hDL hd₁
        obtain ⟨r₂, hr₂⟩ := hDL hd₂
        have hr₁_ne : r₁ ≠ 0 :=
          fun h ↦ div_ne_zero hLx hx0 (neg_eq_zero.mp (by rw [hr₁, h, mul_zero]))
        have hr₂_ne : r₂ ≠ 0 :=
          fun h ↦ div_ne_zero hLx hxu0 (neg_eq_zero.mp (by rw [hr₂, h, mul_zero]))
        have hprod_sq : 1 * x ^ 2 + u₀ * x + 0 = (L x / (r₁ * r₂)) ^ 2 := by
          have hmul : (r₁ * r₁) * (r₂ * r₂) = (-(L x / x)) * (-(L x / (x + u₀))) := by
            rw [← hr₁, ← hr₂]
          have hxx : x * (x + u₀) * (r₁ * r₂) ^ 2 = (L x) ^ 2 := by
            calc x * (x + u₀) * (r₁ * r₂) ^ 2
                = x * (x + u₀) * ((r₁ * r₁) * (r₂ * r₂)) := by ring
              _ = x * (x + u₀) * ((-(L x / x)) * (-(L x / (x + u₀)))) := by rw [hmul]
              _ = (L x) ^ 2 := by field_simp [hx0, hxu0]
          have hr12 : (r₁ * r₂) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr₁_ne hr₂_ne)
          rw [div_pow, eq_div_iff hr12]
          linear_combination hxx
        rw [hprod_sq]
        exact quadraticChar_sq_one' (div_ne_zero hLx (mul_ne_zero hr₁_ne hr₂_ne))
      -- Inside `Kfin`, `0` and `-u₀` are distinct zeros of `x ^ 2 + u₀ * x`.
      have h0_mem : (0 : F) ∈ Kfin := by simp [Kfin]
      have hnu_mem : -u₀ ∈ Kfin.erase 0 := by
        rw [Finset.mem_erase]
        exact ⟨neg_ne_zero.mpr hu₀_ne, by simp [Kfin, hLu₀]⟩
      have hK_ge2 : 2 ≤ Kfin.card := by
        have hpos : 1 ≤ (Kfin.erase 0).card := Finset.card_pos.mpr ⟨-u₀, hnu_mem⟩
        have her := Finset.card_erase_of_mem h0_mem
        omega
      let Krest : Finset F := (Kfin.erase 0).erase (-u₀)
      have hsum_K : (∑ x ∈ Kfin, quadraticChar F (1 * x ^ 2 + u₀ * x + 0)) =
          ∑ x ∈ Krest, quadraticChar F (1 * x ^ 2 + u₀ * x + 0) := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have h0_val : quadraticChar F (1 * (0 : F) ^ 2 + u₀ * 0 + 0) = 0 := by simp
        rw [h0_val, zero_add, ← Finset.add_sum_erase _ _ hnu_mem]
        have hnu_val : quadraticChar F (1 * (-u₀) ^ 2 + u₀ * (-u₀) + 0) = 0 := by
          have : 1 * (-u₀) ^ 2 + u₀ * (-u₀) + 0 = 0 := by ring
          rw [this, quadraticChar_zero]
        rw [hnu_val, zero_add]
      have hKrest_ge : -((Krest.card : ℤ)) ≤
          ∑ x ∈ Krest, quadraticChar F (1 * x ^ 2 + u₀ * x + 0) := by
        have hterm : ∀ x ∈ Krest, (-1 : ℤ) ≤ quadraticChar F (1 * x ^ 2 + u₀ * x + 0) := by
          intro x _
          by_cases hx0 : 1 * x ^ 2 + u₀ * x + 0 = 0
          · rw [hx0, quadraticChar_zero]; omega
          · rcases quadraticChar_dichotomy hx0 with h | h <;> omega
        calc -((Krest.card : ℤ)) = ∑ _x ∈ Krest, (-1 : ℤ) := by simp
          _ ≤ ∑ x ∈ Krest, quadraticChar F (1 * x ^ 2 + u₀ * x + 0) := Finset.sum_le_sum hterm
      have hKrest_card : Krest.card = Kfin.card - 2 := by
        dsimp only [Krest]
        rw [Finset.card_erase_of_mem hnu_mem, Finset.card_erase_of_mem h0_mem]
        omega
      have hKc_card : Kfinᶜ.card = q - Kfin.card := Finset.card_compl Kfin
      have hsum_split : (∑ x : F, quadraticChar F (1 * x ^ 2 + u₀ * x + 0)) =
          (∑ x ∈ Kfin, quadraticChar F (1 * x ^ 2 + u₀ * x + 0)) +
            ∑ x ∈ Kfinᶜ, quadraticChar F (1 * x ^ 2 + u₀ * x + 0) := by
        rw [Finset.sum_add_sum_compl]
      have hout_sum : (∑ x ∈ Kfinᶜ, quadraticChar F (1 * x ^ 2 + u₀ * x + 0)) =
          (Kfinᶜ.card : ℤ) := by
        rw [Finset.sum_congr rfl hout_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_split, hsum_K, hout_sum, hKc_card] at hsum_eval
      have hKfin_le : Kfin.card ≤ q := by
        change Kfin.card ≤ Fintype.card F
        exact Finset.card_le_univ Kfin
      omega
    -- Apply Carlitz–McConnel to `-L`.
    have hneg_sub : directionSet (fun x : F ↦ -L x) ⊆ powSet F 2 := by
      intro d hd
      obtain ⟨x, y, hxy, rfl⟩ := mem_directionSet.mp hd
      have hmemL : (L x - L y) / (x - y) ∈ directionSet L := ⟨x, y, hxy, rfl⟩
      have hne0 : (L x - L y) / (x - y) ≠ 0 := fun h ↦ h0_not (h ▸ hmemL)
      have heq_neg : (-L x - -L y) / (x - y) = -((L x - L y) / (x - y)) := by ring
      rw [heq_neg, mem_powSet]
      obtain ⟨r, hr⟩ := hDL hmemL
      have hr0 : r ≠ 0 := fun h ↦ hne0 (neg_eq_zero.mp (by rw [hr, h, mul_zero]))
      exact ⟨r, hr0, by rw [sq]; exact hr.symm⟩
    have hdvd2 : 2 ∣ Nat.card F - 1 := by
      rw [Nat.card_eq_fintype_card]
      rcases hodd with ⟨m, hm⟩
      omega
    obtain ⟨k, a, b, hnegL⟩ :=
      exists_const_add_mul_pow_char_of_directionSet_subset_powSet one_lt_two hdvd2 hneg_sub
    have ha0 : a = 0 := by
      have h0 := hnegL 0
      rw [map_zero, neg_zero, zero_pow (pow_ne_zero k hp.ne_zero), mul_zero, add_zero] at h0
      exact h0.symm
    obtain ⟨n, _, hcard_n⟩ := FiniteField.card F p
    have hn_pos : 0 < (n : ℕ) := n.pos
    set h := k % (n : ℕ)
    have hh_lt : h < (n : ℕ) := Nat.mod_lt k hn_pos
    have hph_lt : p ^ h < q := by
      rw [show q = p ^ (n : ℕ) from hcard_n]
      exact Nat.pow_lt_pow_right hp.one_lt hh_lt
    have hpow_mod : ∀ x : F, x ^ (p ^ k) = x ^ (p ^ h) := fun x ↦ by
      have hper : ∀ m : ℕ, x ^ (p ^ ((n : ℕ) * m)) = x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard_n, FiniteField.pow_card]
      conv_lhs => rw [← Nat.div_add_mod k (n : ℕ)]
      rw [pow_add, pow_mul, hper (k / (n : ℕ))]
    set s : F := -b
    have hL_form : ∀ x : F, L x = s * x ^ (p ^ h) := fun x ↦ by
      have hx := hnegL x
      rw [ha0, zero_add, hpow_mod x] at hx
      dsimp only [s]
      linear_combination -hx
    have hs_mem : s ∈ directionSet L := by
      refine ⟨1, 0, one_ne_zero, ?_⟩
      rw [hL_form 1, map_zero, sub_zero, sub_zero, one_pow, mul_one, div_one]
    exact ⟨s, t, h, hph_lt,
      fun m hm ↦ (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hm ▸ hph_lt),
      hDL hs_mem, fun x ↦ by rw [hf_eq x, hL_form x]⟩

end NegatedSquareCarlitzMcConnel

/-! ### 2. Frobenius Descent for Absolute Irreducibility of Quotient Factors -/

section FrobeniusDescent

open _root_.Polynomial

/-- **Absolute Irreducibility by Frobenius Descent**: if `F₀ ∈ F[Y][X]` is monic and irreducible
of `X`-degree `d ≥ 2` and divides `Q = (X^q - X) /ₘ H(X, Y)`, then `F₀` is irreducible over
`AlgebraicClosure F` (and hence `Bivariate.equivMvPolynomial F F₀` is absolutely irreducible). -/
lemma isAbsolutelyIrreducible_of_irreducible_dvd_Q {F : Type*} [Field F] [Fintype F]
    {S : Finset F} (hS2 : 2 ≤ S.card) (hS_lt : S.card < Fintype.card F)
    (g : F → F) {F₀ : (F[X])[X]} (hF₀_mon : F₀.Monic) (hF₀_irr : Irreducible F₀)
    (hF₀_deg : 2 ≤ F₀.natDegree)
    (hF₀_dvd : F₀ ∣ (X ^ Fintype.card F - X) /ₘ (partialRedeiH S g)) :
    (Bivariate.equivMvPolynomial F F₀).IsAbsolutelyIrreducible := by
  classical
  set q := Fintype.card F
  set L := AlgebraicClosure F
  set fL := algebraMap F L
  have hQ_dvd_L : F₀.map (mapRingHom fL) ∣
      ((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL) := map_dvd _ hF₀_dvd
  have hF₀L_mon : (F₀.map (mapRingHom fL)).Monic := hF₀_mon.map _
  have hF₀L_ne : F₀.map (mapRingHom fL) ≠ 0 := hF₀L_mon.ne_zero
  rw [MvPolynomial.isAbsolutelyIrreducible_iff,
    ← MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial L).symm]
  have hmap_eq : (Bivariate.equivMvPolynomial L).symm
      ((Bivariate.equivMvPolynomial F F₀).map fL) = F₀.map (mapRingHom fL) := by
    apply (Bivariate.equivMvPolynomial L).injective
    rw [AlgEquiv.apply_symm_apply]
    ext s
    rw [MvPolynomial.coeff_map, coeff_equivMvPolynomial, coeff_equivMvPolynomial,
      coeff_map, coe_mapRingHom, coeff_map]
  rw [hmap_eq]
  obtain ⟨A₀, hA₀_irr, hA₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by
      have hdeg0 := natDegree_eq_zero_of_isUnit hu
      rw [hF₀_mon.natDegree_map] at hdeg0
      omega)
    hF₀L_ne
  obtain ⟨B₀, hF₀_AB₀⟩ := hA₀_dvd
  have hA₀_lc_deg0 : A₀.leadingCoeff.natDegree = 0 := by
    have hlc_prod : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hF₀_AB₀, hF₀L_mon.leadingCoeff]
    have hA₀_ne : A₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA₀_irr.ne_zero
    have hB₀_ne : B₀.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul (hF₀_AB₀ ▸ hF₀L_ne))
    have hsum := congrArg natDegree hlc_prod
    rw [natDegree_mul hA₀_ne hB₀_ne, natDegree_one] at hsum
    omega
  set cA : L := A₀.leadingCoeff.coeff 0
  have hcA_ne : cA ≠ 0 := fun h0 ↦ by
    have h0' : A₀.leadingCoeff = 0 := by
      rw [eq_C_of_natDegree_eq_zero hA₀_lc_deg0, show A₀.leadingCoeff.coeff 0 = cA from rfl,
        h0, _root_.map_zero]
    exact leadingCoeff_ne_zero.mpr hA₀_irr.ne_zero h0'
  set A : (L[X])[X] := C (C cA⁻¹) * A₀
  have hA_mon : A.Monic := by
    have hmul_ne : (C (C cA⁻¹) : (L[X])[X]).leadingCoeff * A₀.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_C, eq_C_of_natDegree_eq_zero hA₀_lc_deg0, ← C_mul,
        inv_mul_cancel₀ hcA_ne, _root_.map_one]
      exact one_ne_zero
    rw [Monic, leadingCoeff_mul' hmul_ne, leadingCoeff_C, eq_C_of_natDegree_eq_zero hA₀_lc_deg0,
      ← C_mul, inv_mul_cancel₀ hcA_ne, _root_.map_one]
  have hu_cA : IsUnit (C (C cA⁻¹) : (L[X])[X]) :=
    isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hcA_ne).isUnit)
  have hA_irr : Irreducible A :=
    Associated.irreducible ⟨hu_cA.unit, mul_comm _ _⟩ hA₀_irr
  have hA_dvd : A ∣ F₀.map (mapRingHom fL) :=
    ⟨C (C cA) * B₀, by
      calc F₀.map (mapRingHom fL) = A₀ * B₀ := hF₀_AB₀
        _ = (C (C cA) * (C (C cA⁻¹) * A₀)) * B₀ := by
            rw [← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ hcA_ne, _root_.map_one,
              _root_.map_one, one_mul]
        _ = A * (C (C cA) * B₀) := by dsimp only [A]; ring⟩
  obtain ⟨B, hF₀_AB⟩ := hA_dvd
  have hB_mon : B.Monic := hA_mon.of_mul_monic_left (hF₀_AB ▸ hF₀L_mon)
  have hA_pos : 1 ≤ A.natDegree := by
    by_contra h0
    have hA1 : A = 1 := hA_mon.natDegree_eq_zero.mp (by omega)
    exact hA_irr.not_isUnit (hA1 ▸ isUnit_one)
  have hQ₀_mon_full : (((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL)).Monic :=
    (coeff_partialRedeiQ_deg_and_top hS2 hS_lt g).1.map (mapRingHom fL)
  have h_tot_le : ∀ {P : (L[X])[X]}, P.Monic →
      P ∣ ((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL) →
      (Bivariate.equivMvPolynomial L P).totalDegree ≤ P.natDegree := by
    intro P hP_m hP_d
    have hQ_coeff_deg :
        ∀ j ≤ (((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL)).natDegree,
          ((((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL)).coeff j).natDegree ≤
            (((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL)).natDegree - j := by
      intro j hj
      have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
      have hdegQ : (((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL)).natDegree =
          q - S.card := by
        rw [haux.1.natDegree_map, haux.2.1]
      rw [hdegQ] at hj ⊢
      rw [coeff_map]
      exact (natDegree_map_le).trans (haux.2.2.2 j hj).1
    exact totalDegree_le_of_coeff_deg_le
      (natDegree_coeff_dvd_le_of_monic_top hP_m hQ₀_mon_full hP_d hQ_coeff_deg) le_rfl
  have hA_dvd_Q : A ∣ ((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL) :=
    dvd_trans ⟨B, hF₀_AB⟩ hQ_dvd_L
  obtain ⟨Q₁, hAQ₁⟩ := hA_dvd_Q
  have hQ₁_mon : Q₁.Monic := hA_mon.of_mul_monic_left (hAQ₁ ▸ hQ₀_mon_full)
  obtain ⟨T₁, _, hT₁_card, hA_top, _⟩ :=
    topHom_factors_of_dvd_Q hS2 hS_lt g hA_mon hQ₁_mon hAQ₁.symm
  obtain ⟨Q₀', hF₀Q₀'⟩ := hQ_dvd_L
  have hQ₀'_mon : Q₀'.Monic := hF₀L_mon.of_mul_monic_left (hF₀Q₀' ▸ hQ₀_mon_full)
  obtain ⟨T_full, _, _, hF₀_top, _⟩ :=
    topHom_factors_of_dvd_Q hS2 hS_lt g hF₀L_mon hQ₀'_mon hF₀Q₀'.symm
  have hB_dvd_Q : B ∣ ((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL) :=
    ⟨A * Q₀', by rw [hF₀Q₀', hF₀_AB]; ring⟩
  obtain ⟨Q₂, hBQ₂⟩ := hB_dvd_Q
  have hQ₂_mon : Q₂.Monic := hB_mon.of_mul_monic_left (hBQ₂ ▸ hQ₀_mon_full)
  obtain ⟨T₂, _, _, hB_top, _⟩ :=
    topHom_factors_of_dvd_Q hS2 hS_lt g hB_mon hQ₂_mon hBQ₂.symm
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
  have hu₀_not_T₂ : u₀ ∉ T₂ := by
    intro hu₀2
    have hAB_tot := h_tot_le hA_mon ⟨Q₁, hAQ₁⟩
    have hB_tot := h_tot_le hB_mon ⟨Q₂, hBQ₂⟩
    have hdeg_AB : A.natDegree + B.natDegree = (F₀.map (mapRingHom fL)).natDegree := by
      rw [hF₀_AB, hA_mon.natDegree_mul hB_mon]
    have hmul_top :
        MvPolynomial.homogeneousComponent A.natDegree (Bivariate.equivMvPolynomial L A) *
          MvPolynomial.homogeneousComponent B.natDegree (Bivariate.equivMvPolynomial L B) =
        MvPolynomial.homogeneousComponent (F₀.map (mapRingHom fL)).natDegree
          (Bivariate.equivMvPolynomial L (F₀.map (mapRingHom fL))) := by
      have h1 := homogeneousComponent_top_mul hAB_tot hB_tot
      rw [hdeg_AB] at h1
      rw [← h1, ← _root_.map_mul (Bivariate.equivMvPolynomial L) A B, ← hF₀_AB]
    rw [hA_top, hB_top, hF₀_top, ← _root_.map_mul] at hmul_top
    have heq_biv := (Bivariate.equivMvPolynomial L).injective hmul_top
    have hsq_dvd : (X + C (C (fL u₀) * X)) ^ 2 ∣ ∏ u ∈ T_full, (X + C (C (fL u) * X)) := by
      rw [← heq_biv, sq]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hu₀) (Finset.dvd_prod_of_mem _ hu₀2)
    have hsq_ev : (X + C (fL u₀) : L[X]) * (X + C (fL u₀) : L[X]) ∣
        ∏ u ∈ T_full, (X + C (fL u) : L[X]) := by
      have h1 := map_dvd (mapRingHom (evalRingHom (1 : L))) hsq_dvd
      have hmap_lin : ∀ u : F,
          (mapRingHom (evalRingHom (1 : L))) (X + C (C (fL u) * X)) = X + C (fL u) := fun u ↦ by
        change (X + C (C (fL u) * X)).map (evalRingHom (1 : L)) = X + C (fL u)
        rw [Polynomial.map_add, map_X, Polynomial.map_C, coe_evalRingHom, eval_mul, eval_C,
          eval_X, mul_one]
      rw [_root_.map_pow, _root_.map_prod, hmap_lin u₀, sq] at h1
      refine h1.trans (dvd_of_eq ?_)
      exact Finset.prod_congr rfl fun u _ ↦ hmap_lin u
    have hprod_neg : (∏ u ∈ T_full, (X + C (fL u) : L[X])) =
        ∏ u ∈ T_full, (X - C (-(fL u)) : L[X]) :=
      Finset.prod_congr rfl fun u _ ↦ by rw [map_neg, sub_neg_eq_add]
    have hsqf : Squarefree (∏ u ∈ T_full, (X + C (fL u) : L[X])) := by
      rw [hprod_neg]
      refine (separable_prod' (fun u _ v _ huv ↦ isCoprime_X_sub_C_of_isUnit_sub <|
        isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ huv (RingHom.injective fL (by
          linear_combination -h)))) fun u _ ↦ ?_).squarefree
      exact separable_X_sub_C
    have hirr_lin : Irreducible (X + C (fL u₀) : L[X]) := by
      simpa only [sub_neg_eq_add, map_neg] using irreducible_X_sub_C (-(fL u₀))
    exact hirr_lin.not_isUnit (hsqf _ hsq_ev)
  have hp_char : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have _ : Fact (ringChar F).Prime := ⟨hp_char⟩
  have _ : CharP F (ringChar F) := ringChar.charP F
  have _ : CharP L (ringChar F) := charP_of_injective_algebraMap fL.injective (ringChar F)
  obtain ⟨m, _, hcard_q⟩ := FiniteField.card F (ringChar F)
  have hpow_fL : ∀ c : F, (fL c) ^ q = fL c := fun c ↦ by
    rw [← _root_.map_pow, FiniteField.pow_card]
  have hfrob_iter : ∀ n : ℕ, ∃ ψ : L →+* L, ∀ z : L, ψ z = z ^ (ringChar F ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨RingHom.id L, fun z ↦ by simp⟩
    | succ n ih =>
      obtain ⟨ψ, hψ⟩ := ih
      refine ⟨(frobenius L (ringChar F)).comp ψ, fun z ↦ ?_⟩
      rw [RingHom.comp_apply, frobenius_def, hψ, ← pow_mul, pow_succ]
  obtain ⟨φ, hφ_iter⟩ := hfrob_iter m
  have hφ_eq : ∀ z : L, φ z = z ^ q := fun z ↦ (hφ_iter z).trans (by rw [← hcard_q])
  have hφ_fix : ∀ c : F, φ (fL c) = fL c := fun c ↦ (hφ_eq (fL c)).trans (hpow_fL c)
  let Φ : (L[X])[X] →+* (L[X])[X] := mapRingHom (mapRingHom φ)
  have hΦ_fix_F₀ : Φ (F₀.map (mapRingHom fL)) = F₀.map (mapRingHom fL) := by
    change (F₀.map (mapRingHom fL)).map (mapRingHom φ) = F₀.map (mapRingHom fL)
    rw [Polynomial.map_map]
    congr 1
    refine Polynomial.ringHom_ext (fun c ↦ ?_) (by simp)
    simp [hφ_fix c]
  have hΦ_dvd : A ∣ Φ A ∨ A ∣ Φ B := by
    have hmul_eq : Φ A * Φ B = A * B := by
      rw [← _root_.map_mul Φ A B, ← hF₀_AB, hΦ_fix_F₀]
    exact hA_irr.prime.dvd_or_dvd (Dvd.intro B hmul_eq.symm)
  have hA_dvd_ΦA : A ∣ Φ A := by
    refine hΦ_dvd.resolve_right fun hAB_dvd ↦ ?_
    obtain ⟨W, hW⟩ := hAB_dvd
    have hΦB_mon : (Φ B).Monic := hB_mon.map _
    have hΦB_dvd_Q : Φ B ∣ ((X ^ q - X) /ₘ (partialRedeiH S g)).map (mapRingHom fL) := by
      have h1 : Φ B ∣ Φ (F₀.map (mapRingHom fL)) := map_dvd Φ ⟨A, by rw [mul_comm, hF₀_AB]⟩
      rw [hΦ_fix_F₀] at h1
      exact dvd_trans h1 ⟨Q₀', hF₀Q₀'⟩
    have hW_mon : W.Monic := hA_mon.of_mul_monic_left (hW ▸ hΦB_mon)
    have hA_tot := h_tot_le hA_mon ⟨Q₁, hAQ₁⟩
    have hW_tot := h_tot_le hW_mon (dvd_trans ⟨A, by rw [mul_comm, hW]⟩ hΦB_dvd_Q)
    have hΦB_deg : (Φ B).natDegree = B.natDegree := by
      change (B.map (mapRingHom φ)).natDegree = B.natDegree
      exact hB_mon.natDegree_map _
    have hdeg_AW : A.natDegree + W.natDegree = B.natDegree := by
      rw [← hΦB_deg, hW, hA_mon.natDegree_mul hW_mon]
    have hmap_hom : ∀ R : (L[X])[X], Bivariate.equivMvPolynomial L (Φ R) =
        (Bivariate.equivMvPolynomial L R).map φ := by
      intro R
      ext s
      rw [MvPolynomial.coeff_map, coeff_equivMvPolynomial, coeff_equivMvPolynomial]
      change ((R.map (mapRingHom φ)).coeff (s 1)).coeff (s 0) = φ ((R.coeff (s 1)).coeff (s 0))
      rw [coeff_map, coe_mapRingHom, coeff_map]
    have hΦ_top : MvPolynomial.homogeneousComponent B.natDegree
          (Bivariate.equivMvPolynomial L (Φ B)) =
        Bivariate.equivMvPolynomial L (∏ u ∈ T₂, (X + C (C (fL u) * X))) := by
      rw [hmap_hom B]
      have hhom_map : MvPolynomial.homogeneousComponent B.natDegree
            ((Bivariate.equivMvPolynomial L B).map φ) =
          (MvPolynomial.homogeneousComponent B.natDegree
            (Bivariate.equivMvPolynomial L B)).map φ := by
        ext s
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent,
          MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hs
        · rfl
        · simp [_root_.map_zero]
      rw [hhom_map, hB_top, ← hmap_hom]
      congr 1
      change (∏ u ∈ T₂, (X + C (C (fL u) * X))).map (mapRingHom φ) = _
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Polynomial.map_add, map_X, Polynomial.map_C, coe_mapRingHom,
        Polynomial.map_mul, Polynomial.map_C, map_X, hφ_fix u]
    have hmul_AW : MvPolynomial.homogeneousComponent A.natDegree (Bivariate.equivMvPolynomial L A) *
        MvPolynomial.homogeneousComponent W.natDegree (Bivariate.equivMvPolynomial L W) =
        MvPolynomial.homogeneousComponent B.natDegree (Bivariate.equivMvPolynomial L (Φ B)) := by
      have h1 := homogeneousComponent_top_mul hA_tot hW_tot
      rw [hdeg_AW] at h1
      rw [← h1, ← _root_.map_mul (Bivariate.equivMvPolynomial L) A W, ← hW]
    rw [hA_top, hΦ_top] at hmul_AW
    have hev := congrArg (MvPolynomial.eval ![1, -(fL u₀)]) hmul_AW
    rw [_root_.map_mul, _root_.map_prod, _root_.map_prod, _root_.map_prod, _root_.map_prod] at hev
    have hL_zero : ∏ u ∈ T₁, MvPolynomial.eval ![1, -(fL u₀)]
        (Bivariate.equivMvPolynomial L (X + C (C (fL u) * X))) = 0 := by
      refine Finset.prod_eq_zero hu₀ ?_
      simp [Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
        Bivariate.equivMvPolynomial_X]
    rw [hL_zero, zero_mul] at hev
    have hR_ne : ∏ u ∈ T₂, MvPolynomial.eval ![1, -(fL u₀)]
        (Bivariate.equivMvPolynomial L (X + C (C (fL u) * X))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_
      simp only [_root_.map_add, Bivariate.equivMvPolynomial_X, _root_.map_mul,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        mul_one]
      intro h0
      have hu_eq : u = u₀ := RingHom.injective fL (by linear_combination h0)
      exact hu₀_not_T₂ (hu_eq ▸ hu)
    exact hR_ne hev.symm
  have hΦA_mon : (Φ A).Monic := hA_mon.map _
  have hΦA_deg : (Φ A).natDegree = A.natDegree := by
    change (A.map (mapRingHom φ)).natDegree = A.natDegree
    exact hA_mon.natDegree_map _
  obtain ⟨U, hU⟩ := hA_dvd_ΦA
  have hU_mon : U.Monic := hA_mon.of_mul_monic_left (hU ▸ hΦA_mon)
  have hU_deg : U.natDegree = 0 := by
    have h1 := congrArg natDegree hU
    rw [hΦA_deg, hA_mon.natDegree_mul hU_mon] at h1
    omega
  have hU1 : U = 1 := hU_mon.natDegree_eq_zero.mp hU_deg
  have hΦA_eq : Φ A = A := by rw [hU, hU1, mul_one]
  have h_in_F : ∀ R : (L[X])[X], Φ R = R → ∃ R_F : (F[X])[X], R_F.map (mapRingHom fL) = R := by
    intro R hΦR
    have hcoeff_fix : ∀ j i : ℕ, ∃ c : F, fL c = (R.coeff j).coeff i := by
      intro j i
      have h1 := congrArg (fun P : (L[X])[X] ↦ (P.coeff j).coeff i) hΦR
      change ((R.map (mapRingHom φ)).coeff j).coeff i = (R.coeff j).coeff i at h1
      rw [coeff_map, coe_mapRingHom, coeff_map, hφ_eq] at h1
      have hroot : ((X ^ q - X : F[X]).map fL).IsRoot ((R.coeff j).coeff i) := by
        simp [IsRoot, h1]
      have hprod : (X ^ q - X : F[X]) = ∏ c : F, (X - C c) :=
        (prod_X_sub_C_eq_X_pow_natCard_sub_X.trans (by rw [Nat.card_eq_fintype_card])).symm
      rw [hprod, Polynomial.map_prod, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨c, _, hc⟩ := hroot
      simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
        sub_eq_zero] at hc
      exact ⟨c, hc.symm⟩
    choose cF hcF using hcoeff_fix
    let R_F : (F[X])[X] := ∑ j ∈ Finset.range (R.natDegree + 1),
      monomial j (∑ i ∈ Finset.range ((R.coeff j).natDegree + 1), monomial i (cF j i))
    refine ⟨R_F, ?_⟩
    ext j i
    rw [coeff_map, coe_mapRingHom, coeff_map]
    dsimp only [R_F]
    rw [finsetSum_coeff]
    by_cases hj : j < R.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp only [coeff_monomial_same, finsetSum_coeff]
        by_cases hi : i < (R.coeff j).natDegree + 1
        · rw [Finset.sum_eq_single i]
          · simp only [coeff_monomial_same]; exact hcF j i
          · intro i' _ hi'; exact coeff_monomial_of_ne _ hi'.symm
          · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
        · rw [Finset.sum_eq_zero (fun i' hi' ↦
            coeff_monomial_of_ne _ (by rw [Finset.mem_range] at hi'; omega)),
            _root_.map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j' _ hj'; exact coeff_monomial_of_ne _ hj'.symm
      · intro hnj; exact absurd (Finset.mem_range.mpr hj) hnj
    · rw [Finset.sum_eq_zero (fun j' hj' ↦
        coeff_monomial_of_ne _ (by rw [Finset.mem_range] at hj'; omega)),
        coeff_zero, _root_.map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < j), coeff_zero]
  obtain ⟨A_F, hAF_eq⟩ := h_in_F A hΦA_eq
  have hΦB_eq : Φ B = B := by
    have h1 : Φ A * Φ B = A * B := by
      rw [← _root_.map_mul Φ A B, ← hF₀_AB, hΦ_fix_F₀]
    rw [hΦA_eq] at h1
    exact mul_left_cancel₀ hA_mon.ne_zero h1
  obtain ⟨B_F, hBF_eq⟩ := h_in_F B hΦB_eq
  have hF₀_eq : F₀ = A_F * B_F := by
    refine Polynomial.map_injective (mapRingHom fL)
      (Polynomial.map_injective fL fL.injective) ?_
    rw [Polynomial.map_mul, hAF_eq, hBF_eq, hF₀_AB]
  have hAF_nu : ¬ IsUnit A_F := by
    intro hu
    have hdeg0 := natDegree_eq_zero_of_isUnit hu
    have hAF_mon : A_F.Monic :=
      monic_of_injective (Polynomial.map_injective fL fL.injective) (hAF_eq ▸ hA_mon)
    have hdeg_eq : A_F.natDegree = A.natDegree := by
      rw [← hAF_eq, hAF_mon.natDegree_map]
    omega
  have hBF_unit : IsUnit B_F :=
    (hF₀_irr.isUnit_or_isUnit hF₀_eq).resolve_left hAF_nu
  have hB_unit : IsUnit B := by
    have h1 := hBF_unit.map (mapRingHom (mapRingHom fL))
    rwa [coe_mapRingHom, hBF_eq] at h1
  rw [hF₀_AB]
  exact Associated.irreducible (associated_mul_unit_right A B hB_unit) hA_irr

end FrobeniusDescent

/-! ### 3. Function-Field Places at `∞` and `m ∉ D_{S, g}` and Splitting Criterion -/

section FunctionFieldPlaces

open _root_.Polynomial

private lemma natDegree_coeff_prod_linear_add_le' {F : Type*} [CommRing F]
    (S : Finset F) (b c : F → F) (j : ℕ) :
    ((∏ x ∈ S, (X + C (C (b x) * X + C (c x)))).coeff j).natDegree ≤ S.card - j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [coeff_one]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set P := ∏ y ∈ S, (X + C (C (b y) * X + C (c y)))
    set L : F[X] := C (b x) * X + C (c x)
    have hL_deg : L.natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by simp))
    have hc : ((X + C L) * P).coeff j =
        (if j = 0 then 0 else P.coeff (j - 1)) + L * P.coeff j := by
      rw [add_mul, coeff_add, coeff_C_mul]
      cases j <;> simp
    have hP_deg : P.natDegree ≤ S.card := by
      refine (natDegree_prod_le _ _).trans ?_
      have h1 : ∀ y ∈ S, (X + C (C (b y) * X + C (c y))).natDegree ≤ 1 := fun y _ ↦
        (natDegree_add_le _ _).trans
          (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))
      exact (Finset.sum_le_sum h1).trans (by simp)
    rw [hc]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · cases j with
      | zero => simp
      | succ k => simp [ih k]
    · by_cases hj_le : S.card < j
      · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hj_le), mul_zero, natDegree_zero]
        exact Nat.zero_le _
      · exact (natDegree_mul_le).trans (by have := ih j; omega)

private lemma prod_X_add_C_eval_one_deg {F : Type*} [Field F] [Fintype F]
    {S : Finset F} (g : F → F) :
    ∀ {F₀ : (F[X])[X]}, F₀.Monic → Irreducible F₀ → 2 ≤ F₀.natDegree →
      F₀ ∣ (X ^ Fintype.card F - X) /ₘ (partialRedeiH S g) →
      2 ≤ S.card → S.card < Fintype.card F →
      ∃ T ⊆ by classical exact (Finset.univ \ S),
        T.card = F₀.natDegree ∧
        (∀ j ≤ F₀.natDegree, (F₀.coeff j).natDegree ≤ F₀.natDegree - j) ∧
        MvPolynomial.homogeneousComponent F₀.natDegree (Bivariate.equivMvPolynomial F F₀) =
          Bivariate.equivMvPolynomial F (∏ u ∈ T, (X + C (C u * X))) := by
  classical
  intro F₀ hF₀_mon _ _ hF₀_dvd hS2 hS_lt
  set q := Fintype.card F
  set Q₀ := (X ^ q - X) /ₘ (partialRedeiH S g)
  have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
  have hQ₀_mon : Q₀.Monic := haux.1
  have hQ₀_deg : Q₀.natDegree = q - S.card := haux.2.1
  have hQ₀_coeff_deg : ∀ j ≤ Q₀.natDegree, (Q₀.coeff j).natDegree ≤ Q₀.natDegree - j := by
    intro j hj
    rw [hQ₀_deg] at hj ⊢
    exact (haux.2.2.2 j hj).1
  have hF₀_coeff_deg :=
    natDegree_coeff_dvd_le_of_monic_top hF₀_mon hQ₀_mon hF₀_dvd hQ₀_coeff_deg
  obtain ⟨G₀, hF₀G₀⟩ := hF₀_dvd
  have hG₀_mon : G₀.Monic := hF₀_mon.of_mul_monic_left (hF₀G₀ ▸ hQ₀_mon)
  have hF₀_map : F₀.map (mapRingHom (algebraMap F F)) * G₀.map (mapRingHom (algebraMap F F)) =
      Q₀.map (mapRingHom (algebraMap F F)) := by
    simp only [Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id]
    exact hF₀G₀.symm
  obtain ⟨T, hT_sub, hT_card, hF₀_top, _⟩ :=
    topHom_factors_of_dvd_Q hS2 hS_lt g hF₀_mon hG₀_mon (by
      simpa only [Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id] using hF₀G₀.symm)
  refine ⟨T, hT_sub, hT_card, hF₀_coeff_deg, ?_⟩
  simpa using hF₀_top

/-- **Bivariate Partial Rédei Extension from Linear Factors**:
given `S : Finset F` with `2 ≤ S.card < |F|` and `g : F → F`, if every monic irreducible factor
of `Q = (X^q - X) /ₘ H(X, Y)` in `F[Y][X]` has `X`-degree `1` and
`(Set.univ \ partialDirectionSet S g).ncard > |F| - S.card`, then there exists a unique
`g' : F → F` extending `g|_S` with `directionSet g' = partialDirectionSet S g`. -/
lemma partialRedei_extension_of_linear_factors {F : Type*} [Field F] [Fintype F]
    {S : Finset F} (hS2 : 2 ≤ S.card) (hS_lt : S.card < Fintype.card F)
    (g : F → F)
    (hsplit : ∀ F₀ : (F[X])[X], F₀.Monic → Irreducible F₀ →
      F₀ ∣ (X ^ Fintype.card F - X) /ₘ (partialRedeiH S g) → F₀.natDegree = 1)
    (hD_card : Fintype.card F - S.card <
      ((Set.univ : Set F) \ partialDirectionSet (S : Set F) g).ncard) :
    ∃! g' : F → F, Set.EqOn g' g S ∧ directionSet g' = partialDirectionSet (S : Set F) g := by
  classical
  set q := Fintype.card F
  set k := q - S.card
  set Q := (X ^ q - X) /ₘ (partialRedeiH S g)
  have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
  have hQ_mon : Q.Monic := haux.1
  have hQ_deg : Q.natDegree = k := haux.2.1
  have hQ_spec := haux.2.2.1
  have hQ_coeff := haux.2.2.2
  have hQ_coeff_deg : ∀ j ≤ Q.natDegree, (Q.coeff j).natDegree ≤ Q.natDegree - j := by
    intro j hj; rw [hQ_deg] at hj ⊢; exact (hQ_coeff j hj).1
  have hfactor_lin : ∀ {P : (F[X])[X]}, P.Monic → P ∣ Q →
      ∃ T ⊆ Finset.univ \ S, ∃ c : F → F,
        T.card = P.natDegree ∧
        P = ∏ u ∈ T, (X + C (C u * X - C (c u))) := by
    intro P hP_mon hP_dvd
    have hstrong : ∀ n : ℕ, ∀ P : (F[X])[X], P.natDegree = n → P.Monic → P ∣ Q →
        ∃ T ⊆ Finset.univ \ S, ∃ c : F → F,
          T.card = P.natDegree ∧
          P = ∏ u ∈ T, (X + C (C u * X - C (c u))) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro P hP_deg hP_mon hP_dvd
        rcases eq_or_ne n 0 with rfl | hn0
        · have hP1 : P = 1 := hP_mon.natDegree_eq_zero.mp hP_deg
          exact ⟨∅, Finset.empty_subset _, fun _ ↦ 0, by simp [hP1], by simp [hP1]⟩
        · have hP_nu : ¬ IsUnit P := fun hu ↦ hn0 (hP_deg ▸ natDegree_eq_zero_of_isUnit hu)
          obtain ⟨A₀, hA₀_irr, hA₀_dvd⟩ :=
            WfDvdMonoid.exists_irreducible_factor hP_nu hP_mon.ne_zero
          obtain ⟨B₀, hP_AB₀⟩ := hA₀_dvd
          have hA₀_lc_deg0 : A₀.leadingCoeff.natDegree = 0 := by
            have hlc_prod : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
              rw [← leadingCoeff_mul, ← hP_AB₀, hP_mon.leadingCoeff]
            have hA₀_ne : A₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA₀_irr.ne_zero
            have hB₀_ne : B₀.leadingCoeff ≠ 0 :=
              leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul (hP_AB₀ ▸ hP_mon.ne_zero))
            have hsum := congrArg natDegree hlc_prod
            rw [natDegree_mul hA₀_ne hB₀_ne, natDegree_one] at hsum
            omega
          set cA : F := A₀.leadingCoeff.coeff 0
          have hcA_ne : cA ≠ 0 := fun h0 ↦ by
            have h0' : A₀.leadingCoeff = 0 := by
              rw [eq_C_of_natDegree_eq_zero hA₀_lc_deg0, show A₀.leadingCoeff.coeff 0 = cA from rfl,
                h0, _root_.map_zero]
            exact leadingCoeff_ne_zero.mpr hA₀_irr.ne_zero h0'
          set A : (F[X])[X] := C (C cA⁻¹) * A₀
          have hA_mon : A.Monic := by
            have hmul_ne : (C (C cA⁻¹) : (F[X])[X]).leadingCoeff * A₀.leadingCoeff ≠ 0 := by
              rw [leadingCoeff_C, eq_C_of_natDegree_eq_zero hA₀_lc_deg0, ← C_mul,
                inv_mul_cancel₀ hcA_ne, _root_.map_one]
              exact one_ne_zero
            rw [Monic, leadingCoeff_mul' hmul_ne, leadingCoeff_C,
              eq_C_of_natDegree_eq_zero hA₀_lc_deg0, ← C_mul, inv_mul_cancel₀ hcA_ne,
              _root_.map_one]
          have hu_cA : IsUnit (C (C cA⁻¹) : (F[X])[X]) :=
            isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hcA_ne).isUnit)
          have hA_irr : Irreducible A :=
            Associated.irreducible ⟨hu_cA.unit, mul_comm _ _⟩ hA₀_irr
          have hA_dvd_P : A ∣ P := ⟨C (C cA) * B₀, by
            calc P = A₀ * B₀ := hP_AB₀
              _ = (C (C cA) * (C (C cA⁻¹) * A₀)) * B₀ := by
                  rw [← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ hcA_ne, _root_.map_one,
                    _root_.map_one, one_mul]
              _ = A * (C (C cA) * B₀) := by dsimp only [A]; ring⟩
          obtain ⟨B, hP_AB⟩ := hA_dvd_P
          have hB_mon : B.Monic := hA_mon.of_mul_monic_left (hP_AB ▸ hP_mon)
          have hA_dvd_Q : A ∣ Q := dvd_trans ⟨B, hP_AB⟩ hP_dvd
          have hA_deg : A.natDegree = 1 := hsplit A hA_mon hA_irr hA_dvd_Q
          have hA_dvd_F : A ∣ Q.map (mapRingHom (algebraMap F F)) := by
            simpa only [Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id] using hA_dvd_Q
          obtain ⟨u₀, hu₀, v₀, hA_eq⟩ :=
            linear_factor_of_dvd_Q hS2 hS_lt g A hA_mon hA_deg hA_dvd_F
          simp only [Algebra.algebraMap_self, RingHom.id_apply] at hA_eq
          have hB_deg : B.natDegree < n := by
            have h1 := congrArg natDegree hP_AB
            rw [hP_deg, hA_mon.natDegree_mul hB_mon, hA_deg] at h1
            omega
          have hB_dvd_Q : B ∣ Q := dvd_trans ⟨A, by rw [mul_comm, hP_AB]⟩ hP_dvd
          obtain ⟨T', hT'_sub, c', hT'_card, hB_eq⟩ := ih B.natDegree hB_deg B rfl hB_mon hB_dvd_Q
          obtain ⟨G', hPG'⟩ := hP_dvd
          have hG'_mon : G'.Monic := hP_mon.of_mul_monic_left (hPG' ▸ hQ_mon)
          have hP_map : P * G' = Q.map (mapRingHom (algebraMap F F)) := by
            simpa only [Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id] using hPG'.symm
          obtain ⟨T_full, _, hTfull_card, hP_top, _⟩ :=
            topHom_factors_of_dvd_Q hS2 hS_lt g hP_mon hG'_mon hP_map
          have hP_top' : MvPolynomial.homogeneousComponent P.natDegree
              (Bivariate.equivMvPolynomial F P) =
              Bivariate.equivMvPolynomial F (∏ u ∈ T_full, (X + C (C u * X))) := by
            simpa using hP_top
          have htop_prod : ∀ (T₀ : Finset F) (c₀ : F → F),
              MvPolynomial.homogeneousComponent T₀.card
                (Bivariate.equivMvPolynomial F (∏ u ∈ T₀, (X + C (C u * X - C (c₀ u))))) =
              Bivariate.equivMvPolynomial F (∏ u ∈ T₀, (X + C (C u * X))) := by
            intro T₀ c₀
            induction T₀ using Finset.induction_on with
            | empty => simp
            | insert u R huR ihR =>
              rw [Finset.prod_insert huR, Finset.prod_insert huR, Finset.card_insert_of_notMem huR,
                add_comm R.card 1]
              have h1_tot :
                  (Bivariate.equivMvPolynomial F (X + C (C u * X - C (c₀ u)))).totalDegree ≤
                    1 := by
                refine totalDegree_le_of_coeff_deg_le (fun j hj ↦ ?_) (by rw [natDegree_X_add_C])
                rw [natDegree_X_add_C] at hj
                rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
                · simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, Nat.sub_zero]
                  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
                    natDegree_X_le) (by simp))
                · simp
              have hR_tot : (Bivariate.equivMvPolynomial F
                  (∏ x ∈ R, (X + C (C x * X - C (c₀ x))))).totalDegree ≤ R.card := by
                have hR_deg : (∏ x ∈ R, (X + C (C x * X - C (c₀ x)))).natDegree = R.card := by
                  rw [natDegree_prod_of_monic R _ fun x _ ↦ monic_X_add_C _]
                  simp_rw [natDegree_X_add_C]; simp
                refine totalDegree_le_of_coeff_deg_le (fun j hj ↦ ?_) hR_deg.le
                have heq' : (∏ x ∈ R, (X + C (C x * X - C (c₀ x)))) =
                    ∏ x ∈ R, (X + C (C (id x) * X + C (-(c₀ x)))) :=
                  Finset.prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
                rw [hR_deg] at hj
                rw [heq']
                exact natDegree_coeff_prod_linear_add_le' R id (fun x ↦ -(c₀ x)) j
              have h1 := homogeneousComponent_top_mul h1_tot hR_tot
              rw [← _root_.map_mul (Bivariate.equivMvPolynomial F)] at h1
              rw [h1, ihR, _root_.map_mul (Bivariate.equivMvPolynomial F)]
              congr 1
              have hCmul : Bivariate.equivMvPolynomial F (C (C u * X)) =
                  MvPolynomial.C u * MvPolynomial.X 0 := by
                rw [C_mul, _root_.map_mul, Bivariate.equivMvPolynomial_C_C,
                  Bivariate.equivMvPolynomial_C_X]
              have hCsub : Bivariate.equivMvPolynomial F (C (C u * X - C (c₀ u))) =
                  MvPolynomial.C u * MvPolynomial.X 0 - MvPolynomial.C (c₀ u) := by
                rw [C_sub, _root_.map_sub, hCmul, Bivariate.equivMvPolynomial_C_C]
              rw [_root_.map_add, Bivariate.equivMvPolynomial_X, hCsub,
                LinearMap.map_add, LinearMap.map_sub]
              have hax : MvPolynomial.homogeneousComponent 1
                  (MvPolynomial.C u * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) =
                  MvPolynomial.C u * MvPolynomial.X 0 := by
                rw [MvPolynomial.homogeneousComponent_of_mem
                  ((MvPolynomial.isHomogeneous_X F (0 : Fin 2)).C_mul u), ite_eq_left rfl]
              have hx1 : MvPolynomial.homogeneousComponent 1
                  (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) = MvPolynomial.X 1 := by
                rw [MvPolynomial.homogeneousComponent_of_mem
                  (MvPolynomial.isHomogeneous_X F (1 : Fin 2)), ite_eq_left rfl]
              have hcv : MvPolynomial.homogeneousComponent 1
                  (MvPolynomial.C (c₀ u) : MvPolynomial (Fin 2) F) = 0 :=
                MvPolynomial.homogeneousComponent_eq_zero _ _
                  (by rw [MvPolynomial.totalDegree_C]; exact zero_lt_one)
              rw [hx1, hax, hcv, sub_zero, _root_.map_add, Bivariate.equivMvPolynomial_X, hCmul]
          have hB_tot : (Bivariate.equivMvPolynomial F B).totalDegree ≤ B.natDegree :=
            totalDegree_le_of_coeff_deg_le
              (natDegree_coeff_dvd_le_of_monic_top hB_mon hQ_mon hB_dvd_Q hQ_coeff_deg) le_rfl
          have hA_tot : (Bivariate.equivMvPolynomial F A).totalDegree ≤ A.natDegree :=
            totalDegree_le_of_coeff_deg_le
              (natDegree_coeff_dvd_le_of_monic_top hA_mon hQ_mon hA_dvd_Q hQ_coeff_deg) le_rfl
          have hA_top' : MvPolynomial.homogeneousComponent A.natDegree
              (Bivariate.equivMvPolynomial F A) =
              Bivariate.equivMvPolynomial F (X + C (C u₀ * X)) := by
            have h1 := htop_prod {u₀} (fun _ ↦ v₀)
            simp only [Finset.card_singleton, Finset.prod_singleton] at h1
            rw [hA_deg, hA_eq]
            exact h1
          have hB_top' : MvPolynomial.homogeneousComponent B.natDegree
              (Bivariate.equivMvPolynomial F B) =
              Bivariate.equivMvPolynomial F (∏ u ∈ T', (X + C (C u * X))) := by
            have h1 := htop_prod T' c'
            rw [← hT'_card, hB_eq]
            exact h1
          have hmul_AB : MvPolynomial.homogeneousComponent A.natDegree
                (Bivariate.equivMvPolynomial F A) *
              MvPolynomial.homogeneousComponent B.natDegree
                (Bivariate.equivMvPolynomial F B) =
              MvPolynomial.homogeneousComponent P.natDegree
                (Bivariate.equivMvPolynomial F P) := by
            have hdeg_sum : A.natDegree + B.natDegree = P.natDegree := by
              rw [hP_AB, hA_mon.natDegree_mul hB_mon]
            have h1 := homogeneousComponent_top_mul hA_tot hB_tot
            rw [hdeg_sum] at h1
            rw [← h1, ← _root_.map_mul (Bivariate.equivMvPolynomial F) A B, ← hP_AB]
          rw [hA_top', hB_top', hP_top', ← _root_.map_mul] at hmul_AB
          have heq_biv := (Bivariate.equivMvPolynomial F).injective hmul_AB
          have hu₀_not : u₀ ∉ T' := by
            intro hu₀_mem
            have hsq_dvd : (X + C (C u₀ * X)) ^ 2 ∣ ∏ u ∈ T_full, (X + C (C u * X)) := by
              rw [← heq_biv, sq]
              exact mul_dvd_mul dvd_rfl (Finset.dvd_prod_of_mem _ hu₀_mem)
            have hsq_ev : (X + C u₀ : F[X]) * (X + C u₀ : F[X]) ∣
                ∏ u ∈ T_full, (X + C u : F[X]) := by
              have h1 := map_dvd (mapRingHom (evalRingHom (1 : F))) hsq_dvd
              have hmap_lin : ∀ u : F,
                  (mapRingHom (evalRingHom (1 : F))) (X + C (C u * X)) = X + C u := fun u ↦ by
                change (X + C (C u * X)).map (evalRingHom (1 : F)) = X + C u
                simp
              rw [_root_.map_pow, _root_.map_prod, hmap_lin u₀, sq] at h1
              exact h1.trans (dvd_of_eq (Finset.prod_congr rfl fun u _ ↦ hmap_lin u))
            have hprod_neg : (∏ u ∈ T_full, (X + C u : F[X])) =
                ∏ u ∈ T_full, (X - C (-u) : F[X]) :=
              Finset.prod_congr rfl fun u _ ↦ by rw [map_neg, sub_neg_eq_add]
            have hsqf : Squarefree (∏ u ∈ T_full, (X + C u : F[X])) := by
              rw [hprod_neg]
              refine (separable_prod' (fun u _ v _ huv ↦ isCoprime_X_sub_C_of_isUnit_sub <|
                isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ huv (by
                  linear_combination -h))) fun u _ ↦ separable_X_sub_C).squarefree
            have hirr_lin : Irreducible (X + C u₀ : F[X]) := by
              simpa only [sub_neg_eq_add, map_neg] using irreducible_X_sub_C (-u₀)
            exact hirr_lin.not_isUnit (hsqf _ hsq_ev)
          let c : F → F := fun u ↦ if u = u₀ then v₀ else c' u
          have hB_c : B = ∏ u ∈ T', (X + C (C u * X - C (c u))) := by
            rw [hB_eq]
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            have hne : u ≠ u₀ := fun h ↦ hu₀_not (h ▸ hu)
            simp [c, hne]
          have hP_prod : P = ∏ u ∈ insert u₀ T', (X + C (C u * X - C (c u))) := by
            rw [Finset.prod_insert hu₀_not, ← hB_c, hP_AB, hA_eq]
            simp [c]
          refine ⟨insert u₀ T', Finset.insert_subset_iff.mpr ⟨hu₀, hT'_sub⟩, c, ?_, hP_prod⟩
          rw [Finset.card_insert_of_notMem hu₀_not, hT'_card, hP_AB, hA_mon.natDegree_mul hB_mon,
            hA_deg, add_comm]
    exact hstrong P.natDegree P rfl hP_mon hP_dvd
  obtain ⟨T_Q, hTQ_sub, c, hTQ_card, hQ_eq⟩ := hfactor_lin hQ_mon dvd_rfl
  have hTQ_eq : T_Q = Finset.univ \ S := Finset.eq_of_subset_of_card_le hTQ_sub <| by
    rw [hTQ_card, hQ_deg, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hTQ_eq] at hQ_eq
  let g' : F → F := fun x ↦ if x ∈ S then g x else c x
  have hg'_ext : Set.EqOn g' g S := fun x hx ↦ by
    have hxS : x ∈ S := hx
    simp [g', hxS]
  have hQ_g' : ∀ m : F, (partialRedeiH S g).map (evalRingHom m) *
      (Q.map (evalRingHom m)) = ∏ x : F, (X - C (g' x - m * x)) := by
    intro m
    have h1 : (partialRedeiH S g).map (evalRingHom m) = ∏ x ∈ S, (X - C (g' x - m * x)) := by
      rw [evalY_partialRedeiH]
      exact Finset.prod_congr rfl fun x hx ↦ by simp [g', hx]
    have h2 : Q.map (evalRingHom m) = ∏ u ∈ Finset.univ \ S, (X - C (g' u - m * u)) := by
      rw [hQ_eq, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hu_nS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      rw [Polynomial.map_add, map_X, Polynomial.map_C]
      simp [g', hu_nS, sub_eq_add_neg, mul_comm m u]
    rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hg'_dir : directionSet g' = partialDirectionSet (S : Set F) g := by
    refine Set.Subset.antisymm ?_ (partialDirectionSet_subset_directionSet hg'_ext)
    intro m hm
    by_contra hm_not
    have hmul_eq : (∏ x : F, (X - C (g' x - m * x))) = X ^ q - X := by
      rw [← hQ_g' m, ← (hQ_spec m hm_not).2]
    have hXq_F : (X ^ q - X : F[X]) = ∏ z : F, (X - C z) := by
      rw [prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
    have hsurj : Function.Surjective (fun x : F ↦ g' x - m * x) := fun z ↦ by
      have hz_root : (∏ x : F, (X - C (g' x - m * x))).IsRoot z := by
        rw [hmul_eq, hXq_F, IsRoot, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp)
      rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz_root
      obtain ⟨x, _, hx⟩ := hz_root
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hx
      exact ⟨x, hx.symm⟩
    have hinj : Function.Injective (fun x : F ↦ g' x - m * x) :=
      Finite.injective_iff_surjective.mpr hsurj
    exact (notMem_directionSet_iff_injective.mpr hinj) hm
  refine ⟨g', ⟨hg'_ext, hg'_dir⟩, fun g₁ ⟨hg₁_ext, hg₁_dir⟩ ↦ ?_⟩
  let Q₁ : (F[X])[X] := ∏ u ∈ Finset.univ \ S, (X + C (C u * X - C (g₁ u)))
  have hQ1_deg : ∀ j : ℕ, (Q₁.coeff j).natDegree ≤ k - j := fun j ↦ by
    have heq : Q₁ = ∏ u ∈ Finset.univ \ S, (X + C (C u * X + C (-g₁ u))) :=
      Finset.prod_congr rfl fun u _ ↦ by simp [sub_eq_add_neg]
    rw [heq]
    have h1 := natDegree_coeff_prod_linear_add_le'
      (Finset.univ \ S) id (fun u ↦ -g₁ u) j
    rwa [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1
  have hQ_g_deg : ∀ j : ℕ, (Q.coeff j).natDegree ≤ k - j := fun j ↦ by
    by_cases hj : j ≤ k
    · exact (hQ_coeff j hj).1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j), natDegree_zero]
      exact Nat.zero_le _
  have hQ1_eq_Q : Q₁ = Q := by
    ext j
    have hsub : Q₁.coeff j - Q.coeff j = 0 := by
      by_contra hpoly_ne
      have hsub_deg : (Q₁.coeff j - Q.coeff j).natDegree ≤ k :=
        (natDegree_sub_le _ _).trans (max_le ((hQ1_deg j).trans (Nat.sub_le k j))
          ((hQ_g_deg j).trans (Nat.sub_le k j)))
      have hroots : ∀ m ∈ Finset.univ.filter (fun m : F ↦ m ∉ partialDirectionSet (S : Set F) g),
          (Q₁.coeff j - Q.coeff j).eval m = 0 := by
        intro m hm
        have hm_not : m ∉ partialDirectionSet (S : Set F) g := (Finset.mem_filter.mp hm).2
        have hm_not1 : m ∉ directionSet g₁ := hg₁_dir ▸ hm_not
        have hinj1 : Function.Injective (fun x : F ↦ g₁ x - m * x) :=
          notMem_directionSet_iff_injective.mp hm_not1
        have hprod1 : (partialRedeiH S g).map (evalRingHom m) * Q₁.map (evalRingHom m) =
            X ^ q - X := by
          have h1 : (partialRedeiH S g).map (evalRingHom m) = ∏ x ∈ S, (X - C (g₁ x - m * x)) := by
            rw [evalY_partialRedeiH]
            exact Finset.prod_congr rfl fun x hx ↦ by rw [hg₁_ext hx]
          have h2 : Q₁.map (evalRingHom m) = ∏ u ∈ Finset.univ \ S, (X - C (g₁ u - m * u)) := by
            dsimp only [Q₁]
            rw [Polynomial.map_prod]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            rw [Polynomial.map_add, map_X, Polynomial.map_C]
            simp [sub_eq_add_neg, mul_comm m u]
          rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ S)]
          have hsurj1 : Function.Surjective (fun x : F ↦ g₁ x - m * x) :=
            Finite.injective_iff_surjective.mp hinj1
          have heq_fintype : (∏ x : F, (X - C (g₁ x - m * x))) = ∏ c : F, (X - C c) :=
            Fintype.prod_bijective (fun x : F ↦ g₁ x - m * x) ⟨hinj1, hsurj1⟩ _ _ fun _ ↦ rfl
          rw [heq_fintype, prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
        have hHm_mon : ((partialRedeiH S g).map (evalRingHom m)).Monic :=
          (monic_partialRedeiH S g).map _
        have hQm_eq : Q₁.map (evalRingHom m) = Q.map (evalRingHom m) := by
          have hmul := hprod1.trans (hQ_spec m hm_not).2
          exact mul_left_cancel₀ hHm_mon.ne_zero hmul
        have hcoeff := congrArg (fun p : F[X] ↦ p.coeff j) hQm_eq
        rw [coeff_map, coeff_map, coe_evalRingHom] at hcoeff
        simpa [eval_sub, sub_eq_zero] using hcoeff
      have hsub_roots : (Finset.univ.filter fun m : F ↦ m ∉ partialDirectionSet (S : Set F) g).val ⊆
          (Q₁.coeff j - Q.coeff j).roots := fun m hm ↦ (mem_roots hpoly_ne).mpr (hroots m hm)
      have hcard_le : (Finset.univ.filter fun m : F ↦ m ∉ partialDirectionSet (S : Set F) g).card ≤
          (Q₁.coeff j - Q.coeff j).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub_roots)
      have hncard_eq : ((Set.univ : Set F) \ partialDirectionSet (S : Set F) g).ncard =
          (Finset.univ.filter fun m : F ↦ m ∉ partialDirectionSet (S : Set F) g).card := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1
        ext m
        simp
      have hcr := card_roots' (Q₁.coeff j - Q.coeff j)
      omega
    exact (sub_eq_zero.mp hsub) ▸ rfl
  ext x
  by_cases hx : x ∈ S
  · rw [hg₁_ext hx, hg'_ext hx]
  · have hx_mem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hdvd1 : (X + C (C x * X - C (g₁ x))) ∣ Q₁ :=
      Finset.dvd_prod_of_mem _ hx_mem
    have hdvd2 : (X + C (C x * X - C (g₁ x))) ∣ Q := hQ1_eq_Q ▸ hdvd1
    have hzero : Q.eval (C (g₁ x) - C x * X) = 0 := by
      obtain ⟨W, hW⟩ := hdvd2
      have hev := congrArg (eval (C (g₁ x) - C x * X)) hW
      have hlin : (X + C (C x * X - C (g₁ x))).eval (C (g₁ x) - C x * X) = 0 := by
        simp
      rwa [eval_mul, hlin, zero_mul] at hev
    rw [hQ_eq, eval_prod, Finset.prod_eq_zero_iff] at hzero
    obtain ⟨u, hu, hu_eq⟩ := hzero
    simp only [eval_add, eval_X, eval_C] at hu_eq
    have heq_lin : C (g₁ x - g' u) + C (u - x) * X = 0 := by
      have hu_nS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hg'u : g' u = c u := by simp [g', hu_nS]
      rw [hg'u]
      calc C (g₁ x - c u) + C (u - x) * X
          = (C (g₁ x) - C x * X) + (C u * X - C (c u)) := by simp only [map_sub]; ring
        _ = 0 := hu_eq
    have hu_eq : u = x := by
      have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) heq_lin
      simp only [coeff_add, coeff_C_succ, zero_add, coeff_C_mul_X, coeff_zero] at hc1
      exact eq_of_sub_eq_zero hc1
    subst hu_eq
    have hc0 := congrArg (fun p : F[X] ↦ p.coeff 0) heq_lin
    simp only [coeff_add, coeff_C_zero, mul_comm (C (u - u)) X, coeff_X_mul_zero, add_zero,
      coeff_zero] at hc0
    exact eq_of_sub_eq_zero hc0

end FunctionFieldPlaces

end FiniteField
