module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.PinnedPillars

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Characteristic-`2` Sharpness for Pinned Distance Theorems

This module proves under standard Lean axioms that the odd-characteristic hypothesis
`ringChar F ≠ 2` is indispensable in both the `(d + 1) / 2` and planar `4 / 3` finite-field
pinned distance theorems:

1. **Zero-sum hyperplanes in arbitrary dimension**: over any finite field `F` with `ringChar F = 2`
   and any `d ≥ 1`, `H = {x : Fin d → F | ∑ i, x i = 0}` has cardinality `|F| ^ (d - 1)`,
   `|quadDistSet H| = 1`, and `|pinnedDistSet y H| = 1` for every `y : Fin d → F`. Taking
   `d = 3` over `GaloisField 2 m` refutes `cehik_exists_subset_pinnedDistSet_ge` without
   `ringChar F ≠ 2` (`not_cehik_of_char_two`).
2. **Planar coset unions**: over any finite field `F` with `ringChar F = 2` and any subset
   `A : Finset F`, `E = {x : Fin 2 → F | x 0 + x 1 ∈ A}` has cardinality `A.card * |F|` and
   satisfies `|pinnedDistSet y E| ≤ A.card` for every `y : Fin 2 → F`. Taking
   `F = GaloisField 2 (3 * m)` and `|A| = 2 ^ m` gives `|E| = |F| ^ (4 / 3)` with
   `|pinnedDistSet y E| ≤ |F| ^ (1 / 3)`, refuting `hanson_lund_rocheNewton_planar_pinned`
   without `ringChar F ≠ 2` (`not_hanson_lund_rocheNewton_of_char_two`).

## Main declarations

- `PaperLib.FiniteFieldDistance.pinnedDistSet_card_eq_one_char_two_hyperplane`
- `PaperLib.FiniteFieldDistance.pinnedDistSet_card_eq_one_zmod_two_hyperplane`
- `PaperLib.FiniteFieldDistance.not_cehik_of_char_two`
- `PaperLib.FiniteFieldDistance.planar_char_two_coset_pinnedDistSet_card_le`
- `PaperLib.FiniteFieldDistance.exists_char_two_field_planar_pinnedDistSet_card_le`
- `PaperLib.FiniteFieldDistance.not_hanson_lund_rocheNewton_of_char_two`
-/

public section

namespace PaperLib.FiniteFieldDistance

private lemma quadNormSq_sub_eq_sum_sub_sq_of_char_two {F : Type*} [Field F]
    (hchar : ringChar F = 2) :
    ∀ {d : ℕ} (x y : Fin d → F), quadNormSq (x - y) = (∑ i : Fin d, x i - ∑ i : Fin d, y i) ^ 2
  | 0, x, y => by simp
  | d + 1, x, y => by
    have h2 : (2 : F) = 0 := by
      have : CharP F 2 := ringChar.of_eq hchar
      exact CharTwo.two_eq_zero
    have hadd_sq (u v : F) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      calc (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
        _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
    rw [quadNormSq_succ, Pi.sub_apply]
    change (x 0 - y 0) ^ 2 + quadNormSq (Fin.tail x - Fin.tail y) =
      (∑ i : Fin (d + 1), x i - ∑ i : Fin (d + 1), y i) ^ 2
    rw [quadNormSq_sub_eq_sum_sub_sq_of_char_two hchar (Fin.tail x) (Fin.tail y),
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hsub : (x 0 + ∑ i : Fin d, x i.succ) - (y 0 + ∑ i : Fin d, y i.succ) =
        (x 0 - y 0) + (∑ i : Fin d, Fin.tail x i - ∑ i : Fin d, Fin.tail y i) := by
      simp only [Fin.tail]
      ring
    rw [hsub, hadd_sq]

/-- Over any finite field `F` of characteristic `2` and any dimension `d ≥ 1`, the zero-sum
hyperplane `H = {x : Fin d → F | ∑ i, x i = 0}` has cardinality `|F| ^ (d - 1)`, satisfies
`|quadDistSet H| = 1`, and satisfies `|pinnedDistSet y H| = 1` for every `y : Fin d → F`. -/
theorem pinnedDistSet_card_eq_one_char_two_hyperplane {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F = 2) {d : ℕ} (hd : 1 ≤ d) :
    let H : Finset (Fin d → F) := Finset.univ.filter (fun x ↦ ∑ i : Fin d, x i = 0)
    H.card = Fintype.card F ^ (d - 1) ∧
      (quadDistSet H).card = 1 ∧
      ∀ y : Fin d → F, (pinnedDistSet y H).card = 1 := by
  intro H
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let g : (Fin d' → F) → (Fin (d' + 1) → F) := fun x ↦ Fin.cons (-∑ i : Fin d', x i) x
  have hg_inj : Function.Injective g := fun x y h ↦ by
    ext i
    simpa [g] using congrFun h i.succ
  have hH_eq : H = (Finset.univ : Finset (Fin d' → F)).image g := by
    ext z
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨Fin.tail z, ?_⟩
      ext i
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      rw [Fin.sum_univ_succ] at hz
      simp only [g, Fin.cons_zero, Fin.tail]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    · rintro ⟨x, rfl⟩
      simp [g, Fin.sum_univ_succ]
  have hcard : H.card = Fintype.card F ^ d' := by
    rw [hH_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have h0H : (0 : Fin (d' + 1) → F) ∈ H := by simp [H]
  have hpin_eq (y : Fin (d' + 1) → F) :
      pinnedDistSet y H = {(∑ i : Fin (d' + 1), y i) ^ 2} := by
    ext t
    simp only [mem_pinnedDistSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : ∑ i : Fin (d' + 1), x i = 0 := (Finset.mem_filter.mp hx).2
      rw [quadNormSq_sub_eq_sum_sub_sq_of_char_two hchar x y, hx0, zero_sub, neg_sq]
    · rintro rfl
      refine ⟨0, h0H, ?_⟩
      rw [quadNormSq_sub_eq_sum_sub_sq_of_char_two hchar 0 y]
      simp
  have hquad_eq : quadDistSet H = {0} := by
    ext t
    simp only [mem_quadDistSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx0 : ∑ i : Fin (d' + 1), x i = 0 := (Finset.mem_filter.mp hx).2
      have hy0 : ∑ i : Fin (d' + 1), y i = 0 := (Finset.mem_filter.mp hy).2
      rw [quadNormSq_sub_eq_sum_sub_sq_of_char_two hchar x y, hx0, hy0]
      simp
    · rintro rfl
      exact ⟨0, h0H, 0, h0H, by simp⟩
  refine ⟨by simpa using hcard, by rw [hquad_eq, Finset.card_singleton], fun y ↦ ?_⟩
  rw [hpin_eq y, Finset.card_singleton]

/-- Over `ZMod 2` in any dimension `d ≥ 2`, the even-parity hyperplane
`E = {x : Fin d → ZMod 2 | ∑ i, x i = 0}` has cardinality `2 ^ (d - 1)` and
`|pinnedDistSet y E| = 1` for every `y : Fin d → ZMod 2`. -/
theorem pinnedDistSet_card_eq_one_zmod_two_hyperplane {d : ℕ} (hd : 2 ≤ d) :
    let E : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun x ↦ ∑ i : Fin d, x i = 0)
    E.card = 2 ^ (d - 1) ∧ ∀ y : Fin d → ZMod 2, (pinnedDistSet y E).card = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  obtain ⟨hcard, -, hpin⟩ :=
    pinnedDistSet_card_eq_one_char_two_hyperplane hchar (by omega : 1 ≤ d)
  rw [ZMod.card 2] at hcard
  exact ⟨hcard, hpin⟩

/-- **Characteristic-`2` sharpness for `cehik_exists_subset_pinnedDistSet_ge`**: in dimension
`d = 3`, there is no positive constant `c > 0` such that `|F| ^ ((3 + 1) / 2) ≤ |E|` implies
`∃ y ∈ E, c * |F| ≤ |pinnedDistSet y E|` across all finite fields without `ringChar F ≠ 2`. -/
theorem not_cehik_of_char_two :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (E : Finset (Fin 3 → F)),
        (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
        ∃ y ∈ E, c * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  rintro ⟨c, hc, hall⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m : ℕ := Nat.ceil (1 / c) + 1
  have hm0 : m ≠ 0 := by positivity
  let F : Type := GaloisField 2 m
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 := by
    have : Algebra (ZMod 2) F := inferInstance
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    exact ringChar.eq F 2
  have hcardF : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  obtain ⟨hHcard, -, hHpin⟩ :=
    pinnedDistSet_card_eq_one_char_two_hyperplane (F := F) hchar (d := 3) (by norm_num)
  let H : Finset (Fin 3 → F) := Finset.univ.filter (fun x ↦ ∑ i : Fin 3, x i = 0)
  have hHE : (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) ≤ (H.card : ℝ) := by
    have hexp : ((3 : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hHcard.symm.le
  obtain ⟨y, -, hy⟩ := hall F H hHE
  rw [hHpin y, Nat.cast_one, hcardF, Nat.cast_pow, Nat.cast_ofNat] at hy
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self
  have hc_lt : 1 / c < (m : ℝ) := by
    have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil (1 / c)
    have hm_cast : (m : ℝ) = (Nat.ceil (1 / c) : ℝ) + 1 := by simp [m]
    linarith
  have h1 : 1 < c * (2 : ℝ) ^ m := by
    have hdiv : 1 / c < (2 : ℝ) ^ m := hc_lt.trans hm_lt
    rw [div_lt_iff₀ hc, mul_comm] at hdiv
    exact hdiv
  linarith

/-- In dimension `2` over any finite field `F` of characteristic `2`, for any subset
`A : Finset F`, the coset preimage `E = {x : Fin 2 → F | x 0 + x 1 ∈ A}` has cardinality
`A.card * Fintype.card F` and satisfies `|pinnedDistSet y E| ≤ A.card` for every `y : Fin 2 → F`. -/
theorem planar_char_two_coset_pinnedDistSet_card_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F = 2) (A : Finset F) :
    let E : Finset (Fin 2 → F) := Finset.univ.filter (fun x ↦ x 0 + x 1 ∈ A)
    E.card = A.card * Fintype.card F ∧
      ∀ y : Fin 2 → F, (pinnedDistSet y E).card ≤ A.card := by
  intro E
  let g : F × F → (Fin 2 → F) := fun p ↦ ![p.1 - p.2, p.2]
  have hg_inj : Function.Injective g := fun p q h ↦ by
    have h1 : p.2 = q.2 := congrFun h 1
    have h0 : p.1 - p.2 = q.1 - q.2 := congrFun h 0
    ext
    · rw [← sub_add_cancel p.1 p.2, h0, h1, sub_add_cancel]
    · exact h1
  have hE_eq : E = (A ×ˢ (Finset.univ : Finset F)).image g := by
    ext x
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, and_true]
    constructor
    · intro hx
      refine ⟨(x 0 + x 1, x 1), hx, ?_⟩
      ext i
      fin_cases i <;> simp [g]
    · rintro ⟨⟨a, b⟩, ha, rfl⟩
      simpa [g] using ha
  have hcard : E.card = A.card * Fintype.card F := by
    rw [hE_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_product, Finset.card_univ]
  refine ⟨hcard, fun y ↦ ?_⟩
  have hsub : pinnedDistSet y E ⊆ A.image (fun a ↦ (a - (y 0 + y 1)) ^ 2) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_pinnedDistSet_iff.mp ht
    have hxA : x 0 + x 1 ∈ A := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨x 0 + x 1, hxA, ?_⟩
    have hnorm := quadNormSq_sub_eq_sum_sub_sq_of_char_two hchar x y
    simpa [Fin.sum_univ_two] using hnorm.symm
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- For every `m ≥ 1`, there exists a finite field `F` of characteristic `2` and cardinality
`2 ^ (3 * m)` together with a planar subset `E ⊆ F²` of cardinality `2 ^ (4 * m) = |F| ^ (4 / 3)`
such that `|pinnedDistSet y E| ≤ 2 ^ m` for every `y ∈ F²`. -/
theorem exists_char_two_field_planar_pinnedDistSet_card_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      ringChar F = 2 ∧ Fintype.card F = 2 ^ (3 * m) ∧
      ∃ E : Finset (Fin 2 → F),
        E.card = 2 ^ (4 * m) ∧
        (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) ∧
        ∀ y : Fin 2 → F, (pinnedDistSet y E).card ≤ 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3m : 3 * m ≠ 0 := by omega
  let F : Type := GaloisField 2 (3 * m)
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 := by
    have : Algebra (ZMod 2) F := inferInstance
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    exact ringChar.eq F 2
  have hcardF : Fintype.card F = 2 ^ (3 * m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (3 * m) h3m]
  have hle : 2 ^ m ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, hcardF]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨hEcard, hEpin⟩ := planar_char_two_coset_pinnedDistSet_card_le hchar A
  let E : Finset (Fin 2 → F) := Finset.univ.filter (fun x ↦ x 0 + x 1 ∈ A)
  have hEcard4 : E.card = 2 ^ (4 * m) := by
    change (Finset.univ.filter (fun x : Fin 2 → F ↦ x 0 + x 1 ∈ A)).card = 2 ^ (4 * m)
    rw [hEcard, hAcard, hcardF, ← pow_add, show m + 3 * m = 4 * m by omega]
  have hrpow : (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) := by
    rw [hcardF, hEcard4, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ) (3 * m), ← Real.rpow_natCast (2 : ℝ) (4 * m),
      ← Real.rpow_mul (by positivity)]
    have hexp : ((3 * m : ℕ) : ℝ) * ((4 : ℝ) / 3) = ((4 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
  exact ⟨F, inferInstance, inferInstance, inferInstance, hchar, hcardF, E, hEcard4, hrpow,
    fun y ↦ (hEpin y).trans hAcard.le⟩

/-- **Characteristic-`2` sharpness for `hanson_lund_rocheNewton_planar_pinned`**: in dimension
`d = 2`, there is no positive constant `c₂ > 0` such that `|F| ^ (4 / 3) ≤ |E|` implies
`∃ y ∈ E, c₂ * |F| ≤ |pinnedDistSet y E|` across all finite fields without `ringChar F ≠ 2`. -/
theorem not_hanson_lund_rocheNewton_of_char_two :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (E : Finset (Fin 2 → F)),
        (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) →
        ∃ y ∈ E, c₂ * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  rintro ⟨c₂, hc₂, hall⟩
  let m : ℕ := Nat.ceil (1 / c₂) + 1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨F, _, _, _, -, hcardF, E, -, hE, hpin⟩ :=
    exists_char_two_field_planar_pinnedDistSet_card_le m hm1
  obtain ⟨y, -, hy⟩ := hall F E hE
  have hy_le : ((pinnedDistSet y E).card : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hpin y
  have hle : c₂ * (2 : ℝ) ^ (3 * m) ≤ (2 : ℝ) ^ m := by
    rw [hcardF, Nat.cast_pow, Nat.cast_ofNat] at hy
    exact hy.trans hy_le
  have hm_lt : (m : ℝ) < (4 : ℝ) ^ m := by
    have h2 : m < 2 ^ m := Nat.lt_two_pow_self
    have h24 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
    exact_mod_cast lt_of_lt_of_le h2 h24
  have hc_lt : 1 / c₂ < (m : ℝ) := by
    have hceil : 1 / c₂ ≤ (Nat.ceil (1 / c₂) : ℝ) := Nat.le_ceil (1 / c₂)
    have hm_cast : (m : ℝ) = (Nat.ceil (1 / c₂) : ℝ) + 1 := by simp [m]
    linarith
  have h1 : 1 < c₂ * (4 : ℝ) ^ m := by
    have hdiv : 1 / c₂ < (4 : ℝ) ^ m := hc_lt.trans hm_lt
    rw [div_lt_iff₀ hc₂, mul_comm] at hdiv
    exact hdiv
  have hpow3 : (2 : ℝ) ^ (3 * m) = (4 : ℝ) ^ m * (2 : ℝ) ^ m := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hgt : (2 : ℝ) ^ m < c₂ * (2 : ℝ) ^ (3 * m) := by
    rw [hpow3, ← mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) h1
  linarith

end PaperLib.FiniteFieldDistance
