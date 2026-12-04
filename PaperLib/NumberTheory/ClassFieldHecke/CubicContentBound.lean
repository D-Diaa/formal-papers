module

public import PaperLib.NumberTheory.ClassFieldHecke.CubicTorsionAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Squarefree.Basic
import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# Content Bounds and `a = 0` Counting for Symmetric Binary Cubic Forms

This module proves two key upper bounds used in the Davenport–Heilbronn large-prime sieve:
1. `card_symCubic_pos_content_le`: for any odd squarefree `g ≥ 1` and any negative quadratic
   discriminant `-D0 ≤ -3`, the number of `v : SymCubic ℤ` with `0 < v.a` whose Hessian is
   `g • f` for some `f ∈ primitiveReducedForms D0` is at most
   `3 * #(Nat.divisors g) * |Pic(O_{-D0})[3]|`, uniformly for ALL (not necessarily fundamental)
   discriminants `-D0`.
2. `card_symCubic_a_eq_zero_le`: the number of `v : SymCubic ℤ` with `v.a = 0`, `0 < v.b`,
   reduced Hessian, and `0 < v.cubicDisc < M` is at most `4 * M`.
-/

open scoped BigOperators Finset
open QuadraticAlgebra

namespace TauCeti.CubicContentBound

public section

open TauCeti.CubicTorsionAlgebra TauCeti.CubicTorsionAlgebra.SymCubic GlobalNumberFields

/-! ### Part 1: Elementary Squarefree Divisibility and `ZMod` Root Counting -/

private theorem dvd_of_dvd_sq_of_squarefree :
    ∀ {g : ℕ}, Squarefree g → ∀ {k : ℤ}, (g : ℤ) ∣ k ^ 2 → (g : ℤ) ∣ k := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg k hk
    by_cases hg1 : g = 1
    · subst hg1; exact one_dvd k
    · have hg0 : g ≠ 0 := hg.ne_zero
      have hgt1 : 1 < g := by omega
      let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ g := Nat.minFac_dvd g
      let m := g / p
      have hgpm : g = p * m := (Nat.mul_div_cancel' hpg).symm
      have hm_lt : m < g := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := by
        rw [hgpm] at hg
        exact hg.of_mul_right
      have hnpm : ¬ p ∣ m := by
        intro hpm
        rw [hgpm] at hg
        have hpp : p * p ∣ p * m := mul_dvd_mul_left p hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hg p hpp))
      have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnpm
      have hkn : g ∣ k.natAbs ^ 2 := by
        have h1 : (g : ℤ) ∣ ((k.natAbs ^ 2 : ℕ) : ℤ) := by
          simpa only [Nat.cast_pow, Int.natAbs_sq] using hk
        exact Int.natCast_dvd_natCast.mp h1
      have hp_dvd : p ∣ k.natAbs := hp.dvd_of_dvd_pow (dvd_trans hpg hkn)
      have hm_dvd_sq : (m : ℤ) ∣ k ^ 2 := dvd_trans (Int.natCast_dvd_natCast.mpr (by
        rw [hgpm]; exact dvd_mul_left m p)) hk
      have hm_dvd : m ∣ k.natAbs := Int.natCast_dvd.mp (ih m hm_lt hm_sq hm_dvd_sq)
      have hpm_dvd : g ∣ k.natAbs := by
        rw [hgpm]
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hm_dvd
      exact Int.natCast_dvd.mpr hpm_dvd

private theorem card_divisors_mul_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hcop : p.Coprime m) : #(Nat.divisors (p * m)) = 2 * #(Nat.divisors m) := by
  have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm.ne'
  have hunion : Nat.divisors (p * m) = Nat.divisors m ∪ (Nat.divisors m).image (p * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, hpm0, hm.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · right
        obtain ⟨d', rfl⟩ := hpd
        exact ⟨d', (Nat.mul_dvd_mul_iff_left hp.pos).mp hd, rfl⟩
      · left
        exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
    · rintro (hd | ⟨d', hd', rfl⟩)
      · exact dvd_mul_of_dvd_right hd p
      · exact mul_dvd_mul_left p hd'
  have hdisj : Disjoint (Nat.divisors m) ((Nat.divisors m).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_image] at hd2
    obtain ⟨d', _, rfl⟩ := hd2
    have hpm : p ∣ m := dvd_trans (dvd_mul_right p d') (Nat.mem_divisors.mp hd1).1
    exact (hp.coprime_iff_not_dvd.mp hcop) hpm
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), two_mul]

private theorem card_sq_eq_prime_le_two {p : ℕ} [NeZero p] (hp : p.Prime) (a : ℤ) :
    ((Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ^ 2 = (a : ZMod p))).card ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let S := (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ^ 2 = (a : ZMod p))
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_sq : x₀ ^ 2 = (a : ZMod p) := (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ {x₀, -x₀} := by
      intro x hx
      have hx_sq : x ^ 2 = (a : ZMod p) := (Finset.mem_filter.mp hx).2
      have hmul : (x - x₀) * (x + x₀) = 0 := by
        calc (x - x₀) * (x + x₀) = x ^ 2 - x₀ ^ 2 := by ring
          _ = (a : ZMod p) - (a : ZMod p) := by rw [hx_sq, hx₀_sq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- For any squarefree `g : ℕ` and any integer `a`, the congruence `x ^ 2 ≡ a [ZMOD g]` has at
most `#(Nat.divisors g)` solutions in `ZMod g`. -/
theorem card_sq_eq_le_card_divisors :
    ∀ {g : ℕ} [NeZero g], Squarefree g → ∀ a : ℤ,
      ((Finset.univ : Finset (ZMod g)).filter (fun x ↦ x ^ 2 = (a : ZMod g))).card ≤
        #(Nat.divisors g) := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro _ hg a
    by_cases hg1 : g = 1
    · subst hg1
      calc ((Finset.univ : Finset (ZMod 1)).filter (fun x ↦ x ^ 2 = (a : ZMod 1))).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ = #(Nat.divisors 1) := by decide
    · have hg0 : g ≠ 0 := hg.ne_zero
      let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ g := Nat.minFac_dvd g
      let m := g / p
      have hgpm : g = p * m := (Nat.mul_div_cancel' hpg).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpg) hp.pos
      have hm_lt : m < g := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := by rw [hgpm] at hg; exact hg.of_mul_right
      have hnpm : ¬ p ∣ m := by
        intro hpm
        rw [hgpm] at hg
        exact hp.ne_one (Nat.isUnit_iff.mp (hg p (mul_dvd_mul_left p hpm)))
      have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnpm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m := ⟨hm_pos.ne'⟩
      let e := (ZMod.ringEquivCongr hgpm).trans (ZMod.chineseRemainder hcop)
      let Sp := (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ^ 2 = (a : ZMod p))
      let Sm := (Finset.univ : Finset (ZMod m)).filter (fun x ↦ x ^ 2 = (a : ZMod m))
      let Sg := (Finset.univ : Finset (ZMod g)).filter (fun x ↦ x ^ 2 = (a : ZMod g))
      have hle : Sg.card ≤ (Sp ×ˢ Sm).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ e x) (fun x hx ↦ ?_)
          (fun x _ y _ hxy ↦ e.injective hxy)
        have hxsq : x ^ 2 = (a : ZMod g) := (Finset.mem_filter.mp hx).2
        have heq : e (x ^ 2) = e (a : ZMod g) := congrArg e hxsq
        rw [map_pow, map_intCast] at heq
        have h1 : (e x).1 ^ 2 = (a : ZMod p) := congrArg Prod.fst heq
        have h2 : (e x).2 ^ 2 = (a : ZMod m) := congrArg Prod.snd heq
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      rw [Finset.card_product] at hle
      have hp_le := card_sq_eq_prime_le_two hp a
      have hm_le := ih m hm_lt hm_sq a
      have hdiv : #(Nat.divisors g) = 2 * #(Nat.divisors m) := by
        rw [hgpm, card_divisors_mul_prime hp hm_pos hcop]
      rw [hdiv]
      exact hle.trans (Nat.mul_le_mul hp_le hm_le)

private theorem card_two_mul_add_sq_le_card_divisors {g : ℕ} [NeZero g] (hg_odd : Odd g)
    (hg_sq : Squarefree g) (D : ℤ) :
    ((Finset.univ : Finset (ZMod g)).filter
        (fun r ↦ (2 * r + (D : ZMod g)) ^ 2 = (D : ZMod g))).card ≤ #(Nat.divisors g) := by
  have h2cop : Nat.Coprime 2 g :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rintro ⟨k, hk⟩; obtain ⟨m, hm⟩ := hg_odd; omega)
  have h2unit : IsUnit (2 : ZMod g) := (ZMod.isUnit_iff_coprime 2 g).mpr h2cop
  have hinj : Function.Injective (fun r : ZMod g ↦ 2 * r + (D : ZMod g)) := by
    intro r₁ r₂ h
    have hmul : (2 : ZMod g) * r₁ = (2 : ZMod g) * r₂ := add_right_cancel h
    exact h2unit.mul_left_cancel hmul
  have hle :
      ((Finset.univ : Finset (ZMod g)).filter
          (fun r ↦ (2 * r + (D : ZMod g)) ^ 2 = (D : ZMod g))).card ≤
        ((Finset.univ : Finset (ZMod g)).filter (fun x ↦ x ^ 2 = (D : ZMod g))).card := by
    refine Finset.card_le_card_of_injOn (fun r ↦ 2 * r + (D : ZMod g)) ?_
      (fun _ _ _ _ h ↦ hinj h)
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  exact hle.trans (card_sq_eq_le_card_divisors hg_sq D)

/-! ### Part 2: Classification of Integral Ideals with Norm Ideal `(g)` -/

section NormGIdeal

variable {D : ℤ} [Fact (¬ IsSquare D)] (hD : D % 4 = 0 ∨ D % 4 = 1)

omit [Fact (¬ IsSquare D)] in
private theorem norm_basis_elem (m n : ℤ) :
    4 * QuadraticAlgebra.norm
        (m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D) =
      (((2 * m + D * n) ^ 2 - D * n ^ 2 : ℤ) : ℚ) := by
  rw [QuadraticAlgebra.norm_def]
  simp only [zsmul_eq_mul, re_add, im_add, re_mul, im_mul, re_intCast, im_intCast, re_one, im_one,
    QuadraticOrder.generator_re, QuadraticOrder.generator_im]
  push_cast
  ring

omit [Fact (¬ IsSquare D)] in
private theorem norm_basis_elem_int (hD : D % 4 = 0 ∨ D % 4 = 1) (m n : ℤ) :
    ∃ N : ℤ,
      4 * N = (2 * m + D * n) ^ 2 - D * n ^ 2 ∧
      QuadraticAlgebra.norm
        (m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D) = (N : ℚ) := by
  have hdiv4 : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases hD with h0 | h1
    · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      exact ⟨4 * k ^ 2 - k, by rw [hk]; ring⟩
    · have : (4 : ℤ) ∣ D - 1 := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨k, hk⟩ := this
      have hD1 : D = 4 * k + 1 := by omega
      exact ⟨4 * k ^ 2 + k, by rw [hD1]; ring⟩
  obtain ⟨q, hq⟩ := hdiv4
  refine ⟨m ^ 2 + D * m * n + q * n ^ 2, ?_, ?_⟩
  · linear_combination n ^ 2 * hq.symm
  · have h4 := norm_basis_elem (D := D) m n
    have h4' : (4 : ℚ) * ((m ^ 2 + D * m * n + q * n ^ 2 : ℤ) : ℚ) =
        (((2 * m + D * n) ^ 2 - D * n ^ 2 : ℤ) : ℚ) := by
      exact_mod_cast (by linear_combination n ^ 2 * hq.symm :
        4 * (m ^ 2 + D * m * n + q * n ^ 2) = (2 * m + D * n) ^ 2 - D * n ^ 2)
    linarith

private theorem dvd_int_of_mem_spanSingleton_nat {d : ℕ} (hd : 0 < d) {n : ℤ}
    (hmem : (n : QuadraticAlgebra ℚ (D : ℚ) 0) ∈
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
        (d : QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (d : ℤ) ∣ n := by
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton S).mp hmem
  have hr' : (r : K) * (d : K) = (n : K) := hr
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd.ne'
  have hr_eq : (r : K) = (((n : ℚ) / (d : ℚ) : ℚ) : K) := by
    apply mul_right_cancel₀ hdK
    rw [hr', Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_mul_cancel₀ _ hdK]
  obtain ⟨q, hq⟩ := exists_int_of_rat_mem_order hD (hr_eq ▸ r.2)
  refine ⟨q, ?_⟩
  have hqQ : (n : ℚ) = (d : ℚ) * (q : ℚ) := by
    rw [hq, mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
  exact_mod_cast hqQ

private theorem norm_dvd_of_mem_norm_ideal {g : ℕ} (hg : 0 < g)
    {𝔍 𝔍bar : FractionalIdeal
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)}
    (hJJb : 𝔍 * 𝔍bar = FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (g : QuadraticAlgebra ℚ (D : ℚ) 0))
    (hstar : ∀ z ∈ 𝔍, star z ∈ 𝔍bar)
    {m n : ℤ}
    (hz : m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D ∈ 𝔍) :
    ∃ N : ℤ, 4 * N = (2 * m + D * n) ^ 2 - D * n ^ 2 ∧ (g : ℤ) ∣ N := by
  obtain ⟨N, h4N, hnorm⟩ := norm_basis_elem_int hD m n
  refine ⟨N, h4N, ?_⟩
  have hmul : (m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D) *
      star (m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D) ∈
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
        (g : QuadraticAlgebra ℚ (D : ℚ) 0) :=
    hJJb ▸ FractionalIdeal.mul_mem_mul hz (hstar _ hz)
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm] at hmul
  have hmul' : (N : QuadraticAlgebra ℚ (D : ℚ) 0) ∈
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
        (g : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    simpa only [map_intCast] using hmul
  exact dvd_int_of_mem_spanSingleton_nat hD hg hmul'

private theorem exists_root_of_norm_ideal {g : ℕ} (hg_odd : Odd g) (hg_sq : Squarefree g)
    {𝔍 𝔍bar : FractionalIdeal
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)}
    (hJ1 : 𝔍 ≤ 1) (hJb1 : 𝔍bar ≤ 1)
    (hJJb : 𝔍 * 𝔍bar = FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (g : QuadraticAlgebra ℚ (D : ℚ) 0))
    (hstar1 : ∀ z ∈ 𝔍, star z ∈ 𝔍bar) (hstar2 : ∀ z ∈ 𝔍bar, star z ∈ 𝔍) :
    ∃ r : ZMod g,
      (2 * r + (D : ZMod g)) ^ 2 = (D : ZMod g) ∧
      ∀ m n : ℤ,
        m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D ∈ 𝔍 ↔
          (m : ZMod g) = (n : ZMod g) * r := by
  let O := (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let S := nonZeroDivisors O
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  classical
  let gen := QuadraticOrder.generator D
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_sq.ne_zero
  have hg_mem_J : (g : K) ∈ 𝔍 := by
    have hle : FractionalIdeal.spanSingleton S (g : K) ≤ 𝔍 := by
      rw [← hJJb]
      calc 𝔍 * 𝔍bar ≤ 𝔍 * 1 := FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
              FractionalIdeal.mul_mem_mul hx (hJb1 hy)
        _ = 𝔍 := mul_one 𝔍
    exact hle (FractionalIdeal.mem_spanSingleton_self S (g : K))
  have hgenO : gen ∈ O := by
    dsimp only [O]
    rw [QuadraticOrder.numberFieldOrder_toSubalgebra, QuadraticOrder.mem_toSubalgebra_iff]
    exact ⟨0, 1, by simp [gen]⟩
  have hg_in_L : ∃ m : ℤ, m • (1 : K) + (g : ℤ) • gen ∈ 𝔍 := by
    refine ⟨0, ?_⟩
    have h1 : (⟨gen, hgenO⟩ : O) • (g : K) ∈ 𝔍 := Submodule.smul_mem _ _ hg_mem_J
    have heq : (0 : ℤ) • (1 : K) + (g : ℤ) • gen = (⟨gen, hgenO⟩ : O) • (g : K) := by
      change (0 : ℤ) • (1 : K) + (g : ℤ) • gen = gen * (g : K)
      simp only [zero_smul, zero_add, zsmul_eq_mul, Int.cast_natCast, mul_comm]
    rw [heq]; exact h1
  have hex_pos : ∃ e : ℕ, 0 < e ∧ ∃ m : ℤ, m • (1 : K) + (e : ℤ) • gen ∈ 𝔍 :=
    ⟨g, hg_pos, hg_in_L⟩
  let e : ℕ := Nat.find hex_pos
  have he_spec := Nat.find_spec hex_pos
  have he_pos : 0 < e := he_spec.1
  have he_dvd_all : ∀ m n : ℤ, m • (1 : K) + n • gen ∈ 𝔍 → (e : ℤ) ∣ n := by
    intro m n hmn
    obtain ⟨me, hme⟩ := he_spec.2
    let q := n / (e : ℤ)
    let r := n % (e : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by exact_mod_cast he_pos.ne')
    have hr_lt : r < (e : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast he_pos)
    have hr_mem : (m - q * me) • (1 : K) + r • gen ∈ 𝔍 := by
      have hsub := Submodule.sub_mem _ hmn (Submodule.smul_mem _ (q : O) hme)
      have hdiv : q * (e : ℤ) + r = n := Int.ediv_mul_add_emod n (e : ℤ)
      have hdivK : (q : K) * (e : K) + (r : K) = (n : K) := by exact_mod_cast hdiv
      have heq : (m - q * me) • (1 : K) + r • gen =
          (m • (1 : K) + n • gen) - (q : O) • (me • (1 : K) + (e : ℤ) • gen) := by
        change (m - q * me) • (1 : K) + r • gen =
          (m • (1 : K) + n • gen) - ((q : O) : K) * (me • (1 : K) + (e : ℤ) • gen)
        simp only [SubringClass.coe_intCast, zsmul_eq_mul, mul_add, mul_one,
          Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        linear_combination gen * hdivK
      rw [heq]; exact hsub
    by_cases hr0' : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0'
    · exfalso
      have hr_nat_pos : 0 < r.toNat := by omega
      have hr_nat_lt : r.toNat < e := by omega
      have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have hmin := Nat.find_min hex_pos hr_nat_lt
      exact hmin ⟨hr_nat_pos, m - q * me, hr_eq.symm ▸ hr_mem⟩
  have he_dvd_g : e ∣ g := Int.natCast_dvd_natCast.mp (he_dvd_all _ _ hg_in_L.choose_spec)
  have he1 : e = 1 := by
    by_contra he_ne1
    let p := e.minFac
    have hp : p.Prime := Nat.minFac_prime he_ne1
    have hpe : p ∣ e := Nat.minFac_dvd e
    have hpg : p ∣ g := dvd_trans hpe he_dvd_g
    have hJ_le_p : 𝔍 ≤ FractionalIdeal.spanSingleton S (p : K) := by
      intro z hz
      have hzO : z ∈ QuadraticOrder.toSubalgebra D hD := by
        obtain ⟨u, hu⟩ := (FractionalIdeal.mem_one_iff S).mp (hJ1 hz)
        have hzO' : z ∈ (QuadraticOrder.numberFieldOrder D hD).toSubalgebra := hu ▸ u.2
        rwa [QuadraticOrder.numberFieldOrder_toSubalgebra] at hzO'
      obtain ⟨m, n, rfl⟩ := (QuadraticOrder.mem_toSubalgebra_iff D hD z).mp hzO
      have hpn : (p : ℤ) ∣ n := dvd_trans (Int.natCast_dvd_natCast.mpr hpe) (he_dvd_all m n hz)
      obtain ⟨N, h4N, hgN⟩ := norm_dvd_of_mem_norm_ideal hD hg_pos hJJb hstar1 hz
      have hpN : (p : ℤ) ∣ N := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) hgN
      have hp4m : (p : ℤ) ∣ (2 * m) ^ 2 := by
        obtain ⟨k, hk⟩ := hpn
        have h1 : (2 * m) ^ 2 = 4 * N - (4 * m * D * k + (D ^ 2 - D) * p * k ^ 2) * p := by
          rw [h4N, hk]; ring
        rw [h1]
        exact dvd_sub (dvd_mul_of_dvd_right hpN 4) (dvd_mul_left _ _)
      have hp_odd : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpg
        obtain ⟨k, hk⟩ := hpg
        obtain ⟨j, hj⟩ := hg_odd
        omega
      have hp2m : (p : ℤ) ∣ 2 * m :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hp4m
      have hpm : (p : ℤ) ∣ m := by
        have h2le : 2 ≤ p := hp.two_le
        have hnot2 : ¬ p ∣ 2 := by
          intro h
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
          omega
        have hcop : IsCoprime (p : ℤ) 2 := (hp.coprime_iff_not_dvd.mpr hnot2).isCoprime
        exact hcop.dvd_of_dvd_mul_left hp2m
      obtain ⟨m', hm'⟩ := hpm
      obtain ⟨n', hn'⟩ := hpn
      have hmemO : m' • (1 : K) + n' • gen ∈ O := by
        dsimp only [O]
        rw [QuadraticOrder.numberFieldOrder_toSubalgebra, QuadraticOrder.mem_toSubalgebra_iff]
        exact ⟨m', n', rfl⟩
      refine (FractionalIdeal.mem_spanSingleton S).mpr ⟨⟨m' • (1 : K) + n' • gen, hmemO⟩, ?_⟩
      change (m' • (1 : K) + n' • gen) * (p : K) = m • (1 : K) + n • gen
      rw [hm', hn']
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_one]
      ring
    have hJb_le_p : 𝔍bar ≤ FractionalIdeal.spanSingleton S (p : K) := by
      intro z hz
      have hsz : star z ∈ FractionalIdeal.spanSingleton S (p : K) := hJ_le_p (hstar2 z hz)
      obtain ⟨u, hu⟩ := (FractionalIdeal.mem_spanSingleton S).mp hsz
      refine (FractionalIdeal.mem_spanSingleton S).mpr
        ⟨⟨star (u : K), star_mem_numberFieldOrder hD u.2⟩, ?_⟩
      have hu' : (u : K) * (p : K) = star z := hu
      change star (u : K) * (p : K) = z
      rw [← star_star z, ← hu', star_mul', star_natCast, mul_comm]
    have hgp2 : FractionalIdeal.spanSingleton S (g : K) ≤
        FractionalIdeal.spanSingleton S ((p ^ 2 : ℕ) : K) := by
      rw [← hJJb]
      calc 𝔍 * 𝔍bar
          ≤ FractionalIdeal.spanSingleton S (p : K) * FractionalIdeal.spanSingleton S (p : K) :=
            FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
              FractionalIdeal.mul_mem_mul (hJ_le_p hx) (hJb_le_p hy)
        _ = FractionalIdeal.spanSingleton S ((p ^ 2 : ℕ) : K) := by
            rw [← map_mul]; congr 1; push_cast; ring
    have hp2_dvd_g : p ^ 2 ∣ g := Int.natCast_dvd_natCast.mp
      (dvd_int_of_mem_spanSingleton_nat hD (pow_pos hp.pos 2)
        (by simpa only [Int.cast_natCast] using
          hgp2 (FractionalIdeal.mem_spanSingleton_self S (g : K))))
    exact hp.ne_one (Nat.isUnit_iff.mp (hg_sq p (by rwa [sq] at hp2_dvd_g)))
  have he_spec2 : ∃ m : ℤ, m • (1 : K) + (e : ℤ) • gen ∈ 𝔍 := he_spec.2
  rw [he1] at he_spec2
  obtain ⟨r₀, hr₀⟩ := he_spec2
  have hz₀ : r₀ • (1 : K) + (1 : ℤ) • gen ∈ 𝔍 := by simpa only [Nat.cast_one] using hr₀
  refine ⟨(r₀ : ZMod g), ?_, ?_⟩
  · obtain ⟨N, h4N, hgN⟩ := norm_dvd_of_mem_norm_ideal hD hg_pos hJJb hstar1 hz₀
    have hdvd : (g : ℤ) ∣ (2 * r₀ + D) ^ 2 - D := by
      have : (2 * r₀ + D) ^ 2 - D = 4 * N := by linarith
      rw [this]
      exact dvd_mul_of_dvd_right hgN 4
    have h0 : (((2 * r₀ + D) ^ 2 - D : ℤ) : ZMod g) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  · intro m n
    constructor
    · intro hmn
      have hk_mem : ((m - n * r₀ : ℤ) : K) ∈ 𝔍 := by
        have hsub : (m • (1 : K) + n • QuadraticOrder.generator D) -
            (n : O) • (r₀ • (1 : K) + (1 : ℤ) • gen) ∈ 𝔍 :=
          Submodule.sub_mem _ hmn (Submodule.smul_mem _ (n : O) hz₀)
        have heq : ((m - n * r₀ : ℤ) : K) = (m • (1 : K) + n • QuadraticOrder.generator D) -
            (n : O) • (r₀ • (1 : K) + (1 : ℤ) • gen) := by
          simp only [gen, Subalgebra.smul_def, SubringClass.coe_intCast, zsmul_eq_mul, mul_one,
            one_mul, Int.cast_sub, Int.cast_mul, Int.cast_one]
          ring
        rwa [heq]
      have hk_bar : ((m - n * r₀ : ℤ) : K) ∈ 𝔍bar := by
        have := hstar1 _ hk_mem
        rwa [star_intCast] at this
      have hk2 : (((m - n * r₀) ^ 2 : ℤ) : K) ∈ FractionalIdeal.spanSingleton S (g : K) := by
        have hmul := FractionalIdeal.mul_mem_mul hk_mem hk_bar
        rw [hJJb] at hmul
        simpa only [sq, Int.cast_mul] using hmul
      have hg_dvd_k2 : (g : ℤ) ∣ (m - n * r₀) ^ 2 :=
        dvd_int_of_mem_spanSingleton_nat hD hg_pos hk2
      have hg_dvd_k : (g : ℤ) ∣ m - n * r₀ := dvd_of_dvd_sq_of_squarefree hg_sq hg_dvd_k2
      have h0 : ((m - n * r₀ : ℤ) : ZMod g) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hg_dvd_k
      push_cast at h0
      exact sub_eq_zero.mp h0
    · intro hmod
      have h0 : ((m - n * r₀ : ℤ) : ZMod g) = 0 := by push_cast; exact sub_eq_zero.mpr hmod
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp h0
      have hsum : (q : O) • (g : K) + (n : O) • (r₀ • (1 : K) + (1 : ℤ) • gen) ∈ 𝔍 :=
        Submodule.add_mem _ (Submodule.smul_mem _ (q : O) hg_mem_J)
          (Submodule.smul_mem _ (n : O) hz₀)
      have hqK : (m : K) - (n : K) * (r₀ : K) = (g : K) * (q : K) := by exact_mod_cast hq
      have heq : m • (1 : K) + n • QuadraticOrder.generator D =
          (q : O) • (g : K) + (n : O) • (r₀ • (1 : K) + (1 : ℤ) • gen) := by
        simp only [gen, Subalgebra.smul_def, SubringClass.coe_intCast, zsmul_eq_mul, mul_one,
          one_mul, Int.cast_one]
        linear_combination hqK
      rwa [heq]

end NormGIdeal

/-! ### Part 3: Conductor-Independent Content-`g` Upper Bound -/

section ContentBound

private theorem ncard_le_of_fiber_bound {α β : Type*} [Finite β] {S : Set α} {k : ℕ}
    (ι : α → β)
    (hfib : ∀ b : β, {x ∈ S | ι x = b}.Finite ∧ {x ∈ S | ι x = b}.ncard ≤ k) :
    S.Finite ∧ S.ncard ≤ Nat.card β * k := by
  classical
  have hS : S = ⋃ b : β, {x ∈ S | ι x = b} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sep_iff]
    exact ⟨fun hx ↦ ⟨ι x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hfin : S.Finite := by
    rw [hS]
    exact Set.finite_iUnion fun b ↦ (hfib b).1
  refine ⟨hfin, ?_⟩
  let U : Finset β := Set.finite_univ.toFinset
  have hU_card : U.card = Nat.card β := by
    have h1 : (Set.univ : Set β).ncard = U.card := Set.ncard_eq_toFinset_card _ Set.finite_univ
    rw [Set.ncard_univ] at h1
    exact h1.symm
  have hSU : S = ⋃ b ∈ U, {x ∈ S | ι x = b} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sep_iff]
    exact ⟨fun hx ↦ ⟨ι x, Set.Finite.mem_toFinset _ |>.mpr (Set.mem_univ _), hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hgen : ∀ A : Finset β, (⋃ b ∈ A, {x ∈ S | ι x = b}).ncard ≤ A.card * k := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have hbi : (⋃ b ∈ insert a s, {x ∈ S | ι x = b}) =
          {x ∈ S | ι x = a} ∪ ⋃ b ∈ s, {x ∈ S | ι x = b} := by
        ext x; simp
      rw [Finset.card_insert_of_notMem has, hbi, Nat.add_mul, one_mul]
      calc ({x ∈ S | ι x = a} ∪ ⋃ b ∈ s, {x ∈ S | ι x = b}).ncard
          ≤ {x ∈ S | ι x = a}.ncard + (⋃ b ∈ s, {x ∈ S | ι x = b}).ncard :=
            Set.ncard_union_le _ _
        _ ≤ k + s.card * k := Nat.add_le_add (hfib a).2 ih
        _ = s.card * k + k := Nat.add_comm _ _
  rw [hSU, ← hU_card]
  exact hgen U

private theorem star_mem_mul_of_star_mem {D : ℤ} [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1)
    {I J I' J' : FractionalIdeal
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)}
    (hI : ∀ x ∈ I, star x ∈ I') (hJ : ∀ y ∈ J, star y ∈ J') :
    ∀ z ∈ I * J, star z ∈ I' * J' := by
  intro z hz
  have hz' : z ∈ FractionalIdeal.coeToSubmodule I * FractionalIdeal.coeToSubmodule J := by
    rwa [← FractionalIdeal.coeToSubmodule_mul]
  refine Submodule.mul_induction_on hz' (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [star_mul']
    exact FractionalIdeal.mul_mem_mul (hI x hx) (hJ y hy)
  · rw [star_add]
    exact Submodule.add_mem _ hx hy

private theorem star_mem_spanSingleton {D : ℤ} [Fact (¬ IsSquare D)]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    ∀ z ∈ FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) α,
      star z ∈ FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) (star α) := by
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  intro z hz
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton S).mp hz
  refine (FractionalIdeal.mem_spanSingleton S).mpr
    ⟨⟨star (r : K), star_mem_numberFieldOrder hD r.2⟩, ?_⟩
  change star (r : K) * star α = star ((r : K) * α)
  rw [star_mul']

private theorem cubicAlpha_ne_zero {D : ℤ} {g : ℕ} (hg_pos : 0 < g)
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hApos : 0 < f.a)
    {v : SymCubic ℤ} (hQ : v.hessianForm = (g : ℤ) • f) :
    cubicAlpha f D v ≠ 0 := by
  intro h0
  have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hnorm := norm_cubicAlpha hf hgZ_ne hQ
  rw [h0, QuadraticAlgebra.norm_zero, Int.cast_natCast] at hnorm
  have hpos : (0 : ℚ) < (g : ℚ) * (f.a : ℚ) ^ 3 := by
    have hgQ : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
    have haQ : (0 : ℚ) < (f.a : ℚ) := by exact_mod_cast hApos
    positivity
  linarith

private lemma cm_mul_rearrange {M : Type*} [CommMonoid M] (a b c d e f k : M)
    (hab : a * b = k * c) (hde : d * e = c) (hcf : c * f = 1) :
    (a * d * f) * (b * e * f) = k := by
  calc (a * d * f) * (b * e * f)
      = (a * b) * (d * e) * (f * f) := by
        rw [mul_mul_mul_comm (a * d) f (b * e) f, mul_mul_mul_comm a d b e]
    _ = k * (c * f) * (c * f) := by
        rw [hab, hde, mul_assoc k, mul_assoc k, mul_mul_mul_comm c c f f, ← mul_assoc]
    _ = k := by rw [hcf, mul_one, mul_one]

private lemma cm_mul_cancel_right {M : Type*} [CommMonoid M] (a b c d e : M)
    (hbc : b * c = d) (hde : d * e = 1) : a * b * e * c = a := by
  rw [mul_assoc (a * b), mul_comm e c, ← mul_assoc (a * b), mul_assoc a b c, hbc,
    mul_assoc a d e, hde, mul_one]

/-- The norm-`g` ideal `𝔍(f, v) = (α₀) * Ibar³ * (A⁻³)` attached to `v` with `Q(v) = g • f`. -/
private noncomputable def cubicJ {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D) (v : SymCubic ℤ) :
    FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  FractionalIdeal.spanSingleton S (cubicAlpha f D v) *
    (f.reflected.fractionalIdeal D (f.discrim_reflected.trans hf)) ^ 3 *
    FractionalIdeal.spanSingleton S (((f.a : K) ^ 3)⁻¹)

/-- The conjugate norm-`g` ideal `𝔍bar(f, v)`. -/
private noncomputable def cubicJBar {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D) (v : SymCubic ℤ) :
    FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  FractionalIdeal.spanSingleton S (star (cubicAlpha f D v)) *
    (f.fractionalIdeal D hf) ^ 3 *
    FractionalIdeal.spanSingleton S (((f.a : K) ^ 3)⁻¹)

private theorem ideal_J_props {g D0 : ℕ} (hg_pos : 0 < g) (hD0 : 3 ≤ D0)
    (hD : (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1)
    [Fact (¬ IsSquare (-(D0 : ℤ)))] [NeZero D0]
    (v : SymCubic ℤ) (f : BinaryQuadraticForm ℤ)
    (hfmem : f ∈ primitiveReducedForms D0) (hQ : v.hessianForm = (g : ℤ) • f) :
    have hf : f.discrim = -(D0 : ℤ) := ((mem_primitiveReducedForms (by omega)).mp hfmem).1
    cubicJ hD f hf v ≤ 1 ∧
      cubicJBar hD f hf v ≤ 1 ∧
      cubicJ hD f hf v * cubicJBar hD f hf v =
        FractionalIdeal.spanSingleton
          (nonZeroDivisors (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) hD).toSubalgebra)
          (g : QuadraticAlgebra ℚ ((-(D0 : ℤ) : ℤ) : ℚ) 0) ∧
      (∀ z ∈ cubicJ hD f hf v, star z ∈ cubicJBar hD f hf v) ∧
      (∀ z ∈ cubicJBar hD f hf v, star z ∈ cubicJ hD f hf v) ∧
      cubicJ hD f hf v * (f.fractionalIdeal (-(D0 : ℤ)) hf) ^ 3 =
        FractionalIdeal.spanSingleton
          (nonZeroDivisors (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) hD).toSubalgebra)
          (cubicAlpha f (-(D0 : ℤ)) v) := by
  let D : ℤ := -(D0 : ℤ)
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  obtain ⟨hf, _, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hfmem
  have hApos : 0 < f.a := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D0).mp
    (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
      hfmem)).2.1
  let hf' : f.reflected.discrim = D := f.discrim_reflected.trans hf
  have hprim' : f.reflected.IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_reflected,
      ← BinaryQuadraticForm.isPrimitive_iff]
    exact hprim
  let I : FractionalIdeal S K := f.fractionalIdeal D hf
  let Ibar : FractionalIdeal S K := f.reflected.fractionalIdeal D hf'
  let α₀ : K := cubicAlpha f D v
  let A : K := (f.a : K)
  let sα : FractionalIdeal S K := FractionalIdeal.spanSingleton S α₀
  let sα' : FractionalIdeal S K := FractionalIdeal.spanSingleton S (star α₀)
  let sA : FractionalIdeal S K := FractionalIdeal.spanSingleton S (A ^ 3)
  let sAi : FractionalIdeal S K := FractionalIdeal.spanSingleton S ((A ^ 3)⁻¹)
  have hAne : A ≠ 0 := by dsimp only [A]; exact_mod_cast hApos.ne'
  have hIIbar : Ibar * I = FractionalIdeal.spanSingleton S A :=
    BinaryQuadraticForm.fractionalIdeal_reflected_mul hf hprim
  have hIbarI3 : Ibar ^ 3 * I ^ 3 = sA := by
    dsimp only [sA]
    rw [← mul_pow, hIIbar, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one,
      map_mul, map_mul]
  have hA3inv : sA * sAi = 1 := by
    dsimp only [sA, sAi]
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 3 hAne), map_one]
  have hle1 : sα ≤ I ^ 3 := spanSingleton_cubicAlpha_le_cube hf hprim hgZ_ne hQ
  have hQrefl : v.reflect.hessianForm = (g : ℤ) • f.reflected := by
    rw [SymCubic.hessianForm_reflect, hQ]
    ext <;> simp only [BinaryQuadraticForm.reflected_a, BinaryQuadraticForm.reflected_b,
      BinaryQuadraticForm.reflected_c, BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
      BinaryQuadraticForm.smul_c', smul_eq_mul, mul_neg]
  have hle2 : sα' ≤ Ibar ^ 3 := by
    dsimp only [sα']
    rw [show star α₀ = cubicAlpha f.reflected D v.reflect from star_cubicAlpha f v]
    exact spanSingleton_cubicAlpha_le_cube hf' hprim' hgZ_ne hQrefl
  have hJ1 : sα * Ibar ^ 3 * sAi ≤ 1 := by
    calc sα * Ibar ^ 3 * sAi
        ≤ I ^ 3 * Ibar ^ 3 * sAi := by
          refine FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦ FractionalIdeal.mul_mem_mul ?_ hy
          exact FractionalIdeal.mul_le.mpr (fun _ ha _ hb ↦
            FractionalIdeal.mul_mem_mul (hle1 ha) hb) hx
      _ = (Ibar ^ 3 * I ^ 3) * sAi := by rw [mul_comm (I ^ 3)]
      _ = 1 := by rw [hIbarI3, hA3inv]
  have hJb1 : sα' * I ^ 3 * sAi ≤ 1 := by
    calc sα' * I ^ 3 * sAi
        ≤ Ibar ^ 3 * I ^ 3 * sAi := by
          refine FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦ FractionalIdeal.mul_mem_mul ?_ hy
          exact FractionalIdeal.mul_le.mpr (fun _ ha _ hb ↦
            FractionalIdeal.mul_mem_mul (hle2 ha) hb) hx
      _ = 1 := by rw [hIbarI3, hA3inv]
  have hαstar : sα * sα' = FractionalIdeal.spanSingleton S (g : K) * sA := by
    dsimp only [sα, sα', sA]
    rw [← map_mul, ← map_mul]
    congr 1
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_cubicAlpha hf hgZ_ne hQ]
    simp only [A, map_mul, map_pow, map_intCast, map_natCast, Int.cast_natCast]
  have hJJb : (sα * Ibar ^ 3 * sAi) * (sα' * I ^ 3 * sAi) =
      FractionalIdeal.spanSingleton S (g : K) :=
    cm_mul_rearrange sα sα' sA (Ibar ^ 3) (I ^ 3) sAi (FractionalIdeal.spanSingleton S (g : K))
      hαstar hIbarI3 hA3inv
  have hstarA3 : star ((A ^ 3)⁻¹ : K) = (A ^ 3)⁻¹ := by
    simp only [A, star_inv₀, star_pow, star_intCast]
  have hstar1 : ∀ z ∈ sα * Ibar ^ 3 * sAi, star z ∈ sα' * I ^ 3 * sAi :=
    star_mem_mul_of_star_mem hD
      (star_mem_mul_of_star_mem hD (star_mem_spanSingleton hD α₀)
        (fun x hx ↦ star_mem_pow_of_star_mem hD
          (fun y hy ↦ star_mem_fractionalIdeal_of_reflected hf hy) 3 hx))
      (fun x hx ↦ by
        dsimp only [sAi] at hx ⊢
        rw [← hstarA3]
        exact star_mem_spanSingleton hD _ x hx)
  have hstar2 : ∀ z ∈ sα' * I ^ 3 * sAi, star z ∈ sα * Ibar ^ 3 * sAi :=
    star_mem_mul_of_star_mem hD
      (star_mem_mul_of_star_mem hD
        (fun x hx ↦ by simpa only [star_star] using star_mem_spanSingleton hD (star α₀) x hx)
        (fun x hx ↦ star_mem_pow_of_star_mem hD
          (fun y hy ↦ star_mem_reflected_fractionalIdeal hf hy) 3 hx))
      (fun x hx ↦ by
        dsimp only [sAi] at hx ⊢
        rw [← hstarA3]
        exact star_mem_spanSingleton hD _ x hx)
  have hJI3 : sα * Ibar ^ 3 * sAi * I ^ 3 = sα :=
    cm_mul_cancel_right sα (Ibar ^ 3) (I ^ 3) sA sAi hIbarI3 hA3inv
  exact ⟨hJ1, hJb1, hJJb, hstar1, hstar2, hJI3⟩

private lemma cm_ratio_cube {M : Type*} [CommMonoid M] (s1 s2 s2i i1 i2 u2i j : M)
    (h1 : j * i1 = s1) (h2 : j * i2 = s2) (hi2 : i2 * u2i = 1) (hs2 : s2 * s2i = 1) :
    s1 * s2i = i1 * u2i := by
  calc s1 * s2i
      = (s1 * i2) * (s2i * u2i) := by rw [mul_mul_mul_comm, hi2, mul_one]
    _ = (j * i1 * i2) * (s2i * u2i) := by rw [← h1]
    _ = (j * i2 * i1) * (s2i * u2i) := by rw [mul_assoc j, mul_comm i1 i2, ← mul_assoc j]
    _ = (s2 * i1) * (s2i * u2i) := by rw [h2]
    _ = (s2 * s2i) * (i1 * u2i) := mul_mul_mul_comm _ _ _ _
    _ = i1 * u2i := by rw [hs2, one_mul]

private theorem pic_cube_of_cubicJ_eq {g D0 : ℕ} (hg_pos : 0 < g) (hD0 : 3 ≤ D0)
    (hD : (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1)
    [Fact (¬ IsSquare (-(D0 : ℤ)))] [NeZero D0]
    {v₁ v₂ : SymCubic ℤ} {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hf₁mem : f₁ ∈ primitiveReducedForms D0) (hf₂mem : f₂ ∈ primitiveReducedForms D0)
    (hQ₁ : v₁.hessianForm = (g : ℤ) • f₁) (hQ₂ : v₂.hessianForm = (g : ℤ) • f₂)
    (hJeq : cubicJ hD f₁ ((mem_primitiveReducedForms (by omega)).mp hf₁mem).1 v₁ =
      cubicJ hD f₂ ((mem_primitiveReducedForms (by omega)).mp hf₂mem).1 v₂) :
    (BinaryQuadraticForm.picClass (-(D0 : ℤ)) hD
      ⟨f₁, inf_le_right (a := BinaryQuadraticForm.posDef D0)
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf₁mem)⟩ *
      (BinaryQuadraticForm.picClass (-(D0 : ℤ)) hD
        ⟨f₂, inf_le_right (a := BinaryQuadraticForm.posDef D0)
          (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
            hf₂mem)⟩)⁻¹) ^ 3 = 1 := by
  let D : ℤ := -(D0 : ℤ)
  let O := QuadraticOrder.numberFieldOrder D hD
  let S := nonZeroDivisors O.toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨hf₁, _, hprim₁⟩ := (mem_primitiveReducedForms (by omega)).mp hf₁mem
  obtain ⟨hf₂, _, hprim₂⟩ := (mem_primitiveReducedForms (by omega)).mp hf₂mem
  have hA1pos : 0 < f₁.a := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D0).mp
    (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf₁mem)).2.1
  have hA2pos : 0 < f₂.a := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D0).mp
    (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf₂mem)).2.1
  have hJI1 := (ideal_J_props hg_pos hD0 hD v₁ f₁ hf₁mem hQ₁).2.2.2.2.2
  have hJI2 := (ideal_J_props hg_pos hD0 hD v₂ f₂ hf₂mem hQ₂).2.2.2.2.2
  let α₁ : K := cubicAlpha f₁ D v₁
  let α₂ : K := cubicAlpha f₂ D v₂
  have hα₁ne : α₁ ≠ 0 := cubicAlpha_ne_zero hg_pos hf₁ hA1pos hQ₁
  have hα₂ne : α₂ ≠ 0 := cubicAlpha_ne_zero hg_pos hf₂ hA2pos hQ₂
  let U₁ := f₁.invertibleFractionalIdeal D hf₁ hprim₁
  let U₂ := f₂.invertibleFractionalIdeal D hf₂ hprim₂
  have hU2inv : (f₂.fractionalIdeal D hf₂) ^ 3 * ((↑U₂⁻¹ : FractionalIdeal S K)) ^ 3 = 1 := by
    rw [← mul_pow, ← BinaryQuadraticForm.coe_invertibleFractionalIdeal f₂ D hf₂ hprim₂,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  have hα2inv : FractionalIdeal.spanSingleton S α₂ * FractionalIdeal.spanSingleton S α₂⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hα₂ne, map_one]
  have hUeq : FractionalIdeal.spanSingleton S (α₁ * α₂⁻¹) =
      (((U₁ * U₂⁻¹) ^ 3 : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) := by
    rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow,
      BinaryQuadraticForm.coe_invertibleFractionalIdeal, map_mul]
    exact cm_ratio_cube (FractionalIdeal.spanSingleton S α₁) (FractionalIdeal.spanSingleton S α₂)
      (FractionalIdeal.spanSingleton S α₂⁻¹) ((f₁.fractionalIdeal D hf₁) ^ 3)
      ((f₂.fractionalIdeal D hf₂) ^ 3) (((↑U₂⁻¹ : FractionalIdeal S K)) ^ 3)
      (cubicJ hD f₁ hf₁ v₁) hJI1 (hJeq ▸ hJI2) hU2inv hα2inv
  rw [BinaryQuadraticForm.picClass_def, BinaryQuadraticForm.picClass_def, ← map_inv,
    ← map_mul, ← map_pow]
  change ClassGroup.mk K ((U₁ * U₂⁻¹) ^ 3) = 1
  rw [ClassGroup.mk_eq_one_iff_exists]
  refine ⟨Units.mk0 (α₁ * α₂⁻¹) (mul_ne_zero hα₁ne (inv_ne_zero hα₂ne)), Units.ext ?_⟩
  rw [coe_toPrincipalIdeal]
  exact hUeq

/-- Conductor-independent upper bound for odd squarefree content `g`: for every `D0 ≥ 3` with
`(-D0 : ℤ) % 4 ∈ {0, 1}`, the number of `v : SymCubic ℤ` with `0 < v.a` and
`v.hessianForm = g • f` for some `f ∈ primitiveReducedForms D0` is at most
`3 * #(Nat.divisors g) * |Pic(O_{-D0})[3]|`. -/
theorem card_symCubic_pos_content_le {g : ℕ} (hg_odd : Odd g) (hg_sq : Squarefree g)
    {D0 : ℕ} (hD0 : 3 ≤ D0) (hD : (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1) :
    let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast (by omega)⟩
    let O := QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) hD
    ({v : SymCubic ℤ | 0 < v.a ∧
        ∃ f ∈ primitiveReducedForms D0, v.hessianForm = (g : ℤ) • f}).Finite ∧
    ({v : SymCubic ℤ | 0 < v.a ∧
        ∃ f ∈ primitiveReducedForms D0, v.hessianForm = (g : ℤ) • f}).ncard ≤
      3 * #(Nat.divisors g) * Nat.card {c : Pic O // c ^ 3 = 1} := by
  classical
  let D : ℤ := -(D0 : ℤ)
  have : Fact (¬ IsSquare D) := ⟨not_isSquare_neg_natCast (by omega)⟩
  have : NeZero D0 := ⟨by omega⟩
  have : NeZero g := ⟨hg_sq.ne_zero⟩
  let O := QuadraticOrder.numberFieldOrder D hD
  let S := nonZeroDivisors O.toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let gen := QuadraticOrder.generator D
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_sq.ne_zero
  have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  let T : Set (SymCubic ℤ) :=
    {v | 0 < v.a ∧ ∃ f ∈ primitiveReducedForms D0, v.hessianForm = (g : ℤ) • f}
  let R := {r : ZMod g // (2 * r + (D : ZMod g)) ^ 2 = (D : ZMod g)}
  let C := {c : Pic O // c ^ 3 = 1}
  have hPic_fin : Finite (Pic O) :=
    Finite.of_equiv _ (Equiv.ofBijective _
      (BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D0 hD))
  have hC_fin : Finite C := Subtype.finite
  have hR_fin : Finite R := Subtype.finite
  have hR_card : Nat.card R ≤ #(Nat.divisors g) := by
    let F := (Finset.univ : Finset (ZMod g)).filter
      (fun r ↦ (2 * r + (D : ZMod g)) ^ 2 = (D : ZMod g))
    have heq : Nat.card R = F.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [heq]
    exact card_two_mul_add_sq_le_card_divisors hg_odd hg_sq D
  by_cases hRne : Nonempty R
  · let r0 : R := Classical.arbitrary R
    let fOf (v : SymCubic ℤ) (hv : v ∈ T) : BinaryQuadraticForm ℤ := Classical.choose hv.2
    have hfOf_spec : ∀ (v : SymCubic ℤ) (hv : v ∈ T),
        fOf v hv ∈ primitiveReducedForms D0 ∧ v.hessianForm = (g : ℤ) • fOf v hv :=
      fun v hv ↦ Classical.choose_spec hv.2
    let JOf (v : SymCubic ℤ) (hv : v ∈ T) : FractionalIdeal S K :=
      cubicJ hD (fOf v hv) ((mem_primitiveReducedForms (by omega)).mp (hfOf_spec v hv).1).1 v
    have hrOf_ex : ∀ (v : SymCubic ℤ) (hv : v ∈ T),
        ∃ r : R, ∀ m n : ℤ,
          m • (1 : K) + n • gen ∈ JOf v hv ↔ (m : ZMod g) = (n : ZMod g) * r.1 := by
      intro v hv
      obtain ⟨hJ1, hJb1, hJJb, hstar1, hstar2, _⟩ :=
        ideal_J_props hg_pos hD0 hD v (fOf v hv) (hfOf_spec v hv).1 (hfOf_spec v hv).2
      obtain ⟨r, hr_sq, hr_iff⟩ :=
        exists_root_of_norm_ideal hD hg_odd hg_sq hJ1 hJb1 hJJb hstar1 hstar2
      exact ⟨⟨r, hr_sq⟩, hr_iff⟩
    let rOf (v : SymCubic ℤ) (hv : v ∈ T) : R := Classical.choose (hrOf_ex v hv)
    have hrOf_spec : ∀ (v : SymCubic ℤ) (hv : v ∈ T) (m n : ℤ),
        m • (1 : K) + n • gen ∈ JOf v hv ↔ (m : ZMod g) = (n : ZMod g) * (rOf v hv).1 :=
      fun v hv ↦ Classical.choose_spec (hrOf_ex v hv)
    have hJ_eq_of_r_eq : ∀ {v₁ v₂ : SymCubic ℤ} (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T),
        rOf v₁ hv₁ = rOf v₂ hv₂ → JOf v₁ hv₁ = JOf v₂ hv₂ := by
      intro v₁ v₂ hv₁ hv₂ hreq
      have hJ1 := (ideal_J_props hg_pos hD0 hD v₁ (fOf v₁ hv₁)
        (hfOf_spec v₁ hv₁).1 (hfOf_spec v₁ hv₁).2).1
      have hJ2 := (ideal_J_props hg_pos hD0 hD v₂ (fOf v₂ hv₂)
        (hfOf_spec v₂ hv₂).1 (hfOf_spec v₂ hv₂).2).1
      have hmem_O : ∀ {I : FractionalIdeal S K}, I ≤ 1 → ∀ z ∈ I,
          z ∈ QuadraticOrder.toSubalgebra D hD := by
        intro I hI z hz
        obtain ⟨u, hu⟩ := (FractionalIdeal.mem_one_iff S).mp (hI hz)
        have hzu : z ∈ (QuadraticOrder.numberFieldOrder D hD).toSubalgebra := hu ▸ u.2
        rwa [QuadraticOrder.numberFieldOrder_toSubalgebra] at hzu
      ext z
      constructor
      · intro hz
        obtain ⟨m, n, rfl⟩ := (QuadraticOrder.mem_toSubalgebra_iff D hD z).mp (hmem_O hJ1 z hz)
        exact (hrOf_spec v₂ hv₂ m n).mpr (hreq ▸ (hrOf_spec v₁ hv₁ m n).mp hz)
      · intro hz
        obtain ⟨m, n, rfl⟩ := (QuadraticOrder.mem_toSubalgebra_iff D hD z).mp (hmem_O hJ2 z hz)
        exact (hrOf_spec v₁ hv₁ m n).mpr (hreq.symm ▸ (hrOf_spec v₂ hv₂ m n).mp hz)
    let picOf (v : SymCubic ℤ) (hv : v ∈ T) : Pic O :=
      BinaryQuadraticForm.picClass D hD
        ⟨fOf v hv, inf_le_right (a := BinaryQuadraticForm.posDef D0)
          (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
            (hfOf_spec v hv).1)⟩
    have hpic_cube : ∀ {v₁ v₂ : SymCubic ℤ} (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T),
        rOf v₁ hv₁ = rOf v₂ hv₂ → (picOf v₁ hv₁ * (picOf v₂ hv₂)⁻¹) ^ 3 = 1 :=
      fun hv₁ hv₂ hreq ↦ pic_cube_of_cubicJ_eq hg_pos hD0 hD (hfOf_spec _ hv₁).1
        (hfOf_spec _ hv₂).1 (hfOf_spec _ hv₁).2 (hfOf_spec _ hv₂).2 (hJ_eq_of_r_eq hv₁ hv₂ hreq)
    let ι : SymCubic ℤ → R × C := fun v ↦
      if hv : v ∈ T then
        let r := rOf v hv
        have hex : ∃ w : SymCubic ℤ, ∃ hw : w ∈ T, rOf w hw = r := ⟨v, hv, rfl⟩
        let w₀ := Classical.choose hex
        have hw₀_spec := Classical.choose_spec hex
        ⟨r, ⟨picOf v hv * (picOf w₀ hw₀_spec.1)⁻¹,
          hpic_cube hv hw₀_spec.1 hw₀_spec.2.symm⟩⟩
      else ⟨r0, ⟨1, one_pow 3⟩⟩
    have hfib : ∀ rc : R × C, {v ∈ T | ι v = rc}.Finite ∧ {v ∈ T | ι v = rc}.ncard ≤ 3 := by
      rintro ⟨r, c⟩
      let F := {v ∈ T | ι v = (r, c)}
      change F.Finite ∧ F.ncard ≤ 3
      by_cases hFne : F.Nonempty
      · obtain ⟨v₁, hv₁T, hv₁eq⟩ := hFne
        have hr₁ : rOf v₁ hv₁T = r := by
          have := congrArg Prod.fst hv₁eq
          simpa only [ι, hv₁T, ↓reduceDIte] using this
        let f₁ := fOf v₁ hv₁T
        obtain ⟨hf₁, _, hprim₁⟩ := (mem_primitiveReducedForms (by omega)).mp (hfOf_spec v₁ hv₁T).1
        have hA1pos : 0 < f₁.a := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D0).mp
          (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
            (hfOf_spec v₁ hv₁T).1)).2.1
        let α₁ : K := cubicAlpha f₁ D v₁
        have hα₁ne : α₁ ≠ 0 := cubicAlpha_ne_zero hg_pos hf₁ hA1pos (hfOf_spec v₁ hv₁T).2
        have hfeq_of_mem : ∀ v : F, rOf v.1 v.2.1 = r ∧ fOf v.1 v.2.1 = f₁ := by
          rintro ⟨v, hvT, hveq⟩
          have hrv : rOf v hvT = r := by
            have := congrArg Prod.fst hveq
            simpa only [ι, hvT, ↓reduceDIte] using this
          have hpic_eq : picOf v hvT = picOf v₁ hv₁T := by
            have hc_v : (ι v).2.1 = c.1 := congrArg (fun x ↦ x.2.1) hveq
            have hc_1 : (ι v₁).2.1 = c.1 := congrArg (fun x ↦ x.2.1) hv₁eq
            let baseOf (r' : R) (hr' : ∃ x, ∃ hx : x ∈ T, rOf x hx = r') : Pic O :=
              picOf (Classical.choose hr') (Classical.choose_spec hr').1
            have hbase : ∀ (w : SymCubic ℤ) (hw : w ∈ T),
                (ι w).2.1 = picOf w hw * (baseOf (rOf w hw) ⟨w, hw, rfl⟩)⁻¹ := by
              intro w hw; simp only [ι, hw, ↓reduceDIte, baseOf]
            have hpic_base : baseOf (rOf v hvT) ⟨v, hvT, rfl⟩ =
                baseOf (rOf v₁ hv₁T) ⟨v₁, hv₁T, rfl⟩ := by
              have hrr : rOf v hvT = rOf v₁ hv₁T := hrv.trans hr₁.symm
              have hcongr : ∀ {ra rb : R} (hra : ∃ x, ∃ hx : x ∈ T, rOf x hx = ra)
                  (hrb : ∃ x, ∃ hx : x ∈ T, rOf x hx = rb),
                  ra = rb → baseOf ra hra = baseOf rb hrb := by
                rintro ra _ hra hrb rfl; rfl
              exact hcongr _ _ hrr
            rw [hbase v hvT, hpic_base] at hc_v
            rw [hbase v₁ hv₁T] at hc_1
            exact mul_right_cancel (hc_v.trans hc_1.symm)
          refine ⟨hrv, ?_⟩
          have hinj := (BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D0 hD).1
          exact congrArg Subtype.val (@hinj ⟨fOf v hvT, (hfOf_spec v hvT).1⟩
            ⟨f₁, (hfOf_spec v₁ hv₁T).1⟩ hpic_eq)
        have hunit_ex : ∀ v : F, ∃ u : (QuadraticOrder.toSubalgebra D hD)ˣ,
            (u.1 : K) * α₁ = cubicAlpha f₁ D v.1 := by
          intro v
          obtain ⟨hrv, hfeq⟩ := hfeq_of_mem v
          have hvT : v.1 ∈ T := v.2.1
          have hspan_eq : FractionalIdeal.spanSingleton S (cubicAlpha f₁ D v.1) =
              FractionalIdeal.spanSingleton S α₁ := by
            have hQv1 : v.1.hessianForm = (g : ℤ) • f₁ := by rw [(hfOf_spec v.1 hvT).2, hfeq]
            have hJIv := (ideal_J_props hg_pos hD0 hD v.1 f₁ (hfOf_spec v₁ hv₁T).1 hQv1).2.2.2.2.2
            have hJI1 := (ideal_J_props hg_pos hD0 hD v₁ f₁
              (hfOf_spec v₁ hv₁T).1 (hfOf_spec v₁ hv₁T).2).2.2.2.2.2
            have hJcongr : ∀ {fa fb : BinaryQuadraticForm ℤ} (hfa : fa.discrim = D)
                (hfb : fb.discrim = D), fa = fb → cubicJ hD fa hfa v.1 = cubicJ hD fb hfb v.1 := by
              rintro fa _ hfa hfb rfl; rfl
            have hJeq : cubicJ hD f₁ hf₁ v.1 = cubicJ hD f₁ hf₁ v₁ :=
              (hJcongr _ _ hfeq).symm.trans (hJ_eq_of_r_eq hvT hv₁T (hrv.trans hr₁.symm))
            rw [← hJIv, ← hJI1, hJeq]
          obtain ⟨u, hu⟩ := (FractionalIdeal.mem_spanSingleton S).mp
            (hspan_eq.symm ▸ FractionalIdeal.mem_spanSingleton_self S (cubicAlpha f₁ D v.1))
          obtain ⟨w, hw⟩ := (FractionalIdeal.mem_spanSingleton S).mp
            (hspan_eq ▸ FractionalIdeal.mem_spanSingleton_self S α₁)
          have h1 : (u : K) * α₁ = cubicAlpha f₁ D v.1 := hu
          have h2 : (w : K) * cubicAlpha f₁ D v.1 = α₁ := hw
          have huw : (u : K) * (w : K) = 1 := by
            apply mul_right_cancel₀ hα₁ne
            rw [mul_assoc, mul_comm (w : K), ← mul_assoc, h1, mul_comm, h2, one_mul]
          have hu_mem : (u : K) ∈ QuadraticOrder.toSubalgebra D hD := by
            rw [← QuadraticOrder.numberFieldOrder_toSubalgebra D hD]
            exact u.2
          have hw_mem : (w : K) ∈ QuadraticOrder.toSubalgebra D hD := by
            rw [← QuadraticOrder.numberFieldOrder_toSubalgebra D hD]
            exact w.2
          exact ⟨⟨⟨u.1, hu_mem⟩, ⟨w.1, hw_mem⟩, Subtype.ext huw,
            Subtype.ext (by rw [mul_comm]; exact huw)⟩, h1⟩
        let uOf (v : F) : (QuadraticOrder.toSubalgebra D hD)ˣ := Classical.choose (hunit_ex v)
        have huOf_spec (v : F) : ((uOf v).1 : K) * α₁ = cubicAlpha f₁ D v.1 :=
          Classical.choose_spec (hunit_ex v)
        have hQ_eq : ∀ v : F, v.1.hessianForm = (g : ℤ) • f₁ := fun v ↦ by
          rw [(hfOf_spec v.1 v.2.1).2, (hfeq_of_mem v).2]
        let emb : F × Bool → (QuadraticOrder.toSubalgebra D hD)ˣ := fun ⟨v, b⟩ ↦
          if b then -(uOf v) else uOf v
        have hemb_inj : Function.Injective emb := by
          rintro ⟨v, b⟩ ⟨w, b'⟩ h
          have heq_case : ∀ (x y : F), uOf x = uOf y → x = y := by
            intro x y hxy
            have hα : cubicAlpha f₁ D x.1 = cubicAlpha f₁ D y.1 := by
              rw [← huOf_spec x, ← huOf_spec y, hxy]
            exact Subtype.ext (symCubic_eq_of_cubicAlpha_eq hA1pos.ne' hgZ_ne hgZ_ne
              (hQ_eq x) (hQ_eq y) hα)
          have hneg_case : ∀ (x y : F), -(uOf x) = uOf y → False := by
            intro x y hxy
            have hα : cubicAlpha f₁ D (-x.1) = cubicAlpha f₁ D y.1 := by
              have hval : (-((uOf x).1 : K)) = ((uOf y).1 : K) := by
                have := congrArg (fun z : (QuadraticOrder.toSubalgebra D hD)ˣ ↦ (z.1 : K)) hxy
                simpa only [Units.val_neg, NegMemClass.coe_neg] using this
              rw [← huOf_spec y, ← hval, neg_mul, huOf_spec x, cubicAlpha_def, cubicAlpha_def,
                neg_a, neg_b, neg_add, neg_zsmul, neg_zsmul]
            have hneg_eq : -x.1 = y.1 := symCubic_eq_of_cubicAlpha_eq hA1pos.ne' hgZ_ne hgZ_ne
              (by rw [hessianForm_neg, hQ_eq x]) (hQ_eq y) hα
            have hxpos : 0 < x.1.a := x.2.1.1
            have hypos : 0 < y.1.a := y.2.1.1
            have ha_eq : -x.1.a = y.1.a := by simpa only [neg_a] using congrArg SymCubic.a hneg_eq
            omega
          cases b <;> cases b' <;> simp only [emb, Bool.false_eq_true, ↓reduceIte] at h
          · exact Prod.ext (heq_case v w h) rfl
          · exact False.elim (hneg_case w v h.symm)
          · exact False.elim (hneg_case v w h)
          · exact Prod.ext (heq_case v w (neg_inj.mp h)) rfl
        have hU_card : Nat.card (QuadraticOrder.toSubalgebra D hD)ˣ ≤ 6 := by
          rw [QuadraticOrder.card_units_of_neg D hD (by omega : D < 0)]
          split_ifs <;> omega
        have hU_pos : Nat.card (QuadraticOrder.toSubalgebra D hD)ˣ ≠ 0 := by
          rw [QuadraticOrder.card_units_of_neg D hD (by omega : D < 0)]
          split_ifs <;> omega
        have hU_fin : Finite (QuadraticOrder.toSubalgebra D hD)ˣ :=
          Nat.finite_of_card_ne_zero hU_pos
        have hFB_fin : Finite (F × Bool) := Finite.of_injective emb hemb_inj
        have hF_fin : F.Finite :=
          Set.finite_coe_iff.mp (Finite.of_injective (fun x : F ↦ (x, false))
            fun _ _ h ↦ (Prod.mk.inj h).1)
        have hcard_le : Nat.card (F × Bool) ≤ 6 :=
          (Nat.card_le_card_of_injective emb hemb_inj).trans hU_card
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
          Nat.card_coe_set_eq] at hcard_le
        exact ⟨hF_fin, by omega⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hFne]
        exact ⟨Set.finite_empty, by simp⟩
    obtain ⟨hTfin, hTcard⟩ := ncard_le_of_fiber_bound ι hfib
    refine ⟨hTfin, ?_⟩
    rw [Nat.card_prod] at hTcard
    calc T.ncard ≤ Nat.card R * Nat.card C * 3 := hTcard
      _ = 3 * Nat.card R * Nat.card C := by ring
      _ ≤ 3 * #(Nat.divisors g) * Nat.card C :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hR_card)
  · have hTempty : T = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      obtain ⟨f, hfmem, hQ⟩ := hv.2
      obtain ⟨hJ1, hJb1, hJJb, hstar1, hstar2, _⟩ := ideal_J_props hg_pos hD0 hD v f hfmem hQ
      obtain ⟨r, hr_sq, _⟩ := exists_root_of_norm_ideal hD hg_odd hg_sq hJ1 hJb1 hJJb hstar1 hstar2
      exact hRne ⟨⟨r, hr_sq⟩⟩
    change T.Finite ∧ T.ncard ≤ 3 * #(Nat.divisors g) * Nat.card C
    rw [hTempty]
    exact ⟨Set.finite_empty, by simp⟩

end ContentBound

/-! ### Part 4: Elementary `a = 0` Bound and Total `3`-Torsion Sum Bound -/

section ZeroABound

private theorem sum_inv_sq_le_two (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 2 := by
  induction M with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ k =>
      have htel : ∑ b ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / ((b : ℝ) ^ 2) ≤
          2 - 1 / ((k + 2 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero =>
          have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
          rw [hI]
          norm_num
        | succ m ihm =>
          have hIcc : Finset.Icc 1 (m + 1 + 2) = insert (m + 3) (Finset.Icc 1 (m + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 2) ≤
              1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hm2.ne' hm3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            have hcast : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            nlinarith
          have h3eq : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [h3eq]
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary upper bound for the `a = 0, b > 0` locus of reduced symmetric binary cubic forms
with `0 < v.cubicDisc < M`: the count is finite and at most `4 * M`. -/
theorem card_symCubic_a_eq_zero_le (M : ℕ) :
    ({v : SymCubic ℤ | v.a = 0 ∧ 0 < v.b ∧ IsReducedForm v.hessianForm ∧
        0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}).Finite ∧
    ({v : SymCubic ℤ | v.a = 0 ∧ 0 < v.b ∧ IsReducedForm v.hessianForm ∧
        0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}).ncard ≤ 4 * M := by
  let S0 : Set (SymCubic ℤ) :=
    {v | v.a = 0 ∧ 0 < v.b ∧ IsReducedForm v.hessianForm ∧
      0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}
  let Sd0 : Set (SymCubic ℤ) := {v ∈ S0 | v.d = 0}
  let Sdneg : Set (SymCubic ℤ) := {v ∈ S0 | v.d < 0}
  have hsub_union : S0 = Sd0 ∪ Sdneg := by
    ext v
    simp only [Sd0, Sdneg, Set.mem_union, Set.mem_sep_iff]
    constructor
    · intro hv
      have ⟨ha0, hbpos, hred, _, _⟩ := hv
      rw [isReducedForm_iff] at hred
      simp only [hessianForm_a, hessianForm_b, hessianForm_c, ha0, zero_mul, sub_zero] at hred
      have hcb : |v.c| ≤ v.b := by
        have h1 : v.b * |v.c| ≤ v.b * v.b := by
          simpa only [abs_mul, abs_of_pos hbpos, sq] using hred.1
        exact le_of_mul_le_mul_left h1 hbpos
      have hc2 : v.c ^ 2 ≤ v.b ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hbpos]; exact hcb)
      have hbd : v.b * v.d ≤ 0 := by linarith [hred.2.1]
      have hdle : v.d ≤ 0 := nonpos_of_mul_nonpos_right hbd hbpos
      rcases lt_or_eq_of_le hdle with hdlt | hdeq
      · exact Or.inr ⟨hv, hdlt⟩
      · exact Or.inl ⟨hv, hdeq⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hSd0_box : ∀ v ∈ Sd0,
      v.b.toNat ∈ Finset.Icc 1 M ∧ (v.c = v.b ∨ v.c = -v.b) := by
    intro v ⟨⟨ha0, hbpos, hred, hΔpos, hΔlt⟩, hd0⟩
    rw [isReducedForm_iff] at hred
    simp only [hessianForm_a, hessianForm_b, hessianForm_c, ha0, hd0, zero_mul, mul_zero,
      sub_zero] at hred
    have hcb : |v.c| ≤ v.b := by
      have h1 : v.b * |v.c| ≤ v.b * v.b := by
        simpa only [abs_mul, abs_of_pos hbpos, sq] using hred.1
      exact le_of_mul_le_mul_left h1 hbpos
    have hc2_ge : v.b ^ 2 ≤ v.c ^ 2 := hred.2.1
    have hc2_le : v.c ^ 2 ≤ v.b ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hbpos]; exact hcb)
    have hc_eq : v.c = v.b ∨ v.c = -v.b := sq_eq_sq_iff_eq_or_eq_neg.mp (le_antisymm hc2_le hc2_ge)
    have hΔ : v.cubicDisc = 3 * v.b ^ 4 := by
      rw [cubicDisc_eq_four_mul_sub_sq, hessianForm_a, hessianForm_b, hessianForm_c, ha0, hd0]
      rcases hc_eq with h | h <;> rw [h] <;> ring
    have hbM : v.b ≤ (M : ℤ) := by
      have hb2 : v.b ≤ v.b ^ 2 := by nlinarith
      have hb4 : v.b ^ 2 ≤ v.b ^ 4 := by nlinarith [sq_nonneg v.b]
      linarith
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc_eq⟩
  let F0 : Finset (SymCubic ℤ) :=
    ((Finset.Icc 1 M) ×ˢ ({true, false} : Finset Bool)).image
      (fun p ↦ ⟨0, (p.1 : ℤ), if p.2 then (p.1 : ℤ) else -(p.1 : ℤ), 0⟩)
  have hSd0_sub : Sd0 ⊆ (F0 : Set (SymCubic ℤ)) := by
    intro v hv
    obtain ⟨hbI, hc_eq⟩ := hSd0_box v hv
    rw [Finset.mem_coe, Finset.mem_image]
    rcases hc_eq with hc | hc
    · refine ⟨(v.b.toNat, true), Finset.mem_product.mpr ⟨hbI, by simp⟩, ?_⟩
      ext <;> simp [hv.1.1, hv.2, hc, Int.toNat_of_nonneg hv.1.2.1.le]
    · refine ⟨(v.b.toNat, false), Finset.mem_product.mpr ⟨hbI, by simp⟩, ?_⟩
      ext <;> simp [hv.1.1, hv.2, hc, Int.toNat_of_nonneg hv.1.2.1.le]
  have hSd0_fin : Sd0.Finite := F0.finite_toSet.subset hSd0_sub
  have hSd0_card : Sd0.ncard ≤ 2 * M := by
    calc Sd0.ncard ≤ (F0 : Set (SymCubic ℤ)).ncard := Set.ncard_le_ncard hSd0_sub F0.finite_toSet
      _ = F0.card := Set.ncard_coe_finset F0
      _ ≤ ((Finset.Icc 1 M) ×ˢ ({true, false} : Finset Bool)).card := Finset.card_image_le
      _ = M * 2 := by simp [Finset.card_product]
      _ = 2 * M := Nat.mul_comm M 2
  let Fneg : Finset (SymCubic ℤ) :=
    (Finset.Icc 1 M).biUnion fun b ↦
      ((Finset.Icc (-(b : ℤ)) (b : ℤ)) ×ˢ (Finset.Icc (1 : ℕ) (M / (4 * b ^ 3)))).image
        (fun p ↦ ⟨0, (b : ℤ), p.1, -(p.2 : ℤ)⟩)
  have hSdneg_sub : Sdneg ⊆ (Fneg : Set (SymCubic ℤ)) := by
    intro v ⟨⟨ha0, hbpos, hred, hΔpos, hΔlt⟩, hdneg⟩
    rw [isReducedForm_iff] at hred
    simp only [hessianForm_a, hessianForm_b, hessianForm_c, ha0, zero_mul, sub_zero] at hred
    have hcb : |v.c| ≤ v.b := by
      have h1 : v.b * |v.c| ≤ v.b * v.b := by
        simpa only [abs_mul, abs_of_pos hbpos, sq] using hred.1
      exact le_of_mul_le_mul_left h1 hbpos
    have hΔ : v.cubicDisc = 3 * v.b ^ 2 * v.c ^ 2 + 4 * v.b ^ 3 * (-v.d) := by
      rw [cubicDisc_eq_four_mul_sub_sq, hessianForm_a, hessianForm_b, hessianForm_c, ha0]
      ring
    have h4b3d : 4 * v.b ^ 3 * (-v.d) < (M : ℤ) := by
      have : 0 ≤ 3 * v.b ^ 2 * v.c ^ 2 := by positivity
      linarith
    have hbM : v.b.toNat ≤ M := by
      have h1 : 1 ≤ -v.d := by omega
      have hb2 : v.b ≤ v.b ^ 2 := by nlinarith
      have hb3 : v.b ^ 2 ≤ v.b ^ 3 := by nlinarith
      have h2 : v.b ≤ 4 * v.b ^ 3 * (-v.d) := by nlinarith
      omega
    have hdn_le : (-v.d).toNat ≤ M / (4 * v.b.toNat ^ 3) := by
      have hbn_pos : 0 < v.b.toNat := by omega
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have h1 : (4 * v.b.toNat ^ 3 * (-v.d).toNat : ℤ) < (M : ℤ) := by
        have hb_eq : (v.b.toNat : ℤ) = v.b := Int.toNat_of_nonneg hbpos.le
        have hd_eq : ((-v.d).toNat : ℤ) = -v.d := Int.toNat_of_nonneg (by omega)
        rw [hb_eq, hd_eq]
        exact h4b3d
      have h2 : 4 * v.b.toNat ^ 3 * (-v.d).toNat < M := by exact_mod_cast h1
      rw [mul_comm]
      omega
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨v.b.toNat, Finset.mem_Icc.mpr ⟨by omega, hbM⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(v.c, (-v.d).toNat), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
      Finset.mem_Icc.mpr ⟨by omega, hdn_le⟩⟩, ?_⟩
    · rw [Int.toNat_of_nonneg hbpos.le]
      exact abs_le.mp hcb
    · ext <;> simp [ha0, Int.toNat_of_nonneg hbpos.le, Int.toNat_of_nonneg (by omega : 0 ≤ -v.d)]
  have hSdneg_fin : Sdneg.Finite := Fneg.finite_toSet.subset hSdneg_sub
  have hSdneg_card : Sdneg.ncard ≤ 2 * M := by
    have hcard_le : Fneg.card ≤ ∑ b ∈ Finset.Icc 1 M, (2 * b + 1) * (M / (4 * b ^ 3)) := by
      calc Fneg.card
          ≤ ∑ b ∈ Finset.Icc 1 M,
              (((Finset.Icc (-(b : ℤ)) (b : ℤ)) ×ˢ
                (Finset.Icc (1 : ℕ) (M / (4 * b ^ 3)))).image
                (fun p ↦ (⟨0, (b : ℤ), p.1, -(p.2 : ℤ)⟩ : SymCubic ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ b ∈ Finset.Icc 1 M,
              ((Finset.Icc (-(b : ℤ)) (b : ℤ)) ×ˢ
                (Finset.Icc (1 : ℕ) (M / (4 * b ^ 3)))).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = ∑ b ∈ Finset.Icc 1 M, (2 * b + 1) * (M / (4 * b ^ 3)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.card_product, Int.card_Icc, Nat.card_Icc]
            congr 1; omega
    have hreal : ((Fneg.card : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      calc ((Fneg.card : ℕ) : ℝ)
          ≤ ∑ b ∈ Finset.Icc 1 M, ((2 * b + 1 : ℕ) : ℝ) * ((M / (4 * b ^ 3) : ℕ) : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ b ∈ Finset.Icc 1 M, (3 * (b : ℝ)) * ((M : ℝ) / (4 * (b : ℝ) ^ 3)) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
            have h1 : ((2 * b + 1 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by
              have : 2 * b + 1 ≤ 3 * b := by omega
              exact_mod_cast this
            have h2 : ((M / (4 * b ^ 3) : ℕ) : ℝ) ≤ (M : ℝ) / (4 * (b : ℝ) ^ 3) := by
              rw [le_div_iff₀ (by positivity)]
              have := Nat.div_mul_le_self M (4 * b ^ 3)
              exact_mod_cast this
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (3 / 4 : ℝ) * (M : ℝ) * ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((b : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
            field_simp [hbpos.ne']
        _ ≤ (3 / 4 : ℝ) * (M : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by positivity)
        _ ≤ 2 * (M : ℝ) := by nlinarith
    have hFneg_le : Fneg.card ≤ 2 * M := by exact_mod_cast hreal
    calc Sdneg.ncard ≤ (Fneg : Set (SymCubic ℤ)).ncard :=
          Set.ncard_le_ncard hSdneg_sub Fneg.finite_toSet
      _ = Fneg.card := Set.ncard_coe_finset Fneg
      _ ≤ 2 * M := hFneg_le
  change S0.Finite ∧ S0.ncard ≤ 4 * M
  rw [hsub_union]
  refine ⟨hSd0_fin.union hSdneg_fin, ?_⟩
  calc (Sd0 ∪ Sdneg).ncard ≤ Sd0.ncard + Sdneg.ncard := Set.ncard_union_le Sd0 Sdneg
    _ ≤ 2 * M + 2 * M := Nat.add_le_add hSd0_card hSdneg_card
    _ = 4 * M := by omega

/-- Explicit finiteness of the set of all `v : SymCubic ℤ` with `0 < v.a`, reduced Hessian, and
`0 < v.cubicDisc < M`. -/
theorem finite_symCubic_pos_reduced (M : ℕ) :
    ({v : SymCubic ℤ | 0 < v.a ∧ IsReducedForm v.hessianForm ∧
        0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}).Finite := by
  let B : ℤ := 2 * (M : ℤ) ^ 2 + 2
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let box : Finset (SymCubic ℤ) :=
    ((Finset.Icc 1 B) ×ˢ (Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B ^ 2 - M) (B ^ 2 + M)) ×ˢ
      (Finset.Icc (-B ^ 3 - M * B - M) (B ^ 3 + M * B + M))).image
      (fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
  refine box.finite_toSet.subset fun v hv ↦ ?_
  obtain ⟨hapos, hred, hΔpos, hΔlt⟩ := hv
  rw [isReducedForm_iff] at hred
  set A := v.hessianForm.a
  set Bq := v.hessianForm.b
  set C := v.hessianForm.c
  have hΔ_eq : v.cubicDisc = 4 * A * C - Bq ^ 2 := cubicDisc_eq_four_mul_sub_sq v
  have hApos : 0 < A := by
    have hnonneg : 0 ≤ A := le_trans (abs_nonneg Bq) hred.1
    rcases lt_or_eq_of_le hnonneg with h | h
    · exact h
    · exfalso
      have hB0' : Bq = 0 := abs_eq_zero.mp (le_antisymm (h ▸ hred.1) (abs_nonneg _))
      rw [← h, hB0'] at hΔ_eq
      omega
  have h3A2 : 3 * A ^ 2 ≤ v.cubicDisc := by
    have hBq2 : Bq ^ 2 ≤ A ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hApos]; exact hred.1)
    have hAC : A ^ 2 ≤ A * C := by nlinarith [hred.2.1]
    linarith
  have hA_le_M : A ≤ (M : ℤ) := by nlinarith
  have hsyz : 4 * A ^ 3 = (2 * A * v.b - Bq * v.a) ^ 2 + v.cubicDisc * v.a ^ 2 :=
    four_mul_hessian_a_cube v
  have ha2_le : v.a ^ 2 ≤ 4 * A ^ 3 := by
    have h1 : v.a ^ 2 ≤ v.cubicDisc * v.a ^ 2 := by nlinarith [sq_nonneg v.a]
    nlinarith [sq_nonneg (2 * A * v.b - Bq * v.a)]
  have ha_le : v.a ≤ B := by
    have h1 : v.a ^ 2 ≤ B ^ 2 := by
      have hM1 : (1 : ℤ) ≤ (M : ℤ) := by omega
      have hA3 : 4 * A ^ 3 ≤ 4 * (M : ℤ) ^ 4 := by
        have h1 : A ^ 3 ≤ (M : ℤ) ^ 3 := by nlinarith [sq_nonneg A, sq_nonneg (M : ℤ)]
        have h2 : (M : ℤ) ^ 3 ≤ (M : ℤ) ^ 4 := by nlinarith [sq_nonneg (M : ℤ)]
        linarith
      dsimp only [B]
      nlinarith
    nlinarith
  have hlin_sq : (2 * A * v.b - Bq * v.a) ^ 2 ≤ 4 * A ^ 3 := by
    nlinarith [sq_nonneg v.a]
  have hlin_abs : |2 * A * v.b - Bq * v.a| ≤ 2 * A ^ 2 := by
    have : (2 * A * v.b - Bq * v.a) ^ 2 ≤ (2 * A ^ 2) ^ 2 := by nlinarith [sq_nonneg A]
    have hle := sq_le_sq.mp this
    rwa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * A ^ 2)] at hle
  have hb_abs : |v.b| ≤ B := by
    have h1 : 2 * A * |v.b| = |2 * A * v.b| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < 2 * A)]
    have h2 : |2 * A * v.b| ≤ |2 * A * v.b - Bq * v.a| + |Bq * v.a| := by
      have := abs_add_le (2 * A * v.b - Bq * v.a) (Bq * v.a)
      simpa only [sub_add_cancel] using this
    have h3 : |Bq * v.a| ≤ A * v.a := by
      rw [abs_mul, abs_of_pos hapos]
      exact mul_le_mul_of_nonneg_right hred.1 hapos.le
    have h4 : 2 * A * |v.b| ≤ 2 * A * B := by
      have hA2B : A ≤ B := by dsimp only [B]; nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h4 (by omega : 0 < 2 * A)
  have hc_abs : |v.c| ≤ B ^ 2 + (M : ℤ) := by
    have h1 : v.a * v.c = v.b ^ 2 - A := by
      have : A = v.b ^ 2 - v.a * v.c := hessianForm_a v
      linarith
    have h2 : |v.c| ≤ |v.a * v.c| := by
      rw [abs_mul, abs_of_pos hapos]
      nlinarith [abs_nonneg v.c]
    have h3 : |v.b ^ 2 - A| ≤ B ^ 2 + (M : ℤ) := by
      have hb2 : v.b ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hB0]; exact hb_abs)
      rw [abs_le]
      constructor <;> linarith [sq_nonneg v.b]
    linarith [h1 ▸ h2]
  have hd_abs : |v.d| ≤ B ^ 3 + (M : ℤ) * B + (M : ℤ) := by
    have h1 : v.a * v.d = v.b * v.c - Bq := by
      have : Bq = v.b * v.c - v.a * v.d := hessianForm_b v
      linarith
    have h2 : |v.d| ≤ |v.a * v.d| := by
      rw [abs_mul, abs_of_pos hapos]
      nlinarith [abs_nonneg v.d]
    have h3 : |v.b * v.c - Bq| ≤ B ^ 3 + (M : ℤ) * B + (M : ℤ) := by
      have hbc : |v.b * v.c| ≤ B * (B ^ 2 + (M : ℤ)) := by
        rw [abs_mul]
        exact mul_le_mul hb_abs hc_abs (abs_nonneg _) hB0
      have hBq : |Bq| ≤ (M : ℤ) := le_trans hred.1 hA_le_M
      have htri : |v.b * v.c - Bq| ≤ |v.b * v.c| + |Bq| := abs_sub _ _
      nlinarith
    linarith [h1 ▸ h2]
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(v.a, v.b, v.c, v.d), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, ha_le⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hb_abs),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨by linarith [(abs_le.mp hc_abs).1], (abs_le.mp hc_abs).2⟩,
        Finset.mem_Icc.mpr
          ⟨by linarith [(abs_le.mp hd_abs).1], (abs_le.mp hd_abs).2⟩⟩⟩⟩, rfl⟩

/-- Bound on the sum of `|Pic(O_{-D0})[3]|` over all quadratic discriminants `-M < -D0 < 0` in
terms of reduced positive-leading cubic forms plus `4 * M + 2`. -/
theorem sum_picThreeTorsionCard_le (M : ℕ) :
    ∑ D0 ∈ (Finset.Ioo (0 : ℕ) M).filter
        (fun D0 : ℕ ↦ (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1),
      (if h : 0 < D0 ∧ ((-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1) then
        let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast h.1⟩
        Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2) // c ^ 3 = 1}
      else 0) ≤
    ({v : SymCubic ℤ | 0 < v.a ∧ IsReducedForm v.hessianForm ∧
        0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}).ncard + 4 * M + 2 := by
  classical
  let F := (Finset.Ioo (0 : ℕ) M).filter
    (fun D0 : ℕ ↦ (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1)
  let Fsmall := F.filter (fun D0 ↦ D0 ≤ 4)
  let Fbig := F.filter (fun D0 ↦ 4 < D0)
  let term : ℕ → ℕ := fun D0 ↦
    if h : 0 < D0 ∧ ((-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1) then
      let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast h.1⟩
      Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2) // c ^ 3 = 1}
    else 0
  have hsplit : ∑ D0 ∈ F, term D0 = ∑ D0 ∈ Fsmall, term D0 + ∑ D0 ∈ Fbig, term D0 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun D0 ↦ D0 ≤ 4)]
    congr 1
    refine Finset.sum_congr (by ext x; simp only [Fbig, Finset.mem_filter, not_le]) fun _ _ ↦ rfl
  have hsmall_le : ∑ D0 ∈ Fsmall, term D0 ≤ 2 := by
    have hsub : Fsmall ⊆ {3, 4} := by
      intro D0 hD0
      simp only [Fsmall, F, Finset.mem_filter, Finset.mem_Ioo] at hD0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hterm_le : ∀ D0 ∈ ({3, 4} : Finset ℕ), term D0 ≤ 1 := by
      intro D0 hD0
      have hcard1 : #(primitiveReducedForms D0) = 1 := by
        rcases Finset.mem_insert.mp hD0 with rfl | h4
        · decide
        · rw [Finset.mem_singleton.mp h4]; decide
      simp only [term]
      split_ifs with h
      · let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast h.1⟩
        let _ : NeZero D0 := ⟨by omega⟩
        have hPic_eq : Nat.card (Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2)) = 1 := by
          have hbij := BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D0 h.2
          rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
            hcard1]
        have hPic_fin : Finite (Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2)) :=
          Nat.finite_of_card_ne_zero (by omega)
        calc Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2) // c ^ 3 = 1}
            ≤ Nat.card (Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2)) :=
              Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          _ = 1 := hPic_eq
      · omega
    calc ∑ D0 ∈ Fsmall, term D0 ≤ ∑ D0 ∈ ({3, 4} : Finset ℕ), term D0 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _D0 ∈ ({3, 4} : Finset ℕ), 1 := Finset.sum_le_sum hterm_le
      _ = 2 := by decide
  let Spos : Set (SymCubic ℤ) :=
    {v | 0 < v.a ∧ IsReducedForm v.hessianForm ∧ 0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}
  let Szero : Set (SymCubic ℤ) :=
    {v | v.a = 0 ∧ 0 < v.b ∧ IsReducedForm v.hessianForm ∧
      0 < v.cubicDisc ∧ v.cubicDisc < (M : ℤ)}
  have hSpos_fin : Spos.Finite := finite_symCubic_pos_reduced M
  obtain ⟨hSzero_fin, hSzero_card⟩ := card_symCubic_a_eq_zero_le M
  let Slex (D0 : ℕ) : Set (SymCubic ℤ) :=
    {v | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms D0}
  have hbig_le : ∑ D0 ∈ Fbig, term D0 ≤ (Spos ∪ Szero).ncard := by
    have hterm_eq : ∀ D0 ∈ Fbig, term D0 = (Slex D0).ncard := by
      intro D0 hD0
      simp only [Fbig, F, Finset.mem_filter, Finset.mem_Ioo] at hD0
      have hcond : 0 < D0 ∧ ((-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1) := ⟨by omega, hD0.1.2⟩
      simp only [term, hcond]
      exact (card_symCubic_lexPos_eq_picThreeTorsion hD0.2 hD0.1.2).2.symm
    have hdisj : Set.PairwiseDisjoint (Fbig : Set ℕ) Slex := by
      intro d1 hd1 d2 hd2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_coe, Fbig, F, Finset.mem_filter, Finset.mem_Ioo] at hd1 hd2
      have h1 := ((mem_primitiveReducedForms (by omega)).mp hv1.2).1
      have h2 := ((mem_primitiveReducedForms (by omega)).mp hv2.2).1
      have : (d1 : ℤ) = (d2 : ℤ) := by linarith
      exact hne (Int.ofNat.inj this)
    have hsub_all : (⋃ D0 ∈ Fbig, Slex D0) ⊆ Spos ∪ Szero := by
      intro v hv
      simp only [Set.mem_iUnion] at hv
      obtain ⟨D0, hD0, hlex, hmem⟩ := hv
      simp only [Fbig, F, Finset.mem_filter, Finset.mem_Ioo] at hD0
      obtain ⟨hdisc, hred, _⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
      have hΔ : v.cubicDisc = (D0 : ℤ) := by rw [cubicDisc_def, hdisc]; ring
      rw [isLexPos_def] at hlex
      rcases hlex with hapos | ⟨ha0, hbpos⟩
      · exact Or.inl ⟨hapos, hred, by omega, by omega⟩
      · exact Or.inr ⟨ha0, hbpos, hred, by omega, by omega⟩
    have hsum_eq : ∑ D0 ∈ Fbig, (Slex D0).ncard = (⋃ D0 ∈ Fbig, Slex D0).ncard := by
      have hfin_each : ∀ D0 ∈ Fbig, (Slex D0).Finite := by
        intro D0 hD0
        simp only [Fbig, F, Finset.mem_filter, Finset.mem_Ioo] at hD0
        exact (card_symCubic_lexPos_eq_picThreeTorsion hD0.2 hD0.1.2).1
      have hsum_gen : ∀ (s : Finset ℕ), Set.PairwiseDisjoint (s : Set ℕ) Slex →
          (∀ D0 ∈ s, (Slex D0).Finite) →
          ∑ D0 ∈ s, (Slex D0).ncard = (⋃ D0 ∈ s, Slex D0).ncard := by
        intro s
        induction s using Finset.induction_on with
        | empty => intros; simp
        | @insert d s hds ih =>
          intro hdj hfn
          have hbi : (⋃ x ∈ insert d s, Slex x) = Slex d ∪ ⋃ x ∈ s, Slex x := by
            ext v; simp
          rw [Finset.sum_insert hds, hbi]
          have hdisj_d : Disjoint (Slex d) (⋃ x ∈ s, Slex x) := by
            rw [Set.disjoint_iUnion_right]
            intro x
            rw [Set.disjoint_iUnion_right]
            intro hx
            exact hdj (Finset.mem_insert_self d s) (Finset.mem_insert_of_mem hx)
              (fun h ↦ hds (h ▸ hx))
          have hfin_d : (Slex d).Finite := hfn d (Finset.mem_insert_self d s)
          have hfin_s : (⋃ x ∈ s, Slex x).Finite :=
            s.finite_toSet.biUnion fun x hx ↦ hfn x (Finset.mem_insert_of_mem hx)
          rw [Set.ncard_union_eq hdisj_d hfin_d hfin_s]
          congr 1
          exact ih (hdj.subset (Finset.subset_insert d s))
            (fun x hx ↦ hfn x (Finset.mem_insert_of_mem hx))
      exact hsum_gen Fbig hdisj hfin_each
    rw [Finset.sum_congr rfl hterm_eq, hsum_eq]
    exact Set.ncard_le_ncard hsub_all (hSpos_fin.union hSzero_fin)
  have hunion_le : (Spos ∪ Szero).ncard ≤ Spos.ncard + 4 * M :=
    (Set.ncard_union_le Spos Szero).trans (Nat.add_le_add_left hSzero_card _)
  change ∑ D0 ∈ F, term D0 ≤ Spos.ncard + 4 * M + 2
  omega

end ZeroABound

end

end TauCeti.CubicContentBound
