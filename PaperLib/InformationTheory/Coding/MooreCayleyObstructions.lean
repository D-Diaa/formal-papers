module

public import PaperLib.InformationTheory.Coding.MooreCayleySets
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kim–He Obstructions and Low-Dimensional Witnesses for Moore Cayley Sets

Kim–He symmetric polynomial power-sum nonexistence criteria when `p = n^2 + n + 1` is prime
(`Finset.not_isExcessOneMoorePair_of_prime_he`, `Finset.not_isRadiusTwoExcessOneMooreSet_of_prime`),
prime-quotient convolution obstructions (`3 ∣ n^2 + n + 1` with `8n - 7` non-square, `n = 18`
modulo `7`, `n = 3` by `ZMod 13` rescaling), unconditional exclusions at `n = 3, 6, 12, 18, 24`,
and concrete positive witnesses at `n = 1` (`C_6` / `C_3`) and `n = 2` (`C_14` / `C_7`).

All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Finset.not_isExcessOneMoorePair_of_prime_he`, `Finset.not_isExcessOneMoorePair_of_prime`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_of_prime_he`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_of_prime`.
- `Finset.not_isExcessOneMoorePair_six`, `Finset.not_isRadiusTwoExcessOneMooreSet_six`,
  `Finset.not_isExcessOneMoorePair_twelve`, `Finset.not_isRadiusTwoExcessOneMooreSet_twelve`,
  `Finset.not_isExcessOneMoorePair_twentyFour`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_twentyFour`.
- `Finset.not_isExcessOneMoorePair_of_three_dvd`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_of_three_dvd`,
  `Finset.not_isExcessOneMoorePair_eighteen`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_eighteen`,
  `Finset.not_isExcessOneMoorePair_three`, `Finset.not_isRadiusTwoExcessOneMooreSet_three`.
- `Finset.isExcessOneMoorePair_one_zmod_three`,
  `Finset.isRadiusTwoExcessOneMooreSet_one_zmod_six`,
  `Finset.isExcessOneMoorePair_two_zmod_seven`,
  `Finset.isRadiusTwoExcessOneMooreSet_two_zmod_fourteen`.
-/

public section

namespace Finset

private lemma finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by simp

section KimHeCriterion

private lemma poly_prod_one_sub_deg_and_coeff {R α : Type*} [CommRing R]
    (s : Finset α) (f : α → R) :
    (∏ a ∈ s, (1 - Polynomial.C (f a) * Polynomial.X)).natDegree ≤ #s ∧
      (∏ a ∈ s, (1 - Polynomial.C (f a) * Polynomial.X)).coeff #s = ∏ a ∈ s, -f a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    set P := ∏ b ∈ s, (1 - Polynomial.C (f b) * Polynomial.X)
    have h1deg : (1 - Polynomial.C (f a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) <|
        (Polynomial.natDegree_mul_le (p := Polynomial.C (f a)) (q := Polynomial.X)).trans
          (by exact Nat.add_le_add (by simp) Polynomial.natDegree_X_le)
    have hnat : ((1 - Polynomial.C (f a) * Polynomial.X) * P).natDegree ≤ #s + 1 := by
      rw [Nat.add_comm]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1deg ih.1)
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    refine ⟨hnat, ?_⟩
    have hexp : (1 - Polynomial.C (f a) * Polynomial.X) * P =
        P - Polynomial.C (f a) * (P * Polynomial.X) := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih.2,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1)]
    ring

private lemma newton_vanishing_contradiction {p n m₀ : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hnp : n < p) (hm₀_gt : n / 2 < m₀) (hm₀_ne : m₀ ≠ n) {U : Finset (ZMod p)}
    (hU : #U = n) (h0 : (0 : ZMod p) ∉ U)
    (hpow : ∀ m ∈ Icc 1 n, m ≠ m₀ → (∑ u ∈ U, u ^ m) = 0) : False := by
  let Q : Polynomial (ZMod p) := ∏ u ∈ U, (1 - Polynomial.C u * Polynomial.X)
  let P : Polynomial (ZMod p) :=
    ∑ r ∈ range n, Polynomial.C (∑ u ∈ U, u ^ (r + 1)) * Polynomial.X ^ r
  have hP_coeff : ∀ j < n, P.coeff j = ∑ u ∈ U, u ^ (j + 1) := fun j hj ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (mem_range.mpr hj) h
  have hQP : Q * P = ∑ u ∈ U,
      Q * ∑ r ∈ range n, Polynomial.C (u ^ (r + 1)) * Polynomial.X ^ r := by
    rw [← mul_sum]; congr 1; simp only [P, map_sum, sum_mul]; exact sum_comm
  have hnewton : ∀ k < n,
      -(Q.coeff (k + 1) * (k + 1 : ZMod p)) =
        ∑ j ∈ range (k + 1), Q.coeff j * ∑ u ∈ U, u ^ (k - j + 1) := fun k hk ↦ by
    have hlhs : -(Q.coeff (k + 1) * (k + 1 : ZMod p)) = (-Polynomial.derivative Q).coeff k := by
      simp [Polynomial.coeff_derivative]
    have hdQ : -Polynomial.derivative Q = ∑ u ∈ U,
        (∏ v ∈ U.erase u, (1 - Polynomial.C v * Polynomial.X)) * Polynomial.C u := by
      rw [Polynomial.derivative_prod_finset, ← sum_neg_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [show Polynomial.derivative (1 - Polynomial.C u * Polynomial.X) =
        -Polynomial.C u by simp]
      ring
    have hterm : ∀ u ∈ U,
        ((∏ v ∈ U.erase u, (1 - Polynomial.C v * Polynomial.X)) * Polynomial.C u).coeff k =
          (Q * ∑ r ∈ range n, Polynomial.C (u ^ (r + 1)) * Polynomial.X ^ r).coeff k := by
      intro u hu
      set R := ∏ v ∈ U.erase u, (1 - Polynomial.C v * Polynomial.X)
      have hQR : (1 - Polynomial.C u * Polynomial.X) * R = Q :=
        mul_prod_erase U (fun v ↦ 1 - Polynomial.C v * Polynomial.X) hu
      have hsum_eq : (∑ r ∈ range n, Polynomial.C (u ^ (r + 1)) * Polynomial.X ^ r) =
          Polynomial.C u * ∑ r ∈ range n, (Polynomial.C u * Polynomial.X) ^ r := by
        rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← pow_succ']
      have hid : Q * (∑ r ∈ range n, Polynomial.C (u ^ (r + 1)) * Polynomial.X ^ r) =
          R * Polynomial.C u -
            (R * Polynomial.C u * (Polynomial.C u) ^ n) * Polynomial.X ^ n := by
        rw [hsum_eq, ← hQR]
        calc
          ((1 - Polynomial.C u * Polynomial.X) * R) *
              (Polynomial.C u * ∑ r ∈ range n, (Polynomial.C u * Polynomial.X) ^ r) =
            ((∑ r ∈ range n, (Polynomial.C u * Polynomial.X) ^ r) *
              (1 - Polynomial.C u * Polynomial.X)) * (R * Polynomial.C u) := by ring
          _ = (1 - (Polynomial.C u * Polynomial.X) ^ n) * (R * Polynomial.C u) := by
            rw [geom_sum_mul_neg]
          _ = R * Polynomial.C u -
              (R * Polynomial.C u * (Polynomial.C u) ^ n) * Polynomial.X ^ n := by
            rw [mul_pow]; ring
      rw [hid, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk)), sub_zero]
    rw [hlhs, hdQ, Polynomial.finsetSum_coeff, sum_congr rfl hterm, ← Polynomial.finsetSum_coeff,
      ← hQP, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun j hj ↦
      by rw [hP_coeff (k - j) (by rw [mem_range] at hj; omega)]
  have hcast_ne : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j : ZMod p) ≠ 0 := fun j hj1 hjn h0j ↦
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff j p).mp h0j)
  have hcoeff_lt : ∀ j : ℕ, 1 ≤ j → j < m₀ → j ≤ n → Q.coeff j = 0 := fun j hj1 hjm hjn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hn1 := hnewton k (by omega)
    have hrhs0 : (∑ i ∈ range (k + 1), Q.coeff i * ∑ u ∈ U, u ^ (k - i + 1)) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [mem_range] at hi
        rw [hpow (k - i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega), mul_zero]
    rw [hrhs0, neg_eq_zero, mul_eq_zero] at hn1
    exact hn1.resolve_right (by simpa using hcast_ne (k + 1) (by omega) hjn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have htop0 : Q.coeff n = 0 := by
    have hn1 := hnewton k (by omega)
    have hkn : k + 1 = n := hk.symm
    have hrhs0 : (∑ j ∈ range (k + 1), Q.coeff j * ∑ u ∈ U, u ^ (k - j + 1)) = 0 :=
      sum_eq_zero fun j hj ↦ by
        rw [mem_range] at hj
        by_cases hjm : k - j + 1 = m₀
        · rw [hcoeff_lt j (by omega) (by omega) (by omega), zero_mul]
        · rw [hpow (k - j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) hjm, mul_zero]
    have hn2 : -(Q.coeff (k + 1) * (k + 1 : ZMod p)) = 0 := hn1.trans hrhs0
    rw [neg_eq_zero, mul_eq_zero] at hn2
    have hnz : (k + 1 : ZMod p) ≠ 0 := by
      have := hcast_ne n (by omega) le_rfl; rwa [← hkn, Nat.cast_add, Nat.cast_one] at this
    exact hkn ▸ hn2.resolve_right hnz
  have hprod_ne : (∏ u ∈ U, -u) ≠ 0 :=
    prod_ne_zero_iff.mpr fun u hu ↦ neg_ne_zero.mpr fun hu0 ↦ h0 (hu0 ▸ hu)
  exact hprod_ne ((hU ▸ (poly_prod_one_sub_deg_and_coeff U id).2).symm.trans htop0)

private lemma zmod_negClosed_squares {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {S : Finset (ZMod p)} (h0 : 0 ∈ S) (hneg : ∀ x ∈ S, -x ∈ S) (hcard : #S = 2 * n + 1) :
    ∃ U : Finset (ZMod p), #U = n ∧ (0 : ZMod p) ∉ U ∧
      ∀ m : ℕ, 1 ≤ m → (∑ a ∈ S, a ^ (2 * m)) = 2 * ∑ u ∈ U, u ^ m := by
  let Spos := S.filter fun x : ZMod p ↦ 1 ≤ x.val ∧ x.val ≤ (p - 1) / 2
  have hdisj : Disjoint Spos (Spos.image (- ·)) := by
    rw [disjoint_left]; intro x hx hxim
    rcases mem_image.mp hxim with ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h ↦ by
      have := (mem_filter.mp hy).2.1; rw [h, ZMod.val_zero] at this; omega
    let _ : NeZero y := ⟨hy0⟩
    have hv := ZMod.val_neg_of_ne_zero y; have hlt := ZMod.val_lt y
    rcases hp_odd with ⟨q, hq⟩
    have hx_le := (mem_filter.mp hx).2.2; have hy_le := (mem_filter.mp hy).2.2; omega
  have herase : S.erase 0 = Spos ∪ Spos.image (- ·) := by
    ext x; constructor
    · intro hx; rcases mem_erase.mp hx with ⟨hx0, hxS⟩
      let _ : NeZero x := ⟨hx0⟩
      have hv := ZMod.val_neg_of_ne_zero x; have hlt := ZMod.val_lt x
      have hv_pos : 1 ≤ x.val := by have := mt (ZMod.val_eq_zero x).mp hx0; omega
      rcases hp_odd with ⟨q, hq⟩
      by_cases hle : x.val ≤ (p - 1) / 2
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hxS, hv_pos, hle⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨-x, mem_filter.mpr ⟨hneg x hxS, by omega, by omega⟩, neg_neg x⟩))
    · intro hx; rcases mem_union.mp hx with hx | hx
      · have hx' := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun h ↦ by have := hx'.2.1; rw [h, ZMod.val_zero] at this; omega,
          hx'.1⟩
      · rcases mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' := mem_filter.mp hy
        exact mem_erase.mpr ⟨neg_ne_zero.mpr fun h ↦ by
          have := hy'.2.1; rw [h, ZMod.val_zero] at this; omega, hneg y hy'.1⟩
  have hc_pos : #Spos = n := by
    have he := congrArg card herase
    rw [card_erase_of_mem h0, hcard, card_union_of_disjoint hdisj,
      card_image_of_injective _ neg_injective] at he
    omega
  have hinj_sq : Set.InjOn (fun x : ZMod p ↦ x ^ 2) Spos := by
    intro x hx y hy hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with rfl | rfl
    · rfl
    · exact absurd (mem_image.mpr ⟨y, hy, rfl⟩) (disjoint_left.mp hdisj hx)
  refine ⟨Spos.image (· ^ 2), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj_sq, hc_pos]
  · intro hmem; rcases mem_image.mp hmem with ⟨x, hx, hx2⟩
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx2
    have := (mem_filter.mp hx).2.1; rw [hx0, ZMod.val_zero] at this; omega
  · intro m hm
    calc
      ∑ a ∈ S, a ^ (2 * m) = 0 ^ (2 * m) + ∑ a ∈ S.erase 0, a ^ (2 * m) :=
        (add_sum_erase S _ h0).symm
      _ = ∑ a ∈ Spos, a ^ (2 * m) + ∑ a ∈ Spos.image (- ·), a ^ (2 * m) := by
        rw [zero_pow (by omega), zero_add, herase, sum_union hdisj]
      _ = ∑ x ∈ Spos, x ^ (2 * m) + ∑ x ∈ Spos, x ^ (2 * m) := by
        rw [sum_image (neg_injective.injOn)]; congr 1
        refine sum_congr rfl fun x _ ↦ ?_
        rw [pow_mul, neg_sq, ← pow_mul]
      _ = 2 * ∑ u ∈ Spos.image (· ^ 2), u ^ m := by
        rw [sum_image (f := fun u : ZMod p ↦ u ^ m) hinj_sq, ← two_mul]; congr 1
        refine sum_congr rfl fun x _ ↦ pow_mul x 2 m

@[simp]
private lemma coeff_nsmul_int {G : Type*} (k : ℕ) (A : MonoidAlgebra ℤ G) (g : G) :
    (k • A).coeff g = k * A.coeff g := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]

@[simp]
private lemma coeff_zsmul_int {G : Type*} (k : ℤ) (A : MonoidAlgebra ℤ G) (g : G) :
    (k • A).coeff g = k * A.coeff g := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private def evalPowZModAddHom (p k : ℕ) [NeZero p] :
    MonoidAlgebra ℤ (Multiplicative (ZMod p)) →+ ZMod p where
  toFun B := ∑ z : ZMod p, (B.coeff (Multiplicative.ofAdd z) : ZMod p) * z ^ k
  map_zero' := by simp
  map_add' _ _ := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_mul,
      sum_add_distrib]

private lemma evalPowZModAddHom_single {p k : ℕ} [NeZero p] (a : ZMod p) (r : ℤ) :
    evalPowZModAddHom p k (MonoidAlgebra.single (Multiplicative.ofAdd a) r) =
      (r : ZMod p) * a ^ k := by
  simp only [evalPowZModAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Multiplicative.ofAdd.injective h).symm hb,
      Int.cast_zero, zero_mul]
  · intro h; exact absurd (mem_univ a) h

/-- **Kim–He Symmetric Polynomial Nonexistence Criterion**: if `2 ≤ n`, `p = n^2 + n + 1` is
prime, and `4^m + 4n + 2 ≠ 0` in `ZMod p` for all `m ∈ [1, n]` except possibly a single `m₀`
with `n / 2 < m₀` and `m₀ ≠ n`, then no excess-one Moore pair of parameter `n` exists. -/
theorem not_isExcessOneMoorePair_of_prime_he {H : Type*} [CommGroup H] [Fintype H]
    {n m₀ : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime (n ^ 2 + n + 1))
    (hm₀_gt : n / 2 < m₀) (hm₀_ne : m₀ ≠ n)
    (hm : ∀ m ∈ Icc 1 n, m ≠ m₀ →
      ((4 : ZMod (n ^ 2 + n + 1)) ^ m + 4 * (n : ZMod (n ^ 2 + n + 1)) + 2) ≠ 0)
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair n T₀ T₁ := by
  intro h
  set p := n ^ 2 + n + 1
  let _ : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := odd_sq_add_self_add_one n
  have hp_gt : 2 < p := by dsimp [p]; nlinarith
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h20 ↦
    Nat.not_dvd_of_pos_of_lt (by omega) hp_gt ((ZMod.natCast_eq_zero_iff 2 p).mp h20)
  have hcardH : Nat.card H = p := by rw [Nat.card_eq_fintype_card, h.card_group]
  have hcardZ : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let eH : H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcardH hcardZ
  have hA : IsExcessOneMoorePair n (T₀.map eH.toEmbedding) (T₁.map eH.toEmbedding) := by
    classical exact (isExcessOneMoorePair_map_iff eH).mpr h
  let D := T₀.map eH.toEmbedding ∪ T₁.map eH.toEmbedding
  let S : Finset (ZMod p) := D.map Multiplicative.toAdd.toEmbedding
  have h0S : (0 : ZMod p) ∈ S :=
    mem_map.mpr ⟨1, mem_union.mpr (Or.inl hA.one_mem_left), rfl⟩
  have hnegS : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨g, hg, rfl⟩
    refine mem_map.mpr ⟨g⁻¹, ?_, toAdd_inv g⟩
    rcases mem_union.mp hg with h0 | h1
    · exact mem_union.mpr (Or.inl (hA.isInvClosed_left h0))
    · exact mem_union.mpr (Or.inr (hA.isInvClosed_right h1))
  have hcardS : #S = 2 * n + 1 := by
    rw [card_map, card_union_of_disjoint hA.disjoint, hA.card_add_card]
  have hD_ring : D.toGroupRing = ∑ a ∈ S, MonoidAlgebra.single (Multiplicative.ofAdd a) 1 := by
    rw [toGroupRing_def, sum_map]; rfl
  have hconv : ∀ m ∈ Icc 1 n,
      (∑ a ∈ S, ∑ b ∈ S, (a + b) ^ (2 * m)) + ∑ a ∈ S, (2 * a) ^ (2 * m) = 0 := by
    intro m hm_mem
    have hm1 : 1 ≤ m := (mem_Icc.mp hm_mem).1; have hmn : m ≤ n := (mem_Icc.mp hm_mem).2
    have hev := congrArg (evalPowZModAddHom p (2 * m)) hA.union_toGroupRing_sq_add_zpowHom_two
    change evalPowZModAddHom p (2 * m) (D.toGroupRing ^ 2 + MonoidAlgebra.zpowHom 2 D.toGroupRing) =
      evalPowZModAddHom p (2 * m)
        (4 • (univ : Finset (Multiplicative (ZMod p))).toGroupRing +
          (2 * (n : ℤ) - 2) • 1) at hev
    rw [map_add, map_add, map_nsmul, map_zsmul] at hev
    have hl1 : evalPowZModAddHom p (2 * m) (D.toGroupRing ^ 2) =
        ∑ a ∈ S, ∑ b ∈ S, (a + b) ^ (2 * m) := by
      have hsq : D.toGroupRing ^ 2 =
          (∑ a ∈ S, MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℤ)) *
            (∑ b ∈ S, MonoidAlgebra.single (Multiplicative.ofAdd b) (1 : ℤ)) := by
        rw [hD_ring, sq]
      rw [hsq, sum_mul, map_sum]; refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum, map_sum]; refine sum_congr rfl fun b _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, one_mul, evalPowZModAddHom_single]
      simp
    have hl2 : evalPowZModAddHom p (2 * m) (MonoidAlgebra.zpowHom 2 D.toGroupRing) =
        ∑ a ∈ S, (2 * a) ^ (2 * m) := by
      have hz2 : MonoidAlgebra.zpowHom 2 D.toGroupRing = ∑ a ∈ S,
          MonoidAlgebra.zpowHom 2 (MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℤ)) := by
        conv_lhs => rw [hD_ring, map_sum]
      rw [hz2, map_sum]; refine sum_congr rfl fun a _ ↦ ?_
      rw [MonoidAlgebra.zpowHom_single, zpow_two, ← ofAdd_add, ← two_mul,
        evalPowZModAddHom_single]
      simp
    have hr1 : evalPowZModAddHom p (2 * m)
        (univ : Finset (Multiplicative (ZMod p))).toGroupRing = 0 := by
      simp only [evalPowZModAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toGroupRing_apply,
        mem_univ, ↓reduceIte, Int.cast_one, one_mul]
      exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (2 * m)
        (by rw [ZMod.card]; dsimp [p]; nlinarith)
    have hr2 : evalPowZModAddHom p (2 * m) 1 = 0 := by
      rw [MonoidAlgebra.one_def, ← ofAdd_zero, evalPowZModAddHom_single, zero_pow (by omega),
        mul_zero]
    rw [hl1, hl2, hr1, hr2, smul_zero, smul_zero, add_zero] at hev; exact hev
  have hodd_sum : ∀ j : ℕ, Odd j → (∑ a ∈ S, a ^ j) = 0 := fun j hj ↦ by
    have hneg_sum : (∑ a ∈ S, a ^ j) = -(∑ a ∈ S, a ^ j) := by
      rw [← sum_neg_distrib]
      exact sum_bij (fun a _ ↦ -a) (fun a ha ↦ hnegS a ha)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun b hb ↦ ⟨-b, hnegS b hb, neg_neg b⟩) fun a _ ↦ by rw [hj.neg_pow, neg_neg]
    have h2z : (2 : ZMod p) * ∑ a ∈ S, a ^ j = 0 := by rw [two_mul]; linear_combination hneg_sum
    exact (mul_eq_zero.mp h2z).resolve_left h2_ne
  let spow : ℕ → ZMod p := fun r ↦ ∑ a ∈ S, a ^ (2 * r)
  have hspow0 : spow 0 = 2 * (n : ZMod p) + 1 := by simp [spow, hcardS]
  have hrec : ∀ m ∈ Icc 1 n,
      ((4 : ZMod p) ^ m + 4 * (n : ZMod p) + 2) * spow m +
        ∑ r ∈ Icc 1 (m - 1), ((2 * m).choose (2 * r) : ZMod p) * spow r * spow (m - r) = 0 := by
    intro m hm_mem
    have hm1 : 1 ≤ m := (mem_Icc.mp hm_mem).1
    have hc := hconv m hm_mem
    have hbin : (∑ a ∈ S, ∑ b ∈ S, (a + b) ^ (2 * m)) =
        ∑ r ∈ range (m + 1), ((2 * m).choose (2 * r) : ZMod p) * spow r * spow (m - r) := by
      have hswap : (∑ a ∈ S, ∑ b ∈ S, (a + b) ^ (2 * m)) =
          ∑ j ∈ range (2 * m + 1),
            ((2 * m).choose j : ZMod p) * (∑ a ∈ S, a ^ j) * ∑ b ∈ S, b ^ (2 * m - j) := by
        simp_rw [add_pow]; rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm, mul_sum]
        have hstep : ∀ b ∈ S,
            (∑ x ∈ S, x ^ j * b ^ (2 * m - j) * ((2 * m).choose j : ZMod p)) =
              ((2 * m).choose j : ZMod p) * (∑ x ∈ S, x ^ j) * b ^ (2 * m - j) := fun b _ ↦ by
          rw [mul_sum, sum_mul]; refine sum_congr rfl fun x _ ↦ by ring
        rw [sum_congr rfl hstep, mul_sum]
      rw [hswap]
      have hsub : (range (m + 1)).image (2 * ·) ⊆ range (2 * m + 1) := by
        intro j hj; rcases mem_image.mp hj with ⟨r, hr, rfl⟩; rw [mem_range] at hr ⊢; omega
      rw [← sum_subset hsub]
      · rw [sum_image (fun r₁ _ r₂ _ h12 ↦ by omega)]
        exact sum_congr rfl fun r _ ↦ by rw [show 2 * m - 2 * r = 2 * (m - r) by omega]
      · intro j hj hnot
        have hj_odd : Odd j := by
          rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ho
          · exfalso; apply hnot; refine mem_image.mpr ⟨r, mem_range.mpr ?_, by omega⟩
            rw [mem_range] at hj; omega
          · exact ho
        rw [hodd_sum j hj_odd, mul_zero, zero_mul]
    have hsplit : (∑ r ∈ range (m + 1),
          ((2 * m).choose (2 * r) : ZMod p) * spow r * spow (m - r)) =
        2 * (2 * (n : ZMod p) + 1) * spow m +
          ∑ r ∈ Icc 1 (m - 1), ((2 * m).choose (2 * r) : ZMod p) * spow r * spow (m - r) := by
      rw [sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, hspow0]
      have hrange_eq : range m = insert 0 (Icc 1 (m - 1)) := by
        ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange_eq, sum_insert (by simp), mul_zero, Nat.choose_zero_right, Nat.sub_zero,
        Nat.cast_one, one_mul, hspow0]
      ring
    have hpow2 : (∑ a ∈ S, (2 * a) ^ (2 * m)) = (4 : ZMod p) ^ m * spow m := by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow, pow_mul (2 : ZMod p) 2 m]; norm_num
    rw [hbin, hsplit, hpow2] at hc; linear_combination hc
  have hspow_zero : ∀ m : ℕ, m ∈ Icc 1 n → m ≠ m₀ → spow m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_mem hm_ne
      have hr := hrec m hm_mem
      have hmid0 : (∑ r ∈ Icc 1 (m - 1),
          ((2 * m).choose (2 * r) : ZMod p) * spow r * spow (m - r)) = 0 :=
        sum_eq_zero fun r hr_mem ↦ by
          rw [mem_Icc] at hm_mem hr_mem
          by_cases hrm : r = m₀
          · rw [ih (m - r) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega), mul_zero]
          · rw [ih r (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩) hrm, mul_zero, zero_mul]
      rw [hmid0, add_zero, mul_eq_zero] at hr
      exact hr.resolve_left (hm m hm_mem hm_ne)
  obtain ⟨U, hU_card, h0U, hU_pow⟩ := zmod_negClosed_squares hp_odd h0S hnegS hcardS
  refine newton_vanishing_contradiction hn (by dsimp [p]; nlinarith) hm₀_gt hm₀_ne hU_card h0U ?_
  intro m hm_mem hm_ne
  have h2u : 2 * ∑ u ∈ U, u ^ m = 0 := by
    rw [← hU_pow m (mem_Icc.mp hm_mem).1]; exact hspow_zero m hm_mem hm_ne
  exact (mul_eq_zero.mp h2u).resolve_left h2_ne

/-- **Kim's Symmetric Polynomial Nonexistence Criterion** (`m₀`-free form): if `2 ≤ n`,
`p = n^2 + n + 1` is prime, and `4^m + 4n + 2 ≠ 0` in `ZMod p` for all `m ∈ [1, n]`, then no
excess-one Moore pair of parameter `n` exists. -/
theorem not_isExcessOneMoorePair_of_prime {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime (n ^ 2 + n + 1))
    (hm : ∀ m ∈ Icc 1 n,
      ((4 : ZMod (n ^ 2 + n + 1)) ^ m + 4 * (n : ZMod (n ^ 2 + n + 1)) + 2) ≠ 0)
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair n T₀ T₁ :=
  not_isExcessOneMoorePair_of_prime_he hn hp (m₀ := n + 1) (by omega) (by omega)
    (fun m hm_mem _ ↦ hm m hm_mem) T₀ T₁

/-- **Kim–He Symmetric Polynomial Nonexistence Criterion** for excess-one radius-`2` Moore Cayley
sets (allowing a single exceptional exponent `m₀ > n / 2` with `m₀ ≠ n`). -/
theorem not_isRadiusTwoExcessOneMooreSet_of_prime_he {G : Type*} [CommGroup G] [Fintype G]
    {n m₀ : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime (n ^ 2 + n + 1))
    (hm₀_gt : n / 2 < m₀) (hm₀_ne : m₀ ≠ n)
    (hm : ∀ m ∈ Icc 1 n, m ≠ m₀ →
      ((4 : ZMod (n ^ 2 + n + 1)) ^ m + 4 * (n : ZMod (n ^ 2 + n + 1)) + 2) ≠ 0)
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet n f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    (not_isExcessOneMoorePair_of_prime_he hn hp hm₀_gt hm₀_ne hm)

/-- **Kim's Symmetric Polynomial Nonexistence Criterion** for excess-one radius-`2` Moore Cayley
sets. -/
theorem not_isRadiusTwoExcessOneMooreSet_of_prime {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime (n ^ 2 + n + 1))
    (hm : ∀ m ∈ Icc 1 n,
      ((4 : ZMod (n ^ 2 + n + 1)) ^ m + 4 * (n : ZMod (n ^ 2 + n + 1)) + 2) ≠ 0)
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet n f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    (not_isExcessOneMoorePair_of_prime hn hp hm)

private def pow4Mod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => (4 * pow4Mod p k) % p

private lemma zmod_pow_four_eq_pow4Mod (p : ℕ) :
    ∀ m : ℕ, (4 : ZMod p) ^ m = (pow4Mod p m : ZMod p)
  | 0 => by simp [pow4Mod]
  | m + 1 => by
    rw [pow_succ', zmod_pow_four_eq_pow4Mod p m, pow4Mod, ZMod.natCast_mod]
    push_cast; ring

private def checkPow4Aux (p c : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | cur, k + 1 =>
    let nxt := (4 * cur) % p
    ((nxt + c) % p != 0) && checkPow4Aux p c nxt k

private lemma checkPow4Aux_sound (p c : ℕ) :
    ∀ k j cur : ℕ, cur = pow4Mod p j → checkPow4Aux p c cur k = true →
      ∀ m : ℕ, j < m → m ≤ j + k → (pow4Mod p m + c) % p ≠ 0
  | 0, j, _, _, _, m, hjm, hmj => by omega
  | k + 1, j, cur, hcur, hchk, m, hjm, hmj => by
    dsimp [checkPow4Aux] at hchk
    rw [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    have hnxt : (4 * cur) % p = pow4Mod p (j + 1) := by rw [hcur, pow4Mod]
    by_cases hm1 : m = j + 1
    · subst hm1; simpa [hnxt] using hchk.1
    · exact checkPow4Aux_sound p c k (j + 1) ((4 * cur) % p) hnxt hchk.2 m (by omega) (by omega)

private lemma zmod_four_pow_add_ne_zero_of_check {n : ℕ} (hp : 1 < n ^ 2 + n + 1)
    (hchk : checkPow4Aux (n ^ 2 + n + 1) (4 * n + 2) 1 n = true) :
    ∀ m ∈ Icc 1 n,
      ((4 : ZMod (n ^ 2 + n + 1)) ^ m + 4 * (n : ZMod (n ^ 2 + n + 1)) + 2) ≠ 0 := by
  set p := n ^ 2 + n + 1
  have h1 : (1 : ℕ) = pow4Mod p 0 := (Nat.mod_eq_of_lt hp).symm
  have hsound := checkPow4Aux_sound p (4 * n + 2) n 0 1 h1 hchk
  intro m hm_mem heq
  rw [mem_Icc] at hm_mem
  have hmod : (pow4Mod p m + (4 * n + 2)) % p ≠ 0 :=
    hsound m (by omega) (by omega)
  have hcast : ((pow4Mod p m + (4 * n + 2) : ℕ) : ZMod p) = 0 := by
    push_cast; rw [← zmod_pow_four_eq_pow4Mod p m]; linear_combination heq
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hcast))

private lemma prime_43 : Nat.Prime 43 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt ⟨k, hk⟩ ↦ ?_⟩
  have hchk : ∀ d ∈ Icc 2 6, ¬ d ∣ 43 := by decide
  by_cases hm6 : m ≤ 6
  · exact hchk m (mem_Icc.mpr ⟨hm2, hm6⟩) ⟨k, hk⟩
  · exact hchk k (mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) ⟨m, by linarith⟩

private lemma prime_157 : Nat.Prime 157 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt ⟨k, hk⟩ ↦ ?_⟩
  have hchk : ∀ d ∈ Icc 2 12, ¬ d ∣ 157 := by decide
  by_cases hm12 : m ≤ 12
  · exact hchk m (mem_Icc.mpr ⟨hm2, hm12⟩) ⟨k, hk⟩
  · exact hchk k (mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) ⟨m, by linarith⟩

private lemma prime_601 : Nat.Prime 601 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt ⟨k, hk⟩ ↦ ?_⟩
  have hchk : ∀ d ∈ Icc 2 24, ¬ d ∣ 601 := by decide
  by_cases hm24 : m ≤ 24
  · exact hchk m (mem_Icc.mpr ⟨hm2, hm24⟩) ⟨k, hk⟩
  · exact hchk k (mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) ⟨m, by linarith⟩

/-- Unconditional nonexistence of excess-one Moore pairs at `n = 6` (`6^2 + 6 + 1 = 43`). -/
theorem not_isExcessOneMoorePair_six {H : Type*} [CommGroup H] [Fintype H]
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair 6 T₀ T₁ :=
  not_isExcessOneMoorePair_of_prime (by omega) prime_43
    (zmod_four_pow_add_ne_zero_of_check (by omega) rfl) T₀ T₁

/-- Unconditional nonexistence of excess-one radius-`2` Moore Cayley sets at `n = 6`. -/
theorem not_isRadiusTwoExcessOneMooreSet_six {G : Type*} [CommGroup G] [Fintype G]
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet 6 f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    not_isExcessOneMoorePair_six

/-- Unconditional nonexistence of excess-one Moore pairs at `n = 12` (`12^2 + 12 + 1 = 157`). -/
theorem not_isExcessOneMoorePair_twelve {H : Type*} [CommGroup H] [Fintype H]
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair 12 T₀ T₁ :=
  not_isExcessOneMoorePair_of_prime (by omega) prime_157
    (zmod_four_pow_add_ne_zero_of_check (by omega) rfl) T₀ T₁

/-- Unconditional nonexistence of excess-one radius-`2` Moore Cayley sets at `n = 12`. -/
theorem not_isRadiusTwoExcessOneMooreSet_twelve {G : Type*} [CommGroup G] [Fintype G]
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet 12 f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    not_isExcessOneMoorePair_twelve

/-- Unconditional nonexistence of excess-one Moore pairs at `n = 24` (`24^2 + 24 + 1 = 601`). -/
theorem not_isExcessOneMoorePair_twentyFour {H : Type*} [CommGroup H] [Fintype H]
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair 24 T₀ T₁ :=
  not_isExcessOneMoorePair_of_prime (by omega) prime_601
    (zmod_four_pow_add_ne_zero_of_check (by omega) rfl) T₀ T₁

/-- Unconditional nonexistence of excess-one radius-`2` Moore Cayley sets at `n = 24`. -/
theorem not_isRadiusTwoExcessOneMooreSet_twentyFour {G : Type*} [CommGroup G] [Fintype G]
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet 24 f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    not_isExcessOneMoorePair_twentyFour

end KimHeCriterion

section QuotientAndSmallNonexistence

private lemma exists_surjective_monoidHom_zmod {H : Type*} [CommGroup H] [Fintype H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Fintype.card H) :
    ∃ π : H →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  obtain ⟨ι, _, m, hm_gt, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite H
  let _ : Fintype ι := Fintype.ofFinite _
  let _ : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm_gt i; omega⟩
  have hcard : Fintype.card H = ∏ i : ι, m i := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
    exact prod_congr rfl fun i _ ↦
      by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hex : ∃ i₀ ∈ (univ : Finset ι), p ∣ m i₀ := by
    have hmem : ∀ s : Finset ι, p ∣ ∏ i ∈ s, m i → ∃ i₀ ∈ s, p ∣ m i₀ := fun s ↦ by
      induction s using Finset.induction with
      | empty => intro h0; rw [prod_empty] at h0; exact absurd (Nat.eq_one_of_dvd_one h0) hp.ne_one
      | insert a t ha ih =>
        intro ht; rw [prod_insert ha] at ht
        rcases hp.dvd_mul.mp ht with hpa | hpt
        · exact ⟨a, mem_insert_self a t, hpa⟩
        · obtain ⟨i₀, hi₀, hpi₀⟩ := ih hpt; exact ⟨i₀, mem_insert_of_mem hi₀, hpi₀⟩
    exact hmem univ (hcard ▸ hdvd)
  obtain ⟨i₀, _, hpi₀⟩ := hex
  let proj := Pi.evalMonoidHom (fun i ↦ Multiplicative (ZMod (m i))) i₀
  let red : Multiplicative (ZMod (m i₀)) →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hpi₀ (ZMod p)).toAddMonoidHom
  refine ⟨red.comp (proj.comp e.toMonoidHom), ?_⟩
  have hred : Function.Surjective red := fun y ↦ by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective hpi₀ (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩
  exact hred.comp ((Function.surjective_eval i₀).comp e.surjective)

private lemma coeff_mapDomainRingHom_toGroupRing {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (π : G →* Q) (D : Finset G) (q : Q) :
    (MonoidAlgebra.mapDomainRingHom ℤ π D.toGroupRing).coeff q =
      (#(D.filter fun g ↦ π g = q) : ℤ) := by
  rw [mapDomainRingHom_toGroupRing, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_boole]

private lemma coeff_mapDomainRingHom_univ_const {G Q : Type*} [Group G] [Fintype G]
    [Group Q] {π : G →* Q} (hπ : Function.Surjective π) (q₁ q₂ : Q) :
    (MonoidAlgebra.mapDomainRingHom ℤ π (Finset.univ : Finset G).toGroupRing).coeff q₁ =
      (MonoidAlgebra.mapDomainRingHom ℤ π (Finset.univ : Finset G).toGroupRing).coeff q₂ := by
  classical
  rw [coeff_mapDomainRingHom_toGroupRing, coeff_mapDomainRingHom_toGroupRing]
  obtain ⟨g₀, hg₀⟩ := hπ (q₂ * q₁⁻¹)
  congr 1
  refine card_bij (fun g _ ↦ g₀ * g) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro g hg; rw [mem_filter] at hg ⊢
    exact ⟨mem_univ _, by rw [map_mul, hg₀, hg.2, inv_mul_cancel_right]⟩
  · intro g hg; rw [mem_filter] at hg
    refine ⟨g₀⁻¹ * g, mem_filter.mpr ⟨mem_univ _, ?_⟩, mul_inv_cancel_left g₀ g⟩
    rw [map_mul, map_inv, hg₀, hg.2, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private lemma coeff_mapDomainRingHom_inv_of_isInvClosed {G Q : Type*} [Group G]
    [Group Q] (π : G →* Q) {D : Finset G} (hD : D.IsInvClosed) (q : Q) :
    (MonoidAlgebra.mapDomainRingHom ℤ π D.toGroupRing).coeff q⁻¹ =
      (MonoidAlgebra.mapDomainRingHom ℤ π D.toGroupRing).coeff q := by
  classical
  rw [coeff_mapDomainRingHom_toGroupRing, coeff_mapDomainRingHom_toGroupRing]
  congr 1
  refine card_bij (fun g _ ↦ g⁻¹) ?_ (fun _ _ _ _ h ↦ inv_injective h) ?_
  · intro g hg; rw [mem_filter] at hg ⊢; exact ⟨hD hg.1, by rw [map_inv, hg.2, inv_inv]⟩
  · intro g hg; rw [mem_filter] at hg
    exact ⟨g⁻¹, mem_filter.mpr ⟨hD hg.1, by rw [map_inv, hg.2]⟩, inv_inv g⟩

private lemma zmod_groupRing_eq_sum_single {m : ℕ} [NeZero m]
    (C : MonoidAlgebra ℤ (Multiplicative (ZMod m))) :
    C = ∑ x : ZMod m,
      MonoidAlgebra.single (Multiplicative.ofAdd x) (C.coeff (Multiplicative.ofAdd x)) := by
  apply MonoidAlgebra.coeff_injective; ext g
  rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_eq_single (Multiplicative.toAdd g)]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Multiplicative.toAdd h) hb
  · intro h; exact absurd (mem_univ _) h

private lemma coeff_sq_add_zpowHom_two_zmod {m : ℕ} [NeZero m]
    (C : MonoidAlgebra ℤ (Multiplicative (ZMod m))) (x : ZMod m) :
    (C ^ 2 + MonoidAlgebra.zpowHom 2 C).coeff (Multiplicative.ofAdd x) =
      (∑ i : ZMod m,
          C.coeff (Multiplicative.ofAdd i) * C.coeff (Multiplicative.ofAdd (x - i))) +
        ∑ i : ZMod m,
          if 2 * i = x then C.coeff (Multiplicative.ofAdd i) else 0 := by
  conv_lhs => rw [zmod_groupRing_eq_sum_single C]
  rw [sq, sum_mul, map_sum, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  congr 1
  · simp_rw [mul_sum, MonoidAlgebra.single_mul_single, ← ofAdd_add]
    rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [sum_eq_single (x - i)]
    · simp [add_sub_cancel i x]
    · intro j _ hj; rw [ite_eq_right_iff]; intro heq
      exact absurd (eq_sub_of_add_eq' (Multiplicative.ofAdd.injective heq)) hj
    · intro h; exact absurd (mem_univ _) h
  · rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [MonoidAlgebra.zpowHom_single, zpow_two, ← ofAdd_add, ← two_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h2 : 2 * i = x
    · simp [h2]
    · have hne : Multiplicative.ofAdd (2 * i) ≠ Multiplicative.ofAdd x :=
        fun h ↦ h2 (Multiplicative.ofAdd.injective h)
      simp [h2, hne]

private lemma union_proj_diff_zero_eq {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    {n p : ℕ} (hp : p.Prime) [NeZero p] (hdvd : p ∣ Fintype.card H) {T₀ T₁ : Finset H}
    (h : IsExcessOneMoorePair n T₀ T₁) :
    ∃ π : H →* Multiplicative (ZMod p),
      let C := MonoidAlgebra.mapDomainRingHom ℤ π (T₀ ∪ T₁).toGroupRing
      (∀ x : ZMod p, C.coeff (Multiplicative.ofAdd (-x)) = C.coeff (Multiplicative.ofAdd x)) ∧
      ∀ x y : ZMod p,
        ((∑ i : ZMod p,
            C.coeff (Multiplicative.ofAdd i) * C.coeff (Multiplicative.ofAdd (x - i))) +
            ∑ i : ZMod p, if 2 * i = x then C.coeff (Multiplicative.ofAdd i) else 0) -
          ((∑ i : ZMod p,
            C.coeff (Multiplicative.ofAdd i) * C.coeff (Multiplicative.ofAdd (y - i))) +
            ∑ i : ZMod p, if 2 * i = y then C.coeff (Multiplicative.ofAdd i) else 0) =
            (if x = 0 then 2 * (n : ℤ) - 2 else 0) -
              (if y = 0 then 2 * (n : ℤ) - 2 else 0) := by
  obtain ⟨π, hπ⟩ := exists_surjective_monoidHom_zmod hp hdvd
  let That := T₀ ∪ T₁
  have hThat_inv : That.IsInvClosed := fun g hg ↦ by
    rcases mem_union.mp hg with h0 | h1
    · exact mem_union.mpr (Or.inl (h.isInvClosed_left h0))
    · exact mem_union.mpr (Or.inr (h.isInvClosed_right h1))
  refine ⟨π, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hinv := coeff_mapDomainRingHom_inv_of_isInvClosed π hThat_inv (Multiplicative.ofAdd x)
    rwa [← ofAdd_neg] at hinv
  · set C := MonoidAlgebra.mapDomainRingHom ℤ π That.toGroupRing with hC_def
    have heq := congrArg (MonoidAlgebra.mapDomainRingHom ℤ π)
      h.union_toGroupRing_sq_add_zpowHom_two
    rw [map_add, map_pow, MonoidAlgebra.mapDomainRingHom_zpowHom, ← hC_def, map_add,
      map_nsmul, map_zsmul, map_one] at heq
    have hcoeff : ∀ z : ZMod p,
        (C ^ 2 + MonoidAlgebra.zpowHom 2 C).coeff (Multiplicative.ofAdd z) =
          4 * (MonoidAlgebra.mapDomainRingHom ℤ π univ.toGroupRing).coeff
            (Multiplicative.ofAdd z) + (if z = 0 then 2 * (n : ℤ) - 2 else 0) := fun z ↦ by
      rw [heq]
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_nsmul_int,
        coeff_zsmul_int, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hz : z = 0
      · subst hz; simp
      · have h0z : (1 : Multiplicative (ZMod p)) ≠ Multiplicative.ofAdd z :=
          fun h1 ↦ hz (Multiplicative.ofAdd.injective h1.symm)
        simp [hz, h0z]
    have hconst := coeff_mapDomainRingHom_univ_const hπ
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    have hdiff :
        (C ^ 2 + MonoidAlgebra.zpowHom 2 C).coeff (Multiplicative.ofAdd x) -
          (C ^ 2 + MonoidAlgebra.zpowHom 2 C).coeff (Multiplicative.ofAdd y) =
            (if x = 0 then 2 * (n : ℤ) - 2 else 0) -
              (if y = 0 then 2 * (n : ℤ) - 2 else 0) := by
      rw [hcoeff x, hcoeff y, hconst]; ring
    rwa [coeff_sq_add_zpowHom_two_zmod, coeff_sq_add_zpowHom_two_zmod] at hdiff

private lemma zmod3_two_mul_iff : ∀ i x : ZMod 3, (2 * i = x ↔ i = 2 * x) := by decide

private lemma zmod3_conv_diff (c : ZMod 3 → ℤ) :
    ((∑ i : ZMod 3, c i * c (0 - i)) + ∑ i : ZMod 3, if 2 * i = 0 then c i else 0) -
      ((∑ i : ZMod 3, c i * c (1 - i)) + ∑ i : ZMod 3, if 2 * i = 1 then c i else 0) =
      (c 0 * c 0 + 2 * c 1 * c 2 + c 0) - (2 * c 0 * c 1 + c 2 * c 2 + c 2) := by
  have htwo : ∀ x : ZMod 3, (∑ i : ZMod 3, if 2 * i = x then c i else 0) = c (2 * x) := fun x ↦ by
    rw [sum_eq_single (2 * x)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ((zmod3_two_mul_iff (2 * x) x).mpr rfl) h
    · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod3_two_mul_iff i x).mp h) hi
    · intro h; exact absurd (mem_univ _) h
  have hsum3 : ∀ f : ZMod 3 → ℤ, (∑ i : ZMod 3, f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three
  rw [htwo 0, htwo 1, hsum3, hsum3]
  have ha : (0 - 0 : ZMod 3) = 0 ∧ (0 - 1 : ZMod 3) = 2 ∧ (0 - 2 : ZMod 3) = 1 ∧
      (1 - 0 : ZMod 3) = 1 ∧ (1 - 1 : ZMod 3) = 0 ∧ (1 - 2 : ZMod 3) = 2 ∧
      (2 * (0 : ZMod 3) = 0) ∧ (2 * (1 : ZMod 3) = 2) := by decide
  simp only [ha]; ring

/-- **Mod-`3` Projection Nonexistence Criterion**: if `3 ∣ n^2 + n + 1` and `8n - 7` is not an
integer square, no excess-one Moore pair of parameter `n` exists in any finite abelian group `H`. -/
theorem not_isExcessOneMoorePair_of_three_dvd {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} (h3 : 3 ∣ n ^ 2 + n + 1) (hnsq : ¬ IsSquare (8 * (n : ℤ) - 7))
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair n T₀ T₁ := by
  classical
  intro h
  obtain ⟨π, hsymm, hdiff⟩ := union_proj_diff_zero_eq Nat.prime_three (h.card_group.symm ▸ h3) h
  set C := MonoidAlgebra.mapDomainRingHom ℤ π (T₀ ∪ T₁).toGroupRing
  let c : ZMod 3 → ℤ := fun x ↦ C.coeff (Multiplicative.ofAdd x)
  have hd : ((∑ i : ZMod 3, c i * c (0 - i)) + ∑ i : ZMod 3, if 2 * i = 0 then c i else 0) -
      ((∑ i : ZMod 3, c i * c (1 - i)) + ∑ i : ZMod 3, if 2 * i = 1 then c i else 0) =
      (if (0 : ZMod 3) = 0 then 2 * (n : ℤ) - 2 else 0) -
        (if (1 : ZMod 3) = 0 then 2 * (n : ℤ) - 2 else 0) := hdiff 0 1
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hc21 : c 2 = c 1 := by
    simpa [c, show (-1 : ZMod 3) = 2 by decide] using hsymm 1
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h10),
    sub_zero, zmod3_conv_diff, hc21] at hd
  exact hnsq ⟨2 * (c 0 - c 1) + 1, by linear_combination -4 * hd⟩

/-- **Mod-`3` Projection Nonexistence Criterion** for excess-one radius-`2` Moore Cayley sets. -/
theorem not_isRadiusTwoExcessOneMooreSet_of_three_dvd {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} (h3 : 3 ∣ n ^ 2 + n + 1) (hnsq : ¬ IsSquare (8 * (n : ℤ) - 7))
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet n f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    (not_isExcessOneMoorePair_of_three_dvd h3 hnsq)

private lemma zmod7_int_check :
    ∀ u₀ ∈ Icc (-6 : ℤ) 5, ∀ x₀ ∈ Icc (-5 : ℤ) 6, u₀ ≠ x₀ →
      (u₀ - x₀) ^ 2 * ((2 * u₀ + 1) ^ 2 + (2 * x₀ - 1) ^ 2 - 139) +
        ((u₀ - x₀) * (2 * x₀ + 1) - (2 * u₀ * x₀ - x₀ ^ 2 - x₀)) ^ 2 ≠ 0 := by decide

private lemma no_int_sol_eighteen (u x y : ℤ)
    (he0 : u ^ 2 + u + 2 * x ^ 2 - 2 * x * y + y ^ 2 - y = 34)
    (he1 : 2 * u * x - y ^ 2 - y = 0)
    (he2 : 2 * u * y + x ^ 2 - 2 * x * y + x - y ^ 2 - y = 0) : False := by
  have hsos : (2 * u + 1) ^ 2 + (2 * x - 2 * y + 1) ^ 2 + (2 * x - 1) ^ 2 = 139 := by
    linear_combination 4 * he0
  by_cases hux : u = x
  · rcases mul_eq_zero.mp (by rw [hux] at he1 he2; linear_combination he1 - he2 :
        x * (x - 1) = 0) with rfl | hx1
    · rw [hux] at hsos; nlinarith [sq_nonneg (-2 * y + 1)]
    · rw [hux, show x = 1 by omega] at he1 hsos
      rcases mul_eq_zero.mp (by linear_combination -he1 : (y - 1) * (y + 2) = 0) with h1 | h2
      · rw [show y = 1 by omega] at hsos; norm_num at hsos
      · rw [show y = -2 by omega] at hsos; norm_num at hsos
  · have hu_mem : u ∈ Icc (-6 : ℤ) 5 :=
      mem_Icc.mpr ⟨by nlinarith [sq_nonneg (2 * x - 2 * y + 1), sq_nonneg (2 * x - 1)],
        by nlinarith [sq_nonneg (2 * x - 2 * y + 1), sq_nonneg (2 * x - 1)]⟩
    have hx_mem : x ∈ Icc (-5 : ℤ) 6 :=
      mem_Icc.mpr ⟨by nlinarith [sq_nonneg (2 * u + 1), sq_nonneg (2 * x - 2 * y + 1)],
        by nlinarith [sq_nonneg (2 * u + 1), sq_nonneg (2 * x - 2 * y + 1)]⟩
    have hlin : 2 * (u - x) * y = 2 * u * x - x ^ 2 - x := by linear_combination he2 - he1
    have hpoly :
        (u - x) ^ 2 * ((2 * u + 1) ^ 2 + (2 * x - 1) ^ 2 - 139) +
          ((u - x) * (2 * x + 1) - (2 * u * x - x ^ 2 - x)) ^ 2 = 0 := by
      have hid1 : (u - x) * (2 * x - 2 * y + 1) =
          (u - x) * (2 * x + 1) - (2 * u * x - x ^ 2 - x) := by linear_combination -hlin
      rw [← hid1]; linear_combination (u - x) ^ 2 * hsos
    exact zmod7_int_check u hu_mem x hx_mem hux hpoly

private lemma zmod7_two_mul_iff : ∀ i x : ZMod 7, (2 * i = x ↔ i = 4 * x) := by decide

private lemma zmod7_sub_table :
    ((0 - 0 : ZMod 7) = 0 ∧ (0 - 1 : ZMod 7) = 6 ∧ (0 - 2 : ZMod 7) = 5 ∧
      (0 - 3 : ZMod 7) = 4 ∧ (0 - 4 : ZMod 7) = 3 ∧ (0 - 5 : ZMod 7) = 2 ∧
      (0 - 6 : ZMod 7) = 1) ∧
    ((1 - 0 : ZMod 7) = 1 ∧ (1 - 1 : ZMod 7) = 0 ∧ (1 - 2 : ZMod 7) = 6 ∧
      (1 - 3 : ZMod 7) = 5 ∧ (1 - 4 : ZMod 7) = 4 ∧ (1 - 5 : ZMod 7) = 3 ∧
      (1 - 6 : ZMod 7) = 2) ∧
    ((2 - 0 : ZMod 7) = 2 ∧ (2 - 1 : ZMod 7) = 1 ∧ (2 - 2 : ZMod 7) = 0 ∧
      (2 - 3 : ZMod 7) = 6 ∧ (2 - 4 : ZMod 7) = 5 ∧ (2 - 5 : ZMod 7) = 4 ∧
      (2 - 6 : ZMod 7) = 3) ∧
    ((3 - 0 : ZMod 7) = 3 ∧ (3 - 1 : ZMod 7) = 2 ∧ (3 - 2 : ZMod 7) = 1 ∧
      (3 - 3 : ZMod 7) = 0 ∧ (3 - 4 : ZMod 7) = 6 ∧ (3 - 5 : ZMod 7) = 5 ∧
      (3 - 6 : ZMod 7) = 4) ∧
    ((4 * (0 : ZMod 7) = 0) ∧ (4 * (1 : ZMod 7) = 4) ∧ (4 * (2 : ZMod 7) = 1) ∧
      (4 * (3 : ZMod 7) = 5)) := by decide

private lemma zmod7_two_mul_sum (c : ZMod 7 → ℤ) (x : ZMod 7) :
    (∑ i : ZMod 7, if 2 * i = x then c i else 0) = c (4 * x) := by
  rw [sum_eq_single (4 * x)]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd ((zmod7_two_mul_iff (4 * x) x).mpr rfl) h
  · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod7_two_mul_iff i x).mp h) hi
  · intro h; exact absurd (mem_univ _) h

private lemma zmod7_conv_vals (c : ZMod 7 → ℤ) :
    ((∑ i : ZMod 7, c i * c (0 - i)) + ∑ i : ZMod 7, if 2 * i = 0 then c i else 0) =
        ((c 0 * c 0 + 2 * c 1 * c 6 + 2 * c 2 * c 5 + 2 * c 3 * c 4) + c 0) ∧
    ((∑ i : ZMod 7, c i * c (1 - i)) + ∑ i : ZMod 7, if 2 * i = 1 then c i else 0) =
        ((2 * c 0 * c 1 + 2 * c 2 * c 6 + 2 * c 3 * c 5 + c 4 * c 4) + c 4) ∧
    ((∑ i : ZMod 7, c i * c (2 - i)) + ∑ i : ZMod 7, if 2 * i = 2 then c i else 0) =
        ((2 * c 0 * c 2 + c 1 * c 1 + 2 * c 3 * c 6 + 2 * c 4 * c 5) + c 1) ∧
    ((∑ i : ZMod 7, c i * c (3 - i)) + ∑ i : ZMod 7, if 2 * i = 3 then c i else 0) =
        ((2 * c 0 * c 3 + 2 * c 1 * c 2 + 2 * c 4 * c 6 + c 5 * c 5) + c 5) := by
  have hsum7 : ∀ f : ZMod 7 → ℤ,
      (∑ i : ZMod 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := Fin.sum_univ_seven
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [zmod7_two_mul_sum, hsum7]; simp only [zmod7_sub_table]; ring

private lemma prime_7 : Nat.Prime 7 := by decide

/-- Unconditional nonexistence of excess-one Moore pairs at `n = 18`
(`18^2 + 18 + 1 = 343 = 7^3`), proved by modulo-`7` fiber projection and sum-of-squares
elimination. -/
theorem not_isExcessOneMoorePair_eighteen {H : Type*} [CommGroup H] [Fintype H]
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair 18 T₀ T₁ := by
  classical
  intro h
  obtain ⟨π, hsymm, hdiff⟩ := union_proj_diff_zero_eq prime_7 (by rw [h.card_group]; omega) h
  set C := MonoidAlgebra.mapDomainRingHom ℤ π (T₀ ∪ T₁).toGroupRing
  let c : ZMod 7 → ℤ := fun x ↦ C.coeff (Multiplicative.ofAdd x)
  have hd0 := hdiff 0 3; have hd1 := hdiff 1 3; have hd2 := hdiff 2 3
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  have h30 : (3 : ZMod 7) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h30)] at hd0
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h10),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h30)] at hd1
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h20),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h30)] at hd2
  obtain ⟨hc0, hc1, hc2, hc3⟩ := zmod7_conv_vals c
  change _ - _ = _ at hd0 hd1 hd2
  rw [hc0, hc3] at hd0; rw [hc1, hc3] at hd1; rw [hc2, hc3] at hd2
  have hc6 : c 6 = c 1 := by simpa [c, show (-1 : ZMod 7) = 6 by decide] using hsymm 1
  have hc5 : c 5 = c 2 := by simpa [c, show (-2 : ZMod 7) = 5 by decide] using hsymm 2
  have hc4 : c 4 = c 3 := by simpa [c, show (-3 : ZMod 7) = 4 by decide] using hsymm 3
  rw [hc6, hc5, hc4] at hd0 hd1 hd2
  exact no_int_sol_eighteen (c 0 - c 3) (c 1 - c 3) (c 2 - c 3)
    (by linear_combination hd0) (by linear_combination hd1) (by linear_combination hd2)

/-- Unconditional nonexistence of excess-one radius-`2` Moore Cayley sets at `n = 18`. -/
theorem not_isRadiusTwoExcessOneMooreSet_eighteen {G : Type*} [CommGroup G] [Fintype G]
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet 18 f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    not_isExcessOneMoorePair_eighteen

private lemma coeff_single_mul_zmod {m : ℕ} [NeZero m] (i z : ZMod m)
    (B : MonoidAlgebra ℤ (Multiplicative (ZMod m))) :
    (MonoidAlgebra.single (Multiplicative.ofAdd i) 1 * B).coeff (Multiplicative.ofAdd z) =
      B.coeff (Multiplicative.ofAdd (z - i)) := by
  conv_lhs => rw [zmod_groupRing_eq_sum_single B]
  simp_rw [mul_sum, MonoidAlgebra.single_mul_single, ← ofAdd_add, one_mul]
  rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_eq_single (z - i)]
  · simp [add_sub_cancel i z]
  · intro j _ hj; rw [ite_eq_right_iff]; intro heq
    exact absurd (eq_sub_of_add_eq' (Multiplicative.ofAdd.injective heq)) hj
  · intro h; exact absurd (mem_univ _) h

private lemma zmod13_s0_card :
    #({Multiplicative.ofAdd (0 : ZMod 13), Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13))) = 3 := by decide

private lemma zmod13_0_notMem :
    Multiplicative.ofAdd (0 : ZMod 13) ∉
      ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 12} :
        Finset (Multiplicative (ZMod 13))) := by decide

private lemma zmod13_1_notMem :
    Multiplicative.ofAdd (1 : ZMod 13) ∉
      ({Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13))) := by decide

private lemma zmod13_sub :
    (1 - 1 : ZMod 13) = 0 ∧ (1 - 12 : ZMod 13) = 2 ∧
    (2 - 1 : ZMod 13) = 1 ∧ (2 - 12 : ZMod 13) = 3 ∧
    (3 - 1 : ZMod 13) = 2 ∧ (3 - 12 : ZMod 13) = 4 ∧
    (4 - 1 : ZMod 13) = 3 ∧ (4 - 12 : ZMod 13) = 5 ∧
    (5 - 1 : ZMod 13) = 4 ∧ (5 - 12 : ZMod 13) = 6 ∧
    (6 - 1 : ZMod 13) = 5 ∧ (6 - 12 : ZMod 13) = 7 ∧
    (7 - 1 : ZMod 13) = 6 ∧ (7 - 12 : ZMod 13) = 8 ∧
    (8 - 1 : ZMod 13) = 7 ∧ (8 - 12 : ZMod 13) = 9 ∧
    (9 - 1 : ZMod 13) = 8 ∧ (9 - 12 : ZMod 13) = 10 ∧
    (10 - 1 : ZMod 13) = 9 ∧ (10 - 12 : ZMod 13) = 11 ∧
    (1 : ZMod 13) ≠ 0 ∧ (2 : ZMod 13) ≠ 0 ∧ (3 : ZMod 13) ≠ 0 ∧ (4 : ZMod 13) ≠ 0 ∧
    (5 : ZMod 13) ≠ 0 ∧ (6 : ZMod 13) ≠ 0 ∧ (7 : ZMod 13) ≠ 0 ∧ (8 : ZMod 13) ≠ 0 ∧
    (9 : ZMod 13) ≠ 0 ∧ (10 : ZMod 13) ≠ 0 := by decide

private lemma zmod13_exhaust (z : ZMod 13) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨
      z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 := by
  have h : z.val < 13 := ZMod.val_lt z
  rw [(ZMod.natCast_zmod_val z).symm]
  rcases (by omega :
      z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 ∨
      z.val = 6 ∨ z.val = 7 ∨ z.val = 8 ∨ z.val = 9 ∨ z.val = 10 ∨ z.val = 11 ∨
      z.val = 12) with
    h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

private lemma zmod13_set_mem_iff (z : ZMod 13) :
    (Multiplicative.ofAdd z ∈ ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 5,
        Multiplicative.ofAdd 8, Multiplicative.ofAdd 11} :
          Finset (Multiplicative (ZMod 13)))) ↔
      (z = 2 ∨ z = 5 ∨ z = 8 ∨ z = 11) := by
  simp [Multiplicative.ofAdd.injective.eq_iff]

private lemma zmod13_not_in_25811 :
    (0 : ZMod 13) ≠ 2 ∧ (0 : ZMod 13) ≠ 5 ∧ (0 : ZMod 13) ≠ 8 ∧ (0 : ZMod 13) ≠ 11 ∧
    (1 : ZMod 13) ≠ 2 ∧ (1 : ZMod 13) ≠ 5 ∧ (1 : ZMod 13) ≠ 8 ∧ (1 : ZMod 13) ≠ 11 ∧
    (3 : ZMod 13) ≠ 2 ∧ (3 : ZMod 13) ≠ 5 ∧ (3 : ZMod 13) ≠ 8 ∧ (3 : ZMod 13) ≠ 11 ∧
    (4 : ZMod 13) ≠ 2 ∧ (4 : ZMod 13) ≠ 5 ∧ (4 : ZMod 13) ≠ 8 ∧ (4 : ZMod 13) ≠ 11 ∧
    (6 : ZMod 13) ≠ 2 ∧ (6 : ZMod 13) ≠ 5 ∧ (6 : ZMod 13) ≠ 8 ∧ (6 : ZMod 13) ≠ 11 ∧
    (7 : ZMod 13) ≠ 2 ∧ (7 : ZMod 13) ≠ 5 ∧ (7 : ZMod 13) ≠ 8 ∧ (7 : ZMod 13) ≠ 11 ∧
    (9 : ZMod 13) ≠ 2 ∧ (9 : ZMod 13) ≠ 5 ∧ (9 : ZMod 13) ≠ 8 ∧ (9 : ZMod 13) ≠ 11 ∧
    (10 : ZMod 13) ≠ 2 ∧ (10 : ZMod 13) ≠ 5 ∧ (10 : ZMod 13) ≠ 8 ∧ (10 : ZMod 13) ≠ 11 ∧
    (12 : ZMod 13) ≠ 2 ∧ (12 : ZMod 13) ≠ 5 ∧ (12 : ZMod 13) ≠ 8 ∧ (12 : ZMod 13) ≠ 11 := by
  decide

private lemma zmod13_c3_ne :
    (∑ a ∈ ({Multiplicative.ofAdd (0 : ZMod 13), Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13))),
      if a⁻¹ * Multiplicative.ofAdd 3 ∈
          ({Multiplicative.ofAdd (0 : ZMod 13), Multiplicative.ofAdd 1,
            Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13)))
        then (1 : ℤ) else 0) +
      (∑ a ∈ ({Multiplicative.ofAdd (2 : ZMod 13), Multiplicative.ofAdd 5,
          Multiplicative.ofAdd 8, Multiplicative.ofAdd 11} :
          Finset (Multiplicative (ZMod 13))),
        if a⁻¹ * Multiplicative.ofAdd 3 ∈
            ({Multiplicative.ofAdd (2 : ZMod 13), Multiplicative.ofAdd 5,
              Multiplicative.ofAdd 8, Multiplicative.ofAdd 11} :
              Finset (Multiplicative (ZMod 13)))
          then (1 : ℤ) else 0) ≠
      (((2 : ℕ) : ℤ) *
          (if Multiplicative.ofAdd (3 : ZMod 13) ∈ (univ : Finset _) then 1 else 0) -
          ∑ a ∈ ({Multiplicative.ofAdd (0 : ZMod 13), Multiplicative.ofAdd 1,
            Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13))),
            if a * a = Multiplicative.ofAdd 3 then 1 else 0) -
        (∑ a ∈ ({Multiplicative.ofAdd (2 : ZMod 13), Multiplicative.ofAdd 5,
            Multiplicative.ofAdd 8, Multiplicative.ofAdd 11} :
            Finset (Multiplicative (ZMod 13))),
          if a * a = Multiplicative.ofAdd 3 then 1 else 0) +
        ((2 * 3 : ℕ) : ℤ) * if 1 = Multiplicative.ofAdd (3 : ZMod 13) then 1 else 0 := by decide

private lemma prime_13 : Nat.Prime 13 := by decide

private lemma not_isExcessOneMoorePair_three_zmod13
    (A₀ A₁ : Finset (Multiplicative (ZMod 13))) : ¬ IsExcessOneMoorePair 3 A₀ A₁ := by
  let _ : Fact (Nat.Prime 13) := ⟨prime_13⟩
  intro hA
  obtain ⟨hcA0, _⟩ := hA.card_eq_of_odd ⟨1, rfl⟩
  have hmem_erase : (A₀.erase 1).Nonempty := by
    rw [← card_pos, card_erase_of_mem hA.one_mem_left, hcA0]; omega
  obtain ⟨g, hg⟩ := hmem_erase
  let a : ZMod 13 := Multiplicative.toAdd g
  have ha : a ≠ 0 := fun h0 ↦ (mem_erase.mp hg).1 (Multiplicative.toAdd.injective h0)
  let scaleMul : Multiplicative (ZMod 13) ≃* Multiplicative (ZMod 13) :=
    AddEquiv.toMultiplicative
      (DistribMulAction.toAddEquiv (ZMod 13) (Units.mk0 a⁻¹ (inv_ne_zero ha)))
  let S₀ := A₀.map scaleMul.toEmbedding; let S₁ := A₁.map scaleMul.toEmbedding
  have hS : IsExcessOneMoorePair 3 S₀ S₁ := (isExcessOneMoorePair_map_iff scaleMul).mpr hA
  obtain ⟨hcS0, _⟩ := hS.card_eq_of_odd ⟨1, rfl⟩
  have h1_in_S0 : Multiplicative.ofAdd (1 : ZMod 13) ∈ S₀ := by
    have hsg : scaleMul g = Multiplicative.ofAdd 1 :=
      Multiplicative.toAdd.injective (inv_mul_cancel₀ ha)
    rw [← hsg]; exact mem_map_of_mem _ (mem_erase.mp hg).2
  have h12_in_S0 : Multiplicative.ofAdd (12 : ZMod 13) ∈ S₀ := by
    have hinv1 : (Multiplicative.ofAdd (1 : ZMod 13))⁻¹ = Multiplicative.ofAdd 12 := rfl
    rw [← hinv1]; exact hS.isInvClosed_left h1_in_S0
  have hS0_eq : S₀ = ({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      Multiplicative.ofAdd 12} : Finset (Multiplicative (ZMod 13))) := by
    refine (eq_of_subset_of_card_le ?_ (by rw [zmod13_s0_card, hcS0])).symm
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hS.one_mem_left
    · exact h1_in_S0
    · exact h12_in_S0
  have hS0_ring : S₀.toGroupRing =
      MonoidAlgebra.single (Multiplicative.ofAdd 0) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 12) 1 := by
    rw [hS0_eq, toGroupRing_def, sum_insert zmod13_0_notMem, sum_insert zmod13_1_notMem,
      sum_singleton, add_assoc]
  let b : ZMod 13 → ℤ := fun x ↦ S₁.toGroupRing.coeff (Multiplicative.ofAdd x)
  have hb_eq : ∀ z : ZMod 13, b z + b (z - 1) + b (z - 12) = if z = 0 then 0 else 1 := fun z ↦ by
    have hc := congrArg (fun M ↦ M.coeff (Multiplicative.ofAdd z)) hS.toGroupRing_mul_eq
    rw [hS0_ring, add_mul, add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      coeff_single_mul_zmod, coeff_single_mul_zmod, coeff_single_mul_zmod, sub_zero,
      MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, toGroupRing_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
    by_cases hz : z = 0
    · subst hz; simpa [b] using hc
    · have h0z : (1 : Multiplicative (ZMod 13)) ≠ Multiplicative.ofAdd z :=
        fun h1 ↦ hz (Multiplicative.ofAdd.injective h1.symm)
      simpa [b, hz, h0z] using hc
  have hb0 : b 0 = 0 := notMem_iff_toGroupRing_apply_eq_zero.mp hS.one_notMem_right
  have hb1 : b 1 = 0 :=
    notMem_iff_toGroupRing_apply_eq_zero.mp (disjoint_left.mp hS.disjoint h1_in_S0)
  have hb12 : b 12 = 0 :=
    notMem_iff_toGroupRing_apply_eq_zero.mp (disjoint_left.mp hS.disjoint h12_in_S0)
  have h1' : b 1 + b 0 + b 2 = 1 := by simpa [zmod13_sub] using hb_eq 1
  have h2' : b 2 + b 1 + b 3 = 1 := by simpa [zmod13_sub] using hb_eq 2
  have h3' : b 3 + b 2 + b 4 = 1 := by simpa [zmod13_sub] using hb_eq 3
  have h4' : b 4 + b 3 + b 5 = 1 := by simpa [zmod13_sub] using hb_eq 4
  have h5' : b 5 + b 4 + b 6 = 1 := by simpa [zmod13_sub] using hb_eq 5
  have h6' : b 6 + b 5 + b 7 = 1 := by simpa [zmod13_sub] using hb_eq 6
  have h7' : b 7 + b 6 + b 8 = 1 := by simpa [zmod13_sub] using hb_eq 7
  have h8' : b 8 + b 7 + b 9 = 1 := by simpa [zmod13_sub] using hb_eq 8
  have h9' : b 9 + b 8 + b 10 = 1 := by simpa [zmod13_sub] using hb_eq 9
  have h10' : b 10 + b 9 + b 11 = 1 := by simpa [zmod13_sub] using hb_eq 10
  have hb_all : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 1 ∧ b 3 = 0 ∧ b 4 = 0 ∧ b 5 = 1 ∧ b 6 = 0 ∧
      b 7 = 0 ∧ b 8 = 1 ∧ b 9 = 0 ∧ b 10 = 0 ∧ b 11 = 1 ∧ b 12 = 0 := by
    refine ⟨hb0, hb1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb12⟩ <;> omega
  have hS1_eq : S₁ = ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 5,
      Multiplicative.ofAdd 8, Multiplicative.ofAdd 11} : Finset (Multiplicative (ZMod 13))) := by
    ext x; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [mem_iff_toGroupRing_apply_eq_one, zmod13_set_mem_iff]; change b z = 1 ↔ _
    rcases zmod13_exhaust z with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hb_all, zmod13_not_in_25811, zero_ne_one, or_self, or_true, true_or]
  have hc3 := congrArg (fun M ↦ M.coeff (Multiplicative.ofAdd 3)) hS.toGroupRing_sq_add_sq_eq
  rw [hS0_eq, hS1_eq] at hc3
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.coe_add,
    Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, coeff_nsmul_int, sq, toGroupRing_mul_apply_eq_sum,
    toGroupRing_apply, MonoidAlgebra.zpowHom_two_toGroupRing_apply,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc3
  exact zmod13_c3_ne hc3

/-- Unconditional nonexistence of excess-one Moore pairs at `n = 3` (`3^2 + 3 + 1 = 13`),
proved by unit rescaling in `ZMod 13` to normalize `T₀ = {0, 1, 12}` and force
`T₁ = {2, 5, 8, 11}`. -/
theorem not_isExcessOneMoorePair_three {H : Type*} [CommGroup H] [Fintype H]
    (T₀ T₁ : Finset H) : ¬ IsExcessOneMoorePair 3 T₀ T₁ := by
  intro h
  have hp13 : Fact (Nat.Prime 13) := ⟨prime_13⟩
  have hcardH : Nat.card H = 13 := by rw [Nat.card_eq_fintype_card, h.card_group]; norm_num
  have hcardZ : Nat.card (Multiplicative (ZMod 13)) = 13 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let eH : H ≃* Multiplicative (ZMod 13) := mulEquivOfPrimeCardEq hcardH hcardZ
  have hA : IsExcessOneMoorePair 3 (T₀.map eH.toEmbedding) (T₁.map eH.toEmbedding) := by
    classical exact (isExcessOneMoorePair_map_iff eH).mpr h
  exact not_isExcessOneMoorePair_three_zmod13 _ _ hA

/-- Unconditional nonexistence of excess-one radius-`2` Moore Cayley sets at `n = 3`. -/
theorem not_isRadiusTwoExcessOneMooreSet_three {G : Type*} [CommGroup G] [Fintype G]
    {f : G} {T : Finset G} : ¬ T.IsRadiusTwoExcessOneMooreSet 3 f :=
  not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair
    not_isExcessOneMoorePair_three

end QuotientAndSmallNonexistence

section PositiveWitnesses

private lemma zmod_monoidAlgebra_eq_iff {m : ℕ}
    (A B : MonoidAlgebra ℤ (Multiplicative (ZMod m))) :
    A = B ↔ ∀ x : ZMod m, A.coeff (Multiplicative.ofAdd x) = B.coeff (Multiplicative.ofAdd x) :=
  ⟨fun h x ↦ congrArg (fun M ↦ M.coeff (Multiplicative.ofAdd x)) h, fun h ↦
    MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ h (Multiplicative.toAdd g))⟩

private lemma isInvClosed_zmod_iff {m : ℕ}
    (D : Finset (Multiplicative (ZMod m))) : D.IsInvClosed ↔ ∀ x ∈ D, x⁻¹ ∈ D := by rfl

private lemma isExcessOneMoorePair_zmod_decide {m n : ℕ} [NeZero m]
    (T₀ T₁ : Finset (Multiplicative (ZMod m)))
    (hcard : Fintype.card (Multiplicative (ZMod m)) = n ^ 2 + n + 1)
    (h1 : (1 : Multiplicative (ZMod m)) ∈ T₀)
    (hinv0 : ∀ x ∈ T₀, x⁻¹ ∈ T₀) (hinv1 : ∀ x ∈ T₁, x⁻¹ ∈ T₁)
    (hsz : #T₀ + #T₁ = 2 * n + 1)
    (hmul : ∀ x : ZMod m,
      (∑ a ∈ T₀, if a⁻¹ * Multiplicative.ofAdd x ∈ T₁ then (1 : ℤ) else 0) =
        (if Multiplicative.ofAdd x ∈ (univ : Finset _) then 1 else 0) -
          if 1 = Multiplicative.ofAdd x then 1 else 0)
    (hsq : ∀ x : ZMod m,
      (∑ a ∈ T₀, if a⁻¹ * Multiplicative.ofAdd x ∈ T₀ then (1 : ℤ) else 0) +
          (∑ a ∈ T₁, if a⁻¹ * Multiplicative.ofAdd x ∈ T₁ then (1 : ℤ) else 0) =
        (((2 : ℕ) : ℤ) * (if Multiplicative.ofAdd x ∈ (univ : Finset _) then 1 else 0) -
            ∑ a ∈ T₀, if a * a = Multiplicative.ofAdd x then 1 else 0) -
          (∑ a ∈ T₁, if a * a = Multiplicative.ofAdd x then 1 else 0) +
          ((2 * n : ℕ) : ℤ) * if 1 = Multiplicative.ofAdd x then 1 else 0) :
    IsExcessOneMoorePair n T₀ T₁ := by
  rw [isExcessOneMoorePair_iff, zmod_monoidAlgebra_eq_iff, zmod_monoidAlgebra_eq_iff,
    isInvClosed_zmod_iff, isInvClosed_zmod_iff]
  refine ⟨hcard, h1, hinv0, hinv1, hsz, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [toGroupRing_mul_apply_eq_sum, MonoidAlgebra.coeff_sub, Finsupp.coe_sub,
      Pi.sub_apply, toGroupRing_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] using hmul x
  · simpa only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, coeff_nsmul_int, sq,
      toGroupRing_mul_apply_eq_sum, toGroupRing_apply,
      MonoidAlgebra.zpowHom_two_toGroupRing_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] using hsq x

private lemma isRadiusTwoExcessOneMooreSet_zmod_decide {m n : ℕ} [NeZero m]
    (f : Multiplicative (ZMod m)) (T : Finset (Multiplicative (ZMod m)))
    (hcard : Fintype.card (Multiplicative (ZMod m)) = 2 * (n ^ 2 + n + 1))
    (hord : orderOf f = 2) (h1 : (1 : Multiplicative (ZMod m)) ∈ T)
    (hinv : ∀ x ∈ T, x⁻¹ ∈ T) (hsz : #T = 2 * n + 1)
    (hsq : ∀ x : ZMod m,
      (∑ a ∈ T, if a⁻¹ * Multiplicative.ofAdd x ∈ T then (1 : ℤ) else 0) =
        ((2 : ℕ) : ℤ) * ((if Multiplicative.ofAdd x ∈ (univ : Finset _) then 1 else 0) -
            if f = Multiplicative.ofAdd x then 1 else 0) -
          (∑ a ∈ T, if a * a = Multiplicative.ofAdd x then 1 else 0) +
          ((2 * n : ℕ) : ℤ) * if 1 = Multiplicative.ofAdd x then 1 else 0) :
    T.IsRadiusTwoExcessOneMooreSet n f := by
  rw [isRadiusTwoExcessOneMooreSet_iff, zmod_monoidAlgebra_eq_iff, isInvClosed_zmod_iff]
  refine ⟨hcard, hord, h1, hinv, hsz, fun x ↦ ?_⟩
  simpa only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.coe_add,
    Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, coeff_nsmul_int, sq,
    toGroupRing_mul_apply_eq_sum, toGroupRing_apply,
    MonoidAlgebra.zpowHom_two_toGroupRing_apply,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] using hsq x

/-- Concrete excess-one Moore pair `({0}, {1, 2})` at `n = 1` in `Multiplicative (ZMod 3)`. -/
theorem isExcessOneMoorePair_one_zmod_three :
    IsExcessOneMoorePair 1
      ({Multiplicative.ofAdd (0 : ZMod 3)} : Finset (Multiplicative (ZMod 3)))
      ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} : Finset (Multiplicative (ZMod 3))) :=
  isExcessOneMoorePair_zmod_decide _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete excess-one radius-`2` Moore Cayley set `{0, 1, 5}` at `n = 1` in
`Multiplicative (ZMod 6)` (realizing the `6`-cycle). -/
theorem isRadiusTwoExcessOneMooreSet_one_zmod_six :
    ({Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd 1, Multiplicative.ofAdd 5} :
      Finset (Multiplicative (ZMod 6))).IsRadiusTwoExcessOneMooreSet 1
      (Multiplicative.ofAdd 3) :=
  isRadiusTwoExcessOneMooreSet_zmod_decide _ _ (by decide)
    (orderOf_eq_prime (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)

/-- Concrete excess-one Moore pair `({0, 1, 6}, {2, 5})` at `n = 2` in
`Multiplicative (ZMod 7)`. -/
theorem isExcessOneMoorePair_two_zmod_seven :
    IsExcessOneMoorePair 2
      ({Multiplicative.ofAdd (0 : ZMod 7), Multiplicative.ofAdd 1, Multiplicative.ofAdd 6} :
        Finset (Multiplicative (ZMod 7)))
      ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 5} : Finset (Multiplicative (ZMod 7))) :=
  isExcessOneMoorePair_zmod_decide _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete excess-one radius-`2` Moore Cayley set `{0, 2, 12, 3, 11}` at `n = 2` in
`Multiplicative (ZMod 14)` (the degree-`4` circulant graph of order `14`). -/
theorem isRadiusTwoExcessOneMooreSet_two_zmod_fourteen :
    ({Multiplicative.ofAdd (0 : ZMod 14), Multiplicative.ofAdd 2, Multiplicative.ofAdd 12,
        Multiplicative.ofAdd 3, Multiplicative.ofAdd 11} :
      Finset (Multiplicative (ZMod 14))).IsRadiusTwoExcessOneMooreSet 2
      (Multiplicative.ofAdd 7) :=
  isRadiusTwoExcessOneMooreSet_zmod_decide _ _ (by decide)
    (orderOf_eq_prime (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)

end PositiveWitnesses

end Finset
