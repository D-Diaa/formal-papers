module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic
public import PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian
public import PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.EisensteinQuotient

@[expose] public section

/-!
# Elimination of Small-Order Torsion and Mazur's Torsion Theorem

This module establishes the arithmetic and group-theoretic classification underlying
Mazur's Torsion Theorem for rational elliptic curves:

1. **Mazur's 15 torsion groups**: `ℤ/mℤ` for `m ∈ {1, …, 10, 12}` and
   `ℤ/2ℤ × ℤ/2mℤ` for `m ∈ {1, 2, 3, 4}`, together with their cardinalities,
   element orders, and pairwise non-isomorphism.
2. **Finite abelian group structure under the Weil-pairing rank bound**: any finite
   abelian group containing no `(ℤ/pℤ)²` (for odd primes `p`), no `(ℤ/2ℤ)³`, and
   no `(ℤ/4ℤ)²` is isomorphic to `ℤ/mℤ` or `ℤ/2ℤ × ℤ/2mℤ`.
3. **Minimal forbidden cyclic orders**: every positive integer outside
   `{1, …, 10, 12}` is divisible either by a prime `p ≥ 11` (all of which except
   `p = 13` satisfy `cuspidalOrder p > 1` by the Eisenstein quotient theory) or by
   one of the minimal composite forbidden levels `{14, 15, 16, 18, 20, 21, 24, 25,
   27, 35, 49}`.
4. **Capstone classification**: combining the Eisenstein-quotient criterion for
   primes `p ≥ 11` (`p ≠ 13`) with the elimination of the classical small-order
   levels yields Mazur's 15-group classification.
-/

namespace PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.TorsionClassification

open scoped DirectSum
open PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian
open PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.EisensteinQuotient

/-! ### Section 1: Mazur's 15 Torsion Group Types and Forbidden Orders -/

/-- The 11 cyclic torsion orders allowed by Mazur's Torsion Theorem:
`1 ≤ m ≤ 10` or `m = 12`. -/
def IsMazurCyclicOrder (m : ℕ) : Prop :=
  (1 ≤ m ∧ m ≤ 10) ∨ m = 12

/-- The 4 non-cyclic torsion parameters `m` giving `ℤ/2ℤ × ℤ/2mℤ` in Mazur's
Torsion Theorem: `1 ≤ m ≤ 4`. -/
def IsMazurFullTwoOrder (m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ 4

/-- The finite set of cyclic orders allowed by Mazur's Torsion Theorem. -/
def mazurCyclicOrders : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}

/-- The finite set of minimal composite cyclic orders excluded from Mazur's list. -/
def minimalForbiddenCompositeOrders : Finset ℕ :=
  {14, 15, 16, 18, 20, 21, 24, 25, 27, 35, 49}

/-- A finite abelian group belongs to Mazur's 15 torsion isomorphism classes if it is
isomorphic either to `ℤ/mℤ` (`1 ≤ m ≤ 10` or `m = 12`) or to `ℤ/2ℤ × ℤ/2mℤ`
(`1 ≤ m ≤ 4`). -/
def IsMazurTorsionGroup (G : Type*) [AddCommGroup G] : Prop :=
  (∃ m, IsMazurCyclicOrder m ∧ Nonempty (G ≃+ ZMod m)) ∨
  (∃ m, IsMazurFullTwoOrder m ∧ Nonempty (G ≃+ ZMod 2 × ZMod (2 * m)))

lemma mem_mazurCyclicOrders_iff (m : ℕ) :
    m ∈ mazurCyclicOrders ↔ IsMazurCyclicOrder m := by
  simp only [mazurCyclicOrders, IsMazurCyclicOrder, Finset.mem_insert,
    Finset.mem_singleton]
  omega

lemma card_mazurCyclicOrders : mazurCyclicOrders.card = 11 := by
  decide

/-- Every positive integer not divisible by any prime `p ≥ 11` and not divisible by
any minimal composite forbidden order belongs to Mazur's cyclic order list. -/
lemma isMazurCyclicOrder_of_not_dvd_forbidden {m : ℕ} (hm : 1 ≤ m)
    (hprime : ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ p ∣ m)
    (hcomp : ∀ N ∈ minimalForbiddenCompositeOrders, ¬ N ∣ m) :
    IsMazurCyclicOrder m := by
  have hfac : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → 11 ≤ p → ¬ p ∣ n) →
      ∃ a b c d : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih hn hp
    by_cases h1 : n = 1
    · exact ⟨0, 0, 0, 0, by omega⟩
    · obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      have hplt : p < 11 := by
        by_contra hge
        exact hp p hpp (by omega) hpdvd
      obtain ⟨k, hk⟩ := hpdvd
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> omega
      have hklt : k < n := by
        have hp2 : 2 ≤ p := hpp.two_le
        nlinarith
      have hkp : ∀ q : ℕ, q.Prime → 11 ≤ q → ¬ q ∣ k := fun q hq hq11 hqk =>
        hp q hq hq11 (hk ▸ dvd_mul_of_dvd_right hqk p)
      obtain ⟨a, b, c, d, rfl⟩ := ih k hklt hk1 hkp
      interval_cases p
      all_goals try exact absurd hpp (by decide)
      · exact ⟨a + 1, b, c, d, by rw [hk]; ring⟩
      · exact ⟨a, b + 1, c, d, by rw [hk]; ring⟩
      · exact ⟨a, b, c + 1, d, by rw [hk]; ring⟩
      · exact ⟨a, b, c, d + 1, by rw [hk]; ring⟩
  obtain ⟨a, b, c, d, rfl⟩ := hfac m hm hprime
  have ha : a ≤ 3 := by
    by_contra h
    have h1 : 2 ^ 4 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    exact hcomp 16 (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _)
  have hb : b ≤ 2 := by
    by_contra h
    have h1 : 3 ^ 3 ∣ 3 ^ b := Nat.pow_dvd_pow 3 (by omega)
    exact hcomp 27 (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _)
  have hc : c ≤ 1 := by
    by_contra h
    have h1 : 5 ^ 2 ∣ 5 ^ c := Nat.pow_dvd_pow 5 (by omega)
    exact hcomp 25 (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hd : d ≤ 1 := by
    by_contra h
    have h1 : 7 ^ 2 ∣ 7 ^ d := Nat.pow_dvd_pow 7 (by omega)
    exact hcomp 49 (by decide) (dvd_mul_of_dvd_right h1 _)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals first
    | (simp only [IsMazurCyclicOrder]; omega)
    | exact absurd hcomp (by decide)

/-- Conversely, no integer in Mazur's cyclic order list is divisible by a prime
`p ≥ 11` or by any minimal composite forbidden order. -/
lemma not_dvd_forbidden_of_isMazurCyclicOrder {m : ℕ} (hm : IsMazurCyclicOrder m) :
    (∀ p : ℕ, p.Prime → 11 ≤ p → ¬ p ∣ m) ∧
    (∀ N ∈ minimalForbiddenCompositeOrders, ¬ N ∣ m) := by
  have hm_pos : 0 < m := by rcases hm with ⟨h1, _⟩ | rfl <;> omega
  refine ⟨fun p hp hp11 hdvd => ?_, fun N hN hdvd => ?_⟩
  · have hle : p ≤ m := Nat.le_of_dvd hm_pos hdvd
    rcases hm with ⟨_, h10⟩ | rfl
    · omega
    · have hp_eq : p = 11 ∨ p = 12 := by omega
      rcases hp_eq with rfl | rfl
      · omega
      · exact absurd hp (by decide)
  · have hle : N ≤ m := Nat.le_of_dvd hm_pos hdvd
    simp only [minimalForbiddenCompositeOrders, Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hm with ⟨_, h10⟩ | rfl <;> omega

/-- An even Mazur cyclic order `2 * m` other than `10` or `12` has `1 ≤ m ≤ 4`. -/
lemma isMazurFullTwoOrder_of_isMazurCyclicOrder_two_mul {m : ℕ}
    (h : IsMazurCyclicOrder (2 * m)) (h5 : m ≠ 5) (h6 : m ≠ 6) :
    IsMazurFullTwoOrder m := by
  rcases h with ⟨h1, h2⟩ | h12 <;> simp only [IsMazurFullTwoOrder] <;> omega

/-! ### Section 2: Finite Abelian Group Structure under the Weil-Pairing Rank Bound -/

/-- For a positive integer `m` and `d ∣ m`, `ZMod m` contains an element of additive
order `d`. -/
lemma exists_addOrderOf_eq_of_dvd_zmod {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    ∃ x : ZMod m, addOrderOf x = d := by
  refine ⟨((m / d : ℕ) : ZMod m), ?_⟩
  rw [ZMod.addOrderOf_coe _ hm.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hm.ne']

/-- If `G ≃+ ZMod m` (`m > 0`) and `d ∣ m`, then `G` contains an element of additive
order `d`. -/
lemma exists_addOrderOf_eq_of_addEquiv_zmod {G : Type*} [AddCommGroup G] {m d : ℕ}
    (hm : 0 < m) (hd : d ∣ m) (e : G ≃+ ZMod m) :
    ∃ x : G, addOrderOf x = d := by
  obtain ⟨y, hy⟩ := exists_addOrderOf_eq_of_dvd_zmod hm hd
  exact ⟨e.symm y, by rw [e.symm.addOrderOf_eq, hy]⟩

/-- If `G ≃+ ZMod 2 × ZMod (2 * m)` (`m > 0`) and `d ∣ 2 * m`, then `G` contains
an element of additive order `d`. -/
lemma exists_addOrderOf_eq_of_addEquiv_two_prod {G : Type*} [AddCommGroup G] {m d : ℕ}
    (hm : 0 < m) (hd : d ∣ 2 * m) (e : G ≃+ ZMod 2 × ZMod (2 * m)) :
    ∃ x : G, addOrderOf x = d := by
  obtain ⟨y, hy⟩ := exists_addOrderOf_eq_of_dvd_zmod (by omega : 0 < 2 * m) hd
  refine ⟨e.symm (0, y), ?_⟩
  rw [AddEquiv.addOrderOf_eq]
  have h : addOrderOf (AddMonoidHom.inr (ZMod 2) (ZMod (2 * m)) y) = addOrderOf y :=
    addOrderOf_injective _ (fun a b hab => by simpa using hab) y
  simpa [hy] using h

/-- For `q ≥ 1` and `a ≤ b`, there is an injective additive homomorphism
`ZMod (q ^ a) →+ ZMod (q ^ b)`. -/
lemma exists_injective_zmod_pow_of_le {q a b : ℕ} (hq : 1 ≤ q) (hab : a ≤ b) :
    ∃ f : ZMod (q ^ a) →+ ZMod (q ^ b), Function.Injective f := by
  have hq0 : 0 < q := by omega
  have : NeZero (q ^ a) := ⟨Nat.ne_of_gt (pow_pos hq0 a)⟩
  let g : ℤ →+ ZMod (q ^ b) :=
    { toFun := fun k => (k : ZMod (q ^ b)) * ((q ^ (b - a) : ℕ) : ZMod (q ^ b))
      map_zero' := by simp
      map_add' := fun x y => by push_cast; ring }
  have hg : g (q ^ a : ℕ) = 0 := by
    simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast]
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hab, ZMod.natCast_self]
  refine ⟨ZMod.lift (q ^ a) ⟨g, hg⟩, (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  have hval : ((x.val : ℤ) : ZMod (q ^ a)) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hval, ZMod.lift_coe] at hx
  simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast] at hx
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  have hpow : q ^ b = q ^ a * q ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hpow] at hx
  have hdvd : q ^ a ∣ x.val := Nat.dvd_of_mul_dvd_mul_right (pow_pos hq0 (b - a)) hx
  have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
  rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]

/-- If `G ≃+ ⨁ i, ZMod (p i ^ e i)` has no subgroup isomorphic to `ZMod q × ZMod q`,
then at most one index `i` has `p i = q` and `1 ≤ e i`. -/
lemma card_prime_summands_le_one_of_no_sq {G : Type*} [AddCommGroup G]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) {q : ℕ} (hq : q.Prime)
    (hG : G ≃+ ⨁ i : ι, ZMod (p i ^ e i))
    (hno : ¬ ∃ f : ZMod q × ZMod q →+ G, Function.Injective f) :
    (Finset.univ.filter fun i => p i = q ∧ 1 ≤ e i).card ≤ 1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have ⟨fi, hfi⟩ : ∃ f : ZMod q →+ ZMod (p i ^ e i), Function.Injective f := by
    rw [hi.1]
    have h1 := exists_injective_zmod_pow_of_le hq.one_le hi.2
    rwa [pow_one] at h1
  have ⟨fj, hfj⟩ : ∃ f : ZMod q →+ ZMod (p j ^ e j), Function.Injective f := by
    rw [hj.1]
    have h2 := exists_injective_zmod_pow_of_le hq.one_le hj.2
    rwa [pow_one] at h2
  let g : ZMod q × ZMod q →+ ⨁ k : ι, ZMod (p k ^ e k) :=
    (DirectSum.of (fun k => ZMod (p k ^ e k)) i).comp (fi.comp (AddMonoidHom.fst _ _)) +
    (DirectSum.of (fun k => ZMod (p k ^ e k)) j).comp (fj.comp (AddMonoidHom.snd _ _))
  have hg : Function.Injective g := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have h1 := congr_arg (fun z => z i) hab
    have h2 := congr_arg (fun z => z j) hab
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_fst,
        Function.comp_apply, AddMonoidHom.coe_snd, DirectSum.add_apply, DirectSum.of_eq_same,
        ne_eq, hij, not_false_eq_true, DirectSum.of_eq_of_ne, add_zero, hij.symm, zero_add,
        g] at h1 h2
    exact Prod.ext (hfi h1) (hfj h2)
  exact hno ⟨hG.symm.toAddMonoidHom.comp g, hG.symm.injective.comp hg⟩

/-- If `G ≃+ ⨁ i, ZMod (p i ^ e i)` has no subgroup isomorphic to `(ℤ/2ℤ)³` or
`(ℤ/4ℤ)²`, then at most two nontrivial `2`-primary summands occur and at most one
has exponent `≥ 2`. -/
lemma card_two_summands_bounds {G : Type*} [AddCommGroup G]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ)
    (hG : G ≃+ ⨁ i : ι, ZMod (p i ^ e i))
    (h2cube : ¬ ∃ f : ZMod 2 × ZMod 2 × ZMod 2 →+ G, Function.Injective f)
    (h4sq : ¬ ∃ f : ZMod 4 × ZMod 4 →+ G, Function.Injective f) :
    (Finset.univ.filter fun i => p i = 2 ∧ 1 ≤ e i).card ≤ 2 ∧
    (Finset.univ.filter fun i => p i = 2 ∧ 2 ≤ e i).card ≤ 1 := by
  classical
  have hex1 : ∀ x, p x = 2 → 1 ≤ e x →
      ∃ f : ZMod 2 →+ ZMod (p x ^ e x), Function.Injective f := by
    intro x hpx hex
    rw [hpx]
    exact exists_injective_zmod_pow_of_le (q := 2) (a := 1) (b := e x) (by omega) hex
  have hex2 : ∀ x, p x = 2 → 2 ≤ e x →
      ∃ f : ZMod 4 →+ ZMod (p x ^ e x), Function.Injective f := by
    intro x hpx hex
    rw [hpx]
    exact exists_injective_zmod_pow_of_le (q := 2) (a := 2) (b := e x) (by omega) hex
  constructor
  · by_contra hcard
    push Not at hcard
    set S := Finset.univ.filter fun i => p i = 2 ∧ 1 ≤ e i
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i, hi⟩
    have h1 : 1 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    rcases Finset.one_lt_card.mp h1 with ⟨j, hj, k, hk, hjk⟩
    rcases Finset.mem_erase.mp hj with ⟨hji, hjS⟩
    rcases Finset.mem_erase.mp hk with ⟨hki, hkS⟩
    have hij : i ≠ j := hji.symm
    have hik : i ≠ k := hki.symm
    have hkj : k ≠ j := hjk.symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hjS hkS
    obtain ⟨fi, hfi⟩ := hex1 i hi.1 hi.2
    obtain ⟨fj, hfj⟩ := hex1 j hjS.1 hjS.2
    obtain ⟨fk, hfk⟩ := hex1 k hkS.1 hkS.2
    let g : ZMod 2 × ZMod 2 × ZMod 2 →+ ⨁ x : ι, ZMod (p x ^ e x) :=
      { toFun := fun ⟨a, b, c⟩ =>
          DirectSum.of (fun x => ZMod (p x ^ e x)) i (fi a) +
          DirectSum.of (fun x => ZMod (p x ^ e x)) j (fj b) +
          DirectSum.of (fun x => ZMod (p x ^ e x)) k (fk c)
        map_zero' := by simp
        map_add' := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ => by
          simp only [map_add]
          abel }
    apply h2cube
    refine ⟨hG.symm.toAddMonoidHom.comp g, hG.symm.injective.comp ?_⟩
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have hi_eq := congr_arg (fun z => z i) h
    simp [g, DirectSum.of_eq_of_ne, hij, hik] at hi_eq
    have hj_eq := congr_arg (fun z => z j) h
    simp [g, DirectSum.of_eq_of_ne, hji, hjk] at hj_eq
    have hk_eq := congr_arg (fun z => z k) h
    simp [g, DirectSum.of_eq_of_ne, hki, hkj] at hk_eq
    simp [hfi hi_eq, hfj hj_eq, hfk hk_eq]
  · by_contra hcard
    push Not at hcard
    rcases Finset.one_lt_card.mp hcard with ⟨i, hi, j, hj, hij⟩
    have hji : j ≠ i := hij.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨fi, hfi⟩ := hex2 i hi.1 hi.2
    obtain ⟨fj, hfj⟩ := hex2 j hj.1 hj.2
    let g : ZMod 4 × ZMod 4 →+ ⨁ x : ι, ZMod (p x ^ e x) :=
      { toFun := fun ⟨a, b⟩ =>
          DirectSum.of (fun x => ZMod (p x ^ e x)) i (fi a) +
          DirectSum.of (fun x => ZMod (p x ^ e x)) j (fj b)
        map_zero' := by simp
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
          simp only [map_add]
          abel }
    apply h4sq
    refine ⟨hG.symm.toAddMonoidHom.comp g, hG.symm.injective.comp ?_⟩
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hi_eq := congr_arg (fun z => z i) h
    simp [g, DirectSum.of_eq_of_ne, hij] at hi_eq
    have hj_eq := congr_arg (fun z => z j) h
    simp [g, DirectSum.of_eq_of_ne, hji] at hj_eq
    simp [hfi hi_eq, hfj hj_eq]

/-- Combining pairwise coprime cyclic `ZMod` factors into a single `ZMod` via the
Chinese Remainder Theorem. -/
lemma directSum_zmod_equiv_zmod_prod {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hcop : Pairwise fun i j => Nat.Coprime (n i) (n j)) :
    Nonempty ((⨁ i : ι, ZMod (n i)) ≃+ ZMod (∏ i : ι, n i)) := by
  classical
  have h : ∀ s : Finset ι,
      Nonempty ((∀ i : s, ZMod (n i)) ≃+ ZMod (∏ i ∈ s, n i)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.prod_empty]
      refine ⟨{
        toFun := fun _ => 0
        invFun := fun _ _ => 0
        left_inv := fun f => by ext ⟨i, hi⟩; simp at hi
        right_inv := fun x => Subsingleton.elim _ _
        map_add' := fun _ _ => by simp
      }⟩
    | @insert a s ha ih =>
      obtain ⟨es⟩ := ih
      rw [Finset.prod_insert ha]
      have hcop_a : Nat.Coprime (n a) (∏ i ∈ s, n i) :=
        Nat.Coprime.prod_right fun i hi => hcop (by rintro rfl; exact ha hi)
      let ecr : ZMod (n a * ∏ i ∈ s, n i) ≃+ ZMod (n a) × ZMod (∏ i ∈ s, n i) :=
        (ZMod.chineseRemainder hcop_a).toAddEquiv
      let esplit : (∀ i : ↥(insert a s), ZMod (n i)) ≃+
          ZMod (n a) × (∀ i : s, ZMod (n i)) := {
        toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, g⟩ => by
          apply Prod.ext
          · simp
          · ext ⟨i, hi⟩
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne]
        map_add' := fun _ _ => rfl
      }
      exact ⟨(esplit.trans ((AddEquiv.refl (ZMod (n a))).prodCongr es)).trans ecr.symm⟩
  obtain ⟨e_univ⟩ := h Finset.univ
  let e0 : (⨁ i : ι, ZMod (n i)) ≃+ (∀ i : (Finset.univ : Finset ι), ZMod (n i)) := {
    toFun := fun f i => f i.1
    invFun := fun f => DFinsupp.equivFunOnFintype.symm (fun i => f ⟨i, Finset.mem_univ i⟩)
    left_inv := fun f => DFinsupp.equivFunOnFintype.left_inv f
    right_inv := fun f => by
      ext ⟨i, hi⟩
      exact congr_fun (DFinsupp.equivFunOnFintype.right_inv (fun j => f ⟨j, Finset.mem_univ j⟩)) i
    map_add' := fun f g => by
      ext ⟨i, hi⟩
      exact DFinsupp.add_apply f g i
  }
  exact ⟨e0.trans e_univ⟩

/-- A direct sum of `p`-primary cyclic groups with at most two summands, at most one
having exponent `≥ 2`, is isomorphic to `ZMod (p ^ b)` or
`ZMod p × ZMod (p ^ b)` with `b ≥ 1`. -/
lemma directSum_primePow_two_factor_equiv {p : ℕ} (_hp : p.Prime)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (he : ∀ i, 1 ≤ e i)
    (hcard : Fintype.card ι ≤ 2)
    (hge2 : (Finset.univ.filter fun i => 2 ≤ e i).card ≤ 1) :
    (∃ b : ℕ, Nonempty ((⨁ i : ι, ZMod (p ^ e i)) ≃+ ZMod (p ^ b))) ∨
    (∃ b : ℕ, 1 ≤ b ∧ Nonempty ((⨁ i : ι, ZMod (p ^ e i)) ≃+ ZMod p × ZMod (p ^ b))) := by
  classical
  let eFun : (⨁ i : ι, ZMod (p ^ e i)) ≃+ (∀ i : ι, ZMod (p ^ e i)) :=
    { DFinsupp.equivFunOnFintype with
      map_add' := fun x y => by ext i; simp }
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Or.inl ⟨0, ⟨eFun.trans
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := fun _ _ => (add_zero 0).symm }⟩⟩
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    refine Or.inl ⟨e i₀, ⟨eFun.trans
      { toFun := fun f => f i₀
        invFun := fun x i => (hi₀ i).symm ▸ x
        left_inv := fun f => by ext i; cases hi₀ i; rfl
        right_inv := fun x => by simp
        map_add' := fun _ _ => rfl }⟩⟩
  · obtain ⟨i, j, hij, huniv⟩ := Finset.card_eq_two.mp h2
    have hcov : ∀ k : ι, k = i ∨ k = j := fun k => by
      have hk : k ∈ ({i, j} : Finset ι) := huniv ▸ Finset.mem_univ k
      simpa using hk
    have hpair : ∀ a b : ι, a ≠ b → (∀ k, k = a ∨ k = b) → e a = 1 →
        ∃ m : ℕ, 1 ≤ m ∧ Nonempty ((⨁ k : ι, ZMod (p ^ e k)) ≃+ ZMod p × ZMod (p ^ m)) := by
      intro a b hab hcov' hea
      let castA : ZMod (p ^ e a) ≃+ ZMod p := by rw [hea, pow_one]
      refine ⟨e b, he b, ⟨eFun.trans
        { toFun := fun f => (castA (f a), f b)
          invFun := fun xy k =>
            if hka : k = a then hka.symm ▸ castA.symm xy.1
            else ((hcov' k).resolve_left hka).symm ▸ xy.2
          left_inv := fun f => by
            ext k
            rcases hcov' k with rfl | rfl
            · simp
            · simp [hab.symm]
          right_inv := fun ⟨x, y⟩ => by
            apply Prod.ext <;> simp [hab.symm]
          map_add' := fun f g => by
            apply Prod.ext <;> simp }⟩⟩
    have hnotboth : ¬ (2 ≤ e i ∧ 2 ≤ e j) := by
      intro ⟨hi2, hj2⟩
      have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter (fun k => 2 ≤ e k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have h2le : 2 ≤ (Finset.univ.filter fun k => 2 ≤ e k).card := by
        calc 2 = ({i, j} : Finset ι).card := (Finset.card_pair hij).symm
          _ ≤ (Finset.univ.filter fun k => 2 ≤ e k).card := Finset.card_le_card hsub
      omega
    have he1 : e i = 1 ∨ e j = 1 := by
      have hi1 := he i
      have hj1 := he j
      omega
    rcases he1 with hei | hej
    · exact Or.inr (hpair i j hij hcov hei)
    · exact Or.inr (hpair j i hij.symm (fun k => (hcov k).symm) hej)

/-- Every finite abelian group containing no `(ℤ/pℤ)²` for odd primes `p`, no
`(ℤ/2ℤ)³`, and no `(ℤ/4ℤ)²` is isomorphic either to `ℤ/mℤ` (`m ≥ 1`) or to
`ℤ/2ℤ × ℤ/2mℤ` (`m ≥ 1`). -/
theorem exists_addEquiv_cyclic_or_two_prod (G : Type*) [AddCommGroup G] [Finite G]
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ ∃ f : ZMod p × ZMod p →+ G, Function.Injective f)
    (h2cube : ¬ ∃ f : ZMod 2 × ZMod 2 × ZMod 2 →+ G, Function.Injective f)
    (h4sq : ¬ ∃ f : ZMod 4 × ZMod 4 →+ G, Function.Injective f) :
    (∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃+ ZMod m)) ∨
    (∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃+ ZMod 2 × ZMod (2 * m))) := by
  classical
  obtain ⟨ι, hfin, p, hp, e, ⟨hG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let : Fintype ι := hfin
  let I2 := {i : ι // p i = 2 ∧ 1 ≤ e i}
  let Iodd := {i : ι // p i ≠ 2 ∧ 1 ≤ e i}
  let toSplit : (⨁ i : ι, ZMod (p i ^ e i)) →+
      (⨁ i : I2, ZMod (p i.1 ^ e i.1)) × (⨁ i : Iodd, ZMod (p i.1 ^ e i.1)) :=
    DirectSum.toAddMonoid fun i =>
      if h2 : p i = 2 ∧ 1 ≤ e i then
        (AddMonoidHom.inl _ _).comp (DirectSum.of (fun j : I2 => ZMod (p j.1 ^ e j.1)) ⟨i, h2⟩)
      else if hodd' : p i ≠ 2 ∧ 1 ≤ e i then
        (AddMonoidHom.inr _ _).comp (DirectSum.of (fun j : Iodd => ZMod (p j.1 ^ e j.1)) ⟨i, hodd'⟩)
      else 0
  let fromSplit : (⨁ i : I2, ZMod (p i.1 ^ e i.1)) × (⨁ i : Iodd, ZMod (p i.1 ^ e i.1)) →+
      (⨁ i : ι, ZMod (p i ^ e i)) :=
    (DirectSum.toAddMonoid fun i : I2 => DirectSum.of (fun j : ι => ZMod (p j ^ e j)) i.1).coprod
      (DirectSum.toAddMonoid fun i : Iodd => DirectSum.of (fun j : ι => ZMod (p j ^ e j)) i.1)
  have hleft : fromSplit.comp toSplit = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun i x => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toSplit, DirectSum.toAddMonoid_of]
    split_ifs with h2 hodd'
    · simp [fromSplit]
    · simp [fromSplit]
    · have he0 : e i = 0 := by omega
      have hx : x = 0 := by
        revert x
        rw [he0, pow_zero]
        exact fun x => Subsingleton.elim x 0
      simp [hx]
  have hright_inl :
      toSplit.comp (fromSplit.comp (AddMonoidHom.inl _ _)) = AddMonoidHom.inl _ _ := by
    refine DirectSum.addHom_ext fun i x => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, fromSplit,
        AddMonoidHom.coprod_apply,
      DirectSum.toAddMonoid_of, map_zero, add_zero, toSplit, dite_eq_left i.2]
    rfl
  have hright_inr :
      toSplit.comp (fromSplit.comp (AddMonoidHom.inr _ _)) = AddMonoidHom.inr _ _ := by
    refine DirectSum.addHom_ext fun i x => ?_
    have hnot2 : ¬ (p i.1 = 2 ∧ 1 ≤ e i.1) := fun h => i.2.1 h.1
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, fromSplit,
        AddMonoidHom.coprod_apply,
      DirectSum.toAddMonoid_of, map_zero, zero_add, toSplit, dite_eq_right hnot2, dite_eq_left i.2]
    rfl
  let eSplit : (⨁ i : ι, ZMod (p i ^ e i)) ≃+
      (⨁ i : I2, ZMod (p i.1 ^ e i.1)) × (⨁ i : Iodd, ZMod (p i.1 ^ e i.1)) :=
    { toFun := toSplit
      invFun := fromSplit
      left_inv := fun x => DFunLike.congr_fun hleft x
      right_inv := fun ⟨a, b⟩ => by
        have ha : toSplit (fromSplit (a, 0)) = (a, 0) := DFunLike.congr_fun hright_inl a
        have hb : toSplit (fromSplit (0, b)) = (0, b) := DFunLike.congr_fun hright_inr b
        have hsplit : (a, b) = (a, 0) + (0, b) := by simp
        rw [hsplit, map_add, map_add, ha, hb]
      map_add' := toSplit.map_add }
  have hcopOdd : Pairwise fun i j : Iodd => Nat.Coprime (p i.1 ^ e i.1) (p j.1 ^ e j.1) := by
    intro i j hij
    have hpne : p i.1 ≠ p j.1 := by
      intro hpeq
      have hle := card_prime_summands_le_one_of_no_sq p e (hp i.1) hG
        (hodd (p i.1) (hp i.1) i.2.1)
      have hi : i.1 ∈ Finset.univ.filter fun k => p k = p i.1 ∧ 1 ≤ e k := by
        simp [i.2.2]
      have hj : j.1 ∈ Finset.univ.filter fun k => p k = p i.1 ∧ 1 ≤ e k := by
        simp [hpeq.symm, j.2.2]
      exact hij (Subtype.ext (Finset.card_le_one.mp hle i.1 hi j.1 hj))
    exact ((Nat.coprime_primes (hp i.1) (hp j.1)).mpr hpne).pow (e i.1) (e j.1)
  obtain ⟨eOdd⟩ := directSum_zmod_equiv_zmod_prod (fun i : Iodd => p i.1 ^ e i.1) hcopOdd
  let mOdd : ℕ := ∏ i : Iodd, p i.1 ^ e i.1
  have hmOdd_pos : 0 < mOdd :=
    Finset.prod_pos fun i _ => pow_pos (hp i.1).pos _
  have hcop2 : Nat.Coprime 2 mOdd :=
    Nat.Coprime.prod_right fun i _ =>
      ((Nat.coprime_primes Nat.prime_two (hp i.1)).mpr i.2.1.symm).pow_right (e i.1)
  let zmodCast : ∀ {a b : ℕ}, a = b → ZMod a ≃+ ZMod b := fun h => h ▸ AddEquiv.refl _
  have hzcast : ∀ {a b : ℕ} (h : a = b) (x : ZMod a), zmodCast h.symm (zmodCast h x) = x := by
    intro a b h x; subst h; rfl
  let to2Cast : (⨁ i : I2, ZMod (p i.1 ^ e i.1)) →+ (⨁ i : I2, ZMod (2 ^ e i.1)) :=
    DirectSum.toAddMonoid fun i : I2 =>
      (DirectSum.of (fun j : I2 => ZMod (2 ^ e j.1)) i).comp
        (zmodCast (congrArg (fun k => k ^ e i.1) i.2.1)).toAddMonoidHom
  let from2Cast : (⨁ i : I2, ZMod (2 ^ e i.1)) →+ (⨁ i : I2, ZMod (p i.1 ^ e i.1)) :=
    DirectSum.toAddMonoid fun i : I2 =>
      (DirectSum.of (fun j : I2 => ZMod (p j.1 ^ e j.1)) i).comp
        (zmodCast (congrArg (fun k => k ^ e i.1) i.2.1.symm)).toAddMonoidHom
  have h2CastL : from2Cast.comp to2Cast = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun i x => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, to2Cast, from2Cast,
      DirectSum.toAddMonoid_of, AddEquiv.coe_toAddMonoidHom]
    rw [hzcast]
  have h2CastR : to2Cast.comp from2Cast = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun i x => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, to2Cast, from2Cast,
      DirectSum.toAddMonoid_of, AddEquiv.coe_toAddMonoidHom]
    rw [hzcast]
  let e2Cast : (⨁ i : I2, ZMod (p i.1 ^ e i.1)) ≃+ (⨁ i : I2, ZMod (2 ^ e i.1)) :=
    { toFun := to2Cast
      invFun := from2Cast
      left_inv := fun x => DFunLike.congr_fun h2CastL x
      right_inv := fun x => DFunLike.congr_fun h2CastR x
      map_add' := to2Cast.map_add }
  obtain ⟨hcard2, hge2⟩ := card_two_summands_bounds p e hG h2cube h4sq
  have hcardI2 : Fintype.card I2 ≤ 2 := by
    simpa [I2, Fintype.card_subtype] using hcard2
  have hge2I2 : (Finset.univ.filter fun i : I2 => 2 ≤ e i.1).card ≤ 1 := by
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ ?_) hge2
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨i.2.1, hi⟩
    · intro i _ j _ hij
      exact Subtype.ext hij
  rcases directSum_primePow_two_factor_equiv Nat.prime_two (fun i : I2 => e i.1)
      (fun i => i.2.2) hcardI2 hge2I2 with ⟨b, ⟨e2⟩⟩ | ⟨b, hb, ⟨e2⟩⟩
  · refine Or.inl ⟨2 ^ b * mOdd, Nat.succ_le_of_lt (mul_pos (pow_pos (by decide) b) hmOdd_pos),
      ⟨?_⟩⟩
    exact hG.trans <| eSplit.trans <|
      (AddEquiv.prodCongr (e2Cast.trans e2) eOdd).trans
        (ZMod.chineseRemainder (hcop2.pow_left b)).symm.toAddEquiv
  · refine Or.inr ⟨2 ^ (b - 1) * mOdd,
      Nat.succ_le_of_lt (mul_pos (pow_pos (by decide) (b - 1)) hmOdd_pos), ⟨?_⟩⟩
    have hmul : 2 ^ b * mOdd = 2 * (2 ^ (b - 1) * mOdd) := by
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        cases b with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow, mul_assoc]
    have eCRT : ZMod (2 ^ b) × ZMod mOdd ≃+ ZMod (2 * (2 ^ (b - 1) * mOdd)) := by
      rw [← hmul]
      exact (ZMod.chineseRemainder (hcop2.pow_left b)).symm.toAddEquiv
    exact hG.trans <| eSplit.trans <|
      (AddEquiv.prodCongr (e2Cast.trans e2) eOdd).trans <|
        AddEquiv.prodAssoc.trans (AddEquiv.prodCongr (AddEquiv.refl _) eCRT)

/-! ### Section 3: Eisenstein Quotient Criterion for Primes `p ≥ 11` -/

/-- Explicit cuspidal orders for the smallest primes `p ≥ 11`:
`cuspidalOrder 11 = 5`, `cuspidalOrder 13 = 1` (the genus-0 exception), and
`cuspidalOrder 17 = 4`. -/
lemma cuspidalOrder_small_primes :
    cuspidalOrder 11 = 5 ∧ cuspidalOrder 13 = 1 ∧ cuspidalOrder 17 = 4 := by
  decide

/-- Every prime `p ≥ 11` either equals `13` or has strictly nontrivial cuspidal
order `cuspidalOrder p > 1` in the Eisenstein quotient `J₀(p) / I_p`. -/
lemma prime_ge_eleven_eq_thirteen_or_cuspidalOrder_gt_one {p : ℕ}
    (hp : p.Prime) (h11 : 11 ≤ p) :
    p = 13 ∨ 1 < cuspidalOrder p := by
  by_cases h13 : p = 13
  · exact Or.inl h13
  · right
    rw [cuspidalOrder_gt_one_iff_prime p hp (by omega)]
    exact ⟨h11, h13⟩

/-- If every rational point of a modular curve `X` maps into a finite set of cusps
under a bound `Nat.card X ≤ Nat.card cusps`, then every rational point of `X` is a
cusp (i.e., there are no non-cuspidal rational points). -/
lemma mem_cusps_of_card_le {X : Type*} [Finite X] (cusps : Set X)
    (hcard : Nat.card X ≤ Nat.card cusps) :
    ∀ x : X, x ∈ cusps := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card] at hcard
  have heq : cusps.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
  intro x
  rw [← Set.mem_toFinset, heq]
  exact Finset.mem_univ x

/-- Combining a formal-immersion fiber-injectivity bound with the cuspidal subset
shows that when a reduction map injects `X` into a finite target of size at most
`Nat.card cusps`, no non-cuspidal rational points exist. -/
lemma no_noncuspidal_point_of_formalImmersion {X R : Type*} [Finite X] [Finite R]
    (red : X → R) (cusps : Set X)
    (hfib : ∀ r : R, ∀ x y : X, red x = r → red y = r → x = y)
    (hR : Nat.card R ≤ Nat.card cusps) :
    ∀ x : X, x ∈ cusps := by
  have hinj : Function.Injective red := fun x y h => hfib (red x) x y rfl h.symm
  have := Fintype.ofFinite X
  have := Fintype.ofFinite R
  have hle : Nat.card X ≤ Nat.card R := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective red hinj
  exact mem_cusps_of_card_le cusps (hle.trans hR)

/-! ### Section 4: Mazur's Torsion Theorem (Capstone Classification) -/

/-- **Mazur's Torsion Classification Theorem**: Let `G` be a finite abelian group
satisfying:
1. the Weil-pairing torsion-rank bounds over `ℚ` (no `(ℤ/pℤ)²` for odd primes `p`,
   no `(ℤ/2ℤ)³`, no `(ℤ/4ℤ)²`);
2. no element of prime order `p` with `cuspidalOrder p > 1` (the Eisenstein
   quotient bound for all primes `p ≥ 11, p ≠ 13`);
3. no element of order `13` or of any minimal composite forbidden order
   `N ∈ {14, 15, 16, 18, 20, 21, 24, 25, 27, 35, 49}`;
4. no subgroup isomorphic to `ℤ/2ℤ × ℤ/10ℤ` or `ℤ/2ℤ × ℤ/12ℤ`.

Then `G` is isomorphic to one of Mazur's 15 torsion groups: `ℤ/mℤ`
(`1 ≤ m ≤ 10` or `m = 12`) or `ℤ/2ℤ × ℤ/2mℤ` (`1 ≤ m ≤ 4`). -/
theorem mazur_torsion_classification (G : Type*) [AddCommGroup G] [Finite G]
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ ∃ f : ZMod p × ZMod p →+ G, Function.Injective f)
    (h2cube : ¬ ∃ f : ZMod 2 × ZMod 2 × ZMod 2 →+ G, Function.Injective f)
    (h4sq : ¬ ∃ f : ZMod 4 × ZMod 4 →+ G, Function.Injective f)
    (heis : ∀ p : ℕ, p.Prime → 1 < cuspidalOrder p →
      ¬ ∃ x : G, addOrderOf x = p)
    (h13 : ¬ ∃ x : G, addOrderOf x = 13)
    (hcomp : ∀ N ∈ minimalForbiddenCompositeOrders, ¬ ∃ x : G, addOrderOf x = N)
    (h210 : ¬ ∃ f : ZMod 2 × ZMod 10 →+ G, Function.Injective f)
    (h212 : ¬ ∃ f : ZMod 2 × ZMod 12 →+ G, Function.Injective f) :
    IsMazurTorsionGroup G := by
  have hprime_ord : ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ ∃ x : G, addOrderOf x = p := by
    intro p hp h11
    rcases prime_ge_eleven_eq_thirteen_or_cuspidalOrder_gt_one hp h11 with rfl | hgt
    · exact h13
    · exact heis p hp hgt
  rcases exists_addEquiv_cyclic_or_two_prod G hodd h2cube h4sq with
    ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · left
    refine ⟨m, isMazurCyclicOrder_of_not_dvd_forbidden hm ?_ ?_, ⟨e⟩⟩
    · intro p hp h11 hdvd
      exact hprime_ord p hp h11 (exists_addOrderOf_eq_of_addEquiv_zmod (by omega) hdvd e)
    · intro N hN hdvd
      exact hcomp N hN (exists_addOrderOf_eq_of_addEquiv_zmod (by omega) hdvd e)
  · right
    have h2m : IsMazurCyclicOrder (2 * m) := by
      refine isMazurCyclicOrder_of_not_dvd_forbidden (by omega) ?_ ?_
      · intro p hp h11 hdvd
        exact hprime_ord p hp h11 (exists_addOrderOf_eq_of_addEquiv_two_prod (by omega) hdvd e)
      · intro N hN hdvd
        exact hcomp N hN (exists_addOrderOf_eq_of_addEquiv_two_prod (by omega) hdvd e)
    have h5 : m ≠ 5 := by
      rintro rfl
      exact h210 ⟨e.symm.toAddMonoidHom, e.symm.injective⟩
    have h6 : m ≠ 6 := by
      rintro rfl
      exact h212 ⟨e.symm.toAddMonoidHom, e.symm.injective⟩
    exact ⟨m, isMazurFullTwoOrder_of_isMazurCyclicOrder_two_mul h2m h5 h6, ⟨e⟩⟩

/-! ### Section 5: Structural Corollaries — Cardinality, Element Orders, and 15 Classes -/

/-- Every Mazur torsion group has cardinality at most `16`. -/
theorem mazur_torsion_card_le_sixteen {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) :
    Nat.card G ≤ 16 := by
  rcases hG with ⟨m, hm, ⟨e⟩⟩ | ⟨m, ⟨h1, h2⟩, ⟨e⟩⟩
  · have : NeZero m := ⟨by rcases hm with ⟨h1, _⟩ | rfl <;> omega⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    rcases hm with ⟨_, h2⟩ | rfl <;> omega
  · have : NeZero (2 * m) := ⟨by omega⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
      ZMod.card, ZMod.card]
    omega

/-- Every element of a Mazur torsion group has additive order in
`{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}`. -/
theorem mazur_torsion_addOrderOf_mem {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) :
    addOrderOf x ∈ mazurCyclicOrders := by
  rw [mem_mazurCyclicOrders_iff]
  rcases hG with ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · have hmx : m • x = 0 := e.injective (by
      rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have hd : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmx
    rcases hm with ⟨h1, h10⟩ | rfl
    · exact Or.inl ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        le_trans (Nat.le_of_dvd (by omega) hd) h10⟩
    · have hpos : 1 ≤ addOrderOf x := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle : addOrderOf x ≤ 12 := Nat.le_of_dvd (by omega) hd
      by_cases h11 : addOrderOf x = 11
      · rw [h11] at hd
        rcases hd with ⟨k, hk⟩
        omega
      · simp only [IsMazurCyclicOrder]
        omega
  · have hmx : (2 * m) • x = 0 := e.injective (by
      apply Prod.ext
      · rw [map_nsmul, map_zero, Prod.fst_zero, Prod.smul_fst, nsmul_eq_mul,
          Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      · rw [map_nsmul, map_zero, Prod.snd_zero, Prod.smul_snd, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul])
    have hd : addOrderOf x ∣ 2 * m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmx
    rcases hm with ⟨h1, h4⟩
    exact Or.inl ⟨Nat.pos_of_dvd_of_pos hd (by omega),
      by have := Nat.le_of_dvd (by omega) hd; omega⟩

/-- No group `ℤ/2ℤ × ℤ/2mℤ` (`m ≥ 1`) is isomorphic to any cyclic group `ℤ/kℤ`. -/
lemma isEmpty_addEquiv_two_prod_zmod {m k : ℕ} (hm : 1 ≤ m) :
    IsEmpty ((ZMod 2 × ZMod (2 * m)) ≃+ ZMod k) := by
  refine ⟨fun e => ?_⟩
  have hcard : Nat.card (ZMod 2 × ZMod (2 * m)) = Nat.card (ZMod k) :=
    Nat.card_congr e.toEquiv
  simp only [Nat.card_prod, Nat.card_zmod] at hcard
  have hk : k = 4 * m := by omega
  subst hk
  have hx : (2 * m) • e.symm 1 = 0 := by
    apply Prod.ext
    · change (2 * m) • (e.symm 1).1 = 0
      rw [nsmul_eq_mul, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h2, zero_mul, zero_mul]
    · change (2 * m) • (e.symm 1).2 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h1 : (2 * m) • (1 : ZMod (4 * m)) = 0 := by
    rw [← e.apply_symm_apply 1, ← map_nsmul, hx, map_zero]
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) h1
  omega

/-- Two cyclic groups `ℤ/mℤ` and `ℤ/nℤ` (`m, n ≥ 1`) are isomorphic iff `m = n`. -/
lemma nonempty_addEquiv_zmod_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty (ZMod m ≃+ ZMod n) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    simpa [ZMod.card] using Fintype.card_congr e.toEquiv
  · rintro rfl
    exact ⟨AddEquiv.refl _⟩

/-- Two groups `ℤ/2ℤ × ℤ/2mℤ` and `ℤ/2ℤ × ℤ/2nℤ` (`m, n ≥ 1`) are isomorphic iff
`m = n`. -/
lemma nonempty_addEquiv_two_prod_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty ((ZMod 2 × ZMod (2 * m)) ≃+ (ZMod 2 × ZMod (2 * n))) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, ZMod.card] at h
    omega
  · rintro rfl
    exact ⟨AddEquiv.refl _⟩

/-- **Distinctness of Mazur's 15 Torsion Classes**: the 11 cyclic groups `ℤ/mℤ`
(`m ∈ mazurCyclicOrders`) and the 4 non-cyclic groups `ℤ/2ℤ × ℤ/2mℤ` (`1 ≤ m ≤ 4`)
are pairwise non-isomorphic. -/
theorem mazur_torsion_pairwise_nonisomorphic :
    (∀ m n, IsMazurCyclicOrder m → IsMazurCyclicOrder n →
      Nonempty (ZMod m ≃+ ZMod n) → m = n) ∧
    (∀ m n, IsMazurFullTwoOrder m → IsMazurFullTwoOrder n →
      Nonempty ((ZMod 2 × ZMod (2 * m)) ≃+ (ZMod 2 × ZMod (2 * n))) → m = n) ∧
    (∀ m k, IsMazurFullTwoOrder m → IsMazurCyclicOrder k →
      IsEmpty ((ZMod 2 × ZMod (2 * m)) ≃+ ZMod k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm hn h
    exact (nonempty_addEquiv_zmod_iff (by rcases hm with ⟨h1, _⟩ | rfl <;> omega)
      (by rcases hn with ⟨h1, _⟩ | rfl <;> omega)).mp h
  · intro m n hm hn h
    exact (nonempty_addEquiv_two_prod_iff hm.1 hn.1).mp h
  · intro m k hm _
    exact isEmpty_addEquiv_two_prod_zmod hm.1

end PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.TorsionClassification
