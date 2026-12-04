/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Order.Spectrum

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Maximum Element Orders, Brauer–Fowler Bounds, Exponent-3 Nilpotency, and the $A_5$ Prime Graph

This module develops element-order bounds, involution parity, the Brauer–Fowler theorem, the
Levi–van der Waerden theorem for exponent `3`, and the spectrum and prime graph of `A_5`,
building unconditionally under standard Lean axioms on `Monoid.orderSpectrum`,
`Monoid.primeSpectrum`, and `Monoid.primeGraph` in `namespace PaperLib.GroupTheory.OrderOfElement`:

1. **Maximum element order**: `maxElementOrder` (`sSup (Monoid.orderSpectrum G)`) for a group `G`,
   with order bounds, exponent comparison, nilpotent equality with `Monoid.exponent`, cyclic
   characterization, and `MulEquiv` invariance.
2. **Involution parity and the Brauer–Fowler theorem (1955)**: odd count of involutions in every
   even-order finite group via inverse pairing, existence of a non-identity element with
   centralizer index at most `|C_G(t)|^2` for any involution `t : G`, and the finite simple-group
   cardinality bound `|G| ≤ (|C_G(t)|^2)!`.
3. **Element-order bounds on nilpotency class and $A_5$**: commutativity and nilpotency class at
   most `1` when `maxElementOrder G ≤ 2`, the Levi–van der Waerden theorem (1933) that every group
   satisfying `g ^ 3 = 1` for all `g` is `2`-Engel and nilpotent of class at most `3`, and the
   complete order spectrum `{1, 2, 3, 5}` and edgeless disconnected prime graph of
   `alternatingGroup (Fin 5)`.

## Main definitions

* `PaperLib.GroupTheory.OrderOfElement.maxElementOrder`: the supremum
  `sSup (Monoid.orderSpectrum G) : ℕ`.

## Main results

* `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_le_iff`,
  `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_eq_one_iff`,
  `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_eq_exponent_of_isNilpotent`,
  `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_eq_natCard_iff_isCyclic`,
  `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_eq_of_mulEquiv`: semantic API for
  maximum element orders in finite groups.
* `PaperLib.GroupTheory.OrderOfElement.odd_natCard_involutions_of_even`,
  `PaperLib.GroupTheory.OrderOfElement.even_natCard_iff_exists_involution`: parity of the
  involution count in finite groups of even order.
* `PaperLib.GroupTheory.OrderOfElement.exists_ne_one_centralizer_index_le_sq`,
  `PaperLib.GroupTheory.OrderOfElement.involutionParity_brauerFowler_centralizerBound`,
  `PaperLib.GroupTheory.OrderOfElement.natCard_le_factorial_sq_centralizer_of_isSimpleGroup`:
  the Brauer–Fowler centralizer index bound and finite simple-group cardinality bound.
* `isNilpotent_and_nilpotencyClass_le_one_of_maxElementOrder_le_two`,
  `commutator_right_self_eq_one_of_pow_three_eq_one`,
  `commutator_four_eq_one_of_pow_three_eq_one`,
  `isNilpotent_and_nilpotencyClass_le_three_of_pow_three_eq_one`,
  `PaperLib.GroupTheory.OrderOfElement.shenShi_maxElementOrder_bounds_groupClass`:
  element-order nilpotency class bounds and the Levi–van der Waerden theorem for exponent `3`.
* `PaperLib.GroupTheory.OrderOfElement.orderSpectrum_alternatingGroup_fin_five`,
  `PaperLib.GroupTheory.OrderOfElement.primeSpectrum_alternatingGroup_fin_five`,
  `PaperLib.GroupTheory.OrderOfElement.maxElementOrder_alternatingGroup_fin_five`,
  `PaperLib.GroupTheory.OrderOfElement.primeGraph_alternatingGroup_fin_five_eq_bot`,
  `PaperLib.GroupTheory.OrderOfElement.not_connected_primeGraph_alternatingGroup_fin_five`:
  order spectrum, prime spectrum, and Gruenberg–Kegel prime graph of `alternatingGroup (Fin 5)`.

## References

* R. Brauer and K. A. Fowler, *On groups of even order*, Annals of Mathematics **62** (1955),
  565–583.
* F. Levi and B. L. van der Waerden, *Über eine besondere Klasse von Gruppen*, Abh. Math. Sem.
  Univ. Hamburg **9** (1933), 154–158.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea Publishing Series 301,
  ISBN 978-0-8218-4342-0.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

open scoped commutatorElement

/-! ### 1. Maximum element order and element-order spectrum API -/

section MaxElementOrder

/-- The maximum element order of a group $G$, defined as `sSup (Monoid.orderSpectrum G)`. -/
@[expose] noncomputable def maxElementOrder (G : Type*) [Group G] : ℕ :=
  sSup (Monoid.orderSpectrum G)

/-- Definitional expansion of `maxElementOrder`. -/
theorem maxElementOrder_def (G : Type*) [Group G] :
    maxElementOrder G = sSup (Monoid.orderSpectrum G) :=
  rfl

/-- The order spectrum of a finite group is bounded above by `Nat.card G`. -/
theorem bddAbove_orderSpectrum (G : Type*) [Group G] [Finite G] :
    BddAbove (Monoid.orderSpectrum G) :=
  ⟨Nat.card G, fun _ ⟨g, _, h⟩ ↦ h ▸ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g)⟩

/-- Every element of a finite group has order at most `maxElementOrder G`. -/
theorem orderOf_le_maxElementOrder {G : Type*} [Group G] [Finite G] (g : G) :
    orderOf g ≤ maxElementOrder G := by
  rw [maxElementOrder_def]
  exact le_csSup (bddAbove_orderSpectrum G)
    (Monoid.orderOf_mem_orderSpectrum (isOfFinOrder_of_finite g))

/-- Every element of `Monoid.orderSpectrum G` is at most `maxElementOrder G`. -/
theorem le_maxElementOrder_of_mem_orderSpectrum {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∈ Monoid.orderSpectrum G) : n ≤ maxElementOrder G := by
  rw [maxElementOrder_def]
  exact le_csSup (bddAbove_orderSpectrum G) hn

/-- `maxElementOrder G ≤ m` if and only if every element of $G$ has order at most $m$. -/
theorem maxElementOrder_le_iff {G : Type*} [Group G] [Finite G] {m : ℕ} :
    maxElementOrder G ≤ m ↔ ∀ g : G, orderOf g ≤ m := by
  refine ⟨fun hm g ↦ (orderOf_le_maxElementOrder g).trans hm, fun hg ↦ ?_⟩
  rw [maxElementOrder_def]
  exact csSup_le ⟨1, Monoid.one_mem_orderSpectrum G⟩ fun _ ⟨g, _, h⟩ ↦ h ▸ hg g

/-- The maximum element order of a finite group belongs to its order spectrum. -/
theorem maxElementOrder_mem_orderSpectrum (G : Type*) [Group G] [Finite G] :
    maxElementOrder G ∈ Monoid.orderSpectrum G := by
  rw [maxElementOrder_def]
  exact Nat.sSup_mem ⟨1, Monoid.one_mem_orderSpectrum G⟩ (bddAbove_orderSpectrum G)

/-- Every finite group contains an element whose order equals `maxElementOrder G`. -/
theorem exists_orderOf_eq_maxElementOrder (G : Type*) [Group G] [Finite G] :
    ∃ g : G, orderOf g = maxElementOrder G := by
  obtain ⟨g, _, hg⟩ := maxElementOrder_mem_orderSpectrum G
  exact ⟨g, hg⟩

/-- The maximum element order of a finite group is at least $1$. -/
theorem one_le_maxElementOrder (G : Type*) [Group G] [Finite G] :
    1 ≤ maxElementOrder G := by
  simpa only [orderOf_one] using orderOf_le_maxElementOrder (1 : G)

/-- The maximum element order of a finite group is strictly positive. -/
theorem maxElementOrder_pos (G : Type*) [Group G] [Finite G] :
    0 < maxElementOrder G :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_maxElementOrder G)

/-- A finite group has maximum element order $1$ if and only if it is a subsingleton. -/
@[simp]
theorem maxElementOrder_eq_one_iff (G : Type*) [Group G] [Finite G] :
    maxElementOrder G = 1 ↔ Subsingleton G := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ le_antisymm ?_ (one_le_maxElementOrder G)⟩
  · have hx : x = 1 := orderOf_eq_one_iff.mp <|
      le_antisymm (h ▸ orderOf_le_maxElementOrder x) (isOfFinOrder_of_finite x).orderOf_pos
    have hy : y = 1 := orderOf_eq_one_iff.mp <|
      le_antisymm (h ▸ orderOf_le_maxElementOrder y) (isOfFinOrder_of_finite y).orderOf_pos
    rw [hx, hy]
  · rw [maxElementOrder_le_iff]
    intro g
    rw [Subsingleton.elim g 1, orderOf_one]

/-- The maximum element order of a finite group is at most its exponent. -/
theorem maxElementOrder_le_exponent (G : Type*) [Group G] [Finite G] :
    maxElementOrder G ≤ Monoid.exponent G :=
  maxElementOrder_le_iff.mpr fun g ↦
    Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
      (Monoid.order_dvd_exponent g)

/-- The maximum element order of a finite group is at most `Nat.card G`. -/
theorem maxElementOrder_le_natCard (G : Type*) [Group G] [Finite G] :
    maxElementOrder G ≤ Nat.card G :=
  maxElementOrder_le_iff.mpr fun g ↦ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g)

private lemma mem_orderSpectrum_of_primePow_mem {G : Type*} [Group G]
    [Group.IsNilpotent G] {n : ℕ} (hn : 0 < n)
    (hpn : ∀ p k : ℕ, p.Prime → p ^ k ∣ n → p ^ k ∈ Monoid.orderSpectrum G) :
    n ∈ Monoid.orderSpectrum G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact Monoid.one_mem_orderSpectrum G
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.minFac_dvd n)
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn)
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hmul
      have hcop : Nat.Coprime (p ^ k) m := by
        refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hpm ↦ ?_)
        have hpk1 : p ^ (k + 1) ∣ n := by
          rw [← hmul, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ k) hpm
        have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk1
        omega
      have hm_mem : m ∈ Monoid.orderSpectrum G :=
        ih m hm_lt hm_pos fun q j hq hqjm ↦ hpn q j hq (hqjm.trans (hmul ▸ dvd_mul_left m _))
      rw [← hmul]
      exact Group.mul_mem_orderSpectrum_of_coprime_of_isNilpotent (hpn p k hp hpk_dvd) hm_mem hcop

/-- In a finite nilpotent group, the maximum element order equals the exponent. -/
theorem maxElementOrder_eq_exponent_of_isNilpotent (G : Type*) [Group G] [Finite G]
    [Group.IsNilpotent G] : maxElementOrder G = Monoid.exponent G := by
  refine le_antisymm (maxElementOrder_le_exponent G) ?_
  have hexp_pos : 0 < Monoid.exponent G :=
    Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G))
  refine le_maxElementOrder_of_mem_orderSpectrum (mem_orderSpectrum_of_primePow_mem hexp_pos ?_)
  intro p k hp hdvd
  obtain ⟨g, hg⟩ := hp.exists_orderOf_eq_pow_factorization_exponent G
  have hle : k ≤ (Monoid.exponent G).factorization p :=
    (hp.pow_dvd_iff_le_factorization hexp_pos.ne').mp hdvd
  exact Monoid.mem_orderSpectrum_of_dvd
    (hg ▸ Monoid.orderOf_mem_orderSpectrum (isOfFinOrder_of_finite g)) (Nat.pow_dvd_pow p hle)

/-- A finite group has maximum element order equal to its cardinality if and only if it is
cyclic. -/
theorem maxElementOrder_eq_natCard_iff_isCyclic (G : Type*) [Group G] [Finite G] :
    maxElementOrder G = Nat.card G ↔ IsCyclic G := by
  rw [isCyclic_iff_exists_orderOf_eq_natCard]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ le_antisymm (maxElementOrder_le_natCard G)
    (hg ▸ orderOf_le_maxElementOrder g)⟩
  obtain ⟨g, hg⟩ := exists_orderOf_eq_maxElementOrder G
  exact ⟨g, hg.trans h⟩

/-- Injective group homomorphisms do not decrease `maxElementOrder`. -/
theorem maxElementOrder_le_of_injective {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (f : G →* H) (hf : Function.Injective f) :
    maxElementOrder G ≤ maxElementOrder H :=
  maxElementOrder_le_iff.mpr fun g ↦
    (orderOf_injective f hf g) ▸ orderOf_le_maxElementOrder (f g)

/-- Group isomorphisms preserve `maxElementOrder`. -/
theorem maxElementOrder_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : maxElementOrder G = maxElementOrder H := by
  rw [maxElementOrder_def, maxElementOrder_def, e.orderSpectrum_eq]

end MaxElementOrder

/-! ### 2. Involution parity and the Brauer–Fowler theorem (1955) -/

section InvolutionParityBrauerFowler

private theorem even_card_of_fpf_involution {α : Type*} (f : α → α) (s : Finset α)
    (hmem : ∀ a ∈ s, f a ∈ s) (hinv : ∀ a ∈ s, f (f a) = a) (hfpf : ∀ a ∈ s, f a ≠ a) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [← hn]
      exact ⟨0, rfl⟩
    · let t := (s.erase a).erase (f a)
      have hfa : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hfpf a ha, hmem a ha⟩
      have hcard : s.card = t.card + 2 := by
        have h1 := Finset.card_erase_add_one ha
        have h2 := Finset.card_erase_add_one hfa
        dsimp only [t]
        omega
      have ht_mem : ∀ x ∈ t, f x ∈ t := fun x hx ↦ by
        have hx1 := (Finset.mem_erase.mp hx).1
        have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact Finset.mem_erase.mpr
          ⟨fun hfx ↦ hx2 (by rw [← hinv x hxs, hfx, hinv a ha]),
            Finset.mem_erase.mpr ⟨fun hfx ↦ hx1 (by rw [← hinv x hxs, hfx]), hmem x hxs⟩⟩
      have ht_even := ih t.card (by omega) t ht_mem
        (fun x hx ↦ hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        (fun x hx ↦ hfpf x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
      rw [← hn, hcard]
      exact ht_even.add ⟨1, rfl⟩

/-- Every finite group of even order contains an odd number of involutions. -/
theorem odd_natCard_involutions_of_even {G : Type*} [Group G] [Finite G]
    (heven : Even (Nat.card G)) : Odd (Nat.card {x : G | orderOf x = 2}) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at heven
  let S : Finset G := Finset.univ.filter fun x : G ↦ x = x⁻¹
  let T : Finset G := Finset.univ.filter fun x : G ↦ x ≠ x⁻¹
  let I : Finset G := Finset.univ.filter fun x : G ↦ orderOf x = 2
  have hST : Fintype.card G = S.card + T.card := by
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S ∪ T = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, T]
      exact iff_true_intro (em _)
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hT_even : Even T.card := even_card_of_fpf_involution Inv.inv T
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ (Finset.mem_filter.mp hx).2 (by simpa only [inv_inv] using h.symm)⟩)
    (fun x _ ↦ inv_inv x) (fun x hx ↦ (Finset.mem_filter.mp hx).2.symm)
  have hSI : S = insert 1 I := by
    ext x
    simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hx1 : x = 1
      · exact Or.inl hx1
      · right
        have hsq : x ^ 2 = 1 := by
          rw [sq]
          exact eq_inv_iff_mul_eq_one.mp hx
        exact (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) |>.resolve_left
          (mt orderOf_eq_one_iff.mp hx1)
    · rintro (rfl | hx2)
      · exact inv_one.symm
      · exact eq_inv_iff_mul_eq_one.mpr
          (by simpa only [sq] using (show x ^ 2 = 1 from hx2 ▸ pow_orderOf_eq_one x))
  have hS_card : S.card = I.card + 1 :=
    hSI ▸ Finset.card_insert_of_notMem (by
      simp only [I, Finset.mem_filter, Finset.mem_univ, orderOf_one, true_and]
      decide)
  have hcard_eq : Nat.card {x : G | orderOf x = 2} = I.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard_eq]
  rcases heven with ⟨m, hm⟩
  rcases hT_even with ⟨k, hk⟩
  exact ⟨m - k - 1, by omega⟩

/-- A finite group has even order if and only if it contains an involution. -/
theorem even_natCard_iff_exists_involution {G : Type*} [Group G] [Finite G] :
    Even (Nat.card G) ↔ ∃ t : G, orderOf t = 2 := by
  refine ⟨fun heven ↦ ?_, fun ⟨t, ht⟩ ↦ even_iff_two_dvd.mpr (ht ▸ orderOf_dvd_natCard t)⟩
  obtain ⟨k, hk⟩ := odd_natCard_involutions_of_even heven
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card {x : G | orderOf x = 2})
  exact ⟨t, ht⟩

private lemma card_conjugates_eq_centralizer_index {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (t : G) :
    (Finset.univ.image (fun g : G ↦ g * t * g⁻¹)).card =
      (Subgroup.centralizer ({t} : Set G)).index := by
  classical
  let C := Subgroup.centralizer ({t} : Set G)
  let φ : G ⧸ C → G := Quotient.lift (fun g : G ↦ g * t * g⁻¹) fun a b hab ↦ by
    have hcomm : t * (a⁻¹ * b) = (a⁻¹ * b) * t :=
      Subgroup.mem_centralizer_iff.mp ((QuotientGroup.leftRel_apply).mp hab) t rfl
    calc a * t * a⁻¹ = a * (a⁻¹ * b * t * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [← hcomm]; group
      _ = b * t * b⁻¹ := by group
  have hφ_inj : Function.Injective φ := fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun a b hab ↦ by
      change QuotientGroup.mk (s := C) a = QuotientGroup.mk (s := C) b
      rw [QuotientGroup.eq, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      change a * t * a⁻¹ = b * t * b⁻¹ at hab
      calc t * (a⁻¹ * b) = a⁻¹ * (a * t * a⁻¹) * b := by group
        _ = a⁻¹ * (b * t * b⁻¹) * b := by rw [hab]
        _ = (a⁻¹ * b) * t := by group
  have hT_eq : Finset.univ.image (fun g : G ↦ g * t * g⁻¹) = Finset.univ.image φ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩,
      fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun g hg ↦ ⟨g, hg⟩) hq⟩
  rw [hT_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

private lemma conj_eq_inv_of_mul_eq_of_sq_eq_one {G : Type*} [Group G] {u v x : G}
    (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = x) :
    u * x * u⁻¹ = x⁻¹ := by
  have hu_inv : u⁻¹ = u := (eq_inv_iff_mul_eq_one.mpr hu).symm
  have hv_inv : v⁻¹ = v := (eq_inv_iff_mul_eq_one.mpr hv).symm
  calc u * x * u⁻¹ = (u * u) * v * u := by rw [← huv, hu_inv]; group
    _ = v⁻¹ * u⁻¹ := by rw [hu, one_mul, hu_inv, hv_inv]
    _ = x⁻¹ := by rw [← mul_inv_rev, huv]

/-- **Brauer–Fowler centralizer index bound (1955)**: if a finite group $G$ contains an
involution $t$, then there exists $x \in G \setminus \{1\}$ such that
$[G : C_G(x)] \le |C_G(t)|^2$. -/
theorem exists_ne_one_centralizer_index_le_sq {G : Type*} [Group G] [Finite G]
    {t : G} (ht : orderOf t = 2) :
    ∃ x : G, x ≠ 1 ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤
        Nat.card (Subgroup.centralizer ({t} : Set G)) ^ 2 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set C := Subgroup.centralizer ({t} : Set G)
  set n := Nat.card G
  set c := Nat.card C
  have ht_ne : t ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at ht
    norm_num at ht
  have ht_sq : t * t = 1 := by
    have hpow : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
    rwa [sq] at hpow
  have hc_ge_two : 2 ≤ c := by
    have ht_mem : t ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
    have : Nontrivial C := ⟨⟨⟨t, ht_mem⟩, 1, fun h ↦ ht_ne (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hlagrange : c * C.index = n := Subgroup.card_mul_index C
  -- Step 1: When `|G| ≤ |C_G(t)|^3`, take `x = t`.
  by_cases hsmall : n ≤ c ^ 3
  · exact ⟨t, ht_ne,
      Nat.le_of_mul_le_mul_left (by nlinarith : c * C.index ≤ c * c ^ 2) (by omega)⟩
  -- Step 2: Otherwise `|G| > |C_G(t)|^3`; map ordered distinct pairs of conjugates of `t`
  -- into `G \ {1}` by multiplication.
  · push Not at hsmall
    let T : Finset G := Finset.univ.image (fun g : G ↦ g * t * g⁻¹)
    let k := C.index
    have hT_card : T.card = k := card_conjugates_eq_centralizer_index t
    have hT_inv : ∀ u ∈ T, u * u = 1 := fun u hu ↦ by
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
      calc (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
        _ = 1 := by rw [ht_sq]; group
    let P : Finset (G × G) := T.offDiag
    let U : Finset G := Finset.univ.erase 1
    have hU_card : U.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ,
        ← Nat.card_eq_fintype_card]
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ U := fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      refine Finset.mem_erase.mpr ⟨fun hmul ↦ hp.2.2 ?_, Finset.mem_univ _⟩
      calc p.1 = (p.1 * p.1) * p.2 := by rw [mul_assoc, hmul, mul_one]
        _ = p.2 := by rw [hT_inv p.1 hp.1, one_mul]
    have hP_card : P.card = k * (k - 1) := by
      rw [Finset.offDiag_card, hT_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    -- Step 3: Choose `x ∈ G \ {1}` maximizing the product-fiber cardinality, and embed its
    -- fiber injectively into `C_G(x)`.
    have hk_gt : c ^ 2 < k := Nat.lt_of_mul_lt_mul_left (by nlinarith : c * c ^ 2 < c * k)
    have hn_gt_one : 1 < n := by nlinarith
    have hU_nonempty : U.Nonempty := by
      rw [← Finset.card_pos, hU_card]
      omega
    let fiber : G → Finset (G × G) := fun y ↦ P.filter (fun p ↦ p.1 * p.2 = y)
    obtain ⟨x, hxU, hx_max⟩ := Finset.exists_max_image U (fun y ↦ (fiber y).card) hU_nonempty
    have hpigeon : P.card ≤ U.card * (fiber x).card := by
      have hsum : ∑ y ∈ U, (fiber y).card = P.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨p.1 * p.2, hmaps p hp, hp, rfl⟩⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint (fiber y₁) (fiber y₂)
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      calc P.card = ∑ y ∈ U, (fiber y).card := hsum.symm
        _ ≤ ∑ _y ∈ U, (fiber x).card := Finset.sum_le_sum fun y hy ↦ hx_max y hy
        _ = U.card * (fiber x).card := by rw [Finset.sum_const, smul_eq_mul]
    have hfiber_pos : 0 < (fiber x).card := by
      have hk2 : 2 ≤ k := by nlinarith
      have hP_pos : 0 < P.card := hP_card ▸ Nat.mul_pos (by omega) (by omega)
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at hpigeon
      omega
    obtain ⟨⟨u₀, v₀⟩, hu₀⟩ := Finset.card_pos.mp hfiber_pos
    have hconj_inv : ∀ u v : G, (u, v) ∈ fiber x → u * x * u⁻¹ = x⁻¹ := fun u v huv ↦ by
      rw [Finset.mem_filter, Finset.mem_offDiag] at huv
      exact conj_eq_inv_of_mul_eq_of_sq_eq_one (hT_inv u huv.1.1) (hT_inv v huv.1.2.1) huv.2
    let Cx := Subgroup.centralizer ({x} : Set G)
    have hfiber_le : (fiber x).card ≤ Nat.card Cx := by
      have hu₀_conj := hconj_inv u₀ v₀ hu₀
      have hmap : ∀ p ∈ fiber x, u₀⁻¹ * p.1 ∈ Cx := fun p hp ↦
        Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          have hcomm : (u₀⁻¹ * p.1) * x * (u₀⁻¹ * p.1)⁻¹ = x := by
            calc (u₀⁻¹ * p.1) * x * (u₀⁻¹ * p.1)⁻¹
                = u₀⁻¹ * (p.1 * x * p.1⁻¹) * u₀ := by group
              _ = u₀⁻¹ * (u₀ * x * u₀⁻¹) * u₀ := by rw [hconj_inv p.1 p.2 hp, ← hu₀_conj]
              _ = x := by group
          calc x * (u₀⁻¹ * p.1) = ((u₀⁻¹ * p.1) * x * (u₀⁻¹ * p.1)⁻¹) * (u₀⁻¹ * p.1) := by
                rw [hcomm]
            _ = (u₀⁻¹ * p.1) * x := by group
      let ψ : fiber x → Cx := fun p ↦ ⟨u₀⁻¹ * p.1.1, hmap p.1 p.2⟩
      have hψ_inj : Function.Injective ψ := fun p₁ p₂ hEq ↦ by
        have h1 : p₁.1.1 = p₂.1.1 := mul_left_cancel (congrArg Subtype.val hEq)
        have h2 : p₁.1.2 = p₂.1.2 := mul_left_cancel
          ((Finset.mem_filter.mp p₁.2).2.trans
            ((Finset.mem_filter.mp p₂.2).2.symm.trans (by rw [h1])))
        exact Subtype.ext (Prod.ext h1 h2)
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (fiber x)]
      exact Fintype.card_le_of_injective ψ hψ_inj
    -- Step 4: Combine the pigeonhole bound with `n > c^3` to deduce `[G : C_G(x)] ≤ c^2`.
    refine ⟨x, (Finset.mem_erase.mp hxU).1, ?_⟩
    set d := Nat.card Cx
    set idx := Cx.index
    have hdx : d * idx = n := Subgroup.card_mul_index Cx
    have hstep1 : k * (k - 1) ≤ (n - 1) * d :=
      hP_card ▸ hpigeon.trans (hU_card ▸ Nat.mul_le_mul_left _ hfiber_le)
    have hck_sub : c * (k - 1) = n - c := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hlagrange]
    have hstep2 : idx * (n - c) * n ≤ c ^ 2 * (n - 1) * n := by
      have hmul := Nat.mul_le_mul_left (c ^ 2 * idx) hstep1
      have hlhs : c ^ 2 * idx * (k * (k - 1)) = idx * (n - c) * n := by
        calc c ^ 2 * idx * (k * (k - 1)) = idx * (c * (k - 1)) * (c * k) := by ring
          _ = idx * (n - c) * n := by rw [hck_sub, hlagrange]
      have hrhs : c ^ 2 * idx * ((n - 1) * d) = c ^ 2 * (n - 1) * n := by
        calc c ^ 2 * idx * ((n - 1) * d) = c ^ 2 * (n - 1) * (d * idx) := by ring
          _ = c ^ 2 * (n - 1) * n := by rw [hdx]
      rwa [hlhs, hrhs] at hmul
    have hstep3 : idx * (n - c) ≤ c ^ 2 * (n - 1) :=
      Nat.le_of_mul_le_mul_right hstep2 (by nlinarith)
    have hstep4 : c ^ 2 * (n - 1) < (c ^ 2 + 1) * (n - c) := by
      zify [show c ≤ n by nlinarith, show 1 ≤ n by nlinarith]
      nlinarith
    have hidx_lt : idx < c ^ 2 + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hstep3 hstep4)
    omega

/-- Combined involution parity and Brauer–Fowler centralizer index bound for any finite group
containing an involution. -/
theorem involutionParity_brauerFowler_centralizerBound {G : Type*} [Group G] [Finite G]
    {t : G} (ht : orderOf t = 2) :
    Odd (Nat.card {x : G | orderOf x = 2}) ∧
      ∃ x : G, x ≠ 1 ∧
        (Subgroup.centralizer ({x} : Set G)).index ≤
          Nat.card (Subgroup.centralizer ({t} : Set G)) ^ 2 :=
  ⟨odd_natCard_involutions_of_even (even_natCard_iff_exists_involution.mpr ⟨t, ht⟩),
    exists_ne_one_centralizer_index_le_sq ht⟩

/-- **Brauer–Fowler simple-group bound (1955)**: every finite simple group $G$ containing an
involution $t$ satisfies $|G| \le (|C_G(t)|^2)!$. -/
theorem natCard_le_factorial_sq_centralizer_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    {t : G} (ht : orderOf t = 2) [IsSimpleGroup G] :
    Nat.card G ≤ (Nat.card (Subgroup.centralizer ({t} : Set G)) ^ 2).factorial := by
  obtain ⟨x, hx1, hidx⟩ := exists_ne_one_centralizer_index_le_sq ht
  set Cx := Subgroup.centralizer ({x} : Set G)
  set c := Nat.card (Subgroup.centralizer ({t} : Set G))
  by_cases htop : Cx = ⊤
  · have hx_cent : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
      have hg : g ∈ Cx := by
        rw [htop]
        trivial
      exact (Subgroup.mem_centralizer_iff.mp hg x (Set.mem_singleton x)).symm
    have hZ_ne : Subgroup.center G ≠ ⊥ := fun hbot ↦ by
      simp only [hbot, Subgroup.mem_bot] at hx_cent
      exact hx1 hx_cent
    have hZ_top : Subgroup.center G = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left hZ_ne
    have hCt_top : Subgroup.centralizer ({t} : Set G) = ⊤ := eq_top_iff.mpr fun g _ ↦
      Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.mem_center_iff.mp (hZ_top.symm ▸ Subgroup.mem_top g) t
    have hc_eq : c = Nat.card G := by
      change Nat.card (Subgroup.centralizer ({t} : Set G)) = Nat.card G
      rw [hCt_top, Subgroup.card_top]
    have hc_le_sq : c ≤ c ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right c Nat.card_pos
    rw [← hc_eq]
    exact hc_le_sq.trans (Nat.self_le_factorial (c ^ 2))
  · classical
    let φ : G →* Equiv.Perm (G ⧸ Cx) := MulAction.toPermHom G (G ⧸ Cx)
    have hker_le : φ.ker ≤ Cx := fun g hg ↦ by
      have hfix : g • (QuotientGroup.mk (s := Cx) (1 : G)) = QuotientGroup.mk (1 : G) := by
        have happ := congrArg (fun π ↦ π (QuotientGroup.mk (s := Cx) (1 : G)))
          (MonoidHom.mem_ker.mp hg)
        simpa only [φ, MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
          using happ
      have hfix' : QuotientGroup.mk (s := Cx) (g * 1) = QuotientGroup.mk (1 : G) := hfix
      rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hfix'
      exact hfix'
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right
        (fun h ↦ htop (top_le_iff.mp (h ▸ hker_le)))
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have : Fintype G := Fintype.ofFinite G
    have : Fintype (G ⧸ Cx) := Fintype.ofFinite (G ⧸ Cx)
    calc Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ Cx)) := Nat.card_le_card_of_injective φ hinj
      _ = (Fintype.card (G ⧸ Cx)).factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      _ = Cx.index.factorial := by
        rw [← Nat.card_eq_fintype_card]
        rfl
      _ ≤ (c ^ 2).factorial := Nat.factorial_le hidx

end InvolutionParityBrauerFowler

/-! ### 3. Element-order class bounds, Levi–van der Waerden (exponent 3), and $A_5$ -/

section MaxOrderClassAndA5

private theorem mul_comm_of_maxElementOrder_le_two {G : Type*} [Group G] [Finite G]
    (h2 : maxElementOrder G ≤ 2) (a b : G) : a * b = b * a := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ by
    have hle : orderOf g ≤ 2 := (orderOf_le_maxElementOrder g).trans h2
    have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
    have hsq : g * g = 1 := by
      rcases (by omega : orderOf g = 1 ∨ orderOf g = 2) with h1 | h2'
      · rw [orderOf_eq_one_iff.mp h1, mul_one]
      · have hpow : g ^ 2 = 1 := h2' ▸ pow_orderOf_eq_one g
        rwa [sq] at hpow
    exact (eq_inv_iff_mul_eq_one.mpr hsq).symm
  calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv a, hinv b]

/-- Every finite group with `maxElementOrder G ≤ 2` is abelian, hence nilpotent of class at most
$1$. -/
theorem isNilpotent_and_nilpotencyClass_le_one_of_maxElementOrder_le_two {G : Type*} [Group G]
    [Finite G] (h2 : maxElementOrder G ≤ 2) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 1 := by
  have hlcs : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, eq_bot_iff,
      Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm_of_maxElementOrder_le_two h2 a b]
    group
  have hnil : Group.IsNilpotent G :=
    Group.IsNilpotent.mk ⟨1,
      Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp hlcs⟩
  exact ⟨hnil, (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := G)).mp hlcs⟩

/-- Every finite group with `maxElementOrder G = 2` is commutative and has nilpotency class $1$. -/
theorem isMulCommutative_and_nilpotencyClass_eq_one_of_maxElementOrder_eq_two {G : Type*}
    [Group G] [Finite G] (h2 : maxElementOrder G = 2) :
    IsMulCommutative G ∧ Group.nilpotencyClass G = 1 := by
  obtain ⟨hnil, hle1⟩ := isNilpotent_and_nilpotencyClass_le_one_of_maxElementOrder_le_two h2.le
  have : Group.IsNilpotent G := hnil
  have hnot_sub : ¬ Subsingleton G := by
    rw [← maxElementOrder_eq_one_iff, h2]
    norm_num
  have hne0 : Group.nilpotencyClass G ≠ 0 := by
    rwa [ne_eq, Group.nilpotencyClass_zero_iff_subsingleton]
  exact ⟨⟨⟨mul_comm_of_maxElementOrder_le_two h2.le⟩⟩, by omega⟩

/-- For every finite nilpotent group, `maxElementOrder G = Monoid.exponent G` and the prime graph
`Monoid.primeGraph G` is complete (`⊤`). -/
theorem maxElementOrder_eq_exponent_and_primeGraph_eq_top_of_isNilpotent {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] :
    maxElementOrder G = Monoid.exponent G ∧ Monoid.primeGraph G = ⊤ :=
  ⟨maxElementOrder_eq_exponent_of_isNilpotent G, Group.primeGraph_eq_top_of_isNilpotent G⟩

/-- If a finite group $G$ has `maxElementOrder G ≤ 3` and `2 ∉ Monoid.primeSpectrum G`, then every
element of $G$ satisfies $g^3 = 1$. -/
theorem pow_three_eq_one_of_maxElementOrder_le_three {G : Type*} [Group G] [Finite G]
    (h3 : maxElementOrder G ≤ 3) (hno2 : 2 ∉ Monoid.primeSpectrum G) (g : G) :
    g ^ 3 = 1 := by
  have hle : orderOf g ≤ 3 := (orderOf_le_maxElementOrder g).trans h3
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hne2 : orderOf g ≠ 2 := fun h2 ↦ hno2 ⟨⟨g, isOfFinOrder_of_finite g, h2⟩, Nat.prime_two⟩
  rcases (by omega : orderOf g = 1 ∨ orderOf g = 3) with h1 | h3'
  · rw [orderOf_eq_one_iff.mp h1, one_pow]
  · exact h3' ▸ pow_orderOf_eq_one g

private theorem commute_conj_of_pow_three_eq_one {G : Type*} [Group G]
    (h3 : ∀ g : G, g ^ 3 = 1) (x y : G) : Commute x (y * x * y⁻¹) := by
  have hsq_inv : ∀ a : G, a * a = a⁻¹ := fun a ↦
    eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_three, mul_assoc] using h3 a)
  have hinv_sq : ∀ a : G, a⁻¹ * a⁻¹ = a := fun a ↦ by simpa only [inv_inv] using hsq_inv a⁻¹
  have hxy : x * y * x = y⁻¹ * x⁻¹ * y⁻¹ := by
    calc x * y * x = (x * y) * (x * y) * y⁻¹ := by group
      _ = (x * y)⁻¹ * y⁻¹ := by rw [hsq_inv (x * y)]
      _ = y⁻¹ * x⁻¹ * y⁻¹ := by rw [mul_inv_rev]
  have hxy_inv : x * y⁻¹ * x = y * x⁻¹ * y := by
    calc x * y⁻¹ * x = (x * y⁻¹) * (x * y⁻¹) * y := by group
      _ = (x * y⁻¹)⁻¹ * y := by rw [hsq_inv (x * y⁻¹)]
      _ = y * x⁻¹ * y := by rw [mul_inv_rev, inv_inv]
  change x * (y * x * y⁻¹) = (y * x * y⁻¹) * x
  calc x * (y * x * y⁻¹) = (x * y * x) * y⁻¹ := by group
    _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by rw [hxy]; group
    _ = (y * y) * x⁻¹ * y := by rw [hinv_sq y, hsq_inv y]
    _ = y * (y * x⁻¹ * y) := by group
    _ = y * (x * y⁻¹ * x) := by rw [← hxy_inv]
    _ = (y * x * y⁻¹) * x := by group

/-- **2-Engel identity in exponent $3$**: if every element of $G$ satisfies $g^3 = 1$, then
$[[x, y], x] = 1$ for all $x, y \in G$. -/
theorem commutator_right_self_eq_one_of_pow_three_eq_one {G : Type*} [Group G]
    (h3 : ∀ g : G, g ^ 3 = 1) (x y : G) : ⁅⁅x, y⁆, x⁆ = 1 := by
  have hc : Commute x (y * x⁻¹ * y⁻¹) := by
    simpa only [inv_inv] using (commute_conj_of_pow_three_eq_one h3 x⁻¹ y).inv_left
  have hcomm : Commute ⁅x, y⁆ x := by
    rw [commutatorElement_def]
    simpa only [mul_assoc] using (Commute.refl x).mul_left hc.symm
  rw [commutatorElement_def, hcomm.eq]
  group

private theorem commute_commutator_left_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (a b : G) : Commute a ⁅a, b⁆ := by
  have h := he a b
  rw [commutatorElement_def] at h
  exact (show ⁅a, b⁆ * a = a * ⁅a, b⁆ from by
    calc ⁅a, b⁆ * a = (⁅a, b⁆ * a * ⁅a, b⁆⁻¹ * a⁻¹) * (a * ⁅a, b⁆) := by group
      _ = a * ⁅a, b⁆ := by rw [h, one_mul]).symm

private theorem commute_commutator_right_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (a b : G) : Commute b ⁅a, b⁆ := by
  have hinv : ⁅b, a⁆⁻¹ = ⁅a, b⁆ := by rw [commutatorElement_def, commutatorElement_def]; group
  simpa only [hinv] using (commute_commutator_left_of_engel2 he b a).inv_right

private theorem commutator_inv_left_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (a b : G) : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have hc := commute_commutator_left_of_engel2 he a b
  calc ⁅a⁻¹, b⁆ = a⁻¹ * (⁅a, b⁆⁻¹ * a) := by
        rw [commutatorElement_def, commutatorElement_def]
        group
    _ = a⁻¹ * (a * ⁅a, b⁆⁻¹) := by rw [hc.inv_right.symm.eq]
    _ = ⁅a, b⁆⁻¹ := by group

private theorem commutator_three_commutes_first {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (a b c : G) : Commute a ⁅b, ⁅a, c⁆⁆ := by
  have h1 := commute_commutator_left_of_engel2 he a (b * c)
  rw [show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]; group] at h1
  have h2 := commute_commutator_left_of_engel2 he a b
  have h3 : Commute a (b * ⁅a, c⁆ * b⁻¹) := mul_left_cancel (a := ⁅a, b⁆) <| by
    calc ⁅a, b⁆ * (a * (b * ⁅a, c⁆ * b⁻¹))
        = (a * ⁅a, b⁆) * (b * ⁅a, c⁆ * b⁻¹) := by rw [← mul_assoc, h2.eq]
      _ = (⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹)) * a := by rw [mul_assoc, h1.eq]
      _ = ⁅a, b⁆ * ((b * ⁅a, c⁆ * b⁻¹) * a) := mul_assoc _ _ _
  rw [show b * ⁅a, c⁆ * b⁻¹ = ⁅b, ⁅a, c⁆⁆ * ⁅a, c⁆ by
    rw [commutatorElement_def]; group] at h3
  have h4 := commute_commutator_left_of_engel2 he a c
  exact mul_right_cancel (b := ⁅a, c⁆) <| by
    calc (a * ⁅b, ⁅a, c⁆⁆) * ⁅a, c⁆ = (⁅b, ⁅a, c⁆⁆ * ⁅a, c⁆) * a := by rw [mul_assoc, h3.eq]
      _ = (⁅b, ⁅a, c⁆⁆ * a) * ⁅a, c⁆ := by rw [mul_assoc, ← h4.eq, ← mul_assoc]

private theorem commutator_three_swap_right_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (x y z : G) : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆⁻¹ := by
  -- Step 1: Establish commutativity among `x, y, z` and the nested commutators `u, v, w, t`.
  have hcomm_third : ∀ p q r : G, Commute r ⁅q, ⁅p, r⁆⁆ := fun p q r ↦ by
    have h := commutator_three_commutes_first he r q p
    have h' : ⁅q, ⁅r, p⁆⁆ = ⁅q, ⁅p, r⁆⁆⁻¹ := by
      have hinv : ⁅r, p⁆ = ⁅p, r⁆⁻¹ := by rw [commutatorElement_def, commutatorElement_def]; group
      calc ⁅q, ⁅r, p⁆⁆ = ⁅⁅p, r⁆⁻¹, q⁆⁻¹ := by
            rw [hinv, commutatorElement_def, commutatorElement_def]; group
        _ = ⁅⁅p, r⁆, q⁆ := by rw [commutator_inv_left_of_engel2 he, inv_inv]
        _ = ⁅q, ⁅p, r⁆⁆⁻¹ := by rw [commutatorElement_def, commutatorElement_def]; group
    rw [h'] at h
    simpa only [inv_inv] using h.inv_right
  set u := ⁅x, y⁆
  set v := ⁅x, z⁆
  set w := ⁅y, v⁆
  set t := ⁅z, u⁆
  have hwy : Commute y w := commute_commutator_left_of_engel2 he y v
  have hwz : Commute z w := hcomm_third x y z
  have hwx : Commute x w := commutator_three_commutes_first he x y z
  have hwu : Commute u w := by
    rw [show u = x * y * x⁻¹ * y⁻¹ from commutatorElement_def x y]
    exact ((hwx.mul_left hwy).mul_left hwx.inv_left).mul_left hwy.inv_left
  have hty : Commute y t := hcomm_third x z y
  have huy : Commute y u := commute_commutator_right_of_engel2 he x y
  have hvz : Commute z v := commute_commutator_right_of_engel2 he x z
  have hyz_comm : Commute (y * z) (u * w * v) := by
    rw [show u * w * v = ⁅x, y * z⁆ by
      simp only [u, v, w, commutatorElement_def]
      group]
    exact commute_commutator_right_of_engel2 he x (y * z)
  -- Step 2: Conjugate `u * w * v = [x, y * z]` by `y * z` to obtain `t * w = 1`.
  have hconj_u : (y * z) * u * (y * z)⁻¹ = t * u := by
    have hzu : z * u * z⁻¹ = t * u := by rw [show t = ⁅z, u⁆ from rfl, commutatorElement_def]; group
    calc (y * z) * u * (y * z)⁻¹ = y * (t * u) * y⁻¹ := by rw [← hzu]; group
      _ = t * (y * u) * y⁻¹ := by rw [← mul_assoc, hty.eq]; group
      _ = t * u := by rw [huy.eq]; group
  have hconj_v : (y * z) * v * (y * z)⁻¹ = w * v := by
    have hyv : y * v * y⁻¹ = w * v := by rw [show w = ⁅y, v⁆ from rfl, commutatorElement_def]; group
    calc (y * z) * v * (y * z)⁻¹ = y * ((v * z) * z⁻¹) * y⁻¹ := by rw [← hvz.eq]; group
      _ = w * v := by rw [← hyv]; group
  have hconj_w : (y * z) * w * (y * z)⁻¹ = w := by
    calc (y * z) * w * (y * z)⁻¹ = (w * (y * z)) * (y * z)⁻¹ := by rw [(hwy.mul_left hwz).eq]
      _ = w := by group
  have htw1 : t * w = 1 := mul_right_cancel (b := u * w * v) <| by
    calc (t * w) * (u * w * v) = t * (w * u) * w * v := by group
      _ = t * (u * w) * w * v := by rw [← hwu.eq]
      _ = ((y * z) * u * (y * z)⁻¹) * ((y * z) * w * (y * z)⁻¹) *
            ((y * z) * v * (y * z)⁻¹) := by rw [hconj_u, hconj_w, hconj_v]; group
      _ = (y * z) * (u * w * v) * (y * z)⁻¹ := by group
      _ = 1 * (u * w * v) := by rw [hyz_comm.eq]; group
  have ht_eq : t = ⁅⁅x, y⁆, z⁆⁻¹ := by
    simp only [t, u, commutatorElement_def]
    group
  have hw_eq : w = ⁅⁅x, z⁆, y⁆⁻¹ := by
    simp only [w, v, commutatorElement_def]
    group
  rw [ht_eq, hw_eq] at htw1
  calc ⁅⁅x, y⁆, z⁆ = ⁅⁅x, y⁆, z⁆ * (⁅⁅x, y⁆, z⁆⁻¹ * ⁅⁅x, z⁆, y⁆⁻¹) := by rw [htw1, mul_one]
    _ = ⁅⁅x, z⁆, y⁆⁻¹ := by group

private theorem commutator_three_swap_left_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (x y z : G) : ⁅⁅y, x⁆, z⁆ = ⁅⁅x, y⁆, z⁆⁻¹ := by
  rw [show ⁅y, x⁆ = ⁅x, y⁆⁻¹ by rw [commutatorElement_def, commutatorElement_def]; group,
    commutator_inv_left_of_engel2 he]

private theorem commutator_three_cyclic_of_engel2 {G : Type*} [Group G]
    (he : ∀ a b : G, ⁅⁅a, b⁆, a⁆ = 1) (x y z : G) : ⁅⁅x, y⁆, z⁆ = ⁅⁅y, z⁆, x⁆ := by
  calc ⁅⁅x, y⁆, z⁆ = ⁅⁅y, x⁆, z⁆⁻¹ := by rw [commutator_three_swap_left_of_engel2 he x y z, inv_inv]
    _ = ⁅⁅y, z⁆, x⁆ := by rw [commutator_three_swap_right_of_engel2 he y z x]

/-- **Levi–van der Waerden 4-fold commutator vanishing**: in any group of exponent dividing $3$,
every 4-fold left-normed commutator vanishes: $[[[x, y], z], w] = 1$. -/
theorem commutator_four_eq_one_of_pow_three_eq_one {G : Type*} [Group G]
    (h3 : ∀ g : G, g ^ 3 = 1) (x y z w : G) : ⁅⁅⁅x, y⁆, z⁆, w⁆ = 1 := by
  have he := commutator_right_self_eq_one_of_pow_three_eq_one h3
  have hpair : ∀ a b c d : G, ⁅⁅⁅a, b⁆, c⁆, d⁆ = ⁅⁅c, d⁆, ⁅a, b⁆⁆ := fun a b c d ↦
    commutator_three_cyclic_of_engel2 he ⁅a, b⁆ c d
  -- Step 1: Adjacent transpositions invert the 4-fold commutator.
  have hswap12 : ∀ a b c d : G, ⁅⁅⁅b, a⁆, c⁆, d⁆ = ⁅⁅⁅a, b⁆, c⁆, d⁆⁻¹ := fun a b c d ↦ by
    rw [commutator_three_swap_left_of_engel2 he a b c, commutator_inv_left_of_engel2 he]
  have hswap23 : ∀ a b c d : G, ⁅⁅⁅a, c⁆, b⁆, d⁆ = ⁅⁅⁅a, b⁆, c⁆, d⁆⁻¹ := fun a b c d ↦ by
    rw [commutator_three_swap_right_of_engel2 he a c b, commutator_inv_left_of_engel2 he]
  have hswap34 : ∀ a b c d : G, ⁅⁅⁅a, b⁆, d⁆, c⁆ = ⁅⁅⁅a, b⁆, c⁆, d⁆⁻¹ := fun a b c d ↦ by
    rw [hpair a b d c, hpair a b c d,
      show ⁅d, c⁆ = ⁅c, d⁆⁻¹ by rw [commutatorElement_def, commutatorElement_def]; group,
      commutator_inv_left_of_engel2 he]
  -- Step 2: Compare even-permutation invariance with pair-swap skew-symmetry to get `u^2 = 1`.
  have heven_perm : ⁅⁅⁅x, y⁆, z⁆, w⁆ = ⁅⁅⁅z, w⁆, x⁆, y⁆ := by
    calc ⁅⁅⁅x, y⁆, z⁆, w⁆ = ⁅⁅⁅x, z⁆, y⁆, w⁆⁻¹ := by rw [hswap23 x y z w, inv_inv]
      _ = ⁅⁅⁅z, x⁆, y⁆, w⁆ := by rw [hswap12 z x y w, inv_inv]
      _ = ⁅⁅⁅z, x⁆, w⁆, y⁆⁻¹ := by rw [hswap34 z x y w, inv_inv]
      _ = ⁅⁅⁅z, w⁆, x⁆, y⁆ := by rw [hswap23 z w x y, inv_inv]
  have hodd_pair : ⁅⁅⁅x, y⁆, z⁆, w⁆ = ⁅⁅⁅z, w⁆, x⁆, y⁆⁻¹ := by
    rw [hpair x y z w, hpair z w x y, commutatorElement_def, commutatorElement_def]
    group
  set u := ⁅⁅⁅x, y⁆, z⁆, w⁆
  have hu_sq : u * u = 1 :=
    eq_inv_iff_mul_eq_one.mp (hodd_pair.trans (congrArg Inv.inv heven_perm.symm))
  have hu_cube : u * u * u = 1 := by simpa only [pow_three, mul_assoc] using h3 u
  calc u = (u * u) * u := by rw [hu_sq, one_mul]
    _ = 1 := hu_cube

/-- **Levi–van der Waerden theorem (1933)**: every group (not assumed finite) in which $g^3 = 1$
for all $g$ is nilpotent of nilpotency class at most $3$. -/
theorem isNilpotent_and_nilpotencyClass_le_three_of_pow_three_eq_one {G : Type*} [Group G]
    (h3 : ∀ g : G, g ^ 3 = 1) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 3 := by
  let Z := Subgroup.center G
  have h4 : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ ∈ Z := fun x y z ↦ Subgroup.mem_center_iff.mpr fun w ↦ by
    have h := commutator_four_eq_one_of_pow_three_eq_one h3 x y z w
    rw [commutatorElement_def] at h
    calc w * ⁅⁅x, y⁆, z⁆
        = (⁅⁅x, y⁆, z⁆ * w * ⁅⁅x, y⁆, z⁆⁻¹ * w⁻¹)⁻¹ * (⁅⁅x, y⁆, z⁆ * w) := by group
      _ = ⁅⁅x, y⁆, z⁆ * w := by rw [h, inv_one, one_mul]
  let Z2 : Subgroup G :=
    { carrier := {g : G | ∀ z : G, ⁅g, z⁆ ∈ Z}
      one_mem' := fun z ↦ by
        rw [commutatorElement_def]
        group
        exact Z.one_mem
      mul_mem' := fun {a b} ha hb z ↦ by
        rw [show ⁅a * b, z⁆ = (a * ⁅b, z⁆ * a⁻¹) * ⁅a, z⁆ by
          rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]; group]
        have hconj : a * ⁅b, z⁆ * a⁻¹ = ⁅b, z⁆ := by
          rw [Subgroup.mem_center_iff.mp (hb z) a]
          group
        rw [hconj]
        exact Z.mul_mem (hb z) (ha z)
      inv_mem' := fun {a} ha z ↦ by
        rw [show ⁅a⁻¹, z⁆ = a⁻¹ * ⁅a, z⁆⁻¹ * a by
          rw [commutatorElement_def, commutatorElement_def]; group]
        have hconj : a⁻¹ * ⁅a, z⁆⁻¹ * a = ⁅a, z⁆⁻¹ := by
          rw [Subgroup.mem_center_iff.mp (Z.inv_mem (ha z)) a⁻¹]
          group
        rw [hconj]
        exact Z.inv_mem (ha z) }
  have hlcs1 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 ≤ Z2 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    exact h4 x y
  have hlcs2 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 ≤ Z := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g hg z _
    exact hlcs1 hg z
  have hlcs3 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3 = ⊥ :=
    Subgroup.lowerCentralSeries_succ_eq_bot ⊤ hlcs2
  have hnil : Group.IsNilpotent G :=
    Group.IsNilpotent.mk ⟨3,
      Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp hlcs3⟩
  exact ⟨hnil, (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := G)).mp hlcs3⟩

/-- **Element-order nilpotency class bounds**: for any finite group $G$,
1. `maxElementOrder G = 1 ↔ Subsingleton G`,
2. `maxElementOrder G ≤ 2` implies $G$ is nilpotent of class at most $1$, and
3. `maxElementOrder G ≤ 3` with `2 ∉ Monoid.primeSpectrum G` implies $g^3 = 1$ for all $g \in G$
   and $G$ is nilpotent of class at most $3$. -/
theorem shenShi_maxElementOrder_bounds_groupClass {G : Type*} [Group G] [Finite G] :
    (maxElementOrder G = 1 ↔ Subsingleton G) ∧
    (maxElementOrder G ≤ 2 → Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 1) ∧
    (maxElementOrder G ≤ 3 → 2 ∉ Monoid.primeSpectrum G →
      (∀ g : G, g ^ 3 = 1) ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 3) :=
  ⟨maxElementOrder_eq_one_iff G,
    isNilpotent_and_nilpotencyClass_le_one_of_maxElementOrder_le_two,
    fun h3 hno2 ↦
      have hpow := pow_three_eq_one_of_maxElementOrder_le_three h3 hno2
      ⟨hpow, isNilpotent_and_nilpotencyClass_le_three_of_pow_three_eq_one hpow⟩⟩

private theorem two_mul_card_le_sum_multiset (c : Multiset ℕ) (htwo : ∀ m ∈ c, 2 ≤ m) :
    2 * c.card ≤ c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := htwo a (Multiset.mem_cons_self a s)
    have hs : 2 * s.card ≤ s.sum := ih fun m hm ↦ htwo m (Multiset.mem_cons_of_mem hm)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem orderOf_mem_1235_alternatingGroup_fin_five (σ : alternatingGroup (Fin 5)) :
    orderOf σ ∈ ({1, 2, 3, 5} : Set ℕ) := by
  have hsign : Equiv.Perm.sign (σ : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp σ.2
  have hord : orderOf σ = (σ : Equiv.Perm (Fin 5)).cycleType.lcm := by
    rw [Subgroup.orderOf_mk, Equiv.Perm.lcm_cycleType]
  set c := (σ : Equiv.Perm (Fin 5)).cycleType
  have hsum : c.sum ≤ 5 := by
    simpa only [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le (σ : Equiv.Perm (Fin 5))
  have htwo : ∀ m ∈ c, 2 ≤ m := fun _ hm ↦ Equiv.Perm.two_le_of_mem_cycleType hm
  have hparity : Even (c.sum + c.card) :=
    (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp
      (by rw [← Equiv.Perm.sign_of_cycleType, hsign])
  have hcard_le : c.card ≤ 2 := by
    have := two_mul_card_le_sum_multiset c htwo
    omega
  rw [hord]
  rcases hcard : c.card with _ | _ | _ | k
  · simp [Multiset.card_eq_zero.mp hcard]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    rw [ha] at hsum htwo hparity ⊢
    have ha2 : 2 ≤ a := htwo a (by simp)
    have ha5 : a ≤ 5 := by simpa only [Multiset.sum_singleton] using hsum
    rw [Multiset.sum_singleton, Multiset.card_singleton] at hparity
    rcases hparity with ⟨r, hr⟩
    rcases (by omega : a = 3 ∨ a = 5) with rfl | rfl <;>
      simp only [Multiset.lcm_singleton, normalize_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;>
      decide
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
    rw [hab] at hsum htwo hparity ⊢
    have ha2 : 2 ≤ a := htwo a (by simp)
    have hb2 : 2 ≤ b := htwo b (by simp)
    have hab5 : a + b ≤ 5 := by simpa only [Multiset.sum_pair] using hsum
    rw [Multiset.sum_pair, Multiset.card_pair] at hparity
    rcases hparity with ⟨r, hr⟩
    rcases (by omega : a = 2 ∧ b = 2) with ⟨rfl, rfl⟩
    simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton,
      normalize_eq, lcm_eq_nat_lcm, Nat.lcm_self, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · omega

private def a5Involution : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    rfl⟩

private def a5ThreeCycle : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    rfl⟩

private def a5FiveCycle : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    rfl⟩

private lemma orderOf_eq_prime_of_pow_eq_one_of_apply_zero_ne {p : ℕ} (hp : p.Prime)
    {σ : alternatingGroup (Fin 5)} (hpow : σ ^ p = 1)
    (h0 : (σ : Equiv.Perm (Fin 5)) 0 ≠ 0) : orderOf σ = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (mt orderOf_eq_one_iff.mp fun h ↦
      h0 (congrArg (fun π : alternatingGroup (Fin 5) ↦ (π : Equiv.Perm (Fin 5)) 0) h))

private theorem orderOf_a5Involution : orderOf a5Involution = 2 :=
  orderOf_eq_prime_of_pow_eq_one_of_apply_zero_ne Nat.prime_two
    (Subtype.ext (by ext i; fin_cases i <;> decide)) (by decide)

private theorem orderOf_a5ThreeCycle : orderOf a5ThreeCycle = 3 :=
  orderOf_eq_prime_of_pow_eq_one_of_apply_zero_ne Nat.prime_three
    (Subtype.ext (by ext i; fin_cases i <;> decide)) (by decide)

private theorem orderOf_a5FiveCycle : orderOf a5FiveCycle = 5 :=
  orderOf_eq_prime_of_pow_eq_one_of_apply_zero_ne (by decide : Nat.Prime 5)
    (Subtype.ext (by ext i; fin_cases i <;> decide)) (by decide)

/-- The order spectrum of the alternating group $A_5$ is $\{1, 2, 3, 5\}$. -/
theorem orderSpectrum_alternatingGroup_fin_five :
    Monoid.orderSpectrum (alternatingGroup (Fin 5)) = {1, 2, 3, 5} := by
  ext n
  refine ⟨fun ⟨σ, _, h⟩ ↦ h ▸ orderOf_mem_1235_alternatingGroup_fin_five σ, fun hn ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact Monoid.one_mem_orderSpectrum _
  · exact ⟨a5Involution, isOfFinOrder_of_finite _, orderOf_a5Involution⟩
  · exact ⟨a5ThreeCycle, isOfFinOrder_of_finite _, orderOf_a5ThreeCycle⟩
  · exact ⟨a5FiveCycle, isOfFinOrder_of_finite _, orderOf_a5FiveCycle⟩

/-- The prime spectrum of $A_5$ is $\{2, 3, 5\}$. -/
theorem primeSpectrum_alternatingGroup_fin_five :
    Monoid.primeSpectrum (alternatingGroup (Fin 5)) = {2, 3, 5} := by
  ext p
  rw [Monoid.mem_primeSpectrum_iff, orderSpectrum_alternatingGroup_fin_five]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hp⟩ ↦ ?_, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl
    · exact (Nat.not_prime_one hp).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), Nat.prime_two⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Nat.prime_three⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by decide⟩

/-- The maximum element order of $A_5$ is $5$. -/
theorem maxElementOrder_alternatingGroup_fin_five :
    maxElementOrder (alternatingGroup (Fin 5)) = 5 := by
  refine le_antisymm (maxElementOrder_le_iff.mpr fun σ ↦ ?_) ?_
  · have h := orderOf_mem_1235_alternatingGroup_fin_five σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega
  · calc 5 = orderOf a5FiveCycle := orderOf_a5FiveCycle.symm
      _ ≤ maxElementOrder (alternatingGroup (Fin 5)) := orderOf_le_maxElementOrder a5FiveCycle

/-- The Gruenberg–Kegel prime graph of $A_5$ is completely edgeless (`⊥`), having three isolated
vertices $2, 3, 5$. -/
theorem primeGraph_alternatingGroup_fin_five_eq_bot :
    Monoid.primeGraph (alternatingGroup (Fin 5)) = ⊥ := by
  ext u v
  simp only [Monoid.primeGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hmul
  set p : ℕ := u.1
  set q : ℕ := v.1
  have hp : p ∈ Monoid.primeSpectrum (alternatingGroup (Fin 5)) := u.2
  have hq : q ∈ Monoid.primeSpectrum (alternatingGroup (Fin 5)) := v.2
  have hpq : p * q ∈ Monoid.orderSpectrum (alternatingGroup (Fin 5)) := hmul
  have hne' : p ≠ q := hne
  rw [primeSpectrum_alternatingGroup_fin_five] at hp hq
  rw [orderSpectrum_alternatingGroup_fin_five] at hpq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hpq
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    rw [hp, hq] at hne' hpq <;> omega

/-- The Gruenberg–Kegel prime graph of $A_5$ is disconnected. -/
theorem not_connected_primeGraph_alternatingGroup_fin_five :
    ¬ (Monoid.primeGraph (alternatingGroup (Fin 5))).Connected := fun hconn ↦ by
  have h2 : (2 : ℕ) ∈ Monoid.primeSpectrum (alternatingGroup (Fin 5)) := by
    rw [primeSpectrum_alternatingGroup_fin_five]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have h3 : (3 : ℕ) ∈ Monoid.primeSpectrum (alternatingGroup (Fin 5)) := by
    rw [primeSpectrum_alternatingGroup_fin_five]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  obtain ⟨w⟩ := hconn ⟨2, h2⟩ ⟨3, h3⟩
  cases w with
  | cons hadj _ =>
    rw [primeGraph_alternatingGroup_fin_five_eq_bot] at hadj
    exact hadj

end MaxOrderClassAndA5

/-! ### 4. Concrete non-vacuity checks -/

section Witnesses

private theorem apply_four_eq_four_of_mem_centralizer_a5Involution
    {g : alternatingGroup (Fin 5)}
    (hg : g ∈ Subgroup.centralizer ({a5Involution} : Set (alternatingGroup (Fin 5)))) :
    (g : Equiv.Perm (Fin 5)) 4 = 4 := by
  have hcomm : (a5Involution : Equiv.Perm (Fin 5)) * (g : Equiv.Perm (Fin 5)) =
      (g : Equiv.Perm (Fin 5)) * (a5Involution : Equiv.Perm (Fin 5)) :=
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hg a5Involution (Set.mem_singleton _))
  have hfix := congrArg (fun π ↦ π 4) hcomm
  have ht4 : (a5Involution : Equiv.Perm (Fin 5)) 4 = 4 := by decide
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht4] at hfix
  generalize (g : Equiv.Perm (Fin 5)) 4 = j at hfix
  fin_cases j <;> revert hfix <;> decide

private theorem eq_one_of_mem_centralizer_a5Involution_of_apply_zero
    {g : alternatingGroup (Fin 5)}
    (hg : g ∈ Subgroup.centralizer ({a5Involution} : Set (alternatingGroup (Fin 5))))
    (h0 : (g : Equiv.Perm (Fin 5)) 0 = 0) : g = 1 := by
  have hcomm : (a5Involution : Equiv.Perm (Fin 5)) * (g : Equiv.Perm (Fin 5)) =
      (g : Equiv.Perm (Fin 5)) * (a5Involution : Equiv.Perm (Fin 5)) :=
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hg a5Involution (Set.mem_singleton _))
  have h4 := apply_four_eq_four_of_mem_centralizer_a5Involution hg
  have h1 : (g : Equiv.Perm (Fin 5)) 1 = 1 := by
    have hfix := congrArg (fun π ↦ π 0) hcomm
    have ht0 : (a5Involution : Equiv.Perm (Fin 5)) 0 = 1 := by decide
    simpa only [Equiv.Perm.mul_apply, ht0, h0] using hfix.symm
  have h2_cases : (g : Equiv.Perm (Fin 5)) 2 = 2 ∨ (g : Equiv.Perm (Fin 5)) 2 = 3 := by
    have hne0 : (g : Equiv.Perm (Fin 5)) 2 ≠ 0 := fun h ↦
      absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans h0.symm)) (by decide)
    have hne1 : (g : Equiv.Perm (Fin 5)) 2 ≠ 1 := fun h ↦
      absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans h1.symm)) (by decide)
    have hne4 : (g : Equiv.Perm (Fin 5)) 2 ≠ 4 := fun h ↦
      absurd ((g : Equiv.Perm (Fin 5)).injective (h.trans h4.symm)) (by decide)
    generalize (g : Equiv.Perm (Fin 5)) 2 = j at hne0 hne1 hne4
    fin_cases j
    · exact absurd rfl hne0
    · exact absurd rfl hne1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne4
  have h3 : (g : Equiv.Perm (Fin 5)) 3 =
      (a5Involution : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5)) 2) := by
    have hfix := congrArg (fun π ↦ π 2) hcomm
    have ht2 : (a5Involution : Equiv.Perm (Fin 5)) 2 = 3 := by decide
    simpa only [Equiv.Perm.mul_apply, ht2] using hfix.symm
  rcases h2_cases with h2 | h2
  · have h3' : (g : Equiv.Perm (Fin 5)) 3 = 3 := by
      rw [h3, h2]
      decide
    apply Subtype.ext
    ext i
    fin_cases i <;> dsimp <;> simp only [h0, h1, h2, h3', h4] <;> decide
  · exfalso
    have h3' : (g : Equiv.Perm (Fin 5)) 3 = 2 := by
      rw [h3, h2]
      decide
    have hswap : (g : Equiv.Perm (Fin 5)) = Equiv.swap 2 3 := by
      ext i
      fin_cases i <;> dsimp <;> simp only [h0, h1, h2, h3', h4] <;> decide
    have hsign : Equiv.Perm.sign (g : Equiv.Perm (Fin 5)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp g.2
    rw [hswap, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)] at hsign
    exact absurd hsign (by decide)

-- Private non-vacuity check on `A_5`: simple of order 60 with involution centralizer of order 4.
private theorem brauerFowlerWitness_alternatingGroup_fin_five :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      Nat.card (alternatingGroup (Fin 5)) = 60 ∧
      ∃ t : alternatingGroup (Fin 5), orderOf t = 2 ∧
        Nat.card (Subgroup.centralizer ({t} : Set (alternatingGroup (Fin 5)))) = 4 ∧
        Nat.card (alternatingGroup (Fin 5)) ≤
          (Nat.card
            (Subgroup.centralizer ({t} : Set (alternatingGroup (Fin 5)))) ^ 2).factorial := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hcard_a5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h2 : 2 * Nat.card (alternatingGroup (Fin 5)) = Nat.card (Equiv.Perm (Fin 5)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact two_mul_card_alternatingGroup
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rfl
    omega
  refine ⟨hsimple, hcard_a5, a5Involution, orderOf_a5Involution, ?_,
    natCard_le_factorial_sq_centralizer_of_isSimpleGroup orderOf_a5Involution⟩
  set C := Subgroup.centralizer ({a5Involution} : Set (alternatingGroup (Fin 5)))
  have hle : Nat.card C ≤ 4 := by
    have h0_lt : ∀ g : C, ((g.1 : Equiv.Perm (Fin 5)) 0).val < 4 := fun g ↦ by
      have h4 := apply_four_eq_four_of_mem_centralizer_a5Involution g.2
      have hne4 : (g.1 : Equiv.Perm (Fin 5)) 0 ≠ 4 := fun h ↦
        absurd ((g.1 : Equiv.Perm (Fin 5)).injective (h.trans h4.symm)) (by decide)
      have hlt5 := ((g.1 : Equiv.Perm (Fin 5)) 0).isLt
      have hval_ne : ((g.1 : Equiv.Perm (Fin 5)) 0).val ≠ 4 := fun hv ↦ hne4 (Fin.ext hv)
      omega
    let ev : C → Fin 4 := fun g ↦ ⟨((g.1 : Equiv.Perm (Fin 5)) 0).val, h0_lt g⟩
    have hev_inj : Function.Injective ev := fun g₁ g₂ hEq ↦ by
      have hval : (g₁.1 : Equiv.Perm (Fin 5)) 0 = (g₂.1 : Equiv.Perm (Fin 5)) 0 :=
        Fin.ext (congrArg (fun x : Fin 4 ↦ x.val) hEq)
      exact inv_mul_eq_one.mp (Subtype.ext <|
        eq_one_of_mem_centralizer_a5Involution_of_apply_zero (g₁⁻¹ * g₂).2 (by
          change ((g₁.1 : Equiv.Perm (Fin 5))⁻¹ * (g₂.1 : Equiv.Perm (Fin 5))) 0 = 0
          rw [Equiv.Perm.mul_apply, ← hval]
          exact (g₁.1 : Equiv.Perm (Fin 5)).symm_apply_apply 0))
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ev hev_inj
  have hge : 4 ≤ Nat.card C := by
    let s2 : alternatingGroup (Fin 5) := ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
      rfl⟩
    let s3 : alternatingGroup (Fin 5) := ⟨Equiv.swap (0 : Fin 5) 3 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
      rfl⟩
    have hm1 : a5Involution ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
    have hm2 : s2 ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      apply Subtype.ext
      ext i
      fin_cases i <;> decide
    have hm3 : s3 ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      apply Subtype.ext
      ext i
      fin_cases i <;> decide
    let ι : Fin 4 → C := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨1, C.one_mem⟩ | ⟨1, _⟩ => ⟨a5Involution, hm1⟩
      | ⟨2, _⟩ => ⟨s2, hm2⟩ | ⟨3, _⟩ => ⟨s3, hm3⟩
    have hι_val : ∀ i : Fin 4, ((ι i).1 : Equiv.Perm (Fin 5)) 0 = ⟨i.val, by omega⟩ := fun i ↦ by
      fin_cases i <;> dsimp [ι, s2, s3, a5Involution] <;> decide
    have hι_inj : Function.Injective ι := fun i j hEq ↦ by
      have h0 := congrArg (fun x : C ↦ ((x.1 : Equiv.Perm (Fin 5)) 0).val) hEq
      have hi := hι_val i
      have hj := hι_val j
      rw [hi, hj] at h0
      exact Fin.ext h0
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ι hι_inj
  omega

-- Private non-vacuity check on `ℤ/6ℤ`: cyclic nilpotent group with `maxElementOrder = 6`.
private theorem nilpotentCyclicWitness_multiplicative_zmod_six :
    Group.IsNilpotent (Multiplicative (ZMod 6)) ∧
      IsCyclic (Multiplicative (ZMod 6)) ∧
      maxElementOrder (Multiplicative (ZMod 6)) = 6 ∧
      Monoid.primeGraph (Multiplicative (ZMod 6)) = ⊤ :=
  ⟨inferInstance, inferInstance,
    by simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using
      (maxElementOrder_eq_natCard_iff_isCyclic (Multiplicative (ZMod 6))).mpr inferInstance,
    primeGraph_multiplicative_zmod_six_eq_top⟩

end Witnesses

end PaperLib.GroupTheory.OrderOfElement

end
