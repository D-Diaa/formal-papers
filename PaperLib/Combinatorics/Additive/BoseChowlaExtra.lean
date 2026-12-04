module

public import PaperLib.Combinatorics.Additive.HigherSidon

import Mathlib.FieldTheory.Finite.Extension

/-!
# The Bose–Chowla Theorem and Signed-Sum Avoidance for $B_h$ Sets

This module proves the modular **Bose–Chowla theorem** (`FiniteField.exists_boseChowla_finset`,
`ZMod.exists_boseChowla_finset_of_isPrimePow`, `ZMod.exists_boseChowla_finset_two_pow`) via
discrete logarithms of affine translates $\theta + c$ ($c \in K$) of a multiplicative primitive
element $\theta$ of the degree-$k$ finite field extension $L / K$, together with the
signed-sum avoidance bridges for $B_h[1]$ sets containing $0$ and concrete witnesses and
sharpness counterexamples in $\mathbb{Z}/7\mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

* `FiniteField.exists_boseChowla_finset`: for every finite field `K` and integer `k ≥ 2`, there
  exists `S : Finset (ZMod (Nat.card K ^ k - 1))` of cardinality `Nat.card K + 1` with `0 ∈ S`,
  `1 ∈ S`, and `Set.IsAddSidonOfOrder (S : Set _) (k - 1) 1`.
* `ZMod.exists_boseChowla_finset_of_isPrimePow`, `ZMod.exists_boseChowla_finset_two_pow`:
  specializations for any prime power `IsPrimePow q` and for `q = 2 ^ t` (`t ≥ 1`).
* `ZMod.isAddSidon_of_boseChowla`: `k = 3` specialization yielding `Set.IsAddSidon` via
  `Set.isAddSidonOfOrder_two_one_iff_isAddSidon`.
* `Set.IsAddSidonOfOrder.sum_ne_sum_of_disjoint_of_card_le`,
  `Set.IsAddSidonOfOrder.sum_ne_sum_of_disjoint`, `Set.IsAddSidonOfOrder.sum_signed_ne_zero`:
  zero-padding bridges from $B_h[1]$ sets containing `0` to non-equality of disjoint subset sums
  and non-vanishing of nonempty `±1`-signed sums on subsets of size at most `h + 1`.
* `ZMod.isAddSidonOfOrder_boseChowla_seven`, `ZMod.sum_signed_ne_zero_boseChowla_seven`,
  `ZMod.not_isAddSidonOfOrder_seven`, `ZMod.exists_sum_signed_eq_zero_not_sidon`,
  `ZMod.not_exists_boseChowla_finset_one`, `Int.exists_sum_signed_eq_zero_of_zero_notMem`,
  `Int.exists_sum_signed_eq_zero_of_card_eq_add_two`: concrete witnesses in `ZMod 7` and
  `ℤ`, and hypothesis-sharpness counterexamples for `2 ≤ k`, the $B_h[1]$ assumption, `0 ∈ S`,
  and `I.card ≤ h + 1`.
-/

public section

open Finset

section OptionHelpers

private lemma filterMap_id_card_add_count_none {α : Type*} [DecidableEq α]
    (s : Multiset (Option α)) :
    (s.filterMap id).card + s.count none = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.count_cons_self, Multiset.card_cons]
      omega
    | some a =>
      rw [Multiset.filterMap_cons_some id (some a) s rfl]
      have hne : (none : Option α) ≠ some a := by simp
      rw [Multiset.count_cons_of_ne hne]
      simp only [Multiset.card_cons]
      omega

private lemma count_some_eq_count_filterMap_id {α : Type*} [DecidableEq α]
    (s : Multiset (Option α)) (a : α) :
    s.count (some a) = (s.filterMap id).count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | none =>
      have hne : (some a : Option α) ≠ none := by simp
      rw [Multiset.count_cons_of_ne hne, Multiset.filterMap_cons_none _ _ rfl, ih]
    | some b =>
      rw [Multiset.filterMap_cons_some id (some b) s rfl]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · have hne : (some a : Option α) ≠ some b := by simp [hab]
        rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_of_ne hab, ih]

private lemma eq_of_filterMap_id_eq_of_card_eq {α : Type*}
    {s₁ s₂ : Multiset (Option α)}
    (hfm : s₁.filterMap id = s₂.filterMap id) (hcard : s₁.card = s₂.card) :
    s₁ = s₂ := by
  classical
  ext x
  cases x with
  | none =>
    have h1 := filterMap_id_card_add_count_none s₁
    have h2 := filterMap_id_card_add_count_none s₂
    rw [hfm, hcard] at h1
    omega
  | some a =>
    rw [count_some_eq_count_filterMap_id, count_some_eq_count_filterMap_id, hfm]

end OptionHelpers

section BoseChowlaDefs

open Polynomial

private noncomputable def bcPoly {K : Type*} [Field K] (u : Multiset (Option K)) : K[X] :=
  ((u.filterMap (Option.map (-·))).map fun a ↦ X - C a).prod

private lemma natDegree_bcPoly_le {K : Type*} [Field K] (u : Multiset (Option K)) :
    (bcPoly u).natDegree ≤ u.card := by
  rw [bcPoly, natDegree_multiset_prod_X_sub_C_eq_card]
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.card_cons]
      omega
    | some c =>
      rw [Multiset.filterMap_cons_some (Option.map (-·)) (some c) u rfl]
      simp only [Multiset.card_cons]
      omega

private lemma bcPoly_roots_eq {K : Type*} [Field K] (u : Multiset (Option K)) :
    (bcPoly u).roots = (u.filterMap id).map (-·) := by
  rw [bcPoly, roots_multiset_prod_X_sub_C]
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.filterMap_cons_none _ _ rfl, ih]
    | some c =>
      rw [Multiset.filterMap_cons_some (Option.map (-·)) (some c) u rfl,
        Multiset.filterMap_cons_some id (some c) u rfl, Multiset.map_cons, ih]

private lemma aeval_bcPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : Lˣ) {N : ℕ} [NeZero N] (hord : orderOf θ = N)
    (f : Option K → ZMod N)
    (hf_none : f none = 0)
    (hf_some : ∀ c : K, ((θ ^ (f (some c)).val : Lˣ) : L) = (θ : L) + algebraMap K L c)
    (u : Multiset (Option K)) :
    Polynomial.aeval (θ : L) (bcPoly u) =
      ((θ ^ ((u.map f).sum).val : Lˣ) : L) := by
  have hmod : ∀ n : ℕ, θ ^ (n % N) = θ ^ n := fun n ↦ hord ▸ pow_mod_orderOf θ n
  have hpow : ∀ m : Multiset (ZMod N), (m.map fun x ↦ θ ^ x.val).prod = θ ^ m.sum.val := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, ← pow_add]
      rw [ZMod.val_add, hmod]
  have haev : ∀ v : Multiset (Option K),
      Polynomial.aeval (θ : L) (bcPoly v) = ((v.map fun o ↦ θ ^ (f o).val).prod : L) := by
    intro v
    induction v using Multiset.induction_on with
    | empty => simp [bcPoly]
    | cons x v ih =>
      cases x with
      | none =>
        have hbc : bcPoly (none ::ₘ v) = bcPoly v := by
          simp [bcPoly]
        rw [hbc, ih, Multiset.map_cons, Multiset.prod_cons, hf_none, ZMod.val_zero, pow_zero,
          one_mul]
      | some c =>
        have hbc : bcPoly (some c ::ₘ v) = (X - C (-c)) * bcPoly v := by
          simp [bcPoly]
        rw [hbc, map_mul, ih, map_sub, aeval_X, aeval_C, map_neg, sub_neg_eq_add,
          Multiset.map_cons, Multiset.prod_cons, Units.val_mul, hf_some c]
  rw [haev u]
  have h1 := hpow (u.map f)
  rw [Multiset.map_map] at h1
  exact_mod_cast congrArg Units.val h1

end BoseChowlaDefs

namespace FiniteField

/-- **Modular Bose–Chowla Theorem (finite-field form)**: for any finite field `K` and integer
`k ≥ 2`, there exists a subset `S ⊆ ZMod (Nat.card K ^ k - 1)` of cardinality `Nat.card K + 1`
containing `0` and `1` that is an additive $B_{k-1}[1]$ set. -/
theorem exists_boseChowla_finset (K : Type*) [Field K] [Finite K] {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (Nat.card K ^ k - 1)),
      S.card = Nat.card K + 1 ∧
      (0 : ZMod (Nat.card K ^ k - 1)) ∈ S ∧
      (1 : ZMod (Nat.card K ^ k - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (Nat.card K ^ k - 1))) (k - 1) 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let p : ℕ := ringChar K
  have hchar : CharP K p := ringChar.charP K
  have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have hfp : Fact p.Prime := ⟨hp_prime⟩
  have hk_ne : NeZero k := ⟨by omega⟩
  let L := FiniteField.Extension K p k
  let q : ℕ := Nat.card K
  have hq_ge : 2 ≤ q := Finite.one_lt_card
  let N : ℕ := q ^ k - 1
  have hqk_ge : 4 ≤ q ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  have hN_ge : 3 ≤ N := by omega
  have hN_ne : NeZero N := ⟨by omega⟩
  have hcard_L : Nat.card L = q ^ k := FiniteField.natCard_extension K p k
  have hcard_Lu : Nat.card Lˣ = N := by
    rw [Nat.card_units, hcard_L]
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord_θ : orderOf θ = N := by
    rw [← hcard_Lu]
    exact orderOf_eq_card_of_forall_mem_zpowers hθ_gen
  have hadj_top : IntermediateField.adjoin K {(θ : L)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    · let u : Lˣ := Units.mk0 x hx
      have hu : u ∈ Submonoid.powers θ :=
        mem_powers_iff_mem_zpowers.mpr (hθ_gen u)
      obtain ⟨m, hm⟩ := hu
      have hxm : (θ : L) ^ m = x :=
        (Units.val_pow_eq_pow_val θ m).symm.trans (congrArg Units.val hm)
      rw [← hxm]
      exact pow_mem (IntermediateField.subset_adjoin K {(θ : L)} (Set.mem_singleton _)) m
  have hdeg_min : (minpoly K (θ : L)).natDegree = k := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K (θ : L)), hadj_top,
      IntermediateField.finrank_top']
    exact FiniteField.finrank_extension K p k
  have hθ_add_ne : ∀ c : K, (θ : L) + algebraMap K L c ≠ 0 := by
    intro c hc
    have haev : Polynomial.aeval (θ : L) (Polynomial.X + Polynomial.C c) = 0 := by
      simp [hc]
    have hdvd : minpoly K (θ : L) ∣ Polynomial.X + Polynomial.C c :=
      minpoly.dvd K (θ : L) haev
    have hdeg_le : (minpoly K (θ : L)).natDegree ≤
        (Polynomial.X + Polynomial.C c).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_add_C_ne_zero c)
    rw [hdeg_min, Polynomial.natDegree_X_add_C] at hdeg_le
    omega
  have hlog : ∀ u : Lˣ, ∃ d : ZMod N, θ ^ d.val = u := by
    intro u
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hθ_gen u)
    change θ ^ m = u at hm
    refine ⟨(m : ZMod N), ?_⟩
    rw [ZMod.val_natCast, ← hord_θ, pow_mod_orderOf, hm]
  let f : Option K → ZMod N := fun o ↦ match o with
    | none => 0
    | some c => Classical.choose (hlog (Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c)))
  have hf_none : f none = 0 := rfl
  have hf_some_pow : ∀ c : K, θ ^ (f (some c)).val =
      Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c) := fun c ↦
    Classical.choose_spec (hlog (Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c)))
  have hf_some : ∀ c : K, ((θ ^ (f (some c)).val : Lˣ) : L) = (θ : L) + algebraMap K L c :=
    fun c ↦ congrArg Units.val (hf_some_pow c)
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ hfo
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some c₂ =>
        have h1 : ((θ ^ (f (some c₂)).val : Lˣ) : L) = 1 := by
          rw [← hfo, hf_none, ZMod.val_zero, pow_zero, Units.val_one]
        rw [hf_some c₂] at h1
        have hc : (θ : L) + algebraMap K L (c₂ - 1) = 0 := by
          rw [map_sub, map_one]
          linear_combination h1
        exact (hθ_add_ne (c₂ - 1) hc).elim
    | some c₁ =>
      cases o₂ with
      | none =>
        have h1 : ((θ ^ (f (some c₁)).val : Lˣ) : L) = 1 := by
          rw [hfo, hf_none, ZMod.val_zero, pow_zero, Units.val_one]
        rw [hf_some c₁] at h1
        have hc : (θ : L) + algebraMap K L (c₁ - 1) = 0 := by
          rw [map_sub, map_one]
          linear_combination h1
        exact (hθ_add_ne (c₁ - 1) hc).elim
      | some c₂ =>
        have h1 : ((θ ^ (f (some c₁)).val : Lˣ) : L) =
            ((θ ^ (f (some c₂)).val : Lˣ) : L) := by
          rw [hfo]
        rw [hf_some c₁, hf_some c₂, add_right_inj] at h1
        exact congrArg some ((algebraMap K L).injective h1)
  have hf_some_zero : f (some 0) = 1 := by
    have h1val : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
    have hpow1 : θ ^ (f (some 0)).val = θ ^ (1 : ZMod N).val := by
      rw [h1val, pow_one, hf_some_pow 0]
      ext
      simp
    have hmod : (f (some 0)).val = (1 : ZMod N).val := by
      have hlt1 : (f (some 0)).val < orderOf θ := hord_θ.symm ▸ ZMod.val_lt _
      have hlt2 : (1 : ZMod N).val < orderOf θ := hord_θ.symm ▸ ZMod.val_lt _
      exact pow_injOn_Iio_orderOf hlt1 hlt2 hpow1
    exact ZMod.val_injective N hmod
  let S : Finset (ZMod N) := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_eq_nat_card]
  · exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, hf_none⟩
  · exact Finset.mem_image.mpr ⟨some 0, Finset.mem_univ _, hf_some_zero⟩
  · rw [Set.isAddSidonOfOrder_iff]
    intro p₀ F hF
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    let g : ZMod N → Option K := fun x ↦
      if hx : ∃ o, f o = x then Classical.choose hx else none
    have hg_inv : ∀ x ∈ S, f (g x) = x := by
      intro x hxS
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hxS
      have hex : ∃ o', f o' = f o := ⟨o, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hm_pull : ∀ m ∈ F, (m.map g).map f = m := by
      intro m hm
      rw [Sym.map_map]
      conv_rhs => rw [← Sym.map_id m]
      exact Sym.map_congr fun x hx ↦ hg_inv x (Finset.mem_coe.mp ((hF m hm).1 x hx))
    let u₁ : Sym (Option K) (k - 1) := m₁.map g
    let u₂ : Sym (Option K) (k - 1) := m₂.map g
    have hu₁_map : u₁.map f = m₁ := hm_pull m₁ hm₁
    have hu₂_map : u₂.map f = m₂ := hm_pull m₂ hm₂
    have hsum : ((u₁ : Multiset (Option K)).map f).sum =
        ((u₂ : Multiset (Option K)).map f).sum := by
      rw [← Sym.coe_map, ← Sym.coe_map, hu₁_map, hu₂_map, (hF m₁ hm₁).2, (hF m₂ hm₂).2]
    have haev_eq :
        Polynomial.aeval (θ : L) (bcPoly (u₁ : Multiset (Option K)) -
          bcPoly (u₂ : Multiset (Option K))) = 0 := by
      rw [map_sub, aeval_bcPoly θ hord_θ f hf_none hf_some,
        aeval_bcPoly θ hord_θ f hf_none hf_some, hsum, sub_self]
    have hpoly_eq : bcPoly (u₁ : Multiset (Option K)) = bcPoly (u₂ : Multiset (Option K)) := by
      by_contra hne
      have hsub_ne :
          bcPoly (u₁ : Multiset (Option K)) - bcPoly (u₂ : Multiset (Option K)) ≠ 0 :=
        sub_ne_zero.mpr hne
      have hdvd : minpoly K (θ : L) ∣
          bcPoly (u₁ : Multiset (Option K)) - bcPoly (u₂ : Multiset (Option K)) :=
        minpoly.dvd K (θ : L) haev_eq
      have hdeg_le : (minpoly K (θ : L)).natDegree ≤
          (bcPoly (u₁ : Multiset (Option K)) - bcPoly (u₂ : Multiset (Option K))).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hsub_le : (bcPoly (u₁ : Multiset (Option K)) -
            bcPoly (u₂ : Multiset (Option K))).natDegree ≤ k - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_bcPoly_le _).trans_eq u₁.card_coe
        · exact (natDegree_bcPoly_le _).trans_eq u₂.card_coe
      rw [hdeg_min] at hdeg_le
      omega
    have hroots : (bcPoly (u₁ : Multiset (Option K))).roots =
        (bcPoly (u₂ : Multiset (Option K))).roots := congrArg Polynomial.roots hpoly_eq
    rw [bcPoly_roots_eq, bcPoly_roots_eq] at hroots
    have hfm : (u₁ : Multiset (Option K)).filterMap id =
        (u₂ : Multiset (Option K)).filterMap id :=
      Multiset.map_injective neg_injective hroots
    have hu_eq : u₁ = u₂ := Sym.ext (eq_of_filterMap_id_eq_of_card_eq hfm
      (u₁.card_coe.trans u₂.card_coe.symm))
    rw [← hu₁_map, ← hu₂_map, hu_eq]

end FiniteField

namespace ZMod

section BoseChowlaSpecializations

/-- **Modular Bose–Chowla Theorem (prime-power form)**: for every prime power `q` and integer
`k ≥ 2`, there exists `S : Finset (ZMod (q ^ k - 1))` of cardinality `q + 1` with `0 ∈ S`,
`1 ∈ S`, and `Set.IsAddSidonOfOrder (S : Set (ZMod (q ^ k - 1))) (k - 1) 1`. -/
theorem exists_boseChowla_finset_of_isPrimePow {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (q ^ k - 1)),
      S.card = q + 1 ∧
      (0 : ZMod (q ^ k - 1)) ∈ S ∧
      (1 : ZMod (q ^ k - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (q ^ k - 1))) (k - 1) 1 := by
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff q).mp hq
  have hfp : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (GaloisField p r) = q := by
    rw [GaloisField.card p (n := r) hr.ne', hpr]
  have hres := FiniteField.exists_boseChowla_finset (GaloisField p r) hk
  rwa [hcard] at hres

/-- **Modular Bose–Chowla Theorem (power-of-two form)**: for all `t ≥ 1` and `k ≥ 2`, there
exists `S : Finset (ZMod (2 ^ (t * k) - 1))` of cardinality `2 ^ t + 1` with `0 ∈ S`, `1 ∈ S`,
and `Set.IsAddSidonOfOrder (S : Set (ZMod (2 ^ (t * k) - 1))) (k - 1) 1`. -/
theorem exists_boseChowla_finset_two_pow {t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (2 ^ (t * k) - 1)),
      S.card = 2 ^ t + 1 ∧
      (0 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      (1 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (2 ^ (t * k) - 1))) (k - 1) 1 := by
  have hq : IsPrimePow (2 ^ t) := Nat.prime_two.isPrimePow.pow (by omega)
  have hres := exists_boseChowla_finset_of_isPrimePow hq hk
  rwa [← pow_mul] at hres

/-- **Bose–Chowla Sidon construction (`k = 3`)**: for every prime power `q`, there exists an
additive Sidon set `S : Finset (ZMod (q ^ 3 - 1))` of cardinality `q + 1` containing `0` and `1`. -/
theorem isAddSidon_of_boseChowla {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 3 - 1)),
      S.card = q + 1 ∧
      (0 : ZMod (q ^ 3 - 1)) ∈ S ∧
      (1 : ZMod (q ^ 3 - 1)) ∈ S ∧
      Set.IsAddSidon (S : Set (ZMod (q ^ 3 - 1))) := by
  obtain ⟨S, hcard, h0, h1, hsid⟩ :=
    exists_boseChowla_finset_of_isPrimePow hq (by decide : 2 ≤ 3)
  exact ⟨S, hcard, h0, h1, Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp hsid⟩

end BoseChowlaSpecializations

end ZMod

namespace Set

section SignedSumAvoidance

/-- Zero-padding disjointness bridge: in an additive commutative monoid, if `0 ∈ S` and
`S` is an additive $B_h[1]$ set, then any two disjoint nonempty finite subsets `P, Q ⊆ S` of
cardinality at most `h` have distinct sums. -/
theorem IsAddSidonOfOrder.sum_ne_sum_of_disjoint_of_card_le
    {α : Type*} [AddCommMonoid α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {P Q : Finset α} (hPQ : Disjoint P Q) (hP : (P : Set α) ⊆ S) (hQ : (Q : Set α) ⊆ S)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hPh : P.card ≤ h) (hQh : Q.card ≤ h) :
    ∑ x ∈ P, x ≠ ∑ y ∈ Q, y := by
  classical
  intro hsum
  let m₁ : Sym α h :=
    ⟨P.val + Multiset.replicate (h - P.card) 0, by simp [hPh]⟩
  let m₂ : Sym α h :=
    ⟨Q.val + Multiset.replicate (h - Q.card) 0, by simp [hQh]⟩
  have hm_mem : ∀ {R : Finset α} (hR : (R : Set α) ⊆ S) (hRh : R.card ≤ h) (a : α),
      a ∈ (Sym.mk (R.val + Multiset.replicate (h - R.card) 0) (by simp [hRh]) : Sym α h) →
        a ∈ S := by
    intro R hR hRh a ha
    rw [Sym.mem_mk, Multiset.mem_add] at ha
    rcases ha with haR | ha0
    · exact hR (Finset.mem_coe.mpr (Finset.mem_def.mpr haR))
    · rw [Multiset.eq_of_mem_replicate ha0]
      exact h0
  have hm₁_sum : (m₁ : Multiset α).sum = ∑ x ∈ P, x := by
    simp only [m₁, Sym.coe_mk, Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, add_zero]
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have hm₂_sum : (m₂ : Multiset α).sum = ∑ y ∈ Q, y := by
    simp only [m₂, Sym.coe_mk, Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, add_zero]
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have hm_ne : m₁ ≠ m₂ := by
    intro heq
    have hm_mult : (m₁ : Multiset α) = m₂ := congrArg Sym.toMultiset heq
    by_cases hP_zero : ∃ a ∈ P, a ≠ 0
    · obtain ⟨a, haP, ha0⟩ := hP_zero
      have ha1 : a ∈ (m₁ : Multiset α) :=
        Multiset.mem_add.mpr (Or.inl (Finset.mem_def.mp haP))
      rw [hm_mult] at ha1
      rcases Multiset.mem_add.mp ha1 with haQ | ha_rep
      · exact Finset.disjoint_left.mp hPQ haP (Finset.mem_def.mpr haQ)
      · exact ha0 (Multiset.eq_of_mem_replicate ha_rep)
    · push Not at hP_zero
      obtain ⟨a₀, ha₀P⟩ := hPne
      have h0P : (0 : α) ∈ P := hP_zero a₀ ha₀P ▸ ha₀P
      have h0nQ : (0 : α) ∉ Q := Finset.disjoint_left.mp hPQ h0P
      obtain ⟨b, hbQ⟩ := hQne
      have hb0 : b ≠ 0 := fun hb ↦ h0nQ (hb ▸ hbQ)
      have hb2 : b ∈ (m₂ : Multiset α) :=
        Multiset.mem_add.mpr (Or.inl (Finset.mem_def.mp hbQ))
      rw [← hm_mult] at hb2
      rcases Multiset.mem_add.mp hb2 with hbP | hb_rep
      · exact Finset.disjoint_left.mp hPQ (Finset.mem_def.mpr hbP) hbQ
      · exact hb0 (Multiset.eq_of_mem_replicate hb_rep)
  have hcard : ({m₁, m₂} : Finset (Sym α h)).card ≤ 1 := by
    refine (isAddSidonOfOrder_iff.mp hS) (∑ x ∈ P, x) {m₁, m₂} fun m hm ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨hm_mem hP hPh, hm₁_sum⟩
    · exact ⟨hm_mem hQ hQh, hm₂_sum.trans hsum.symm⟩
  rw [Finset.card_pair hm_ne] at hcard
  omega

/-- Zero-padding disjointness bridge under `P.card + Q.card ≤ h + 1`: in an additive commutative
monoid, if `0 ∈ S` and `S` is an additive $B_h[1]$ set, then any two disjoint nonempty finite
subsets `P, Q ⊆ S` with `P.card + Q.card ≤ h + 1` have distinct sums. -/
theorem IsAddSidonOfOrder.sum_ne_sum_of_disjoint
    {α : Type*} [AddCommMonoid α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {P Q : Finset α} (hPQ : Disjoint P Q) (hP : (P : Set α) ⊆ S) (hQ : (Q : Set α) ⊆ S)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hcard : P.card + Q.card ≤ h + 1) :
    ∑ x ∈ P, x ≠ ∑ y ∈ Q, y := by
  have hPpos : 1 ≤ P.card := hPne.card_pos
  have hQpos : 1 ≤ Q.card := hQne.card_pos
  exact hS.sum_ne_sum_of_disjoint_of_card_le h0 hPQ hP hQ hPne hQne (by omega) (by omega)

/-- Signed-sum avoidance for $B_h[1]$ sets containing `0`: in an additive commutative group, if
`0 ∈ S` and `S` is an additive $B_h[1]$ set, then for any finite subset `I ⊆ S` with
`I.card ≤ h + 1` and any `±1`-weighting `ε : α → ℤ` taking both `+1` and `-1` on `I`, the signed
sum `∑ x ∈ I, ε x • x` is nonzero. -/
theorem IsAddSidonOfOrder.sum_signed_ne_zero
    {α : Type*} [AddCommGroup α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {I : Finset α} (hI : (I : Set α) ⊆ S) (hcard : I.card ≤ h + 1)
    (ε : α → ℤ) (hε : ∀ x ∈ I, ε x = 1 ∨ ε x = -1)
    (hpos : ∃ x ∈ I, ε x = 1) (hneg : ∃ y ∈ I, ε y = -1) :
    ∑ x ∈ I, ε x • x ≠ 0 := by
  classical
  let P : Finset α := I.filter fun x ↦ ε x = 1
  let Q : Finset α := I.filter fun x ↦ ε x = -1
  have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by omega
  have hPUQ : P ∪ Q = I := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hε x hx with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
  have hcardPQ : P.card + Q.card ≤ h + 1 := by
    rw [← Finset.card_union_of_disjoint hPQ, hPUQ]
    exact hcard
  have hPne : P.Nonempty :=
    let ⟨x, hx, hx1⟩ := hpos
    ⟨x, Finset.mem_filter.mpr ⟨hx, hx1⟩⟩
  have hQne : Q.Nonempty :=
    let ⟨y, hy, hy1⟩ := hneg
    ⟨y, Finset.mem_filter.mpr ⟨hy, hy1⟩⟩
  have hne := hS.sum_ne_sum_of_disjoint h0 hPQ
    (fun x hx ↦ hI (Finset.mem_filter.mp hx).1)
    (fun y hy ↦ hI (Finset.mem_filter.mp hy).1)
    hPne hQne hcardPQ
  have hsumP : ∑ x ∈ P, ε x • x = ∑ x ∈ P, x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, one_zsmul]
  have hsumQ : ∑ y ∈ Q, ε y • y = -∑ y ∈ Q, y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, neg_one_zsmul]
  rw [← hPUQ, Finset.sum_union hPQ, hsumP, hsumQ, ← sub_eq_add_neg, sub_ne_zero]
  exact hne

end SignedSumAvoidance

end Set

namespace ZMod

section Witnesses

/-- Concrete Bose–Chowla $B_2[1]$ witness in `ZMod 7` (`q = 2, k = 3`): `{0, 1, 3}` is an
additive $B_2[1]$ set. -/
theorem isAddSidonOfOrder_boseChowla_seven :
    Set.IsAddSidonOfOrder ({0, 1, 3} : Set (ZMod 7)) 2 1 := by
  have h : Set.IsAddSidonOfOrder (({0, 1, 3} : Finset (ZMod 7)) : Set (ZMod 7)) 2 1 := by
    decide
  simpa using h

/-- Joint non-vacuity witness for `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: on the
Bose–Chowla $B_2[1]$ set `{0, 1, 3} ⊆ ZMod 7`, any `±1`-weighting with both signs has nonzero sum;
here `0 + 1 - 3 ≠ 0`. -/
theorem sum_signed_ne_zero_boseChowla_seven :
    ∑ x ∈ ({0, 1, 3} : Finset (ZMod 7)), (if x = 3 then (-1 : ℤ) else 1) • x ≠ 0 := by
  refine isAddSidonOfOrder_boseChowla_seven.sum_signed_ne_zero (by simp)
    (by simp) (by decide) (fun x ↦ if x = 3 then -1 else 1)
    (fun x _ ↦ by split_ifs <;> simp) ⟨1, by decide, by decide⟩ ⟨3, by decide, by decide⟩

/-- Concrete non-$B_2[1]$ witness in `ZMod 7`: `{0, 1, 2}` fails `Set.IsAddSidonOfOrder · 2 1`
(since `0 + 2 = 1 + 1`). -/
theorem not_isAddSidonOfOrder_seven :
    ¬ Set.IsAddSidonOfOrder ({0, 1, 2} : Set (ZMod 7)) 2 1 := by
  have h : ¬ Set.IsAddSidonOfOrder (({0, 1, 2} : Finset (ZMod 7)) : Set (ZMod 7)) 2 1 := by
    decide
  simpa using h

/-- Hypothesis sharpness for `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: on
`S = {0, 1, 2, 3} ⊆ ZMod 7` (which contains `0` but is not $B_2[1]$), the subset `I = {1, 2, 3}`
satisfies `I.card ≤ 2 + 1` and admits a nontrivial `±1`-signed sum `1 + 2 - 3 = 0`. -/
theorem exists_sum_signed_eq_zero_not_sidon :
    ∃ (S : Set (ZMod 7)) (I : Finset (ZMod 7)) (ε : ZMod 7 → ℤ),
      (0 : ZMod 7) ∈ S ∧ (I : Set (ZMod 7)) ⊆ S ∧ I.card ≤ 2 + 1 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 ∧ ¬ Set.IsAddSidonOfOrder S 2 1 := by
  let S : Finset (ZMod 7) := {0, 1, 2, 3}
  let I : Finset (ZMod 7) := {1, 2, 3}
  let ε : ZMod 7 → ℤ := fun x ↦ if x = 3 then -1 else 1
  refine ⟨(S : Set (ZMod 7)), I, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [S, I]
  · decide
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · decide
  · decide

/-- Hypothesis sharpness for `2 ≤ k` in `FiniteField.exists_boseChowla_finset` and
`ZMod.exists_boseChowla_finset_of_isPrimePow`: for `k = 1` and every `q ≥ 2`, `ZMod (q ^ 1 - 1)`
has cardinality `q - 1 < q + 1`, so no subset of size `q + 1` can exist. -/
theorem not_exists_boseChowla_finset_one {q : ℕ} (hq : 2 ≤ q) :
    ¬ ∃ S : Finset (ZMod (q ^ 1 - 1)), S.card = q + 1 := by
  rintro ⟨S, hcard⟩
  have hne : NeZero (q ^ 1 - 1) := ⟨by simp; omega⟩
  have hle : S.card ≤ q - 1 := by
    calc
      S.card ≤ Fintype.card (ZMod (q ^ 1 - 1)) := Finset.card_le_univ S
      _ = q ^ 1 - 1 := ZMod.card (q ^ 1 - 1)
      _ = q - 1 := by rw [pow_one]
  omega

end Witnesses

end ZMod

namespace Int

section SharpnessWitnesses

/-- Hypothesis sharpness for `0 ∈ S` in `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: in `ℤ`, the
set `S = {1, 4, 5}` is an additive $B_2[1]$ set with `0 ∉ S`, yet `1 + 4 - 5 = 0`. -/
theorem exists_sum_signed_eq_zero_of_zero_notMem :
    ∃ (S : Set ℤ) (I : Finset ℤ) (ε : ℤ → ℤ),
      (0 : ℤ) ∉ S ∧ Set.IsAddSidonOfOrder S 2 1 ∧ (I : Set ℤ) ⊆ S ∧ I.card ≤ 2 + 1 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 := by
  let S : Finset ℤ := {1, 4, 5}
  let ε : ℤ → ℤ := fun x ↦ if x = 5 then -1 else 1
  refine ⟨(S : Set ℤ), S, ε, by decide, by decide, Set.Subset.rfl, by decide, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · decide

/-- Hypothesis sharpness for `I.card ≤ h + 1` in `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: in
`ℤ`, `S = {0, 1, 3, 8, 12}` is an additive $B_2[1]$ set with `0 ∈ S`, yet `I = {1, 3, 8, 12}` of
cardinality `4 = 2 + 2` satisfies `1 + 3 + 8 - 12 = 0`. -/
theorem exists_sum_signed_eq_zero_of_card_eq_add_two :
    ∃ (S : Set ℤ) (I : Finset ℤ) (ε : ℤ → ℤ),
      (0 : ℤ) ∈ S ∧ Set.IsAddSidonOfOrder S 2 1 ∧ (I : Set ℤ) ⊆ S ∧ I.card = 2 + 2 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 := by
  let S : Finset ℤ := {0, 1, 3, 8, 12}
  let I : Finset ℤ := {1, 3, 8, 12}
  let ε : ℤ → ℤ := fun x ↦ if x = 12 then -1 else 1
  refine ⟨(S : Set ℤ), I, ε, by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · simp [S, I]
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨12, by decide, by decide⟩
  · decide

end SharpnessWitnesses

end Int
