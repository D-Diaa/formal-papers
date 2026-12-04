/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift

/-!
# Level-Three Congruence Transvections and Divisible Central Root Lifts

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift`, the level-`3`
congruence transvection calculus and the exact `9`-divisible central-cover root lifts at rank
`5 ≤ N`:

1. **Ordered Finite Products and Level-`3` Congruence Transvections (`congElem`, `congTransvec`)**:
   equips `(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))` with its elementary level-`3`
   generators `congTransvec`, proving additivity, non-chained commutation, Chevalley's chained
   commutator law `⁅congTransvec i j r, congTransvec j k s⁆ = congTransvec i k (3 * r * s)`, and
   exact off-diagonal division by `3` (`threeQuot`).
2. **Canonical `9`-th Power Lifts (`nineLift`) and Divisible Root Lifts (`rootLift`, `5 ≤ N`)**:
   constructs `nineLift` via auxiliary elementary commutators, divides its central discrepancy in
   `ℝ` by `9` to obtain the unique lift `rootLift` satisfying `(rootLift r) ^ 9 = nineLift r`, and
   proves exact additivity (`rootLift_add`), non-chained commutation (`rootLift_comm`), and
   Chevalley's commutator formula (`rootLift_chain`) with zero central error.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift

universe u

/-! ### 1. Ordered Finite Products and Level-`3` Congruence Transvections -/

/-- Inequality of `Fin N` indices from inequality of underlying natural numbers
(`\label{prop:gs-crl-prod}`). -/
theorem fin_ne_val {N : ℕ} {i j : Fin N} (h : i.1 ≠ j.1) : i ≠ j :=
  fun heq ↦ h (congrArg Fin.val heq)

/-- Left-associated ordered product `(f 0) * (f 1) * ⋯ * (f (n - 1))` in a group `G`
(`\label{def:gs-crl-prod}`). -/
@[expose]
def finProd {G : Type*} [Group G] : (n : ℕ) → (Fin n → G) → G
  | 0, _ => 1
  | k + 1, f => finProd k (f ∘ Fin.castSucc) * f (Fin.last k)

/-- Empty ordered product `finProd 0 f = 1` (`\label{prop:gs-crl-prod}`). -/
@[simp]
theorem finProd_zero {G : Type*} [Group G] (f : Fin 0 → G) :
    finProd 0 f = 1 :=
  rfl

/-- Step unfolding `finProd (k + 1) f = finProd k (f ∘ Fin.castSucc) * f (Fin.last k)`
(`\label{prop:gs-crl-prod}`). -/
@[simp]
theorem finProd_succ {G : Type*} [Group G] (k : ℕ) (f : Fin (k + 1) → G) :
    finProd (k + 1) f = finProd k (f ∘ Fin.castSucc) * f (Fin.last k) :=
  rfl

/-- Ordered product of identities `finProd n (fun _ ↦ 1) = 1` (`\label{prop:gs-crl-prod}`). -/
theorem finProd_one {G : Type*} [Group G] :
    ∀ n : ℕ, finProd n (fun _ : Fin n ↦ (1 : G)) = 1
  | 0 => rfl
  | k + 1 => by
      rw [finProd_succ]
      change finProd k (fun _ : Fin k ↦ (1 : G)) * 1 = 1
      rw [finProd_one k, mul_one]

/-- Homomorphic image `φ (finProd n f) = finProd n (fun t ↦ φ (f t))`
(`\label{prop:gs-crl-prod}`). -/
theorem finProd_map {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ (n : ℕ) (f : Fin n → G), φ (finProd n f) = finProd n (fun t ↦ φ (f t))
  | 0, _ => φ.map_one
  | k + 1, f => by
      rw [finProd_succ, finProd_succ, φ.map_mul, finProd_map φ k]
      rfl

/-- Additive evaluation `Multiplicative.toAdd (φ (finProd n f)) = ∑ t, toAdd (φ (f t))`
(`\label{prop:gs-crl-prod}`). -/
theorem finProd_add {G A : Type*} [Group G] [AddCommGroup A]
    (φ : G →* Multiplicative A) :
    ∀ (n : ℕ) (f : Fin n → G),
      Multiplicative.toAdd (φ (finProd n f)) = ∑ t : Fin n, Multiplicative.toAdd (φ (f t))
  | 0, _ => by simp [finProd_zero]
  | k + 1, f => by
      rw [finProd_succ, φ.map_mul, toAdd_mul, finProd_add φ k, Fin.sum_univ_castSucc]
      rfl

/-- Elementwise commutation lifts to `Commute g (finProd n f)` (`\label{prop:gs-crl-prod}`). -/
theorem finProd_comm {G : Type*} [Group G] {g : G} :
    ∀ (n : ℕ) {f : Fin n → G}, (∀ t : Fin n, Commute g (f t)) → Commute g (finProd n f)
  | 0, _, _ => Commute.one_right g
  | k + 1, _, hc => by
      rw [finProd_succ]
      exact (finProd_comm k fun t ↦ hc t.castSucc).mul_right (hc (Fin.last k))

/-- Pairwise commutation distributes `finProd n (fun t ↦ f t * g t) = finProd n f * finProd n g`
(`\label{prop:gs-crl-prod}`). -/
theorem finProd_mul {G : Type*} [Group G] :
    ∀ (n : ℕ) {f g : Fin n → G},
      (∀ s t : Fin n, Commute (f s) (g t)) →
      finProd n (fun t ↦ f t * g t) = finProd n f * finProd n g
  | 0, _, _, _ => (mul_one 1).symm
  | k + 1, f, g, hc => by
      rw [finProd_succ, finProd_succ, finProd_succ]
      have ih := finProd_mul k (f := f ∘ Fin.castSucc) (g := g ∘ Fin.castSucc)
        (fun s t ↦ hc s.castSucc t.castSucc)
      have hcomm : Commute (f (Fin.last k)) (finProd k (g ∘ Fin.castSucc)) :=
        finProd_comm k fun t ↦ hc (Fin.last k) t.castSucc
      have hlhs : (finProd k fun t : Fin k ↦ f t.castSucc * g t.castSucc) =
          finProd k (f ∘ Fin.castSucc) * finProd k (g ∘ Fin.castSucc) := ih
      calc (finProd k fun t : Fin k ↦ f t.castSucc * g t.castSucc) *
            (f (Fin.last k) * g (Fin.last k))
          = finProd k (f ∘ Fin.castSucc) *
              (finProd k (g ∘ Fin.castSucc) * f (Fin.last k)) *
              g (Fin.last k) := by
                rw [hlhs]
                group
        _ = (finProd k (f ∘ Fin.castSucc) * f (Fin.last k)) *
              (finProd k (g ∘ Fin.castSucc) * g (Fin.last k)) := by
                rw [hcomm.symm.eq]
                group

/-- Level-`3` congruence subgroup `(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))`
(`\label{def:gs-crl-cong}`). -/
@[expose]
def congElem (F₀ : Type u) [Field F₀] (N : ℕ) :
    Subgroup (elemSubgroup N (𝓞 F₀)) :=
  (pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))

/-- Membership characterization for `congElem F₀ N` (`\label{def:gs-crl-cong}`). -/
@[simp]
theorem mem_congElem {F₀ : Type u} [Field F₀] {N : ℕ} {g : elemSubgroup N (𝓞 F₀)} :
    g ∈ congElem F₀ N ↔ g.1 ∈ pureCongThree F₀ N :=
  Subgroup.mem_subgroupOf

/-- Extensionality of elements in `congElem F₀ N` via their underlying `N × N` matrices
(`\label{prop:gs-crl-cong-laws}`). -/
theorem congElem_ext {F₀ : Type u} [Field F₀] {N : ℕ} {x y : congElem F₀ N}
    (h : x.1.1.1 = y.1.1.1) : x = y :=
  Subtype.ext (Subtype.ext (Subtype.ext h))

/-- Level-`3` elementary transvection `I_N + (3 * r) E_{ij}` inside `congElem F₀ N`
(`\label{def:gs-crl-cong}`). -/
@[expose]
def congTransvec (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j) (r : 𝓞 F₀) :
    congElem F₀ N :=
  ⟨⟨slTransvec hij (3 * r), ⟨steinbergGenOf N (𝓞 F₀) hij (3 * r),
    Subtype.ext (steinbergToSpecial_gen N (𝓞 F₀) hij (3 * r))⟩⟩, by
    rw [mem_congElem, mem_pureCongThree]
    apply Subtype.ext
    ext a b
    change Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)}) (Matrix.transvection i j (3 * r) a b) =
      (1 : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)})) a b
    rw [Matrix.transvection, Matrix.add_apply, map_add]
    have hzero : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)})
        (Matrix.single i j (3 * r) a b) = 0 := by
      by_cases hia : i = a
      · by_cases hjb : j = b
        · simp only [hia, hjb, Matrix.single_apply_same, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton]
          exact ⟨r, rfl⟩
        · simp [hia, hjb]
      · simp [hia]
    rw [hzero, add_zero]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]⟩

/-- Underlying matrix `(congTransvec F₀ hij r).1.1.1 = Matrix.transvection i j (3 * r)`
(`\label{prop:gs-crl-cong-laws}`). -/
@[simp]
theorem congTransvec_coe (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (r : 𝓞 F₀) :
    (congTransvec F₀ hij r).1.1.1 = Matrix.transvection i j (3 * r) :=
  rfl

/-- Identity evaluation `congTransvec F₀ hij 0 = 1` (`\label{prop:gs-crl-cong-laws}`). -/
@[simp]
theorem congTransvec_zero (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    congTransvec F₀ hij 0 = 1 := by
  apply congElem_ext
  simp [Matrix.transvection]

/-- Additivity `congTransvec F₀ hij r * congTransvec F₀ hij s = congTransvec F₀ hij (r + s)`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem congTransvec_add (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (r s : 𝓞 F₀) :
    congTransvec F₀ hij r * congTransvec F₀ hij s = congTransvec F₀ hij (r + s) := by
  apply congElem_ext
  change Matrix.transvection i j (3 * r) * Matrix.transvection i j (3 * s) =
    Matrix.transvection i j (3 * (r + s))
  rw [Matrix.transvection_mul_transvection_same i j hij, mul_add]

/-- Inversion `(congTransvec F₀ hij r)⁻¹ = congTransvec F₀ hij (-r)`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem congTransvec_inv (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (r : 𝓞 F₀) :
    (congTransvec F₀ hij r)⁻¹ = congTransvec F₀ hij (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [congTransvec_add, add_neg_cancel, congTransvec_zero]

/-- Vanishing product `Matrix.single i j r * Matrix.single k l s = 0` when `j ≠ k`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem single_mul_ne {N : ℕ} {R : Type u} [CommRing R]
    {i j k l : Fin N} (hjk : j ≠ k) (r s : R) :
    Matrix.single i j r * Matrix.single k l s = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hjm : j = m
  · have hkm : k ≠ m := fun h ↦ hjk (hjm.trans h.symm)
    simp [hkm]
  · simp [hjm]

private theorem single_mul_eq {N : ℕ} {R : Type u} [CommRing R]
    (i j k : Fin N) (r s : R) :
    Matrix.single i j r * Matrix.single j k s = Matrix.single i k (r * s) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hia : i = a
    · by_cases hkb : k = b
      · simp [hia, hkb]
      · simp [hia, hkb]
    · simp [hia]
  · intro m _ hmj
    simp [hmj.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Non-chained commutation of `congTransvec` when `j ≠ k` and `i ≠ l`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem congTransvec_comm (F₀ : Type u) [Field F₀] {N : ℕ} {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : 𝓞 F₀) :
    Commute (congTransvec F₀ hij r) (congTransvec F₀ hkl s) := by
  rw [commute_iff_eq]
  apply congElem_ext
  change Matrix.transvection i j (3 * r) * Matrix.transvection k l (3 * s) =
    Matrix.transvection k l (3 * s) * Matrix.transvection i j (3 * r)
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hjk, add_zero,
    add_mul, one_mul, mul_add, mul_one, single_mul_ne hil.symm, add_zero]
  abel

/-- Chained commutator identity `⁅congTransvec F₀ hij r, congTransvec F₀ hjk s⁆ =
congTransvec F₀ hik (3 * r * s)` (`\label{prop:gs-crl-cong-laws}`). -/
theorem congTransvec_chain (F₀ : Type u) [Field F₀] {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : 𝓞 F₀) :
    ⁅congTransvec F₀ hij r, congTransvec F₀ hjk s⁆ = congTransvec F₀ hik (3 * r * s) := by
  apply eq_of_mul_inv_eq_one
  have hab : congTransvec F₀ hij r * congTransvec F₀ hjk s =
      congTransvec F₀ hik (3 * r * s) * (congTransvec F₀ hjk s * congTransvec F₀ hij r) := by
    apply congElem_ext
    change Matrix.transvection i j (3 * r) * Matrix.transvection j k (3 * s) =
      Matrix.transvection i k (3 * (3 * r * s)) *
        (Matrix.transvection j k (3 * s) * Matrix.transvection i j (3 * r))
    have hba : Matrix.transvection j k (3 * s) * Matrix.transvection i j (3 * r) =
        1 + Matrix.single j k (3 * s) + Matrix.single i j (3 * r) := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hik.symm, add_zero]
      abel
    have hprod : Matrix.transvection i j (3 * r) * Matrix.transvection j k (3 * s) =
        1 + Matrix.single i j (3 * r) + Matrix.single j k (3 * s) +
          Matrix.single i k ((3 * r) * (3 * s)) := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, single_mul_eq]
      abel
    rw [hba, hprod]
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_add, mul_one,
      single_mul_ne hjk.symm, single_mul_ne hik.symm, add_zero, add_zero]
    have hring : (3 : 𝓞 F₀) * (3 * r * s) = (3 * r) * (3 * s) := by ring
    rw [hring]
    abel
  rw [commutatorElement_def, hab]
  group

/-- Natural-power law `(congTransvec F₀ hij r) ^ n = congTransvec F₀ hij (n * r)`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem congTransvec_pow (F₀ : Type u) [Field F₀] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (r : 𝓞 F₀) :
    ∀ n : ℕ, (congTransvec F₀ hij r) ^ n = congTransvec F₀ hij ((n : 𝓞 F₀) * r)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, congTransvec_pow F₀ hij r n, congTransvec_add]
      congr 1
      push_cast
      ring

private theorem three_ne_zero (F₀ : Type u) [Field F₀] [CharZero F₀] :
    (3 : 𝓞 F₀) ≠ 0 := by
  intro h
  have hmap := congrArg (algebraMap (𝓞 F₀) F₀) h
  rw [map_ofNat, map_zero] at hmap
  exact absurd hmap (by norm_num)

/-- Existence of exact division by `3` on off-diagonal entries of `γ ∈ congElem F₀ N`
(`\label{prop:gs-crl-cong-laws}`). -/
theorem exists_three_div {F₀ : Type u} [Field F₀] {N : ℕ} (γ : congElem F₀ N)
    {i j : Fin N} (hij : i ≠ j) :
    ∃ r : 𝓞 F₀, 3 * r = γ.1.1.1 i j := by
  have hmem := mem_congElem.mp γ.2
  rw [mem_pureCongThree] at hmem
  have hent := congrArg (fun g : Matrix.SpecialLinearGroup (Fin N) _ ↦ g.1 i j) hmem
  change Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)}) (γ.1.1.1 i j) =
    (1 : Matrix (Fin N) (Fin N) _) i j at hent
  rw [Matrix.one_apply_ne hij, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hent
  rcases hent with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

/-- Exact division-by-`3` off-diagonal coordinate `(γ.1.1.1 i j) / 3` in `𝓞 F₀` for `γ ∈ congElem`
(`\label{def:gs-crl-cong}`). -/
@[expose]
def threeQuot {F₀ : Type u} [Field F₀] {N : ℕ} (γ : congElem F₀ N)
    {i j : Fin N} (hij : i ≠ j) : 𝓞 F₀ :=
  Classical.choose (exists_three_div γ hij)

/-- Defining identity `3 * threeQuot γ hij = γ.1.1.1 i j` (`\label{prop:gs-crl-cong-laws}`). -/
@[simp]
theorem mul_threeQuot {F₀ : Type u} [Field F₀] {N : ℕ} (γ : congElem F₀ N)
    {i j : Fin N} (hij : i ≠ j) :
    3 * threeQuot γ hij = γ.1.1.1 i j :=
  Classical.choose_spec (exists_three_div γ hij)

/-- Uniqueness characterization `3 * r = γ.1.1.1 i j → r = threeQuot γ hij` in characteristic zero
(`\label{prop:gs-crl-cong-laws}`). -/
theorem eq_threeQuot {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ}
    (γ : congElem F₀ N) {i j : Fin N} (hij : i ≠ j) {r : 𝓞 F₀}
    (hr : 3 * r = γ.1.1.1 i j) :
    r = threeQuot γ hij := by
  have hne := three_ne_zero F₀
  have hmul : (3 : 𝓞 F₀) * r = 3 * threeQuot γ hij := hr.trans (mul_threeQuot γ hij).symm
  have hinj : Function.Injective (algebraMap (𝓞 F₀) F₀) := Subtype.val_injective
  apply hinj
  have hF : algebraMap (𝓞 F₀) F₀ (3 * r) = algebraMap (𝓞 F₀) F₀ (3 * threeQuot γ hij) :=
    congrArg _ hmul
  rw [map_mul, map_mul] at hF
  have hneF : algebraMap (𝓞 F₀) F₀ 3 ≠ 0 := fun h0 ↦ hne (hinj (h0.trans (map_zero _).symm))
  exact mul_left_cancel₀ hneF hF

/-! ### 2. `9`-th Power Lifts (`nineLift`) and Exact Root Lifts (`rootLift`, `5 ≤ N`) -/

private theorem exists_off_four {N : ℕ} (hN : 5 ≤ N) (a b c d : Fin N) :
    ∃ m : Fin N, m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d := by
  classical
  let S : Finset (Fin N) := {a, b, c, d}
  have hcard : S.card ≤ 4 := by
    calc S.card ≤ ({b, c, d} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d} : Finset (Fin N)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({d} : Finset (Fin N)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hpos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  have hnot : m ∉ S := (Finset.mem_sdiff.mp hm).2
  dsimp [S] at hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨m, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩

/-- Canonical commutator lift of `congTransvec F₀ hik (9 * r)` inside
`CentralCover (congElem F₀ N) α` (`5 ≤ N`) (`\label{def:gs-crl-lifts}`). -/
@[expose]
def nineLift {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (_hik : i ≠ k) (r : 𝓞 F₀) :
    CentralCover (congElem F₀ N) α :=
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  liftComm (congTransvec F₀ hj.1.symm 3) (congTransvec F₀ hj.2 r)

/-- Base projection `(nineLift hN hik r).base = congTransvec F₀ hik (9 * r)`
(`\label{prop:gs-crl-lifts}`). -/
@[simp]
theorem nineLift_base {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (nineLift hN (α := α) hik r).base = congTransvec F₀ hik (9 * r) := by
  dsimp [nineLift]
  rw [liftComm_base, congTransvec_chain F₀ _ _ hik]
  congr 1
  ring

private theorem swap_cong_aux {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i a b k : Fin N} (hia : i ≠ a) (hib : i ≠ b) (hik : i ≠ k)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (r s : 𝓞 F₀) :
    liftComm (α := α) (congTransvec F₀ hia 1) (congTransvec F₀ hak (3 * r * s)) =
      liftComm (α := α) (congTransvec F₀ hib (3 * r)) (congTransvec F₀ hbk s) := by
  obtain ⟨m, hmi, hma, hmb, hmk⟩ := exists_off_four hN i a b k
  let A : CentralCover _ α := ⟨congTransvec F₀ hia 1, 0⟩
  let B : CentralCover _ α := ⟨congTransvec F₀ hab r, 0⟩
  let C : CentralCover _ α := ⟨congTransvec F₀ hbk s, 0⟩
  let U : CentralCover _ α := ⟨congTransvec F₀ hib (3 * r), 0⟩
  let W : CentralCover _ α := liftComm (congTransvec F₀ hma.symm 1) (congTransvec F₀ hmk (r * s))
  have hBC_base : ⁅B, C⁆.base = congTransvec F₀ hak (3 * r * s) := by
    rw [comm_eq_lift, liftComm_base]
    exact congTransvec_chain F₀ hab hbk hak r s
  have hW_base : W.base = congTransvec F₀ hak (3 * r * s) := by
    dsimp [W]
    rw [liftComm_base, congTransvec_chain F₀ hma.symm hmk hak]
    congr 1
    ring
  have hBC_diff : (⁅B, C⁆ * W⁻¹).base = 1 := by
    change coverBase (α := α) (⁅B, C⁆ * W⁻¹) = 1
    rw [map_mul, map_inv, coverBase_apply, coverBase_apply, hBC_base, hW_base, mul_inv_cancel]
  have hAC_comm : Commute A.base C.base :=
    congTransvec_comm F₀ hia hbk hab hik 1 s
  have hACA_base : (A * C * A⁻¹).base = C.base := by
    change A.base * C.base * A.base⁻¹ = C.base
    rw [hAC_comm.eq]
    group
  have hABA_base : (A * B * A⁻¹).base = (U * B).base := by
    change congTransvec F₀ hia 1 * congTransvec F₀ hab r * (congTransvec F₀ hia 1)⁻¹ =
      congTransvec F₀ hib (3 * r) * congTransvec F₀ hab r
    have hch := congTransvec_chain F₀ hia hab hib 1 r
    rw [commutatorElement_def] at hch
    have hmul : (3 : 𝓞 F₀) * 1 * r = 3 * r := by ring
    rw [hmul] at hch
    rw [← hch]
    group
  have hLHS : A * ⁅B, C⁆ * A⁻¹ =
      liftComm (congTransvec F₀ hia 1) (congTransvec F₀ hak (3 * r * s)) * ⁅B, C⁆ := by
    have hcomm_eq : ⁅A, ⁅B, C⁆⁆ =
        liftComm (congTransvec F₀ hia 1) (congTransvec F₀ hak (3 * r * s)) := by
      rw [comm_eq_lift, hBC_base]
    calc A * ⁅B, C⁆ * A⁻¹
        = ⁅A, ⁅B, C⁆⁆ * ⁅B, C⁆ := by
            rw [commutatorElement_def]
            group
      _ = liftComm (congTransvec F₀ hia 1) (congTransvec F₀ hak (3 * r * s)) * ⁅B, C⁆ := by
            rw [hcomm_eq]
  have hRHS_conj : A * ⁅B, C⁆ * A⁻¹ = ⁅U * B, C⁆ := by
    have hconj : A * ⁅B, C⁆ * A⁻¹ = ⁅A * B * A⁻¹, A * C * A⁻¹⁆ := by
      rw [commutatorElement_def, commutatorElement_def]
      group
    rw [hconj, comm_eq_lift, hABA_base, hACA_base, ← comm_eq_lift]
  have hUW_comm : Commute U W := by
    refine (comm_of_base ?_ ?_).symm
    · exact congTransvec_comm F₀ hma.symm hib hmi hab 1 (3 * r)
    · exact congTransvec_comm F₀ hmk hib hik.symm hmb (r * s) (3 * r)
  have hUBC_comm : Commute U ⁅B, C⁆ := by
    have hcent : Commute U (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff U).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUW_comm
  have hUCW_comm : Commute ⁅U, C⁆ W := by
    have hUC_base : ⁅U, C⁆.base = congTransvec F₀ hik (3 * (3 * r) * s) := by
      rw [comm_eq_lift, liftComm_base]
      exact congTransvec_chain F₀ hib hbk hik (3 * r) s
    refine (comm_of_base ?_ ?_).symm
    · rw [hUC_base]
      exact congTransvec_comm F₀ hma.symm hik hmi hak 1 _
    · rw [hUC_base]
      exact congTransvec_comm F₀ hmk hik hik.symm hmk (r * s) _
  have hUCBC : Commute ⁅U, C⁆ ⁅B, C⁆ := by
    have hcent : Commute ⁅U, C⁆ (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff ⁅U, C⁆).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUCW_comm
  have hUBC : ⁅U * B, C⁆ = ⁅U, C⁆ * ⁅B, C⁆ := by
    calc ⁅U * B, C⁆
        = (U * ⁅B, C⁆ * U⁻¹) * ⁅U, C⁆ := by
            rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
            group
      _ = ⁅B, C⁆ * ⁅U, C⁆ := by
            rw [hUBC_comm.eq]
            group
      _ = ⁅U, C⁆ * ⁅B, C⁆ := hUCBC.symm.eq
  have heq_all :
      liftComm (congTransvec F₀ hia 1) (congTransvec F₀ hak (3 * r * s)) * ⁅B, C⁆ =
        ⁅U, C⁆ * ⁅B, C⁆ :=
    hLHS.symm.trans (hRHS_conj.trans hUBC)
  have hcancel := mul_right_cancel heq_all
  rwa [comm_eq_lift] at hcancel

/-- Independence of the auxiliary index in `nineLift`: for every `j ∉ {i, k}`, both
`liftComm (congTransvec F₀ hij 3) (congTransvec F₀ hjk r)` and
`liftComm (congTransvec F₀ hij 1) (congTransvec F₀ hjk (3 * r))` equal `nineLift hN hik r`
(`\label{prop:gs-crl-lifts}`). -/
theorem nineLift_eq {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r : 𝓞 F₀) :
    liftComm (α := α) (congTransvec F₀ hij 3) (congTransvec F₀ hjk r) = nineLift hN hik r ∧
      liftComm (α := α) (congTransvec F₀ hij 1) (congTransvec F₀ hjk (3 * r)) =
        nineLift hN hik r := by
  let jz := thirdIdx (by omega : 3 ≤ N) i k
  have hjz := thirdIdx_ne (by omega : 3 ≤ N) i k
  obtain ⟨a, hai, haj, hak, hajz⟩ := exists_off_four hN i j k jz
  have haj_eq : liftComm (α := α) (congTransvec F₀ hai.symm 1) (congTransvec F₀ hak (3 * r)) =
      liftComm (congTransvec F₀ hij 3) (congTransvec F₀ hjk r) := by
    have h := swap_cong_aux (α := α) hN hai.symm hij hik haj hak hjk 1 r
    simpa [mul_one, one_mul] using h
  have hajz_eq : liftComm (α := α) (congTransvec F₀ hai.symm 1) (congTransvec F₀ hak (3 * r)) =
      nineLift hN hik r := by
    have h := swap_cong_aux (α := α) hN hai.symm hjz.1.symm hik hajz hak hjz.2 1 r
    dsimp [nineLift]
    simpa [mul_one, one_mul] using h
  have hfirst : liftComm (α := α) (congTransvec F₀ hij 3) (congTransvec F₀ hjk r) =
      nineLift hN hik r :=
    haj_eq.symm.trans hajz_eq
  refine ⟨hfirst, ?_⟩
  have hja_eq : liftComm (α := α) (congTransvec F₀ hij 1) (congTransvec F₀ hjk (3 * r)) =
      liftComm (congTransvec F₀ hai.symm 3) (congTransvec F₀ hak r) := by
    have h := swap_cong_aux (α := α) hN hij hai.symm hik haj.symm hjk hak 1 r
    simpa [mul_one, one_mul] using h
  have hanine : liftComm (α := α) (congTransvec F₀ hai.symm 3) (congTransvec F₀ hak r) =
      liftComm (congTransvec F₀ hij 3) (congTransvec F₀ hjk r) := by
    obtain ⟨b, hbi, hba, hbk, hbj⟩ := exists_off_four hN i a k j
    have ha := swap_cong_aux (α := α) hN hbi.symm hai.symm hik hba hbk hak 1 r
    have hb := swap_cong_aux (α := α) hN hbi.symm hij hik hbj hbk hjk 1 r
    simpa [mul_one, one_mul] using ha.symm.trans hb
  exact hja_eq.trans (hanine.trans hfirst)

/-- Additivity `nineLift hN hik r * nineLift hN hik s = nineLift hN hik (r + s)` (`5 ≤ N`)
(`\label{prop:gs-crl-lifts}`). -/
theorem nineLift_add {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : 𝓞 F₀) :
    nineLift hN (α := α) hik r * nineLift hN hik s = nineLift hN hik (r + s) := by
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  let j := thirdIdx (by omega : 3 ≤ N) i k
  let x : CentralCover _ α := ⟨congTransvec F₀ hj.1.symm 3, 0⟩
  let ya : CentralCover _ α := ⟨congTransvec F₀ hj.2 r, 0⟩
  let yb : CentralCover _ α := ⟨congTransvec F₀ hj.2 s, 0⟩
  have hy_prod : (ya * yb).base = congTransvec F₀ hj.2 (r + s) := by
    change ya.base * yb.base = _
    rw [congTransvec_add]
  have hsum : nineLift hN (α := α) hik (r + s) = ⁅x, ya * yb⁆ := by
    rw [comm_eq_lift, hy_prod]
    rfl
  have hr : nineLift hN (α := α) hik r = ⁅x, ya⁆ := rfl
  have hs : nineLift hN (α := α) hik s = ⁅x, yb⁆ := rfl
  obtain ⟨b, hbi, hbj, hbk, _⟩ := exists_off_four hN i j k i
  have hya_comm : Commute ya (nineLift hN (α := α) hik s) := by
    rw [← (nineLift_eq hN hbi.symm hbk hik s).1]
    refine (comm_of_base ?_ ?_).symm
    · exact congTransvec_comm F₀ hbi.symm hj.2 hbj hik 3 r
    · exact congTransvec_comm F₀ hbk hj.2 hj.2.symm hbk s r
  rw [hs] at hya_comm
  rw [hsum, hr, hs]
  calc ⁅x, ya⁆ * ⁅x, yb⁆
      = ⁅x, ya⁆ * (ya * ⁅x, yb⁆ * ya⁻¹) := by
          rw [hya_comm.eq]
          group
    _ = ⁅x, ya * yb⁆ := by
          rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
          group

private theorem central_pow {G : Type u} [Group G] {α : G × G → ℝ}
    [hα : Fact (NormCocycle G α)] (c : ℝ) :
    ∀ n : ℕ, (⟨1, c⟩ : CentralCover G α) ^ n = ⟨1, (n : ℝ) * c⟩
  | 0 => by
      rw [pow_zero]
      refine CentralCover.ext rfl ?_
      change (0 : ℝ) = ((0 : ℕ) : ℝ) * c
      simp
  | n + 1 => by
      rw [pow_succ, central_pow c n]
      refine CentralCover.ext (mul_one 1) ?_
      change (n : ℝ) * c + c + α (1, 1) = ((n + 1 : ℕ) : ℝ) * c
      rw [hα.out.2, add_zero]
      push_cast
      ring

private theorem mul_central_pow {G : Type u} [Group G] {α : G × G → ℝ}
    [Fact (NormCocycle G α)] (x : CentralCover G α) (c : ℝ) (n : ℕ) :
    (x * ⟨1, c⟩) ^ n = x ^ n * ⟨1, (n : ℝ) * c⟩ := by
  have hcomm : Commute x (⟨1, c⟩ : CentralCover G α) := (comm_base_one rfl x).symm
  rw [hcomm.mul_pow, central_pow]

/-- Exact `9`-divisible central-cover root lift of `congTransvec F₀ hik r` (`5 ≤ N`)
(`\label{def:gs-crl-lifts}`). -/
@[expose]
def rootLift {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    CentralCover (congElem F₀ N) α :=
  let z : CentralCover (congElem F₀ N) α := ⟨congTransvec F₀ hik r, 0⟩
  z * ⟨1, (nineLift hN (α := α) hik r * (z ^ 9)⁻¹).fiber / 9⟩

/-- Base projection `(rootLift hN hik r).base = congTransvec F₀ hik r`
(`\label{prop:gs-crl-lifts}`). -/
@[simp]
theorem rootLift_base {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (rootLift hN (α := α) hik r).base = congTransvec F₀ hik r := by
  dsimp [rootLift]
  change congTransvec F₀ hik r * 1 = congTransvec F₀ hik r
  exact mul_one _

/-- Exact `9`-th power law `(rootLift hN hik r) ^ 9 = nineLift hN hik r`
(`\label{prop:gs-crl-lifts}`). -/
theorem rootLift_pow {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (rootLift hN (α := α) hik r) ^ 9 = nineLift hN (α := α) hik r := by
  let z : CentralCover (congElem F₀ N) α := ⟨congTransvec F₀ hik r, 0⟩
  let d : CentralCover (congElem F₀ N) α := nineLift hN (α := α) hik r * (z ^ 9)⁻¹
  have hz_base : (z ^ 9).base = congTransvec F₀ hik (9 * r) := by
    change coverBase (α := α) (z ^ 9) = _
    rw [map_pow, coverBase_apply, congTransvec_pow]
    congr 1
  have hd_base : d.base = 1 := by
    change (nineLift hN (α := α) hik r).base * ((z ^ 9)⁻¹).base = 1
    rw [nineLift_base, show ((z ^ 9)⁻¹).base = ((z ^ 9).base)⁻¹ from rfl, hz_base, mul_inv_cancel]
  have hd_eq : d = ⟨1, d.fiber⟩ := CentralCover.ext hd_base rfl
  change (z * ⟨1, d.fiber / 9⟩) ^ 9 = nineLift hN (α := α) hik r
  rw [mul_central_pow]
  have hring : ((9 : ℕ) : ℝ) * (d.fiber / 9) = d.fiber := by
    push_cast
    ring
  rw [hring, ← hd_eq, (comm_base_one hd_base (z ^ 9)).symm.eq]
  dsimp [d]
  group

private theorem eq_base_pow {G : Type u} [Group G] {α : G × G → ℝ}
    [Fact (NormCocycle G α)] {n : ℕ} (hn : 0 < n) {x y : CentralCover G α}
    (hbase : x.base = y.base) (hpow : x ^ n = y ^ n) :
    x = y := by
  let d := x * y⁻¹
  have hd_base : d.base = 1 := by
    change x.base * (y.base)⁻¹ = 1
    rw [hbase, mul_inv_cancel]
  have hd_eq : d = ⟨1, d.fiber⟩ := CentralCover.ext hd_base rfl
  have hx_eq : x = y * ⟨1, d.fiber⟩ := by
    rw [← hd_eq, (comm_base_one hd_base y).symm.eq]
    dsimp [d]
    group
  rw [hx_eq, mul_central_pow] at hpow
  have hone : (⟨1, (n : ℝ) * d.fiber⟩ : CentralCover G α) = 1 :=
    mul_left_cancel (hpow.trans (mul_one (y ^ n)).symm)
  have hfib : (n : ℝ) * d.fiber = 0 := congrArg CentralCover.fiber hone
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdf : d.fiber = 0 := (mul_eq_zero.mp hfib).resolve_left hnR
  have hd_one : d = 1 := by
    rw [hd_eq, hdf]
    rfl
  exact eq_of_mul_inv_eq_one hd_one

/-- Uniqueness characterization of `rootLift hN hik r` by its base and `9`-th power
(`\label{prop:gs-crl-lifts}`). -/
theorem eq_rootLift {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) {w : CentralCover (congElem F₀ N) α}
    (hb : w.base = congTransvec F₀ hik r) (hp : w ^ 9 = nineLift hN (α := α) hik r) :
    w = rootLift hN (α := α) hik r :=
  eq_base_pow (by omega : 0 < 9) (hb.trans (rootLift_base hN hik r).symm)
    (hp.trans (rootLift_pow hN hik r).symm)

private theorem comm_nine_same {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : 𝓞 F₀)
    {z : CentralCover (congElem F₀ N) α} (hz : z.base = congTransvec F₀ hik s) :
    Commute (nineLift hN (α := α) hik r) z := by
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  dsimp [nineLift]
  refine comm_of_base ?_ ?_
  · rw [hz]
    exact congTransvec_comm F₀ hj.1.symm hik hj.1 hik 3 s
  · rw [hz]
    exact congTransvec_comm F₀ hj.2 hik hik.symm hj.2 r s

/-- Non-chained commutation `Commute (rootLift hij r) (rootLift hkl s)` when `j ≠ k` and `i ≠ l`
(`5 ≤ N`) (`\label{thm:gs-crl-root-rels}`). -/
theorem rootLift_comm {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : 𝓞 F₀) :
    Commute (rootLift hN (α := α) hij r) (rootLift hN (α := α) hkl s) := by
  let u := rootLift hN (α := α) hij r
  let v := rootLift hN (α := α) hkl s
  obtain ⟨m, hmi, hmj, hmk, hml⟩ := exists_off_four hN i j k l
  have hnine_comm : Commute (nineLift hN (α := α) hij r) v := by
    rw [← (nineLift_eq hN hmi.symm hmj hij r).1]
    refine comm_of_base ?_ ?_
    · rw [rootLift_base]
      exact congTransvec_comm F₀ hmi.symm hkl hmk hil 3 s
    · rw [rootLift_base]
      exact congTransvec_comm F₀ hmj hkl hjk hml r s
  have hconj_eq : v * u * v⁻¹ = u := by
    refine eq_rootLift hN hij r ?_ ?_
    · change v.base * u.base * v.base⁻¹ = _
      rw [rootLift_base, rootLift_base,
        (congTransvec_comm F₀ hkl hij hil.symm hjk.symm s r).eq]
      group
    · rw [conj_pow, rootLift_pow, hnine_comm.symm.eq]
      group
  rw [commute_iff_eq]
  calc u * v = (v * u * v⁻¹) * v := by rw [hconj_eq]
    _ = v * u := by group

/-- Exact additivity `rootLift hN hik r * rootLift hN hik s = rootLift hN hik (r + s)` (`5 ≤ N`)
(`\label{thm:gs-crl-root-rels}`). -/
theorem rootLift_add {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : 𝓞 F₀) :
    rootLift hN (α := α) hik r * rootLift hN hik s = rootLift hN hik (r + s) := by
  let u := rootLift hN (α := α) hik r
  let v := rootLift hN (α := α) hik s
  have huv_comm : Commute u v := by
    have hnine_v : Commute (nineLift hN (α := α) hik r) v :=
      comm_nine_same hN hik r s (rootLift_base hN hik s)
    have hconj : v * u * v⁻¹ = u := by
      refine eq_rootLift hN hik r ?_ ?_
      · change v.base * u.base * v.base⁻¹ = _
        rw [rootLift_base, rootLift_base, congTransvec_add, add_comm, ← congTransvec_add]
        group
      · rw [conj_pow, rootLift_pow, hnine_v.symm.eq]
        group
    rw [commute_iff_eq]
    calc u * v = (v * u * v⁻¹) * v := by rw [hconj]
      _ = v * u := by group
  refine eq_rootLift hN hik (r + s) ?_ ?_
  · change u.base * v.base = _
    rw [rootLift_base, rootLift_base, congTransvec_add]
  · rw [huv_comm.mul_pow, rootLift_pow, rootLift_pow, nineLift_add]

/-- Identity evaluation `rootLift hN hik 0 = 1` (`\label{thm:gs-crl-root-rels}`). -/
@[simp]
theorem rootLift_zero {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) :
    rootLift hN (α := α) hik 0 = 1 := by
  have h := rootLift_add hN (α := α) hik 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- Inversion `(rootLift hN hik r)⁻¹ = rootLift hN hik (-r)` (`\label{thm:gs-crl-root-rels}`).
-/
theorem rootLift_inv {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (rootLift hN (α := α) hik r)⁻¹ = rootLift hN (α := α) hik (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [rootLift_add, add_neg_cancel, rootLift_zero]

private theorem comm_pow_left {G : Type*} [Group G] {u v : G} (hc : Commute u ⁅u, v⁆) :
    ∀ n : ℕ, ⁅u ^ n, v⁆ = ⁅u, v⁆ ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := comm_pow_left hc n
      calc ⁅u ^ (n + 1), v⁆
          = (u ^ n * ⁅u, v⁆ * (u ^ n)⁻¹) * ⁅u ^ n, v⁆ := by
              rw [pow_succ, commutatorElement_def, commutatorElement_def, commutatorElement_def]
              group
        _ = ⁅u, v⁆ * ⁅u, v⁆ ^ n := by
              rw [(hc.pow_left n).eq, ih]
              group
        _ = ⁅u, v⁆ ^ (n + 1) := by rw [← pow_succ']

/-- Exact Chevalley commutator relation `⁅rootLift hij r, rootLift hjk s⁆ =
rootLift hik (3 * r * s)` (`5 ≤ N`) (`\label{thm:gs-crl-root-rels}`). -/
theorem rootLift_chain {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : 𝓞 F₀) :
    ⁅rootLift hN (α := α) hij r, rootLift hN (α := α) hjk s⁆ =
      rootLift hN (α := α) hik (3 * r * s) := by
  let u := rootLift hN (α := α) hij r
  let v := rootLift hN (α := α) hjk s
  let w := ⁅u, v⁆
  let t := rootLift hN (α := α) hik (3 * r * s)
  have hw_base : w.base = congTransvec F₀ hik (3 * r * s) := by
    change coverBase (α := α) ⁅u, v⁆ = _
    rw [map_commutatorElement, coverBase_apply, coverBase_apply, rootLift_base, rootLift_base,
      congTransvec_chain F₀ hij hjk hik]
  have hwt_one : (w * t⁻¹).base = 1 := by
    change w.base * t.base⁻¹ = 1
    rw [hw_base, rootLift_base, mul_inv_cancel]
  have hu_w : Commute u w := by
    have heq : w = (w * t⁻¹) * t := by group
    rw [heq]
    exact (comm_base_one hwt_one u).symm.mul_right
      (rootLift_comm hN hij hik hij.symm hik r (3 * r * s))
  have hv_unine : Commute v ⁅v, u ^ 9⁆⁻¹ := by
    have hbase_nine : ⁅u ^ 9, v⁆.base = congTransvec F₀ hik (27 * r * s) := by
      change coverBase (α := α) ⁅u ^ 9, v⁆ = _
      rw [map_commutatorElement, coverBase_apply, coverBase_apply, rootLift_pow, nineLift_base,
        rootLift_base, congTransvec_chain F₀ hij hjk hik]
      congr 1
      ring
    let tnine := rootLift hN (α := α) hik (27 * r * s)
    have hdiff : (⁅u ^ 9, v⁆ * tnine⁻¹).base = 1 := by
      change ⁅u ^ 9, v⁆.base * tnine.base⁻¹ = 1
      rw [hbase_nine, rootLift_base, mul_inv_cancel]
    have hv_comm : Commute v ⁅u ^ 9, v⁆ := by
      have heq_nine : ⁅u ^ 9, v⁆ = (⁅u ^ 9, v⁆ * tnine⁻¹) * tnine := by group
      rw [heq_nine]
      exact (comm_base_one hdiff v).symm.mul_right
        (rootLift_comm hN hjk hik hik.symm hjk s (27 * r * s))
    rwa [commutatorElement_inv]
  have hv_pow : ⁅u ^ 9, v ^ 9⁆ = ⁅u ^ 9, v⁆ ^ 9 := by
    have ha : Commute v ⁅v, u ^ 9⁆ := by
      have h := hv_unine.inv_right
      rwa [inv_inv] at h
    have hb := comm_pow_left ha 9
    have hc : ⁅u ^ 9, v ^ 9⁆ = ⁅v ^ 9, u ^ 9⁆⁻¹ := (commutatorElement_inv _ _).symm
    have hd : ⁅u ^ 9, v⁆ = ⁅v, u ^ 9⁆⁻¹ := (commutatorElement_inv _ _).symm
    rw [hc, hb, hd, inv_pow]
  have hw_high : w ^ 81 = ⁅nineLift hN (α := α) hij r, nineLift hN (α := α) hjk s⁆ := by
    have hprod : (81 : ℕ) = 9 * 9 := rfl
    rw [hprod, pow_mul, ← comm_pow_left hu_w 9, ← hv_pow, rootLift_pow, rootLift_pow]
  have ht_high : t ^ 81 = ⁅nineLift hN (α := α) hij r, nineLift hN (α := α) hjk s⁆ := by
    have hprod : (81 : ℕ) = 9 * 9 := rfl
    rw [hprod, pow_mul, rootLift_pow]
    have hnine_pow : ∀ (m : ℕ) (x : 𝓞 F₀),
        (nineLift hN (α := α) hik x) ^ m = nineLift hN hik ((m : 𝓞 F₀) * x) := by
      intro m x
      induction m with
      | zero =>
          have hz : nineLift hN (α := α) hik 0 = 1 := by
            have ha := nineLift_add hN (α := α) hik 0 0
            rw [add_zero] at ha
            exact mul_left_cancel (ha.trans (mul_one _).symm)
          simp [hz]
      | succ m ihm =>
          rw [pow_succ, ihm, nineLift_add]
          congr 1
          push_cast
          ring
    rw [hnine_pow 9 (3 * r * s)]
    obtain ⟨a, hai, haj, hak, _⟩ := exists_off_four hN i j k i
    have hcomm_nine : ⁅nineLift hN (α := α) hij r, nineLift hN (α := α) hjk s⁆ =
        nineLift hN hik (((9 : ℕ) : 𝓞 F₀) * (3 * r * s)) := by
      rw [comm_eq_lift, nineLift_base, nineLift_base]
      have hnine_r : (9 * r : 𝓞 F₀) = 3 * (3 * r) := by ring
      rw [hnine_r, ← swap_cong_aux hN hai.symm hij hik haj hak hjk (3 * r) (9 * s)]
      have harg : (3 * (3 * r) * (9 * s) : 𝓞 F₀) =
          3 * (((9 : ℕ) : 𝓞 F₀) * (3 * r * s)) := by
        push_cast
        ring
      rw [harg]
      exact (nineLift_eq hN hai.symm hak hik _).2
    exact hcomm_nine.symm
  exact eq_base_pow (by omega : 0 < 81) (hw_base.trans (rootLift_base hN hik _).symm)
    (hw_high.trans ht_high.symm)

/-! ### 3. Concrete Rational Ground Witness (`F₀ = ℚ`, `N = 5`, `α = 0`) -/

/-- Ground witness exercising `finProd`, `congElem`, `congTransvec`, `threeQuot`, `nineLift`, and
`rootLift` over `ℚ` at rank `5` (`\label{prop:gs-crl-ground}`). -/
theorem ground_root_lift :
    let hne : (0 : Fin 5) ≠ 1 := fin_ne_val (by omega : (0 : ℕ) ≠ 1)
    let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
    finProd 2 (fun _ : Fin 2 ↦ (1 : congElem ℚ 5)) = 1 ∧
      threeQuot (congTransvec ℚ hne 1) hne = 1 ∧
      (@nineLift ℚ _ 5 le_rfl 0 hinst 0 1 hne 1).base = congTransvec ℚ hne 9 ∧
      (@rootLift ℚ _ 5 le_rfl 0 hinst 0 1 hne 1).base = congTransvec ℚ hne 1 := by
  let hne : (0 : Fin 5) ≠ 1 := fin_ne_val (by omega : (0 : ℕ) ≠ 1)
  let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
  refine ⟨finProd_one 2, ?_, ?_, ?_⟩
  · refine (eq_threeQuot (congTransvec ℚ hne 1) hne ?_).symm
    rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne,
      zero_add, Matrix.single_apply_same]
  · simp
  · exact @rootLift_base ℚ _ 5 le_rfl 0 hinst 0 1 hne 1

end PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift

end
