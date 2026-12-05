module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hecht-Schmid Minimal `K`-Types and Chamber Separation for `U(p, q)`

Concrete combinatorial and root-theoretic core of Blattner's multiplicity formula (Hecht and
Schmid, 1975, Theorem 1.3) and Vogan's minimal `K`-type separation theory (Knapp and Vogan,
1995, Theorem 11.178) for discrete-series Vogan packets of `U(p, q)` relative to `U(p) × U(q)`.
-/

namespace RepresentationTheory.RealReductive.HechtMinimalType

@[expose] public section

/-- Standard decreasing Weyl half-sum `ρ_std(r) = (n - 1 - 2r) / 2` on `Fin n`. -/
def stdHalfRho (n : ℕ) : Fin n → ℚ := fun r => ((n : ℚ) - 1 - 2 * (r.1 : ℚ)) * 2⁻¹

private theorem two_mul_stdHalfRho (n : ℕ) (r : Fin n) :
    2 * stdHalfRho n r = (n : ℚ) - 1 - 2 * (r.1 : ℚ) := by
  unfold stdHalfRho
  ring

/-- The standard Weyl half-sum `stdHalfRho n` is strictly decreasing on `Fin n`. -/
theorem strictAnti_stdHalfRho (n : ℕ) : StrictAnti (stdHalfRho n) := fun a b hab => by
  have hab_q : (a.1 : ℚ) < (b.1 : ℚ) := by exact_mod_cast hab
  linarith [two_mul_stdHalfRho n a, two_mul_stdHalfRho n b]

/-- Regular integral-gap condition requiring `Λ₀(a) - Λ₀(b) ≥ b - a` whenever `a < b`. -/
def IsRegularGap {n : ℕ} (Λ₀ : Fin n → ℚ) : Prop :=
  ∀ a b : Fin n, a < b → (b.1 : ℚ) - (a.1 : ℚ) ≤ Λ₀ a - Λ₀ b

/-- The standard Weyl half-sum `stdHalfRho n` satisfies the regular integral-gap condition. -/
theorem isRegularGap_stdHalfRho (n : ℕ) : IsRegularGap (stdHalfRho n) := fun a b _ => by
  linarith [two_mul_stdHalfRho n a, two_mul_stdHalfRho n b]

/-- Every weight satisfying `IsRegularGap` is strictly decreasing. -/
theorem strictAnti_of_isRegularGap {n : ℕ} {Λ₀ : Fin n → ℚ} (hΛ : IsRegularGap Λ₀) :
    StrictAnti Λ₀ := fun a b hab => by
  have hcast : (a.1 : ℚ) + 1 ≤ (b.1 : ℚ) := by exact_mod_cast (hab : a.1 + 1 ≤ b.1)
  linarith [hΛ a b hab]

/-- The `Finset` of `p`-element index subsets of `Fin (p + q)` parameterizing `(p, q)`-chambers. -/
def chamberSubsets (p q : ℕ) : Finset (Finset (Fin (p + q))) := Finset.univ.powersetCard p

/-- There are `Nat.choose (p + q) p` discrete-series chambers for `U(p, q)`. -/
theorem card_chamberSubsets (p q : ℕ) : (chamberSubsets p q).card = Nat.choose (p + q) p := by
  rw [chamberSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Block-ordered target index sending `S` to `{0, ..., |S|-1}` and `Sᶜ` to `{|S|, ..., n-1}`. -/
def shuffleRank {n : ℕ} (S : Finset (Fin n)) (r : Fin n) : ℕ :=
  if r ∈ S then (S.filter (· < r)).card else S.card + ((Finset.univ \ S).filter (· < r)).card

private theorem card_filter_lt_self {n : ℕ} {S : Finset (Fin n)} {r : Fin n} (hr : r ∈ S) :
    (S.filter (· < r)).card < S.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
  intro heq
  have hmem : r ∈ S.filter (· < r) := by
    rw [heq]
    exact hr
  exact lt_irrefl r (Finset.mem_filter.mp hmem).2

/-- `shuffleRank S r` always lies strictly below `n`. -/
theorem shuffleRank_lt {n : ℕ} (S : Finset (Fin n)) (r : Fin n) : shuffleRank S r < n := by
  unfold shuffleRank
  split_ifs with hr
  · have hlt := card_filter_lt_self hr
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  · set T := (Finset.univ \ S).filter (· < r)
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun _ hxS hxT =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxT).1).2 hxS
    have hcu := Finset.card_le_card (s := S ∪ T) (t := Finset.univ.erase r) fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_union.mp hx).elim (fun hxS hxr => hr (hxr ▸ hxS))
        (fun hxT => ne_of_lt (Finset.mem_filter.mp hxT).2), Finset.mem_univ x⟩
    rw [Finset.card_union_of_disjoint hdisj] at hcu
    have her : (Finset.univ.erase r).card < n := by
      simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ r)
    omega

private theorem shuffleRank_lt_card_iff {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    shuffleRank S r < S.card ↔ r ∈ S := by
  unfold shuffleRank
  split_ifs with hr
  · exact ⟨fun _ => hr, fun _ => card_filter_lt_self hr⟩
  · exact ⟨fun hlt => by omega, fun hmem => False.elim (hr hmem)⟩

private theorem card_filter_lt_strictMono {n : ℕ} (A : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ A) (hab : a < b) : (A.filter (· < a)).card < (A.filter (· < b)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hab⟩, fun heq => ?_⟩)
  have ha_in : a ∈ A.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
  rw [← heq, Finset.mem_filter] at ha_in
  exact lt_irrefl a ha_in.2

private theorem shuffleRank_strictMono {n : ℕ} (S : Finset (Fin n)) {x y : Fin n}
    (hxy : x < y) (hmem : x ∈ S ↔ y ∈ S) : shuffleRank S x < shuffleRank S y := by
  by_cases hx : x ∈ S
  · have hs := card_filter_lt_strictMono S hx hxy
    rwa [shuffleRank, ite_eq_left hx, shuffleRank, ite_eq_left (hmem.mp hx)]
  · have hs := card_filter_lt_strictMono (Finset.univ \ S)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩) hxy
    rw [shuffleRank, ite_eq_right hx, shuffleRank, ite_eq_right (fun hy => hx (hmem.mpr hy))]
    omega

/-- `shuffleRank S` defines a bijection onto `Fin n`. -/
theorem shuffleRank_bijective {n : ℕ} (S : Finset (Fin n)) :
    Function.Bijective (fun r : Fin n => (⟨shuffleRank S r, shuffleRank_lt S r⟩ : Fin n)) := by
  refine Finite.injective_iff_bijective.mp fun a b hab => ?_
  have hval : shuffleRank S a = shuffleRank S b := congrArg Fin.val hab
  have hiff : a ∈ S ↔ b ∈ S := by
    rw [← shuffleRank_lt_card_iff S a, ← shuffleRank_lt_card_iff S b, hval]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hval (ne_of_lt (shuffleRank_strictMono S hlt hiff))
  · rfl
  · exact absurd hval (ne_of_gt (shuffleRank_strictMono S hgt hiff.symm))

/-- Block-order-preserving shuffle permutation associated with a subset `S ⊆ Fin n`. -/
def shufflePerm {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) where
  toFun r := ⟨shuffleRank S r, shuffleRank_lt S r⟩
  invFun := Fintype.bijInv (shuffleRank_bijective S)
  left_inv := Fintype.leftInverse_bijInv (shuffleRank_bijective S)
  right_inv := Fintype.rightInverse_bijInv (shuffleRank_bijective S)

/-- `shufflePerm S` maps `S` precisely onto `{0, ..., S.card - 1}`. -/
theorem shufflePerm_lt_card_iff {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    (shufflePerm S r).1 < S.card ↔ r ∈ S := shuffleRank_lt_card_iff S r

private theorem symm_shufflePerm_mem_iff {p q : ℕ} {S : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) (i : Fin (p + q)) : (shufflePerm S).symm i ∈ S ↔ i.1 < p := by
  have h1 := shufflePerm_lt_card_iff S ((shufflePerm S).symm i)
  rwa [(Finset.mem_powersetCard.mp hS).2, Equiv.apply_symm_apply, iff_comm] at h1

/-- `(shufflePerm S).symm` is strictly increasing inside both the `U(p)` and `U(q)` blocks. -/
theorem shufflePerm_symm_strictMono {p q : ℕ} {S : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) {i j : Fin (p + q)} (hij : i < j)
    (hsame : i.1 < p ↔ j.1 < p) : (shufflePerm S).symm i < (shufflePerm S).symm j := by
  have hvi := congrArg Fin.val (Equiv.apply_symm_apply (shufflePerm S) i)
  have hvj := congrArg Fin.val (Equiv.apply_symm_apply (shufflePerm S) j)
  have hmem : (shufflePerm S).symm i ∈ S ↔ (shufflePerm S).symm j ∈ S :=
    (symm_shufflePerm_mem_iff hS i).trans (hsame.trans (symm_shufflePerm_mem_iff hS j).symm)
  rcases lt_trichotomy ((shufflePerm S).symm i) ((shufflePerm S).symm j) with hlt | heq | hgt
  · exact hlt
  · exact absurd ((shufflePerm S).symm.injective heq) (ne_of_lt hij)
  · have hrank := shuffleRank_strictMono S hgt hmem.symm
    change shuffleRank S _ = i.1 at hvi
    change shuffleRank S _ = j.1 at hvj
    have hij_nat : i.1 < j.1 := hij
    omega

/-- Shuffled Harish-Chandra parameter `Λ_S(i) = Λ₀(w_S⁻¹(i))` for chamber `S`. -/
def chamberWeight {n : ℕ} (Λ₀ : Fin n → ℚ) (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => Λ₀ ((shufflePerm S).symm i)

/-- Root vector `e_{r.1} - e_{r.2}` in `(Fin n → ℚ)` attached to an ordered pair `r`. -/
def rootVec {n : ℕ} (r : Fin n × Fin n) : Fin n → ℚ :=
  fun i => (if i = r.1 then (1 : ℚ) else 0) - (if i = r.2 then (1 : ℚ) else 0)

/-- Every root vector `e_j - e_k` has vanishing coordinate sum. -/
@[scoped simp] theorem sum_rootVec {n : ℕ} (r : Fin n × Fin n) :
    (∑ i : Fin n, rootVec r i) = 0 := by simp [rootVec, Finset.sum_sub_distrib]

/-- Compact positive roots `Δ⁺_c(p, q)` of `U(p) × U(q)` inside `Fin (p + q) × Fin (p + q)`. -/
def compactPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.univ.filter fun r => r.1 < r.2 ∧ (r.1.1 < p ↔ r.2.1 < p)

/-- Noncompact `Λ`-positive roots `Δ⁺_n(Λ)` crossing between the `U(p)` and `U(q)` blocks. -/
def noncompactPosRoots (p q : ℕ) (Λ : Fin (p + q) → ℚ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.univ.filter fun r => r.1 ≠ r.2 ∧ ¬(r.1.1 < p ↔ r.2.1 < p) ∧ Λ r.2 < Λ r.1

/-- Full `Λ`-positive root set `Δ⁺(Λ) = {(j, k) | j ≠ k ∧ Λ(k) < Λ(j)}`. -/
def chamberPosRoots {n : ℕ} (Λ : Fin n → ℚ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun r => r.1 ≠ r.2 ∧ Λ r.2 < Λ r.1

/-- Compact and noncompact `Λ`-positive root sets are always disjoint. -/
theorem disjoint_compact_noncompact (p q : ℕ) (Λ : Fin (p + q) → ℚ) :
    Disjoint (compactPosRoots p q) (noncompactPosRoots p q Λ) :=
  Finset.disjoint_left.mpr fun _ hcomp hnon =>
    (Finset.mem_filter.mp hnon).2.2.1 (Finset.mem_filter.mp hcomp).2.2

/-- For regular decreasing `Λ₀` and `S ∈ chamberSubsets p q`, `Δ⁺_c ∪ Δ⁺_n(Λ_S) = Δ⁺(Λ_S)`. -/
theorem compact_union_noncompact_eq (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    compactPosRoots p q ∪ noncompactPosRoots p q (chamberWeight Λ₀ S) =
      chamberPosRoots (chamberWeight Λ₀ S) := Finset.ext fun r => by
  simp only [Finset.mem_union, compactPosRoots, noncompactPosRoots, chamberPosRoots,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨hne, hpos⟩ => ?_⟩
  · rintro (⟨hlt, hsame⟩ | ⟨hne, _, hpos⟩)
    · exact ⟨ne_of_lt hlt, hΛ (shufflePerm_symm_strictMono hS hlt hsame)⟩
    · exact ⟨hne, hpos⟩
  · by_cases hsame : r.1.1 < p ↔ r.2.1 < p
    · refine Or.inl ⟨?_, hsame⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · unfold chamberWeight at hpos
        linarith [hΛ (shufflePerm_symm_strictMono hS hgt hsame.symm)]
    · exact Or.inr ⟨hne, hsame, hpos⟩

private theorem two_mul_choose_two_add (k : ℕ) : 2 * Nat.choose k 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

private theorem card_orderedPairs_finset {n : ℕ} (A : Finset (Fin n)) :
    ((A ×ˢ A).filter (fun r => r.1 < r.2)).card = Nat.choose A.card 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (fun r => r.1 < r.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (A ×ˢ A).filter (fun r => ¬r.1 < r.2)) (fun r => r.2 < r.1)
  have hQ : ((A ×ˢ A).filter (fun r => ¬r.1 < r.2)).filter (fun r => r.2 < r.1) =
      ((A ×ˢ A).filter (fun r => r.1 < r.2)).image Prod.swap := Finset.ext fun ⟨x, y⟩ => by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists]
    refine ⟨fun ⟨⟨hA, _⟩, hyx⟩ => ⟨y, x, ⟨⟨hA.2, hA.1⟩, hyx⟩, rfl⟩, ?_⟩
    rintro ⟨a, b, ⟨hA, hab⟩, h⟩
    cases h
    exact ⟨⟨⟨hA.2, hA.1⟩, not_lt_of_gt hab⟩, hab⟩
  have hD : ((A ×ˢ A).filter (fun r => ¬r.1 < r.2)).filter (fun r => ¬r.2 < r.1) =
      A.image (fun x => (x, x)) := Finset.ext fun ⟨x, y⟩ => by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    refine ⟨fun ⟨⟨hA, hn1⟩, hn2⟩ =>
      ⟨x, hA.1, Prod.ext rfl (le_antisymm (le_of_not_gt hn2) (le_of_not_gt hn1))⟩, ?_⟩
    rintro ⟨a, ha, h⟩
    cases h
    exact ⟨⟨⟨ha, ha⟩, lt_irrefl x⟩, lt_irrefl x⟩
  rw [hQ, Finset.card_image_of_injective _ Prod.swap_injective, hD,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at h2
  rw [← h2, Finset.card_product] at h1
  have hc := two_mul_choose_two_add A.card
  omega

private theorem card_leftBlock (p q : ℕ) :
    ((Finset.univ : Finset (Fin (p + q))).filter (fun x => x.1 < p)).card = p := by
  have heq : (Finset.univ : Finset (Fin (p + q))).filter (fun x => x.1 < p) =
      (Finset.univ : Finset (Fin p)).image (Fin.castAdd q) := Finset.ext fun x => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective p q),
    Finset.card_univ, Fintype.card_fin]

private theorem card_rightBlock (p q : ℕ) :
    ((Finset.univ : Finset (Fin (p + q))).filter (fun x => p ≤ x.1)).card = q := by
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (p + q)))) (fun x => x.1 < p)
  have heq : (Finset.univ : Finset (Fin (p + q))).filter (fun x => ¬x.1 < p) =
      (Finset.univ : Finset (Fin (p + q))).filter (fun x => p ≤ x.1) := Finset.ext fun _ => by simp
  rw [card_leftBlock p q, heq, Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem compactPosRoots_decomp (p q : ℕ) :
    let L := (Finset.univ : Finset (Fin (p + q))).filter (fun x => x.1 < p)
    let R := (Finset.univ : Finset (Fin (p + q))).filter (fun x => p ≤ x.1)
    Disjoint ((L ×ˢ L).filter (fun r => r.1 < r.2)) ((R ×ˢ R).filter (fun r => r.1 < r.2)) ∧
      compactPosRoots p q =
        (L ×ˢ L).filter (fun r => r.1 < r.2) ∪ (R ×ˢ R).filter (fun r => r.1 < r.2) := by
  refine ⟨Finset.disjoint_left.mpr fun _ hL hR => ?_, Finset.ext fun r => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter] at hL hR
    omega
  · simp only [compactPosRoots, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hlt, hiff⟩ => (lt_or_ge r.1.1 p).imp (fun hp => ⟨⟨hp, hiff.mp hp⟩, hlt⟩)
      (fun hge => ⟨⟨hge, Nat.le_of_not_lt fun h2 => Nat.not_lt.mpr hge (hiff.mpr h2)⟩, hlt⟩),
      fun h => h.elim (fun ⟨⟨h1, h2⟩, hlt⟩ => ⟨hlt, ⟨fun _ => h2, fun _ => h1⟩⟩)
        (fun ⟨⟨h1, h2⟩, hlt⟩ => ⟨hlt, ⟨fun h => absurd h (Nat.not_lt.mpr h1),
          fun h => absurd h (Nat.not_lt.mpr h2)⟩⟩)⟩

/-- Exact cardinality `|Δ⁺_c(p, q)| = Nat.choose p 2 + Nat.choose q 2`. -/
theorem card_compactPosRoots (p q : ℕ) :
    (compactPosRoots p q).card = Nat.choose p 2 + Nat.choose q 2 := by
  obtain ⟨hdisj, hunion⟩ := compactPosRoots_decomp p q
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_orderedPairs_finset,
    card_orderedPairs_finset, card_leftBlock p q, card_rightBlock p q]

private theorem chamberPosRoots_eq_map {n : ℕ} {Λ₀ : Fin n → ℚ} (hΛ : StrictAnti Λ₀)
    (S : Finset (Fin n)) : chamberPosRoots (chamberWeight Λ₀ S) =
      (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun r => r.1 < r.2)).map
        (Equiv.prodCongr (shufflePerm S) (shufflePerm S)).toEmbedding := by
  set σ := (shufflePerm S).symm
  ext r
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have hr' : r.1 ≠ r.2 ∧ chamberWeight Λ₀ S r.2 < chamberWeight Λ₀ S r.1 := by
      simpa [chamberPosRoots] using hr
    refine Finset.mem_map.mpr ⟨(σ r.1, σ r.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩,
      Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)⟩
    by_contra hge
    rcases lt_or_eq_of_le (le_of_not_gt hge) with hgt | heq
    · unfold chamberWeight at hr'
      linarith [hΛ hgt, hr'.2]
    · exact hr'.1 (σ.injective heq.symm)
  · rcases Finset.mem_map.mp hr with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun heq => ne_of_lt ha.2 ((shufflePerm S).injective heq),
      by simpa [chamberWeight] using hΛ ha.2⟩

/-- Exact cardinality `|Δ⁺(Λ_S)| = Nat.choose n 2` for any decreasing `Λ₀` and subset `S`. -/
theorem card_chamberPosRoots_chamberWeight {n : ℕ} {Λ₀ : Fin n → ℚ} (hΛ : StrictAnti Λ₀)
    (S : Finset (Fin n)) : (chamberPosRoots (chamberWeight Λ₀ S)).card = Nat.choose n 2 := by
  rw [chamberPosRoots_eq_map hΛ S, Finset.card_map, card_orderedPairs_finset,
    Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality `|Δ⁺_n(Λ_S)| = p * q` for every regular `(p, q)`-chamber `S`. -/
theorem card_noncompactPosRoots (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    (noncompactPosRoots p q (chamberWeight Λ₀ S)).card = p * q := by
  have hunion := congrArg Finset.card (compact_union_noncompact_eq p q hΛ hS)
  rw [Finset.card_union_of_disjoint (disjoint_compact_noncompact p q (chamberWeight Λ₀ S)),
    card_compactPosRoots p q, card_chamberPosRoots_chamberWeight hΛ S] at hunion
  have h1 := two_mul_choose_two_add p
  have h2 := two_mul_choose_two_add q
  have h3 := two_mul_choose_two_add (p + q)
  have hexpand : (p + q) * (p + q) = p * p + q * q + 2 * (p * q) := by ring
  omega

/-- Half-sum `(1 / 2) • ∑_{r ∈ R} rootVec r` of a finite collection `R` of roots. -/
def halfRootSum {n : ℕ} (R : Finset (Fin n × Fin n)) : Fin n → ℚ :=
  fun i => (2⁻¹ : ℚ) * ∑ r ∈ R, rootVec r i

/-- Half-sum decomposition `ρ(S) = ρ_c + ρ_n(S)` across compact and noncompact positive roots. -/
theorem halfRootSum_chamber_decomp (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    halfRootSum (chamberPosRoots (chamberWeight Λ₀ S)) = halfRootSum (compactPosRoots p q) +
      halfRootSum (noncompactPosRoots p q (chamberWeight Λ₀ S)) := funext fun i => by
  simp only [Pi.add_apply, halfRootSum, ← compact_union_noncompact_eq p q hΛ hS,
    Finset.sum_union (disjoint_compact_noncompact p q (chamberWeight Λ₀ S)), mul_add]

private theorem sum_orderedPairs_rootVec {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (∑ r ∈ (A ×ˢ A).filter (fun r => r.1 < r.2), rootVec r i) =
      if i ∈ A then (A.card : ℚ) - 1 - 2 * ((A.filter (· < i)).card : ℚ) else 0 := by
  set P := (A ×ˢ A).filter (fun r => r.1 < r.2)
  split_ifs with hi
  · unfold rootVec
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have hfst : P.filter (fun r => i = r.1) = (A.filter (i < ·)).image (i, ·) :=
      Finset.ext fun r => by
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨fun ⟨⟨⟨_, h2⟩, hlt⟩, he⟩ => he ▸ ⟨r.2, ⟨h2, he ▸ hlt⟩, rfl⟩,
          fun ⟨k, ⟨hk, hlt⟩, hr⟩ => hr ▸ ⟨⟨⟨hi, hk⟩, hlt⟩, rfl⟩⟩
    have hsnd : P.filter (fun r => i = r.2) = (A.filter (· < i)).image (·, i) :=
      Finset.ext fun r => by
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨fun ⟨⟨⟨h1, _⟩, hlt⟩, he⟩ => he ▸ ⟨r.1, ⟨h1, he ▸ hlt⟩, rfl⟩,
          fun ⟨j, ⟨hj, hlt⟩, hr⟩ => hr ▸ ⟨⟨⟨hj, hi⟩, hlt⟩, rfl⟩⟩
    rw [hfst, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      hsnd, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    have hc := Finset.card_filter_add_card_filter_not (s := A.erase i) (· < i)
    have hL : (A.erase i).filter (· < i) = A.filter (· < i) := Finset.ext fun _ => by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨ne_of_lt h, hx⟩, h⟩⟩
    have hU : (A.erase i).filter (fun x => ¬x < i) = A.filter (i < ·) := Finset.ext fun _ => by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, hx⟩, hge⟩ => ⟨hx, lt_of_le_of_ne (le_of_not_gt hge) hne.symm⟩,
        fun ⟨hx, hgt⟩ => ⟨⟨ne_of_gt hgt, hx⟩, not_lt_of_gt hgt⟩⟩
    rw [hL, hU] at hc
    have her := Finset.card_erase_add_one hi
    have hq : ((A.filter (· < i)).card : ℚ) + ((A.filter (i < ·)).card : ℚ) + 1 = (A.card : ℚ) := by
      exact_mod_cast (by omega : (A.filter (· < i)).card + (A.filter (i < ·)).card + 1 = A.card)
    linarith
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_filter, Finset.mem_product] at hr
    unfold rootVec
    rw [ite_eq_right (fun h : i = r.1 => hi (h ▸ hr.1.1)),
      ite_eq_right (fun h : i = r.2 => hi (h ▸ hr.1.2)), sub_zero]

private theorem two_mul_compactHalfRho (p q : ℕ) (i : Fin (p + q)) :
    2 * halfRootSum (compactPosRoots p q) i =
      if i.1 < p then (p : ℚ) - 1 - 2 * (i.1 : ℚ)
      else 2 * (p : ℚ) + (q : ℚ) - 1 - 2 * (i.1 : ℚ) := by
  set L := (Finset.univ : Finset (Fin (p + q))).filter (fun x => x.1 < p)
  set R := (Finset.univ : Finset (Fin (p + q))).filter (fun x => p ≤ x.1)
  obtain ⟨hdisj, hunion⟩ := compactPosRoots_decomp p q
  unfold halfRootSum
  rw [hunion, Finset.sum_union hdisj, sum_orderedPairs_rootVec L i, sum_orderedPairs_rootVec R i]
  by_cases hi : i.1 < p
  · have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hiR : i ∉ R := fun h => Nat.not_le.mpr hi (Finset.mem_filter.mp h).2
    have hIio : L.filter (· < i) = Finset.Iio i := Finset.ext fun x => by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨And.right, fun h => ⟨lt_trans h hi, h⟩⟩
    rw [ite_eq_left hi, ite_eq_left hiL, ite_eq_right hiR, card_leftBlock p q, hIio, Fin.card_Iio]
    ring
  · have hge := Nat.le_of_not_lt hi
    have hiL : i ∉ L := fun h => hi (Finset.mem_filter.mp h).2
    have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Iio i) (fun x => x.1 < p)
    have h1 : (Finset.Iio i).filter (fun x => x.1 < p) = L := Finset.ext fun x => by
      simp only [L, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hx => ⟨Fin.lt_def.mpr (lt_of_lt_of_le hx hge), hx⟩⟩
    have h2 : (Finset.Iio i).filter (fun x => ¬x.1 < p) = R.filter (· < i) := Finset.ext fun _ => by
      simp [R, Nat.le_iff_lt_or_eq, and_comm]
    rw [h1, h2, card_leftBlock p q, Fin.card_Iio] at hc
    have hcast : (p : ℚ) + ((R.filter (· < i)).card : ℚ) = (i.1 : ℚ) := by exact_mod_cast hc
    rw [ite_eq_right hi, ite_eq_right hiL, ite_eq_left hiR, card_rightBlock p q]
    linarith

/-- Full chamber half-sum `ρ(S)` equals the shuffled standard half-sum `w_S · ρ_std`. -/
theorem halfRootSum_chamber_eq_perm (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    (S : Finset (Fin (p + q))) (i : Fin (p + q)) :
    halfRootSum (chamberPosRoots (chamberWeight Λ₀ S)) i =
      stdHalfRho (p + q) ((shufflePerm S).symm i) := by
  set σ := (shufflePerm S).symm
  set U := (Finset.univ : Finset (Fin (p + q)))
  unfold halfRootSum
  rw [chamberPosRoots_eq_map hΛ S, Finset.sum_map]
  have hvec : ∀ r : Fin (p + q) × Fin (p + q),
      rootVec ((Equiv.prodCongr (shufflePerm S) (shufflePerm S)) r) i = rootVec r (σ i) :=
    fun r => by
      have h1 : (i = shufflePerm S r.1) ↔ (σ i = r.1) :=
        ⟨fun h => by simp [σ, h], fun h => by simp [σ, ← h]⟩
      have h2 : (i = shufflePerm S r.2) ↔ (σ i = r.2) :=
        ⟨fun h => by simp [σ, h], fun h => by simp [σ, ← h]⟩
      simp [rootVec, h1, h2]
  simp_rw [Equiv.coe_toEmbedding, hvec]
  have hIio : U.filter (· < σ i) = Finset.Iio (σ i) := Finset.ext fun _ => by simp [U]
  have hu : U.card = p + q := by rw [Finset.card_univ, Fintype.card_fin]
  rw [sum_orderedPairs_rootVec U (σ i), ite_eq_left (Finset.mem_univ (σ i)), hIio, Fin.card_Iio, hu]
  unfold stdHalfRho
  push_cast
  ring

/-- Blattner minimal `K`-type highest weight `μ_S = Λ_S + ρ_n(S) - ρ_c` of chamber `S`. -/
def blattnerParam (p q : ℕ) (Λ₀ : Fin (p + q) → ℚ) (S : Finset (Fin (p + q))) : Fin (p + q) → ℚ :=
  chamberWeight Λ₀ S + halfRootSum (noncompactPosRoots p q (chamberWeight Λ₀ S)) -
    halfRootSum (compactPosRoots p q)

/-- Vogan shift identity `μ_S + 2ρ_c = Λ_S + ρ(S)` canceling the compact half-sum defect. -/
theorem blattnerParam_add_two_rho_c (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    blattnerParam p q Λ₀ S + (2 : ℚ) • halfRootSum (compactPosRoots p q) =
      chamberWeight Λ₀ S + halfRootSum (chamberPosRoots (chamberWeight Λ₀ S)) := funext fun i => by
  have hdec := congrFun (halfRootSum_chamber_decomp p q hΛ hS) i
  simp only [blattnerParam, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hdec ⊢
  linarith

/-- Explicit coordinate formula for `2 * blattnerParam p q Λ₀ S i` on both blocks. -/
theorem two_mul_blattnerParam_apply (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) (i : Fin (p + q)) :
    2 * blattnerParam p q Λ₀ S i =
      2 * Λ₀ ((shufflePerm S).symm i) + 1 - 2 * (((shufflePerm S).symm i).1 : ℚ) +
        4 * (i.1 : ℚ) + if i.1 < p then (q : ℚ) - (p : ℚ) else -3 * (p : ℚ) - (q : ℚ) := by
  have hv := congrFun (blattnerParam_add_two_rho_c p q hΛ hS) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chamberWeight] at hv
  have hstd := two_mul_stdHalfRho (p + q) ((shufflePerm S).symm i)
  push_cast at hstd
  have hc := two_mul_compactHalfRho p q i
  have hperm := halfRootSum_chamber_eq_perm p q hΛ S i
  by_cases hi : i.1 < p
  · rw [ite_eq_left hi] at hc ⊢
    linarith
  · rw [ite_eq_right hi] at hc ⊢
    linarith

/-- `K`-dominance of a weight `μ` on `U(p) × U(q)` (`μ` weakly decreasing on each block). -/
def IsBlockDominant (p : ℕ) {n : ℕ} (μ : Fin n → ℚ) : Prop :=
  ∀ i j : Fin n, i ≤ j → (i.1 < p ↔ j.1 < p) → μ j ≤ μ i

/-- Under `IsRegularGap Λ₀`, every Blattner parameter `μ_S` is `K`-dominant on `U(p) × U(q)`. -/
theorem isBlockDominant_blattnerParam (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : IsRegularGap Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    IsBlockDominant p (blattnerParam p q Λ₀ S) := by
  have hanti := strictAnti_of_isRegularGap hΛ
  have hadj : ∀ m k : Fin (p + q), k.1 = m.1 + 1 → (m.1 < p ↔ k.1 < p) →
      blattnerParam p q Λ₀ S k ≤ blattnerParam p q Λ₀ S m := fun m k hkm hsame => by
    have hord := shufflePerm_symm_strictMono hS (Fin.lt_def.mpr (by omega)) hsame
    have hstep : (((shufflePerm S).symm m).1 : ℚ) + 1 ≤ (((shufflePerm S).symm k).1 : ℚ) := by
      exact_mod_cast (hord : ((shufflePerm S).symm m).1 + 1 ≤ ((shufflePerm S).symm k).1)
    have hkm_q : (k.1 : ℚ) = (m.1 : ℚ) + 1 := by exact_mod_cast hkm
    have hm_eq := two_mul_blattnerParam_apply p q hanti hS m
    have hk_eq := two_mul_blattnerParam_apply p q hanti hS k
    simp only [hsame.symm] at hk_eq
    linarith [hΛ _ _ hord]
  intro i j hij hsame
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hij : i.1 ≤ j.1)
  induction d generalizing j with
  | zero => exact (Fin.ext (by omega) : i = j) ▸ le_rfl
  | succ d ih =>
    let m : Fin (p + q) := ⟨i.1 + d, by omega⟩
    have hm_val : m.1 = i.1 + d := rfl
    have hsm : i.1 < p ↔ m.1 < p := ⟨fun hip => by
      have hjp := hsame.mp hip
      omega, fun _ => by omega⟩
    linarith [ih m (Fin.le_def.mpr (by omega)) hsm hm_val,
      hadj m j (by omega) (hsm.symm.trans hsame)]

/-- Standard invariant bilinear pairing `⟨u, v⟩ = ∑_i u_i v_i` on rational weights. -/
def innerWeight {n : ℕ} (u v : Fin n → ℚ) : ℚ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm `‖u‖² = ⟨u, u⟩` on rational weights. -/
def weightNormSq {n : ℕ} (u : Fin n → ℚ) : ℚ := innerWeight u u

/-- Pairing a weight `u` against a root vector `e_{r.1} - e_{r.2}` yields `u(r.1) - u(r.2)`. -/
@[scoped simp] theorem innerWeight_rootVec {n : ℕ} (u : Fin n → ℚ) (r : Fin n × Fin n) :
    innerWeight u (rootVec r) = u r.1 - u r.2 := by
  simp [innerWeight, rootVec, mul_sub, Finset.sum_sub_distrib]

/-- Squared weight norm `weightNormSq u` is always nonnegative. -/
theorem weightNormSq_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ weightNormSq u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private theorem weightNormSq_eq_zero_iff {n : ℕ} (u : Fin n → ℚ) :
    weightNormSq u = 0 ↔ u = 0 := by
  unfold weightNormSq innerWeight
  exact ⟨fun h => funext fun i => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h i
      (Finset.mem_univ i)), fun h => by simp [h]⟩

/-- Finite `Finset` of nonnegative integer root decompositions `∑_{β ∈ Δ⁺_n(Λ)} m_β β = ν`. -/
def kostantSolutions (p q : ℕ) (Λ ν : Fin (p + q) → ℚ) :
    Finset (Fin (p + q) × Fin (p + q) → ℕ) :=
  let R := noncompactPosRoots p q Λ
  let D : ℕ := ∏ s ∈ R, (Λ s.1 - Λ s.2).den
  let B := Nat.floor ((D : ℚ) * innerWeight Λ ν)
  (Fintype.piFinset fun r => if r ∈ R then Finset.range (B + 1) else {0}).filter
    fun m => (∑ r ∈ R, (m r : ℚ) • rootVec r) = ν

private theorem innerWeight_sum_smul_rootVec {n : ℕ} (u : Fin n → ℚ)
    (R : Finset (Fin n × Fin n)) (m : Fin n × Fin n → ℕ) :
    innerWeight u (∑ r ∈ R, (m r : ℚ) • rootVec r) =
      ∑ r ∈ R, (m r : ℚ) * (u r.1 - u r.2) := by
  unfold innerWeight
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := innerWeight_rootVec u r
  unfold innerWeight at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Universal characterization of `kostantSolutions` without artificial multiplicity cutoffs. -/
theorem mem_kostantSolutions_iff (p q : ℕ) (Λ ν : Fin (p + q) → ℚ)
    (m : Fin (p + q) × Fin (p + q) → ℕ) :
    m ∈ kostantSolutions p q Λ ν ↔ (∀ r, r ∉ noncompactPosRoots p q Λ → m r = 0) ∧
      (∑ r ∈ noncompactPosRoots p q Λ, (m r : ℚ) • rootVec r) = ν := by
  set R := noncompactPosRoots p q Λ
  unfold kostantSolutions
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hbox, hsum⟩ => ⟨fun r hr => ?_, hsum⟩, fun ⟨hsupp, hsum⟩ => ⟨fun r => ?_, hsum⟩⟩
  · have hm := hbox r
    rwa [ite_eq_right hr, Finset.mem_singleton] at hm
  · by_cases hr : r ∈ R
    · rw [ite_eq_left hr, Finset.mem_range]
      set D : ℕ := ∏ s ∈ R, (Λ s.1 - Λ s.2).den
      set g := Λ r.1 - Λ r.2
      have hg_num : (1 : ℚ) ≤ (g.num : ℚ) := by
        exact_mod_cast (Rat.num_pos.mpr (sub_pos.mpr (Finset.mem_filter.mp hr).2.2.2) : 1 ≤ g.num)
      have hdiv := (div_eq_iff (Nat.cast_ne_zero.mpr g.den_ne_zero)).mp g.num_div_den
      have hrest_ge : (1 : ℚ) ≤ ((∏ s ∈ R.erase r, (Λ s.1 - Λ s.2).den : ℕ) : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)
      have hD_split : (D : ℚ) =
          (g.den : ℚ) * ((∏ s ∈ R.erase r, (Λ s.1 - Λ s.2).den : ℕ) : ℚ) := by
        exact_mod_cast (Finset.mul_prod_erase R (fun s => (Λ s.1 - Λ s.2).den) hr).symm
      have hge1 : 1 ≤ (D : ℚ) * g := by
        have hmul := mul_le_mul hrest_ge ((by linarith : (g.den : ℚ) * g = g.num) ▸ hg_num)
          zero_le_one (le_trans zero_le_one hrest_ge)
        rw [hD_split]
        linarith
      have hterm_le : (m r : ℚ) * g ≤ innerWeight Λ ν := by
        rw [← hsum, innerWeight_sum_smul_rootVec]
        exact Finset.single_le_sum (fun s hs => mul_nonneg (Nat.cast_nonneg _)
          (le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hs).2.2.2))) hr
      have hfl := Nat.le_floor (a := (D : ℚ) * innerWeight Λ ν) (by
        linarith [mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg (m r)),
          mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg D)] : (m r : ℚ) ≤ _)
      omega
    · rw [ite_eq_right hr, Finset.mem_singleton]
      exact hsupp r hr

private theorem pos_inner_of_mem_noncompact (p q : ℕ) (Λ : Fin (p + q) → ℚ)
    {m : Fin (p + q) × Fin (p + q) → ℕ} {r : Fin (p + q) × Fin (p + q)}
    (hr : r ∈ noncompactPosRoots p q Λ) (hmr : m r ≠ 0) :
    0 < ∑ s ∈ noncompactPosRoots p q Λ, (m s : ℚ) * (Λ s.1 - Λ s.2) := by
  have hm_pos : (1 : ℚ) ≤ (m r : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hmr : 1 ≤ m r)
  have hr' : Λ r.2 < Λ r.1 := (Finset.mem_filter.mp hr).2.2.2
  exact lt_of_lt_of_le (mul_pos (by linarith) (by linarith))
    (Finset.single_le_sum (fun s hs => mul_nonneg (Nat.cast_nonneg (m s))
      (le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hs).2.2.2))) hr)

/-- At zero weight `ν = 0`, the unique noncompact Kostant partition is the zero tuple. -/
theorem kostantSolutions_zero (p q : ℕ) (Λ : Fin (p + q) → ℚ) :
    kostantSolutions p q Λ 0 = {0} := Finset.ext fun m => by
  rw [mem_kostantSolutions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hsupp, hsum⟩ => funext fun r => ?_, fun h =>
    h ▸ ⟨fun _ _ => rfl, Finset.sum_eq_zero fun _ _ => funext fun _ => by simp⟩⟩
  by_cases hr : r ∈ noncompactPosRoots p q Λ
  · by_contra hne
    have hp := innerWeight_sum_smul_rootVec Λ (noncompactPosRoots p q Λ) m
    rw [hsum] at hp
    have h0 : innerWeight Λ 0 = 0 := by simp [innerWeight]
    linarith [pos_inner_of_mem_noncompact p q Λ hr hne]
  · exact hsupp r hr

/-- Noncompact Kostant partition function `P_n(Λ, ν) = |kostantSolutions p q Λ ν|`. -/
def noncompactKostant (p q : ℕ) (Λ ν : Fin (p + q) → ℚ) : ℕ := (kostantSolutions p q Λ ν).card

/-- Normalization `P_n(Λ, 0) = 1` of the noncompact Kostant partition function. -/
@[scoped simp] theorem noncompactKostant_zero (p q : ℕ) (Λ : Fin (p + q) → ℚ) :
    noncompactKostant p q Λ 0 = 1 := by
  rw [noncompactKostant, kostantSolutions_zero, Finset.card_singleton]

/-- `P_n(Λ, ν) = 0` whenever `ν ≠ 0` and `⟨Λ, ν⟩ ≤ 0`. -/
theorem noncompactKostant_zero_of_inner_le (p q : ℕ) (Λ ν : Fin (p + q) → ℚ)
    (hν : ν ≠ 0) (hpair : innerWeight Λ ν ≤ 0) : noncompactKostant p q Λ ν = 0 := by
  rw [noncompactKostant, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_kostantSolutions_iff] at hm
  obtain ⟨r, hr, hmr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm.2.symm ▸ hν)
  have hne : m r ≠ 0 := fun h0 => hmr (funext fun _ => by simp [h0])
  have hp := innerWeight_sum_smul_rootVec Λ (noncompactPosRoots p q Λ) m
  rw [hm.2] at hp
  linarith [pos_inner_of_mem_noncompact p q Λ hr hne]

/-- Every noncompact positive root `β ∈ Δ⁺_n(Λ)` satisfies `1 ≤ P_n(Λ, β)`. -/
theorem pos_noncompactKostant_rootVec (p q : ℕ) (Λ : Fin (p + q) → ℚ)
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ noncompactPosRoots p q Λ) :
    1 ≤ noncompactKostant p q Λ (rootVec r) := by
  refine Finset.one_le_card.mpr ⟨fun s => if s = r then 1 else 0, (mem_kostantSolutions_iff ..).mpr
    ⟨fun s hs => ite_eq_right (fun h : s = r => hs (h ▸ hr)), ?_⟩⟩
  rw [← Finset.add_sum_erase _ _ hr]
  simp only [↓reduceIte, Nat.cast_one, one_smul]
  rw [Finset.sum_eq_zero fun s hs => funext fun _ => by simp [(Finset.mem_erase.mp hs).1], add_zero]

/-- Compact Weyl group `W_K(p, q)` preserving the `U(p)` and `U(q)` coordinate blocks. -/
def compactWeylGroup (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun w => ∀ i : Fin (p + q), i.1 < p ↔ (w i).1 < p

/-- The identity permutation belongs to `compactWeylGroup p q`. -/
theorem one_mem_compactWeylGroup (p q : ℕ) :
    (1 : Equiv.Perm (Fin (p + q))) ∈ compactWeylGroup p q := by simp [compactWeylGroup]

/-- Left Weyl group action `(w · μ)(i) = μ(w⁻¹(i))` on weights. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (μ : Fin n → ℚ) : Fin n → ℚ := fun i => μ (w.symm i)

/-- Orthogonal invariance `‖w · μ‖² = ‖μ‖²` of `weightNormSq` under `weylAct`. -/
theorem weightNormSq_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (μ : Fin n → ℚ) :
    weightNormSq (weylAct w μ) = weightNormSq μ := Equiv.sum_comp w.symm (fun i => μ i * μ i)

private theorem eq_one_of_strictMono_perm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : StrictMono σ) : σ = 1 := Equiv.Perm.ext fun x => by
  have himg : (Finset.Iio x).image σ = Finset.Iio (σ x) := Finset.ext fun z => by
    simp only [Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ hσ hy, fun hz => ⟨σ.symm z, by_contra fun hge =>
      not_lt_of_ge (σ.apply_symm_apply z ▸ hσ.monotone (le_of_not_gt hge)) hz,
      σ.apply_symm_apply z⟩⟩
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio, Fin.card_Iio] at hc
  exact Fin.ext hc.symm

private theorem swap_mem_compactWeylGroup {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))}
    (hσ : σ ∈ compactWeylGroup p q) {a b : Fin (p + q)} (hsame : a.1 < p ↔ b.1 < p) :
    σ * Equiv.swap a b ∈ compactWeylGroup p q := by
  rw [compactWeylGroup, Finset.mem_filter] at hσ ⊢
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  rw [Equiv.Perm.mul_apply]
  rcases eq_or_ne i a with rfl | hia
  · rwa [Equiv.swap_apply_left, ← hσ.2 b]
  · rcases eq_or_ne i b with rfl | hib
    · rw [Equiv.swap_apply_right, ← hσ.2 a]
      exact hsame.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
      exact hσ.2 i

private theorem innerWeight_comp_swap_sub {n : ℕ} (u v : Fin n → ℚ) (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a ≠ b) :
    (∑ i : Fin n, u i * v ((σ * Equiv.swap a b) i)) - (∑ i : Fin n, u i * v (σ i)) =
      (u a - u b) * (v (σ b) - v (σ a)) := by
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hb,
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => u i * v (σ i)) (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) (f := fun i => u i * v (σ i)) hb,
    Finset.sum_congr rfl fun x hx => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1],
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  ring

/-- Strict block rearrangement inequality on `compactWeylGroup p q` for `w ≠ 1`. -/
theorem innerWeight_weylAct_lt_of_ne_one (p q : ℕ) {u v : Fin (p + q) → ℚ}
    (hu : ∀ i j : Fin (p + q), i < j → (i.1 < p ↔ j.1 < p) → u j < u i)
    (hv : ∀ i j : Fin (p + q), i < j → (i.1 < p ↔ j.1 < p) → v j < v i)
    {w : Equiv.Perm (Fin (p + q))} (hw : w ∈ compactWeylGroup p q) (hne : w ≠ 1) :
    innerWeight u (weylAct w v) < innerWeight u v := by
  have hstep : ∀ {σ : Equiv.Perm (Fin (p + q))}, σ ∈ compactWeylGroup p q → σ ≠ 1 →
      ∃ τ ∈ compactWeylGroup p q, (∑ i, u i * v (σ i)) < ∑ i, u i * v (τ i) :=
    fun {σ} hσ hσ1 => by
      have hex_inv : ∃ a b : Fin (p + q), a < b ∧ σ b ≤ σ a := by_contra fun hall =>
        hσ1 (eq_one_of_strictMono_perm fun a b hab =>
          by_contra fun hnot => hall ⟨a, b, hab, le_of_not_gt hnot⟩)
      rcases hex_inv with ⟨a, b, hab, hge⟩
      have hba : σ b < σ a := lt_of_le_of_ne hge (fun h => ne_of_lt hab (σ.injective h.symm))
      have hσm := (Finset.mem_filter.mp hσ).2
      have hsame : a.1 < p ↔ b.1 < p := ⟨fun hap => by_contra fun hbp =>
        not_lt_of_ge (le_trans (Nat.le_of_not_lt fun h => hbp ((hσm b).mpr h))
          (le_of_lt hba)) ((hσm a).mp hap), fun hbp => lt_trans hab hbp⟩
      refine ⟨σ * Equiv.swap a b, swap_mem_compactWeylGroup hσ hsame, ?_⟩
      have hpos := mul_pos (sub_pos.mpr (hu a b hab hsame))
        (sub_pos.mpr (hv (σ b) (σ a) hba ((hσm b).symm.trans (hsame.symm.trans (hσm a)))))
      linarith [innerWeight_comp_swap_sub u v σ (ne_of_lt hab)]
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := Finset.exists_max_image (compactWeylGroup p q)
    (fun σ => ∑ i, u i * v (σ i)) ⟨1, one_mem_compactWeylGroup p q⟩
  have hσ₀_eq : σ₀ = 1 := by_contra fun hne0 => by
    rcases hstep hσ₀_mem hne0 with ⟨τ, hτ_mem, hτ_gt⟩
    linarith [hσ₀_max τ hτ_mem]
  subst hσ₀_eq
  have hsymm_mem : w.symm ∈ compactWeylGroup p q := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i => by simpa using ((Finset.mem_filter.mp hw).2 (w.symm i)).symm⟩
  rcases hstep hsymm_mem (fun h => hne (Equiv.Perm.ext fun x => by
    simpa using (Equiv.Perm.ext_iff.mp h (w x)).symm)) with ⟨τ, hτ_mem, hτ_gt⟩
  exact lt_of_lt_of_le hτ_gt (hσ₀_max τ hτ_mem)

private theorem strictBlockAnti_add_compactHalfRho (p q : ℕ) {μ : Fin (p + q) → ℚ}
    (hdom : IsBlockDominant p μ) : ∀ i j : Fin (p + q), i < j → (i.1 < p ↔ j.1 < p) →
      (μ + halfRootSum (compactPosRoots p q)) j < (μ + halfRootSum (compactPosRoots p q)) i :=
  fun i j hij hsame => by
    have hμ := hdom i j (le_of_lt hij) hsame
    have hij_q : (i.1 : ℚ) < (j.1 : ℚ) := by exact_mod_cast hij
    have hci := two_mul_compactHalfRho p q i
    have hcj := two_mul_compactHalfRho p q j
    simp only [hsame.symm] at hcj
    simp only [Pi.add_apply]
    by_cases hip : i.1 < p
    · rw [ite_eq_left hip] at hci hcj
      linarith
    · rw [ite_eq_right hip] at hci hcj
      linarith

/-- Hecht-Schmid alternating Blattner `K`-type multiplicity `m(π_S, μ)` on `U(p) × U(q)`. -/
def blattnerMultiplicity (p q : ℕ) (Λ₀ : Fin (p + q) → ℚ)
    (S : Finset (Fin (p + q))) (μ : Fin (p + q) → ℚ) : ℤ :=
  let ΛS := chamberWeight Λ₀ S
  let ρc := halfRootSum (compactPosRoots p q)
  let μS := blattnerParam p q Λ₀ S
  ∑ w ∈ compactWeylGroup p q,
    (Equiv.Perm.sign w : ℤ) * (noncompactKostant p q ΛS (weylAct w (μ + ρc) - (μS + ρc)) : ℤ)

/-- Compact Weyl reflection antisymmetry of `blattnerMultiplicity` around `μ_S + ρ_c`. -/
theorem blattnerMultiplicity_weyl_shift (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q)
    {w₀ : Equiv.Perm (Fin (p + q))} (hw₀ : w₀ ∈ compactWeylGroup p q) :
    blattnerMultiplicity p q Λ₀ S
      (weylAct w₀ (blattnerParam p q Λ₀ S + halfRootSum (compactPosRoots p q)) -
        halfRootSum (compactPosRoots p q)) = Equiv.Perm.sign w₀ := by
  set ρc := halfRootSum (compactPosRoots p q)
  set μS := blattnerParam p q Λ₀ S
  set ΛS := chamberWeight Λ₀ S
  have hw₀_inv : w₀⁻¹ ∈ compactWeylGroup p q := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i => by simpa using ((Finset.mem_filter.mp hw₀).2 (w₀⁻¹ i)).symm⟩
  have hact : ∀ w : Equiv.Perm (Fin (p + q)),
      weylAct w (weylAct w₀ (μS + ρc) - ρc + ρc) = weylAct (w * w₀) (μS + ρc) :=
    fun w => funext fun _ => by simp [weylAct, Equiv.Perm.mul_def]
  change (∑ w ∈ compactWeylGroup p q, (Equiv.Perm.sign w : ℤ) *
    (noncompactKostant p q ΛS (weylAct w (weylAct w₀ (μS + ρc) - ρc + ρc) - (μS + ρc)) : ℤ)) = _
  simp_rw [hact]
  rw [← Finset.add_sum_erase _ _ hw₀_inv, inv_mul_cancel]
  have hw1 : weylAct (1 : Equiv.Perm (Fin (p + q))) (μS + ρc) = μS + ρc := rfl
  rw [hw1, sub_self, noncompactKostant_zero, Nat.cast_one, mul_one, Equiv.Perm.sign_inv]
  have hrest : (∑ w ∈ (compactWeylGroup p q).erase w₀⁻¹, (Equiv.Perm.sign w : ℤ) *
      (noncompactKostant p q ΛS (weylAct (w * w₀) (μS + ρc) - (μS + ρc)) : ℤ)) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases Finset.mem_erase.mp hw with ⟨hne, hw_mem⟩
      have hprod : w * w₀ ∈ compactWeylGroup p q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => ((Finset.mem_filter.mp hw₀).2 i).trans ((Finset.mem_filter.mp hw_mem).2 (w₀ i))⟩
      have hlt := innerWeight_weylAct_lt_of_ne_one p q (u := ΛS) (v := μS + ρc)
        (fun _ _ hij hs => (strictAnti_of_isRegularGap hΛ) (shufflePerm_symm_strictMono hS hij hs))
        (strictBlockAnti_add_compactHalfRho p q (isBlockDominant_blattnerParam p q hΛ hS))
        hprod (fun h => hne (mul_eq_one_iff_eq_inv.mp h))
      set ν := weylAct (w * w₀) (μS + ρc) - (μS + ρc)
      have hpair : innerWeight ΛS ν < 0 := by
        have hsub : innerWeight ΛS ν =
            innerWeight ΛS (weylAct (w * w₀) (μS + ρc)) - innerWeight ΛS (μS + ρc) := by
          unfold innerWeight ν
          simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [noncompactKostant_zero_of_inner_le p q ΛS ν
        (fun h0 => by simp [h0, innerWeight] at hpair) (le_of_lt hpair)]
      simp
  omega

/-- Hecht-Schmid / Knapp-Vogan Theorem: the minimal `K`-type `μ_S` occurs with multiplicity `1`. -/
theorem blattnerMultiplicity_minimal_eq_one (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    blattnerMultiplicity p q Λ₀ S (blattnerParam p q Λ₀ S) = 1 := by
  have h := blattnerMultiplicity_weyl_shift p q hΛ hS (one_mem_compactWeylGroup p q)
  have hw1 : weylAct (1 : Equiv.Perm (Fin (p + q)))
      (blattnerParam p q Λ₀ S + halfRootSum (compactPosRoots p q)) =
      blattnerParam p q Λ₀ S + halfRootSum (compactPosRoots p q) := rfl
  rwa [hw1, add_sub_cancel_right, Equiv.Perm.sign_one, Units.val_one] at h

/-- Vogan's squared `K`-type norm `‖μ + 2ρ_c‖²` on `U(p) × U(q)`. -/
def voganNormSq (p q : ℕ) (μ : Fin (p + q) → ℚ) : ℚ :=
  weightNormSq (μ + (2 : ℚ) • halfRootSum (compactPosRoots p q))

/-- Hecht-Schmid's shifted squared `K`-type norm `‖μ + ρ_c‖²` on `U(p) × U(q)`. -/
def shiftedNormSq (p q : ℕ) (μ : Fin (p + q) → ℚ) : ℚ :=
  weightNormSq (μ + halfRootSum (compactPosRoots p q))

private theorem weightNormSq_add {n : ℕ} (u v : Fin n → ℚ) :
    weightNormSq (u + v) = weightNormSq u + 2 * innerWeight u v + weightNormSq v := by
  unfold weightNormSq innerWeight
  simp_rw [Pi.add_apply]
  have hpt : ∀ i : Fin n, (u i + v i) * (u i + v i) =
      u i * u i + 2 * (u i * v i) + v i * v i := fun _ => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem inner_vogan_shift_pos (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) {r : Fin (p + q) × Fin (p + q)}
    (hr : r ∈ noncompactPosRoots p q (chamberWeight Λ₀ S)) :
    0 < innerWeight (blattnerParam p q Λ₀ S + (2 : ℚ) • halfRootSum (compactPosRoots p q))
      (rootVec r) := by
  rw [blattnerParam_add_two_rho_c p q hΛ hS, innerWeight_rootVec]
  simp only [Pi.add_apply]
  have hr' : chamberWeight Λ₀ S r.2 < chamberWeight Λ₀ S r.1 := (Finset.mem_filter.mp hr).2.2.2
  have hord : (shufflePerm S).symm r.1 < (shufflePerm S).symm r.2 := by_contra fun hge => by
    rcases lt_or_eq_of_le (le_of_not_gt hge) with hgt | heq
    · unfold chamberWeight at hr'
      linarith [hΛ hgt]
    · exact (Finset.mem_filter.mp hr).2.1 ((shufflePerm S).symm.injective heq.symm)
  linarith [halfRootSum_chamber_eq_perm p q hΛ S r.1,
    halfRootSum_chamber_eq_perm p q hΛ S r.2, strictAnti_stdHalfRho (p + q) hord]

/-- Adding any noncompact positive root `β ∈ Δ⁺_n(Λ_S)` strictly increases Vogan's norm. -/
theorem voganNormSq_lt_add_noncompactRoot (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : StrictAnti Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q)
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ noncompactPosRoots p q (chamberWeight Λ₀ S)) :
    voganNormSq p q (blattnerParam p q Λ₀ S) <
      voganNormSq p q (blattnerParam p q Λ₀ S + rootVec r) := by
  unfold voganNormSq
  have hassoc :
      blattnerParam p q Λ₀ S + rootVec r + (2 : ℚ) • halfRootSum (compactPosRoots p q) =
        (blattnerParam p q Λ₀ S + (2 : ℚ) • halfRootSum (compactPosRoots p q)) + rootVec r :=
    funext fun _ => by
      simp only [Pi.add_apply]
      ring
  rw [hassoc, weightNormSq_add (blattnerParam p q Λ₀ S +
    (2 : ℚ) • halfRootSum (compactPosRoots p q)) (rootVec r)]
  linarith [inner_vogan_shift_pos p q hΛ hS hr, weightNormSq_nonneg (rootVec r)]

/-- Vogan-norm uniqueness of the minimal `K`-type `μ_S` among `K`-dominant weights. -/
theorem eq_blattnerParam_of_voganNormSq_le (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q)
    {μ : Fin (p + q) → ℚ} (hdom : IsBlockDominant p μ) (hmul : blattnerMultiplicity p q Λ₀ S μ ≠ 0)
    (hnorm : voganNormSq p q μ ≤ voganNormSq p q (blattnerParam p q Λ₀ S)) :
    μ = blattnerParam p q Λ₀ S := by
  set ρc := halfRootSum (compactPosRoots p q)
  set μS := blattnerParam p q Λ₀ S
  obtain ⟨w, hw_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
  have hkost : noncompactKostant p q (chamberWeight Λ₀ S) (weylAct w (μ + ρc) - (μS + ρc)) ≠ 0 :=
    fun h0 => hterm (by rw [h0, Nat.cast_zero, mul_zero])
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hkost) with ⟨m, hm⟩
  rw [mem_kostantSolutions_iff] at hm
  set ν := weylAct w (μ + ρc) - (μS + ρc)
  have h0 : IsBlockDominant p (0 : Fin (p + q) → ℚ) := fun _ _ _ _ => le_rfl
  have hρc_anti : ∀ i j : Fin (p + q), i < j → (i.1 < p ↔ j.1 < p) → ρc j < ρc i :=
    fun i j hij hs => by simpa [ρc] using strictBlockAnti_add_compactHalfRho p q h0 i j hij hs
  have hcomm : ∀ x : Fin (p + q) → ℚ, innerWeight x ρc = innerWeight ρc x :=
    fun _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hv_μ : voganNormSq p q μ =
      weightNormSq (μ + ρc) + 2 * innerWeight ρc (μ + ρc) + weightNormSq ρc := by
    rw [voganNormSq, (funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                                         ring : μ + (2 : ℚ) • ρc = (μ + ρc) + ρc),
      weightNormSq_add, hcomm]
  have hv_w : voganNormSq p q μS + 2 * innerWeight (μS + (2 : ℚ) • ρc) ν + weightNormSq ν =
      weightNormSq (μ + ρc) + 2 * innerWeight ρc (weylAct w (μ + ρc)) + weightNormSq ρc := by
    rw [voganNormSq, ← weightNormSq_add (μS + (2 : ℚ) • ρc) ν,
      ← (funext fun _ => by simp only [ν, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                            ring : weylAct w (μ + ρc) + ρc = (μS + (2 : ℚ) • ρc) + ν),
      weightNormSq_add, weightNormSq_weylAct, hcomm]
  have hinner_nn : 0 ≤ innerWeight (μS + (2 : ℚ) • ρc) ν := by
    rw [← hm.2, innerWeight_sum_smul_rootVec]
    refine Finset.sum_nonneg fun r hr => ?_
    have hpos := inner_vogan_shift_pos p q (strictAnti_of_isRegularGap hΛ) hS hr
    rw [innerWeight_rootVec] at hpos
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
  have hrearr : innerWeight ρc (weylAct w (μ + ρc)) ≤ innerWeight ρc (μ + ρc) := by
    rcases eq_or_ne w 1 with rfl | hw1
    · exact le_rfl
    · exact le_of_lt (innerWeight_weylAct_lt_of_ne_one p q hρc_anti
        (strictBlockAnti_add_compactHalfRho p q hdom) hw_mem hw1)
  have hν0 : ν = 0 := (weightNormSq_eq_zero_iff ν).mp (by linarith [weightNormSq_nonneg ν])
  have hw1 : w = 1 := by_contra fun hw_ne => by
    linarith [innerWeight_weylAct_lt_of_ne_one p q hρc_anti
      (strictBlockAnti_add_compactHalfRho p q hdom) hw_mem hw_ne, weightNormSq_nonneg ν]
  subst hw1
  refine funext fun i => ?_
  have hi : (μ i + ρc i) - (μS i + ρc i) = 0 := congrFun hν0 i
  linarith

/-- Vogan-norm lower-bound exclusion `m(π_S, μ) = 0` for `K`-dominant `μ` below `μ_S`. -/
theorem blattnerMult_zero_of_voganNorm_lt (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q)
    {μ : Fin (p + q) → ℚ} (hdom : IsBlockDominant p μ)
    (hnorm : voganNormSq p q μ < voganNormSq p q (blattnerParam p q Λ₀ S)) :
    blattnerMultiplicity p q Λ₀ S μ = 0 := by
  by_contra hne
  exact lt_irrefl _ (eq_blattnerParam_of_voganNormSq_le p q hΛ hS hdom hne
    (le_of_lt hnorm) ▸ hnorm)

/-- Shifted-norm lower-bound exclusion `m(π_S, μ) = 0` when `‖μ + ρ_c‖² < ‖μ_S + ρ_c‖²`. -/
theorem blattnerMult_zero_of_shiftedNorm_lt (p q : ℕ) (Λ₀ : Fin (p + q) → ℚ)
    (S : Finset (Fin (p + q))) (hpos : ∀ r ∈ noncompactPosRoots p q (chamberWeight Λ₀ S),
      (blattnerParam p q Λ₀ S + halfRootSum (compactPosRoots p q)) r.2 ≤
        (blattnerParam p q Λ₀ S + halfRootSum (compactPosRoots p q)) r.1) {μ : Fin (p + q) → ℚ}
    (hnorm : shiftedNormSq p q μ < shiftedNormSq p q (blattnerParam p q Λ₀ S)) :
    blattnerMultiplicity p q Λ₀ S μ = 0 := by
  by_contra hmul
  set ρc := halfRootSum (compactPosRoots p q)
  set μS := blattnerParam p q Λ₀ S
  obtain ⟨w, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
  have hne : noncompactKostant p q (chamberWeight Λ₀ S) (weylAct w (μ + ρc) - (μS + ρc)) ≠ 0 :=
    fun h0 => hterm (by rw [h0, Nat.cast_zero, mul_zero])
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨m, hm⟩
  rw [mem_kostantSolutions_iff] at hm
  set ν := weylAct w (μ + ρc) - (μS + ρc)
  have hnorm_w : shiftedNormSq p q μ =
      shiftedNormSq p q μS + 2 * innerWeight (μS + ρc) ν + weightNormSq ν := by
    rw [shiftedNormSq, ← weightNormSq_weylAct w (μ + ρc),
      (funext fun _ => by simp [ν] : weylAct w (μ + ρc) = (μS + ρc) + ν),
      weightNormSq_add, ← shiftedNormSq]
  have hinner_nn : 0 ≤ innerWeight (μS + ρc) ν := by
    rw [← hm.2, innerWeight_sum_smul_rootVec]
    exact Finset.sum_nonneg fun r hr =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hpos r hr))
  linarith [weightNormSq_nonneg ν]

private theorem blattnerParam_ne_of_min_mem (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : StrictAnti Λ₀) {S T : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) (hT : T ∈ chamberSubsets p q) {r : Fin (p + q)}
    (hrS : r ∈ S) (hrT : r ∉ T) (hflt : S.filter (· < r) = T.filter (· < r)) :
    blattnerParam p q Λ₀ S ≠ blattnerParam p q Λ₀ T := fun heq => by
  set i := shufflePerm S r
  have hi_lt : i.1 < p := by
    have h1 := (shufflePerm_lt_card_iff S r).mpr hrS
    have hSc := (Finset.mem_powersetCard.mp hS).2
    omega
  set r' := (shufflePerm T).symm i
  have hr'T : r' ∈ T := (symm_shufflePerm_mem_iff hT i).mpr hi_lt
  have hi_S : i.1 = (S.filter (· < r)).card := by
    change shuffleRank S r = _
    rw [shuffleRank, ite_eq_left hrS]
  have hi_T : i.1 = (T.filter (· < r')).card := by
    have hv := congrArg Fin.val (Equiv.apply_symm_apply (shufflePerm T) i)
    change shuffleRank T r' = i.1 at hv
    rwa [shuffleRank, ite_eq_left hr'T, eq_comm] at hv
  have hlt_rr' : r < r' := by
    rcases lt_trichotomy r r' with hlt | heq_rr | hgt
    · exact hlt
    · exact False.elim (hrT (heq_rr ▸ hr'T))
    · refine False.elim (ne_of_lt (card_filter_lt_strictMono T hr'T hgt) ?_)
      rw [← hi_T, hi_S, hflt]
  have h1 := two_mul_blattnerParam_apply p q hΛ hS i
  rw [Equiv.symm_apply_apply (shufflePerm S) r] at h1
  have hr_q : (r.1 : ℚ) < (r'.1 : ℚ) := by exact_mod_cast hlt_rr'
  linarith [two_mul_blattnerParam_apply p q hΛ hT i, hΛ hlt_rr', congrFun heq i]

/-- Complete chamber separation across `Π_{p,q}(Λ₀)`: `μ_S = μ_T ↔ S = T`. -/
theorem blattnerParam_eq_iff (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S T : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) (hT : T ∈ chamberSubsets p q) :
    blattnerParam p q Λ₀ S = blattnerParam p q Λ₀ T ↔ S = T := by
  refine ⟨fun hμ => by_contra fun hne => ?_, fun h => h ▸ rfl⟩
  set D := (S \ T) ∪ (T \ S)
  have hmemD : ∀ {x}, x ∈ D ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := fun {x} => by
    simp [D, Finset.mem_union, Finset.mem_sdiff]
  have hD : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp => hne <| Finset.ext fun x =>
    ⟨fun hxS => by_contra fun hxT => Finset.notMem_empty x (hemp ▸ hmemD.mpr (Or.inl ⟨hxS, hxT⟩)),
     fun hxT => by_contra fun hxS => Finset.notMem_empty x (hemp ▸ hmemD.mpr (Or.inr ⟨hxT, hxS⟩))⟩
  set r := D.min' hD
  have hflt : S.filter (· < r) = T.filter (· < r) := Finset.ext fun x => by
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxS, hxr⟩ => ⟨by_contra fun hxT =>
        not_lt_of_ge (Finset.min'_le D x (hmemD.mpr (Or.inl ⟨hxS, hxT⟩))) hxr, hxr⟩,
      fun ⟨hxT, hxr⟩ => ⟨by_contra fun hxS =>
        not_lt_of_ge (Finset.min'_le D x (hmemD.mpr (Or.inr ⟨hxT, hxS⟩))) hxr, hxr⟩⟩
  rcases hmemD.mp (Finset.min'_mem D hD) with ⟨hrS, hrT⟩ | ⟨hrT, hrS⟩
  · exact blattnerParam_ne_of_min_mem p q hΛ hS hT hrS hrT hflt hμ
  · exact blattnerParam_ne_of_min_mem p q hΛ hT hS hrT hrS hflt.symm hμ.symm

/-- Every minimal `K`-type in the Vogan packet image determines a unique chamber `S`. -/
theorem existsUnique_chamber_of_ktype (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {μ : Fin (p + q) → ℚ} (hμ : μ ∈ (chamberSubsets p q).image (blattnerParam p q Λ₀)) :
    ∃! S : Finset (Fin (p + q)), S ∈ chamberSubsets p q ∧ blattnerParam p q Λ₀ S = μ := by
  rcases Finset.mem_image.mp hμ with ⟨S, hS, rfl⟩
  exact ⟨S, ⟨hS, rfl⟩, fun T ⟨hT, hTS⟩ => (blattnerParam_eq_iff p q hΛ hT hS).mp hTS⟩

/-- Vogan-norm constancy across all chambers in `Π_{p,q}(Λ₀)`: `‖μ_S + 2ρ_c‖² = ‖Λ₀ + ρ_std‖²`. -/
theorem voganNormSq_blattnerParam_eq (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    voganNormSq p q (blattnerParam p q Λ₀ S) = weightNormSq (Λ₀ + stdHalfRho (p + q)) := by
  rw [voganNormSq, blattnerParam_add_two_rho_c p q hΛ hS,
    (funext fun i => by simp [chamberWeight, weylAct, halfRootSum_chamber_eq_perm p q hΛ S i] :
      chamberWeight Λ₀ S + halfRootSum (chamberPosRoots (chamberWeight Λ₀ S)) =
        weylAct (shufflePerm S) (Λ₀ + stdHalfRho (p + q))),
    weightNormSq_weylAct]

/-- Kronecker-delta diagonalization of minimal `K`-type multiplicities across `Π_{p,q}(Λ₀)`. -/
theorem blattnerMultiplicity_kronecker (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S T : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) (hT : T ∈ chamberSubsets p q) :
    blattnerMultiplicity p q Λ₀ S (blattnerParam p q Λ₀ T) = if S = T then 1 else 0 := by
  have hanti := strictAnti_of_isRegularGap hΛ
  split_ifs with hST
  · exact hST ▸ blattnerMultiplicity_minimal_eq_one p q hΛ hS
  · by_contra hmul
    have hnorm_le : voganNormSq p q (blattnerParam p q Λ₀ T) ≤
        voganNormSq p q (blattnerParam p q Λ₀ S) := by
      rw [voganNormSq_blattnerParam_eq p q hanti hT, voganNormSq_blattnerParam_eq p q hanti hS]
    exact hST ((blattnerParam_eq_iff p q hanti hT hS).mp
      (eq_blattnerParam_of_voganNormSq_le p q hΛ hS
        (isBlockDominant_blattnerParam p q hΛ hT) hmul hnorm_le)).symm

/-- Real dimension `dim_ℝ(U(p, q) / (U(p) × U(q))) = 2 * p * q` of the symmetric quotient. -/
def symmetricRealDim (p q : ℕ) : ℕ := 2 * (p * q)

/-- Half-real symmetric dimension `q(U(p, q)) = p * q`. -/
def symmetricHalfDim (p q : ℕ) : ℕ := p * q

/-- Exact dimension doubling relation `2 * q(U(p, q)) = dim_ℝ(U(p, q) / (U(p) × U(q)))`. -/
theorem two_mul_symmetricHalfDim (p q : ℕ) : 2 * symmetricHalfDim p q = symmetricRealDim p q := rfl

/-- Harish-Chandra elliptic character sign `(-1)^{q(U(p,q))} = (-1)^{pq}`. -/
def harishChandraSign (p q : ℕ) : ℤ := (-1 : ℤ) ^ symmetricHalfDim p q

/-- Explicit formula `harishChandraSign p q = (-1)^{p * q}` and involutive square `= 1`. -/
theorem harishChandraSign_eq_pow (p q : ℕ) :
    harishChandraSign p q = (-1 : ℤ) ^ (p * q) ∧ harishChandraSign p q ^ 2 = 1 :=
  ⟨rfl, by rw [harishChandraSign, symmetricHalfDim, ← pow_mul, mul_comm _ 2, pow_mul]
           norm_num⟩

/-- Standard negative roots `Δ⁻_std = {(j, k) | k < j}` on `Fin n`. -/
def stdNegRoots (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun r => r.2 < r.1

/-- Weyl-group sign of `shufflePerm S` equals `(-1)^{|Δ⁺_n(Λ_S) ∩ Δ⁻_std|}` across all chambers. -/
theorem sign_shufflePerm_mul_neg_pow (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀)
    {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    ((Equiv.Perm.sign (shufflePerm S) : ℤˣ) : ℤ) *
      (-1 : ℤ) ^ (noncompactPosRoots p q (chamberWeight Λ₀ S) ∩ stdNegRoots (p + q)).card = 1 := by
  set σ := (shufflePerm S).symm
  rw [(Equiv.Perm.sign_symm (shufflePerm S)).symm, Equiv.Perm.sign_eq_prod_prod_Ioi σ]
  have hinner : ∀ i : Fin (p + q), (∏ j ∈ Finset.Ioi i, if σ i < σ j then (1 : ℤˣ) else -1) =
      (-1 : ℤˣ) ^ ((Finset.Ioi i).filter (fun j => ¬σ i < σ j)).card := fun i => by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hinner, Finset.prod_pow_eq_pow_sum, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  have hbi : (∑ i : Fin (p + q), ((Finset.Ioi i).filter (fun j => ¬σ i < σ j)).card) =
      (noncompactPosRoots p q (chamberWeight Λ₀ S) ∩ stdNegRoots (p + q)).card := by
    have hfull : noncompactPosRoots p q (chamberWeight Λ₀ S) ∩ stdNegRoots (p + q) =
        chamberPosRoots (chamberWeight Λ₀ S) ∩ stdNegRoots (p + q) := by
      have hemp : compactPosRoots p q ∩ stdNegRoots (p + q) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ hr =>
          lt_asymm (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.1
            (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2
      rw [← compact_union_noncompact_eq p q hΛ hS, Finset.union_inter_distrib_right,
        hemp, Finset.empty_union]
    have hunion : Finset.univ.biUnion
        (fun i : Fin (p + q) => ((Finset.Ioi i).filter (fun j => ¬σ i < σ j)).image (·, i)) =
        chamberPosRoots (chamberWeight Λ₀ S) ∩ stdNegRoots (p + q) := Finset.ext fun r => by
      simp only [chamberPosRoots, stdNegRoots, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter, Finset.mem_Ioi, Finset.mem_inter]
      refine ⟨?_, fun ⟨⟨_, hpos⟩, hgt⟩ => ⟨r.2, r.1, ⟨hgt, fun hlt => ?_⟩, rfl⟩⟩
      · rintro ⟨i, j, ⟨hlt, hnot⟩, rfl⟩
        exact ⟨⟨ne_of_gt hlt, hΛ (lt_of_le_of_ne (le_of_not_gt hnot)
          (fun h => ne_of_lt hlt (σ.injective h.symm)))⟩, hlt⟩
      · unfold chamberWeight at hpos
        linarith [hΛ hlt]
    rw [hfull, ← hunion, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).symm
    · intro i _ k _ hik
      exact Finset.disjoint_left.mpr fun _ hri hrk => by
        rcases Finset.mem_image.mp hri with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hrk with ⟨_, _, heq⟩
        exact hik (congrArg Prod.snd heq).symm
  rw [hbi, ← mul_pow]
  norm_num

/-- Pure data record for a discrete-series chamber member of `U(p, q)`. -/
structure DiscreteChamber (p q : ℕ) where
  /-- Standard decreasing Harish-Chandra infinitesimal character `Λ₀`. -/
  infChar : Fin (p + q) → ℚ
  /-- `p`-element index subset `S` selecting the `U(p)` block ranks. -/
  posIndices : Finset (Fin (p + q))
  /-- Blattner minimal `K`-type highest weight `μ_S`. -/
  minimalKType : Fin (p + q) → ℚ
  /-- Harish-Chandra elliptic character sign `(-1)^{pq}`. -/
  hcSign : ℤ

/-- Canonical constructor assembling `DiscreteChamber p q` from `(Λ₀, S)`. -/
def mkDiscreteChamber (p q : ℕ) (Λ₀ : Fin (p + q) → ℚ) (S : Finset (Fin (p + q))) :
    DiscreteChamber p q := ⟨Λ₀, S, blattnerParam p q Λ₀ S, harishChandraSign p q⟩

/-- Admissibility predicate for a regular discrete-series chamber record. -/
def IsAdmissibleChamber {p q : ℕ} (C : DiscreteChamber p q) : Prop :=
  IsRegularGap C.infChar ∧ C.posIndices ∈ chamberSubsets p q ∧
    C = mkDiscreteChamber p q C.infChar C.posIndices

/-- Regular `mkDiscreteChamber` instances have multiplicity `1` at their minimal `K`-type. -/
theorem mkDiscreteChamber_multiplicity_one (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ}
    (hΛ : IsRegularGap Λ₀) {S : Finset (Fin (p + q))} (hS : S ∈ chamberSubsets p q) :
    blattnerMultiplicity p q Λ₀ S (mkDiscreteChamber p q Λ₀ S).minimalKType = 1 :=
  blattnerMultiplicity_minimal_eq_one p q hΛ hS

/-- Closed `0`-binder holomorphic discrete-series chamber of `U(1, 1)` at trivial character. -/
def u11HolomorphicChamber : DiscreteChamber 1 1 := mkDiscreteChamber 1 1 (stdHalfRho 2) {0}

/-- Closed `0`-binder antiholomorphic discrete-series chamber of `U(1, 1)` at trivial character. -/
def u11AntiholomorphicChamber : DiscreteChamber 1 1 := mkDiscreteChamber 1 1 (stdHalfRho 2) {1}

/-- Closed `0`-binder holomorphic discrete-series chamber of `U(2, 1)` at trivial character. -/
def u21HolomorphicChamber : DiscreteChamber 2 1 := mkDiscreteChamber 2 1 (stdHalfRho 3) {0, 1}

/-- Closed `0`-binder middle non-holomorphic discrete-series chamber of `U(2, 1)`. -/
def u21MiddleChamber : DiscreteChamber 2 1 := mkDiscreteChamber 2 1 (stdHalfRho 3) {0, 2}

/-- Closed `0`-binder antiholomorphic discrete-series chamber of `U(2, 1)` at trivial character. -/
def u21AntiholomorphicChamber : DiscreteChamber 2 1 := mkDiscreteChamber 2 1 (stdHalfRho 3) {1, 2}

/-- Standalone admissibility witness for `u21MiddleChamber` on `U(2, 1)`. -/
theorem isAdmissibleChamber_u21Mid : IsAdmissibleChamber u21MiddleChamber :=
  ⟨isRegularGap_stdHalfRho 3, by decide, rfl⟩

/-- Pure data record for the full discrete-series Vogan packet `Π_{p,q}(Λ₀)`. -/
structure VoganPacket (p q : ℕ) where
  /-- Common regular decreasing infinitesimal character `Λ₀`. -/
  baseChar : Fin (p + q) → ℚ
  /-- Indexing family of `p`-element chamber subsets. -/
  chambers : Finset (Finset (Fin (p + q)))
  /-- Minimal `K`-type spectrum across all packet members. -/
  ktypeSpectrum : Finset (Fin (p + q) → ℚ)
  /-- Uniform Harish-Chandra elliptic character sign `(-1)^{pq}`. -/
  packetSign : ℤ

/-- Canonical constructor for the discrete-series Vogan packet `Π_{p,q}(Λ₀)`. -/
def mkVoganPacket (p q : ℕ) (Λ₀ : Fin (p + q) → ℚ) : VoganPacket p q :=
  ⟨Λ₀, chamberSubsets p q, (chamberSubsets p q).image (blattnerParam p q Λ₀), harishChandraSign p q⟩

/-- Regularity predicate for a discrete-series Vogan packet record. -/
def IsRegularPacket {p q : ℕ} (P : VoganPacket p q) : Prop :=
  IsRegularGap P.baseChar ∧ P = mkVoganPacket p q P.baseChar

/-- The minimal `K`-type spectrum of `mkVoganPacket p q Λ₀` has size `Nat.choose (p + q) p`. -/
theorem card_ktypeSpectrum_mkVoganPacket (p q : ℕ) {Λ₀ : Fin (p + q) → ℚ} (hΛ : StrictAnti Λ₀) :
    (mkVoganPacket p q Λ₀).ktypeSpectrum.card = Nat.choose (p + q) p := by
  unfold mkVoganPacket
  dsimp only
  rw [Finset.card_image_of_injOn
    (fun _ hS _ hT hμ => (blattnerParam_eq_iff p q hΛ hS hT).mp hμ), card_chamberSubsets]

/-- Closed `0`-binder trivial-character Vogan packet of `U(1, 1)`. -/
def u11TrivialPacket : VoganPacket 1 1 := mkVoganPacket 1 1 (stdHalfRho 2)

/-- Closed `0`-binder trivial-character Vogan packet of `U(2, 1)`. -/
def u21TrivialPacket : VoganPacket 2 1 := mkVoganPacket 2 1 (stdHalfRho 3)

/-- Standalone regularity witness for `u21TrivialPacket` on `U(2, 1)`. -/
theorem isRegularPacket_u21Trivial : IsRegularPacket u21TrivialPacket :=
  ⟨isRegularGap_stdHalfRho 3, rfl⟩

private theorem vec2_ext {f g : Fin 2 → ℚ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem vec3_ext {f g : Fin 3 → ℚ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem blattner_std_eq {p q : ℕ} {S : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) {i r : Fin (p + q)} (hr : shufflePerm S r = i) {v : ℚ}
    (hv : (if i.1 < p then (q : ℚ) else -(p : ℚ)) - 2 * (r.1 : ℚ) + 2 * (i.1 : ℚ) = v) :
    (mkDiscreteChamber p q (stdHalfRho (p + q)) S).minimalKType i = v := by
  rw [← hv]
  have hc := two_mul_blattnerParam_apply p q (strictAnti_stdHalfRho _) hS i
  rw [(by rw [← hr, Equiv.symm_apply_apply] : (shufflePerm S).symm i = r)] at hc
  have hstd := two_mul_stdHalfRho (p + q) r
  push_cast at hstd
  change blattnerParam p q (stdHalfRho (p + q)) S i = _
  by_cases hi : i.1 < p
  · rw [ite_eq_left hi] at hc ⊢
    linarith
  · rw [ite_eq_right hi] at hc ⊢
    linarith

private theorem mkChamber_std_spec {p q : ℕ} {S : Finset (Fin (p + q))}
    (hS : S ∈ chamberSubsets p q) {μ : Fin (p + q) → ℚ} {ε : ℤ}
    (hμ : (mkDiscreteChamber p q (stdHalfRho (p + q)) S).minimalKType = μ)
    (hε : (mkDiscreteChamber p q (stdHalfRho (p + q)) S).hcSign = ε) :
    (mkDiscreteChamber p q (stdHalfRho (p + q)) S).minimalKType = μ ∧
      (mkDiscreteChamber p q (stdHalfRho (p + q)) S).hcSign = ε ∧
      blattnerMultiplicity p q (mkDiscreteChamber p q (stdHalfRho (p + q)) S).infChar
        (mkDiscreteChamber p q (stdHalfRho (p + q)) S).posIndices
        (mkDiscreteChamber p q (stdHalfRho (p + q)) S).minimalKType = 1 ∧
      IsAdmissibleChamber (mkDiscreteChamber p q (stdHalfRho (p + q)) S) :=
  ⟨hμ, hε, blattnerMultiplicity_minimal_eq_one p q (isRegularGap_stdHalfRho _) hS,
    ⟨isRegularGap_stdHalfRho _, hS, rfl⟩⟩

/-- Explicit specification of `u11HolomorphicChamber` on `U(1, 1)`. -/
theorem u11HolomorphicChamber_spec :
    u11HolomorphicChamber.minimalKType = ![1, -1] ∧ u11HolomorphicChamber.hcSign = -1 ∧
      blattnerMultiplicity 1 1 u11HolomorphicChamber.infChar
        u11HolomorphicChamber.posIndices u11HolomorphicChamber.minimalKType = 1 ∧
      IsAdmissibleChamber u11HolomorphicChamber :=
  mkChamber_std_spec (by decide) (vec2_ext (blattner_std_eq (by decide) (r := 0) (by decide)
    (by norm_num)) (blattner_std_eq (by decide) (r := 1) (by decide) (by norm_num))) rfl

/-- Explicit specification of `u11AntiholomorphicChamber` on `U(1, 1)`. -/
theorem u11AntiholomorphicChamber_spec :
    u11AntiholomorphicChamber.minimalKType = ![-1, 1] ∧ u11AntiholomorphicChamber.hcSign = -1 ∧
      blattnerMultiplicity 1 1 u11AntiholomorphicChamber.infChar
        u11AntiholomorphicChamber.posIndices u11AntiholomorphicChamber.minimalKType = 1 ∧
      IsAdmissibleChamber u11AntiholomorphicChamber :=
  mkChamber_std_spec (by decide) (vec2_ext (blattner_std_eq (by decide) (r := 1) (by decide)
    (by norm_num)) (blattner_std_eq (by decide) (r := 0) (by decide) (by norm_num))) rfl

/-- Explicit specification of `u21HolomorphicChamber` on `U(2, 1)`. -/
theorem u21HolomorphicChamber_spec :
    u21HolomorphicChamber.minimalKType = ![1, 1, -2] ∧ u21HolomorphicChamber.hcSign = 1 ∧
      blattnerMultiplicity 2 1 u21HolomorphicChamber.infChar
        u21HolomorphicChamber.posIndices u21HolomorphicChamber.minimalKType = 1 ∧
      IsAdmissibleChamber u21HolomorphicChamber :=
  mkChamber_std_spec (by decide) (vec3_ext
    (blattner_std_eq (by decide) (r := 0) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 1) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 2) (by decide)
      (by norm_num [Matrix.tail_cons, Matrix.head_cons]))) rfl

/-- Explicit specification of `u21MiddleChamber` on `U(2, 1)`. -/
theorem u21MiddleChamber_spec :
    u21MiddleChamber.minimalKType = ![1, -1, 0] ∧ u21MiddleChamber.hcSign = 1 ∧
      blattnerMultiplicity 2 1 u21MiddleChamber.infChar
        u21MiddleChamber.posIndices u21MiddleChamber.minimalKType = 1 ∧
      IsAdmissibleChamber u21MiddleChamber :=
  mkChamber_std_spec (by decide) (vec3_ext
    (blattner_std_eq (by decide) (r := 0) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 2) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 1) (by decide)
      (by norm_num [Matrix.tail_cons, Matrix.head_cons]))) rfl

/-- Explicit specification of `u21AntiholomorphicChamber` on `U(2, 1)`. -/
theorem u21AntiholomorphicChamber_spec :
    u21AntiholomorphicChamber.minimalKType = ![-1, -1, 2] ∧ u21AntiholomorphicChamber.hcSign = 1 ∧
      blattnerMultiplicity 2 1 u21AntiholomorphicChamber.infChar
        u21AntiholomorphicChamber.posIndices u21AntiholomorphicChamber.minimalKType = 1 ∧
      IsAdmissibleChamber u21AntiholomorphicChamber :=
  mkChamber_std_spec (by decide) (vec3_ext
    (blattner_std_eq (by decide) (r := 1) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 2) (by decide) (by norm_num))
    (blattner_std_eq (by decide) (r := 0) (by decide)
      (by norm_num [Matrix.tail_cons, Matrix.head_cons]))) rfl

/-- Complete specification of `u11TrivialPacket` exercising all `VoganPacket` fields. -/
theorem u11TrivialPacket_spec :
    (2 : ℚ) • u11TrivialPacket.baseChar = ![1, -1] ∧
      u11TrivialPacket.chambers.card + u11TrivialPacket.ktypeSpectrum.card = 4 ∧
      u11TrivialPacket.packetSign = -1 ∧ IsRegularPacket u11TrivialPacket := by
  refine ⟨vec2_ext (by norm_num [u11TrivialPacket, mkVoganPacket, stdHalfRho])
    (by norm_num [u11TrivialPacket, mkVoganPacket, stdHalfRho]), ?_, rfl,
    ⟨isRegularGap_stdHalfRho 2, rfl⟩⟩
  change (chamberSubsets 1 1).card + (mkVoganPacket 1 1 (stdHalfRho 2)).ktypeSpectrum.card = 4
  rw [card_chamberSubsets 1 1, card_ktypeSpectrum_mkVoganPacket 1 1 (strictAnti_stdHalfRho 2)]
  decide

/-- Complete specification of `u21TrivialPacket` exercising all `VoganPacket` fields. -/
theorem u21TrivialPacket_spec :
    u21TrivialPacket.baseChar = ![1, 0, -1] ∧
      u21TrivialPacket.chambers.card + u21TrivialPacket.ktypeSpectrum.card = 6 ∧
      u21TrivialPacket.packetSign = 1 ∧ IsRegularPacket u21TrivialPacket := by
  refine ⟨vec3_ext (by norm_num [u21TrivialPacket, mkVoganPacket, stdHalfRho])
    (by norm_num [u21TrivialPacket, mkVoganPacket, stdHalfRho])
    (by norm_num [u21TrivialPacket, mkVoganPacket, stdHalfRho, Matrix.tail_cons,
      Matrix.head_cons]), ?_, rfl, isRegularPacket_u21Trivial⟩
  change (chamberSubsets 2 1).card + (mkVoganPacket 2 1 (stdHalfRho 3)).ktypeSpectrum.card = 6
  rw [card_chamberSubsets 2 1, card_ktypeSpectrum_mkVoganPacket 2 1 (strictAnti_stdHalfRho 3)]
  decide

/-- Singular compact-wall weight `(0, 0, -1)` on `U(2, 1)` violating `IsRegularGap`. -/
def singularWallChar : Fin 3 → ℚ := ![0, 0, -1]

/-- At `singularWallChar`, the formal Blattner parameter of `{0, 1}` evaluates to `(0, 1, -2)`. -/
theorem singularWallChar_blattner_eval :
    blattnerParam 2 1 singularWallChar ({0, 1} : Finset (Fin 3)) = ![0, 1, -2] := by
  have hperm : shufflePerm ({0, 1} : Finset (Fin 3)) = 1 := by decide
  have hcw : chamberWeight singularWallChar ({0, 1} : Finset (Fin 3)) = ![0, 0, -1] := by
    unfold chamberWeight
    rw [hperm]
    rfl
  have hnc : noncompactPosRoots 2 1 (![0, 0, -1] : Fin 3 → ℚ) = {(0, 2), (1, 2)} := by decide
  have hcp : compactPosRoots 2 1 = {(0, 1)} := by decide
  have hne : ((0 : Fin 3), (2 : Fin 3)) ∉ ({(1, 2)} : Finset _) := by decide
  have hs : ∀ i : Fin 3,
      ((![0, 0, -1] + halfRootSum {(0, 2), (1, 2)} - halfRootSum {(0, 1)} : Fin 3 → ℚ)) i =
      (![0, 0, -1] : Fin 3 → ℚ) i + 2⁻¹ * (rootVec (0, 2) i + rootVec (1, 2) i) -
        2⁻¹ * rootVec (0, 1) i := fun i => by
    rw [Pi.sub_apply, Pi.add_apply, halfRootSum, Finset.sum_insert hne,
      Finset.sum_singleton, halfRootSum, Finset.sum_singleton]
  unfold blattnerParam
  rw [hcw, hnc, hcp]
  exact vec3_ext
    (by rw [hs]
        norm_num [rootVec])
    (by rw [hs]
        norm_num [rootVec])
    (by rw [hs]
        norm_num [rootVec, Matrix.tail_cons, Matrix.head_cons])

/-- Sharpness (a): `K`-dominance failure on a compact wall and chamber collision at `0`. -/
theorem not_isBlockDominant_singularWall :
    ¬IsBlockDominant 2 (blattnerParam 2 1 singularWallChar ({0, 1} : Finset (Fin 3))) ∧
      blattnerParam 1 1 0 ({0} : Finset (Fin 2)) =
        blattnerParam 1 1 0 ({1} : Finset (Fin 2)) := by
  refine ⟨fun hdom => ?_, ?_⟩
  · rw [singularWallChar_blattner_eval] at hdom
    have hle : (1 : ℚ) ≤ 0 := hdom 0 1 (by decide) (by decide)
    norm_num at hle
  · have hnc : ∀ S : Finset (Fin 2), noncompactPosRoots 1 1 (chamberWeight 0 S) = ∅ :=
      fun S => Finset.eq_empty_iff_forall_notMem.mpr fun _ hr => by
        have hlt := (Finset.mem_filter.mp hr).2.2.2
        simp [chamberWeight] at hlt
    ext i
    simp [blattnerParam, chamberWeight, hnc]

/-- Non-`K`-dominant compact-Weyl-reflected weight `(-2, 2, 0)` on `U(2, 1)`. -/
def reflectedNonDomWeight : Fin 3 → ℚ := ![-2, 2, 0]

/-- Sharpness (b): omitting `K`-dominance yields negative multiplicity `-1` at equal norm. -/
theorem blattnerMultiplicity_reflectedNonDom :
    blattnerMultiplicity 2 1 (stdHalfRho 3) ({0, 2} : Finset (Fin 3)) reflectedNonDomWeight = -1 ∧
      shiftedNormSq 2 1 reflectedNonDomWeight =
        shiftedNormSq 2 1 (blattnerParam 2 1 (stdHalfRho 3) ({0, 2} : Finset (Fin 3))) := by
  have hw0 : Equiv.swap (0 : Fin 3) 1 ∈ compactWeylGroup 2 1 := by decide
  have hc0 := two_mul_compactHalfRho 2 1 0
  have hc1 := two_mul_compactHalfRho 2 1 1
  have hc2 := two_mul_compactHalfRho 2 1 2
  have hmid : blattnerParam 2 1 (stdHalfRho 3) ({0, 2} : Finset (Fin 3)) = ![1, -1, 0] :=
    u21MiddleChamber_spec.1
  have hrefl : reflectedNonDomWeight = weylAct (Equiv.swap (0 : Fin 3) 1)
      (blattnerParam 2 1 (stdHalfRho 3) ({0, 2} : Finset (Fin 3)) +
        halfRootSum (compactPosRoots 2 1)) - halfRootSum (compactPosRoots 2 1) := by
    rw [hmid]
    have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    exact vec3_ext
      (by dsimp only [Pi.add_apply, Pi.sub_apply, weylAct]
          norm_num [reflectedNonDomWeight] at hc0 hc1 ⊢
          linarith)
      (by dsimp only [Pi.add_apply, Pi.sub_apply, weylAct]
          norm_num [reflectedNonDomWeight] at hc0 hc1 ⊢
          linarith)
      (by dsimp only [Pi.add_apply, Pi.sub_apply, weylAct]
          norm_num [reflectedNonDomWeight, hsw, Matrix.tail_cons, Matrix.head_cons] at hc2 ⊢)
  refine ⟨?_, ?_⟩
  · rw [hrefl, blattnerMultiplicity_weyl_shift 2 1 (isRegularGap_stdHalfRho 3) (by decide) hw0,
      Equiv.Perm.sign_swap (by decide)]
    rfl
  · rw [shiftedNormSq, hrefl, sub_add_cancel, weightNormSq_weylAct, ← shiftedNormSq]

/-- Excited holomorphic `K`-type `(2, 1, -3) = μ_{0,1} + (e_0 - e_2)` on `U(2, 1)`. -/
def excitedHolomorphicWeight : Fin 3 → ℚ := ![2, 1, -3]

/-- Sharpness (c): `μ_{0,1} + (e_0 - e_2)` has positive Kostant count and strictly larger norm. -/
theorem excitedHolomorphicWeight_strict_norm :
    excitedHolomorphicWeight =
        blattnerParam 2 1 (stdHalfRho 3) ({0, 1} : Finset (Fin 3)) + rootVec (0, 2) ∧
      1 ≤ noncompactKostant 2 1 (chamberWeight (stdHalfRho 3) ({0, 1} : Finset (Fin 3)))
        (rootVec (0, 2)) ∧
      voganNormSq 2 1 (blattnerParam 2 1 (stdHalfRho 3) ({0, 1} : Finset (Fin 3))) <
        voganNormSq 2 1 excitedHolomorphicWeight := by
  have hholo : blattnerParam 2 1 (stdHalfRho 3) ({0, 1} : Finset (Fin 3)) = ![1, 1, -2] :=
    u21HolomorphicChamber_spec.1
  have heq : excitedHolomorphicWeight =
      blattnerParam 2 1 (stdHalfRho 3) ({0, 1} : Finset (Fin 3)) + rootVec (0, 2) := by
    rw [hholo]
    have ha : ∀ i : Fin 3, ((![1, 1, -2] + rootVec (0, 2) : Fin 3 → ℚ)) i =
        (![1, 1, -2] : Fin 3 → ℚ) i + rootVec (0, 2) i := fun _ => rfl
    exact vec3_ext (by norm_num [ha, excitedHolomorphicWeight, rootVec])
      (by norm_num [ha, excitedHolomorphicWeight, rootVec])
      (by norm_num [ha, excitedHolomorphicWeight, rootVec, Matrix.tail_cons, Matrix.head_cons])
  have hr : ((0 : Fin 3), (2 : Fin 3)) ∈
      noncompactPosRoots 2 1 (chamberWeight (stdHalfRho 3) ({0, 1} : Finset (Fin 3))) := by
    have hperm : shufflePerm ({0, 1} : Finset (Fin 3)) = 1 := by decide
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide, ?_⟩
    unfold chamberWeight
    rw [hperm]
    exact strictAnti_stdHalfRho 3 (by decide : (0 : Fin 3) < 2)
  refine ⟨heq, pos_noncompactKostant_rootVec 2 1 _ hr, ?_⟩
  rw [heq]
  exact voganNormSq_lt_add_noncompactRoot 2 1 (strictAnti_stdHalfRho 3) (by decide) hr

end

end RepresentationTheory.RealReductive.HechtMinimalType
