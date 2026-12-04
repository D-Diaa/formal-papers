module

public import PaperLib.Order.PartialOrder.BigRamsey.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.Data.Finset.Sort

/-!
# Order Duality of Pointwise Negation and Big Ramsey Degrees of the Integers

This module establishes the order duality of pointwise set negation in ordered commutative additive
groups and computes the exact big Ramsey degrees of the integer linear order
$\zeta = (\mathbb{Z}, \le)$:

1. **`PaperLib.OrderIso.negSet`**: for any subset `S : Set G` of an ordered commutative additive
   group `G`, pointwise negation `x ↦ -x` defines an explicit order isomorphism
   `S ≃o (-S : Set G)ᵒᵈ` onto the order dual of `-S`.
2. **`PaperLib.Int.hasBigRamseyBound_two_pow` and `PaperLib.Int.bigRamseyDegree_eq_two_pow`**: for
   every `n : ℕ`, every finite coloring of `Set.powersetCard ℤ n` admits a `ℤ`-`2 ^ n`-homogeneous
   subset, and no smaller uniform bound exists; hence
   `PaperLib.Order.bigRamseyDegree n ℤ = ((2 ^ n : ℕ) : ℕ∞)`.

## Main declarations

- `PaperLib.OrderIso.negSet`, `PaperLib.OrderIso.negSet_apply`,
  `PaperLib.OrderIso.negSet_symm_apply`
- `PaperLib.Int.hasBigRamseyBound_two_pow`, `PaperLib.Int.bigRamseyDegree_eq_two_pow`
-/

public section

namespace PaperLib

namespace OrderIso

section NegSet

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Pointwise negation `x ↦ -x` on a subset `S : Set G` of an ordered commutative additive group `G`
as an explicit order isomorphism onto the order dual `(-S : Set G)ᵒᵈ` of its pointwise negation. -/
@[expose]
def negSet (S : Set G) : S ≃o (-S : Set G)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨-x.1, Set.neg_mem_neg.mpr x.2⟩
  invFun y := ⟨-(OrderDual.ofDual y).1, Set.mem_neg.mp (OrderDual.ofDual y).2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (neg_neg (OrderDual.ofDual y).1)
  map_rel_iff' := by
    intro x y
    change (⟨-y.1, Set.neg_mem_neg.mpr y.2⟩ : (-S : Set G)) ≤
      ⟨-x.1, Set.neg_mem_neg.mpr x.2⟩ ↔ x ≤ y
    exact neg_le_neg_iff

@[simp, grind =]
theorem negSet_apply (S : Set G) (x : S) :
    negSet S x = OrderDual.toDual ⟨-x.1, Set.neg_mem_neg.mpr x.2⟩ :=
  rfl

@[simp, grind =]
theorem negSet_symm_apply (S : Set G) (y : (-S : Set G)ᵒᵈ) :
    ((negSet S).symm y : G) = -(OrderDual.ofDual y).1 :=
  rfl

end NegSet

end OrderIso

namespace Int

section UpperBound

private def signedPosTuple {n : ℕ} (v : Fin n → ℕ) (b : Fin n → Bool) : Fin n → ℤ :=
  fun j ↦ if b j then ((v j + 1 : ℕ) : ℤ) else -((v j + 1 : ℕ) : ℤ)

private lemma signedPosTuple_natAbs {n : ℕ} (v : Fin n → ℕ) (b : Fin n → Bool) (j : Fin n) :
    (signedPosTuple v b j).natAbs = v j + 1 := by
  dsimp only [signedPosTuple]
  cases b j <;> omega

private lemma signedPosTuple_injective {n : ℕ} {v : Fin n → ℕ} (hv : StrictMono v)
    (b : Fin n → Bool) : Function.Injective (signedPosTuple v b) := by
  intro i j hij
  have habs : (signedPosTuple v b i).natAbs = (signedPosTuple v b j).natAbs :=
    congrArg Int.natAbs hij
  rw [signedPosTuple_natAbs, signedPosTuple_natAbs] at habs
  exact hv.injective (Nat.succ.inj habs)

private def signedPosPowersetCard {n : ℕ} {v : Fin n → ℕ} (hv : StrictMono v)
    (b : Fin n → Bool) : Set.powersetCard ℤ n :=
  ⟨Finset.univ.map ⟨signedPosTuple v b, signedPosTuple_injective hv b⟩, by simp⟩

private def parityCode (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs + 1 else 2 * (-z - 1).natAbs

private lemma parityCode_mod_two_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    parityCode z % 2 = 1 := by
  simp only [parityCode, hz, ↓reduceIte]
  omega

private lemma parityCode_mod_two_of_lt_zero {z : ℤ} (hz : z < 0) :
    parityCode z % 2 = 0 := by
  have hnot : ¬ (0 ≤ z) := not_le.mpr hz
  simp only [parityCode, hnot, ↓reduceIte]
  omega

private lemma parityCode_injective : Function.Injective parityCode := by
  intro x y hxy
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [parityCode, hx, hy, ↓reduceIte] at hxy
    have habs : (x.natAbs : ℤ) = (y.natAbs : ℤ) := by omega
    rw [Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy] at habs
    exact habs
  · have h1 := parityCode_mod_two_of_nonneg hx
    have h2 := parityCode_mod_two_of_lt_zero (not_le.mp hy)
    omega
  · have h1 := parityCode_mod_two_of_lt_zero (not_le.mp hx)
    have h2 := parityCode_mod_two_of_nonneg hy
    omega
  · simp only [parityCode, hx, hy, ↓reduceIte] at hxy
    have hx' : 0 ≤ -x - 1 := by omega
    have hy' : 0 ≤ -y - 1 := by omega
    have habs : ((-x - 1).natAbs : ℤ) = ((-y - 1).natAbs : ℤ) := by omega
    rw [Int.natAbs_of_nonneg hx', Int.natAbs_of_nonneg hy'] at habs
    omega

private def alternatingOrderEmb {G : ℕ → ℕ} (hG : StrictMono G) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono
    (fun z ↦ if 0 ≤ z then ((G (parityCode z) + 1 : ℕ) : ℤ)
      else -((G (parityCode z) + 1 : ℕ) : ℤ))
    (by
      intro x y hxy
      by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
      · simp only [hx, hy, ↓reduceIte]
        have hlt : parityCode x < parityCode y := by
          simp only [parityCode, hx, hy, ↓reduceIte]
          have hxabs : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
          have hyabs : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
          omega
        have hGlt : G (parityCode x) < G (parityCode y) := hG hlt
        omega
      · exfalso
        omega
      · simp only [hx, hy, ↓reduceIte]
        omega
      · simp only [hx, hy, ↓reduceIte]
        have hlt : parityCode y < parityCode x := by
          simp only [parityCode, hx, hy, ↓reduceIte]
          have hx' : 0 ≤ -x - 1 := by omega
          have hy' : 0 ≤ -y - 1 := by omega
          have hxabs : ((-x - 1).natAbs : ℤ) = -x - 1 := Int.natAbs_of_nonneg hx'
          have hyabs : ((-y - 1).natAbs : ℤ) = -y - 1 := Int.natAbs_of_nonneg hy'
          omega
        have hGlt : G (parityCode y) < G (parityCode x) := hG hlt
        omega)

private lemma alternatingOrderEmb_apply_eq_signedPosTuple {G : ℕ → ℕ} (hG : StrictMono G)
    (z : ℤ) :
    alternatingOrderEmb hG z =
      if 0 ≤ z then ((G (parityCode z) + 1 : ℕ) : ℤ)
      else -((G (parityCode z) + 1 : ℕ) : ℤ) :=
  rfl

/-- Every `n : ℕ` admits `2 ^ n` as a uniform big Ramsey bound on `ℤ`: for every finite coloring of
`Set.powersetCard ℤ n`, there exists an order-isomorphic copy of `ℤ` on whose `n`-element subsets
at most `2 ^ n` colors appear. -/
theorem hasBigRamseyBound_two_pow (n : ℕ) : Order.HasBigRamseyBound ℤ n (2 ^ n) := by
  refine Order.hasBigRamseyBound_of_orderEmbedding fun r c ↦ ?_
  let profile : (Fin n → ℕ) → ((Fin n → Bool) → Fin (r + 1)) := fun v ↦
    if hv : StrictMono v then fun b ↦ c (signedPosPowersetCard hv b) else fun _ ↦ 0
  obtain ⟨p, G, hG, hp⟩ := Set.exists_strictMono_tuple_color profile
  classical
  refine ⟨alternatingOrderEmb hG, Finset.univ.image p, ?_, fun e he ↦ ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
  · have hz_ex : ∀ x : {a : ℤ // a ∈ (e : Finset ℤ)},
        ∃ z : ℤ, alternatingOrderEmb hG z = x.1 := fun x ↦
      he (Finset.mem_coe.mpr x.2)
    choose z hz using hz_ex
    let codeOf : {a : ℤ // a ∈ (e : Finset ℤ)} → ℕ := fun x ↦ parityCode (z x)
    have hcode_inj : Function.Injective codeOf := fun x y hxy ↦ by
      have hz_eq : z x = z y := parityCode_injective hxy
      exact Subtype.ext ((hz x).symm.trans ((congrArg (alternatingOrderEmb hG) hz_eq).trans (hz y)))
    let s : Finset ℕ := (e : Finset ℤ).attach.map ⟨codeOf, hcode_inj⟩
    have hs_card : s.card = n := by
      rw [Finset.card_map, Finset.card_attach, e.prop]
    let u : Fin n ↪o ℕ := s.orderEmbOfFin hs_card
    have hu_mem : ∀ j : Fin n, u j ∈ s := Finset.orderEmbOfFin_mem s hs_card
    choose xOf hxOf using fun j : Fin n ↦ Finset.mem_map.mp (hu_mem j)
    let b : Fin n → Bool := fun j ↦ decide (0 ≤ z (xOf j))
    have hGu_strict : StrictMono (G ∘ u) := hG.comp u.strictMono
    have he_eq : signedPosPowersetCard hGu_strict b = e := by
      apply Subtype.ext
      ext m
      simp only [signedPosPowersetCard, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, rfl⟩
        have hcode_j : parityCode (z (xOf j)) = u j := (hxOf j).2
        have hval : signedPosTuple (G ∘ u) b j = alternatingOrderEmb hG (z (xOf j)) := by
          simp only [signedPosTuple, Function.comp_apply, ← hcode_j,
            alternatingOrderEmb_apply_eq_signedPosTuple, b]
          by_cases hzj : 0 ≤ z (xOf j) <;> simp [hzj]
        rw [hval, hz (xOf j)]
        exact (xOf j).2
      · intro hm
        have hmem_s : codeOf ⟨m, hm⟩ ∈ s :=
          Finset.mem_map.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩
        have hmem_range : codeOf ⟨m, hm⟩ ∈ Set.range u := by
          rw [Finset.range_orderEmbOfFin]
          exact hmem_s
        obtain ⟨j, hj⟩ := hmem_range
        refine ⟨j, ?_⟩
        have hx_eq : xOf j = ⟨m, hm⟩ := hcode_inj ((hxOf j).2.trans hj)
        have hcode_j : parityCode (z (xOf j)) = u j := (hxOf j).2
        have hval : signedPosTuple (G ∘ u) b j = alternatingOrderEmb hG (z (xOf j)) := by
          simp only [signedPosTuple, Function.comp_apply, ← hcode_j,
            alternatingOrderEmb_apply_eq_signedPosTuple, b]
          by_cases hzj : 0 ≤ z (xOf j) <;> simp [hzj]
        rw [hval, hz (xOf j), hx_eq]
    have hprof : profile (G ∘ u) = p := hp u u.strictMono
    have hpb : profile (G ∘ u) b = c e := by
      simp only [profile, hGu_strict, ↓reduceDIte, he_eq]
    rw [← hpb, hprof]
    exact Finset.mem_image_of_mem p (Finset.mem_univ b)

end UpperBound

section LowerBound

private def absSignLexEmb : ℤ ↪ ℕ ×ₗ Bool where
  toFun z := toLex (z.natAbs, decide (0 ≤ z))
  inj' x y hxy := by
    have hpair : (x.natAbs, decide (0 ≤ x)) = (y.natAbs, decide (0 ≤ y)) :=
      ofLex.injective hxy
    have habs : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg Nat.cast (congrArg Prod.fst hpair)
    have hsign : decide (0 ≤ x) = decide (0 ≤ y) := congrArg Prod.snd hpair
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rwa [Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy] at habs
    · simp [hx, hy] at hsign
    · simp [hx, hy] at hsign
    · have hx' : x ≤ 0 := (not_le.mp hx).le
      have hy' : y ≤ 0 := (not_le.mp hy).le
      rw [Int.ofNat_natAbs_of_nonpos hx', Int.ofNat_natAbs_of_nonpos hy'] at habs
      exact neg_inj.mp habs

private def signLexColoring (n : ℕ) (e : Set.powersetCard ℤ n) : Fin n → Bool :=
  let s : Finset (ℕ ×ₗ Bool) := (e : Finset ℤ).map absSignLexEmb
  have hs : s.card = n := by rw [Finset.card_map, e.prop]
  fun j ↦ (ofLex (s.orderEmbOfFin hs j)).2

private lemma strictMono_add_nat_le {f : ℤ → ℤ} (hf : StrictMono f) :
    ∀ m : ℕ, f 0 + (m : ℤ) ≤ f (m : ℤ)
  | 0 => by simp
  | m + 1 => by
    have ih := strictMono_add_nat_le hf m
    have hstep : f (m : ℤ) < f ((m + 1 : ℕ) : ℤ) := hf (by omega)
    omega

private lemma strictMono_sub_nat_ge {f : ℤ → ℤ} (hf : StrictMono f) :
    ∀ m : ℕ, f (-((m : ℤ))) ≤ f 0 - (m : ℤ)
  | 0 => by simp
  | m + 1 => by
    have ih := strictMono_sub_nat_ge hf m
    have hstep : f (-(((m + 1 : ℕ) : ℤ))) < f (-((m : ℤ))) := hf (by omega)
    omega

private lemma exists_mem_sign_and_gt_natAbs {S : Set ℤ} (eS : S ≃o ℤ) (b : Bool) (M : ℕ) :
    ∃ z ∈ S, decide (0 ≤ z) = b ∧ M < z.natAbs := by
  let f : ℤ → ℤ := fun k ↦ (eS.symm k).1
  have hf : StrictMono f := fun x y hxy ↦ eS.symm.strictMono hxy
  cases b with
  | true =>
    let m : ℕ := (f 0).natAbs + M + 1
    refine ⟨f (m : ℤ), (eS.symm (m : ℤ)).2, ?_, ?_⟩
    · have hge : f 0 + (m : ℤ) ≤ f (m : ℤ) := strictMono_add_nat_le hf m
      have hf0 : -((f 0).natAbs : ℤ) ≤ f 0 :=
        neg_le.mpr (Int.le_natAbs (a := -(f 0)) |>.trans_eq (by simp))
      have hpos : 0 ≤ f (m : ℤ) := by omega
      exact decide_eq_true hpos
    · have hge : f 0 + (m : ℤ) ≤ f (m : ℤ) := strictMono_add_nat_le hf m
      have hf0 : -((f 0).natAbs : ℤ) ≤ f 0 :=
        neg_le.mpr (Int.le_natAbs (a := -(f 0)) |>.trans_eq (by simp))
      have hpos : 0 ≤ f (m : ℤ) := by omega
      have hfm : ((f (m : ℤ)).natAbs : ℤ) = f (m : ℤ) := Int.natAbs_of_nonneg hpos
      omega
  | false =>
    let m : ℕ := (f 0).natAbs + M + 1
    refine ⟨f (-(m : ℤ)), (eS.symm (-(m : ℤ))).2, ?_, ?_⟩
    · have hle : f (-(m : ℤ)) ≤ f 0 - (m : ℤ) := strictMono_sub_nat_ge hf m
      have hf0 : f 0 ≤ ((f 0).natAbs : ℤ) := Int.le_natAbs
      have hneg : ¬ (0 ≤ f (-(m : ℤ))) := by omega
      exact decide_eq_false hneg
    · have hle : f (-(m : ℤ)) ≤ f 0 - (m : ℤ) := strictMono_sub_nat_ge hf m
      have hf0 : f 0 ≤ ((f 0).natAbs : ℤ) := Int.le_natAbs
      have hneg : f (-(m : ℤ)) ≤ 0 := by omega
      have hfm : ((f (-(m : ℤ))).natAbs : ℤ) = -f (-(m : ℤ)) := Int.ofNat_natAbs_of_nonpos hneg
      omega

private lemma exists_tuple_realizing_signLex {S : Set ℤ} (eS : S ≃o ℤ) :
    ∀ (m : ℕ) (b : Fin m → Bool),
      ∃ x : Fin m → ℤ, (∀ j, x j ∈ S) ∧ (∀ j, decide (0 ≤ x j) = b j) ∧
        StrictMono (fun j ↦ (x j).natAbs)
  | 0, _ => ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | m + 1, b => by
    obtain ⟨x', hx'S, hx'b, hx'mono⟩ := exists_tuple_realizing_signLex eS m (Fin.init b)
    let M : ℕ := if hm : 0 < m then (x' ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).natAbs else 0
    obtain ⟨z, hzS, hzb, hzM⟩ := exists_mem_sign_and_gt_natAbs eS (b (Fin.last m)) M
    refine ⟨Fin.snoc x' z, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hzS
      | cast i => simpa using hx'S i
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hzb
      | cast i => simpa [Fin.init] using hx'b i
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact False.elim (lt_irrefl _ hij)
        | cast i' =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i'.1) i'.2
          have hi_le : i' ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
            Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i'.2)
          have hle_M : (x' i').natAbs ≤ M := by
            simp only [M, hm, ↓reduceDIte]
            exact hx'mono.monotone hi_le
          exact lt_of_le_of_lt hle_M hzM
      | cast j' =>
        induction i using Fin.lastCases with
        | last =>
          exact False.elim (not_lt_of_ge (Fin.le_last (Fin.castSucc j')) hij)
        | cast i' =>
          simp only [Fin.snoc_castSucc]
          exact hx'mono (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma two_pow_le_bigRamseyDegree (n : ℕ) :
    ((2 ^ n : ℕ) : ℕ∞) ≤ Order.bigRamseyDegree n ℤ := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [← hcard]
  refine Order.card_le_bigRamseyDegree_of_forall_mem_range (signLexColoring n)
    fun S ⟨eS⟩ b ↦ ?_
  obtain ⟨x, hxS, hxb, hxmono⟩ := exists_tuple_realizing_signLex eS n b
  have hx_inj : Function.Injective x := fun i j hij ↦
    hxmono.injective (congrArg Int.natAbs hij)
  let e : Set.powersetCard ℤ n := ⟨Finset.univ.map ⟨x, hx_inj⟩, by simp⟩
  refine ⟨e, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hz) with ⟨j, _, rfl⟩
    exact hxS j
  · let s : Finset (ℕ ×ₗ Bool) := (e : Finset ℤ).map absSignLexEmb
    have hs : s.card = n := by rw [Finset.card_map, e.prop]
    let f : Fin n → ℕ ×ₗ Bool := fun j ↦ absSignLexEmb (x j)
    have hf_mem : ∀ j : Fin n, f j ∈ s := fun j ↦
      Finset.mem_map.mpr ⟨x j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
    have hf_mono : StrictMono f := fun i j hij ↦
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hxmono hij))
    have hf_eq : f = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique hs hf_mem hf_mono
    ext j
    change (ofLex (s.orderEmbOfFin hs j)).2 = b j
    rw [← congrFun hf_eq j]
    exact hxb j

end LowerBound

/-- The big Ramsey degree $T(n, \zeta)$ of `n`-element subsets of the integers `ℤ` is `2 ^ n` for
every `n : ℕ`. -/
@[simp]
theorem bigRamseyDegree_eq_two_pow (n : ℕ) :
    Order.bigRamseyDegree n ℤ = ((2 ^ n : ℕ) : ℕ∞) :=
  le_antisymm
    (Order.bigRamseyDegree_le_natCast_iff.mpr (hasBigRamseyBound_two_pow n))
    (two_pow_le_bigRamseyDegree n)

end Int

end PaperLib
