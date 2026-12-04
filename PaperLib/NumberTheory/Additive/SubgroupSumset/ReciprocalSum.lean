module

public import PaperLib.NumberTheory.Additive.SubgroupSumset.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Difference Sums on Finite Sets

Combinatorial and symmetric-polynomial evaluation of reciprocal-difference sums
`PaperLib.Finset.recipDiffSum B k t = ∑^*_{B^{t+1}} b_0^{k+t} / ∏_{i=1}^t (b_0 - b_i)` over fields
(under standard Lean axioms).

1. **Composition and complete-homogeneous evaluation**: partial-fraction induction establishing
   `PaperLib.Finset.mul_recipDiffSum_eq_sum_finAntidiagonal` and
   `PaperLib.Finset.mul_recipDiffSum_eq_sum_completeHomogInt`.
2. **Order-1 and order-2 symmetrization identities**: explicit power-sum expansions
   `PaperLib.Finset.two_mul_recipDiffSum_one` and `PaperLib.Finset.three_mul_recipDiffSum_two`,
   together with their specializations when intermediate power sums vanish
   (`PaperLib.Finset.two_mul_recipDiffSum_one_of_powerSum_eq_zero`,
   `PaperLib.Finset.three_mul_recipDiffSum_two_of_powerSum_eq_zero`).

## Main declarations

- `PaperLib.Finset.recipDiffSum`, `PaperLib.Finset.recipDiffSum_def`,
  `PaperLib.Finset.recipDiffSum_of_lt`, `PaperLib.Finset.recipDiffSum_of_card_lt`,
  `PaperLib.Finset.recipDiffSum_zero`, `PaperLib.Finset.recipDiffSum_natCast_zero`,
  `PaperLib.Finset.recipDiffSum_one_eq`,
  `PaperLib.Finset.recipDiffSum_natCast_eq_factorial_mul_elemSymm`.
- `PaperLib.Finset.mul_recipDiffSum_eq_sum_finAntidiagonal`,
  `PaperLib.Finset.mul_recipDiffSum_natCast_eq_sum_finAntidiagonal`,
  `PaperLib.Finset.mul_recipDiffSum_eq_sum_completeHomogInt`.
- `PaperLib.Finset.two_mul_recipDiffSum_one`,
  `PaperLib.Finset.two_mul_recipDiffSum_one_of_powerSum_eq_zero`,
  `PaperLib.Finset.three_mul_recipDiffSum_two`,
  `PaperLib.Finset.three_mul_recipDiffSum_two_of_powerSum_eq_zero`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

section RecipDiffSum

variable {K : Type*} [Field K]

/-- The reciprocal-difference sum `S_{k, t}(B)` over injective `(t + 1)`-tuples in `B`:
`∑^*_{B^{t+1}} b_0^{k+t} / ∏_{i=1}^t (b_0 - b_i)` when `0 ≤ k + t`, and `0` otherwise. -/
noncomputable def recipDiffSum (B : Finset K) (k : ℤ) (t : ℕ) : K :=
  if 0 ≤ k + (t : ℤ) then
    ∑ f : Fin (t + 1) ↪ B,
      (f 0 : K) ^ (k + (t : ℤ)).toNat * (∏ i : Fin t, ((f 0 : K) - (f i.succ : K)))⁻¹
  else 0

/-- Defining formula of `PaperLib.Finset.recipDiffSum`. -/
theorem recipDiffSum_def (B : Finset K) (k : ℤ) (t : ℕ) :
    recipDiffSum B k t =
      if 0 ≤ k + (t : ℤ) then
        ∑ f : Fin (t + 1) ↪ B,
          (f 0 : K) ^ (k + (t : ℤ)).toNat * (∏ i : Fin t, ((f 0 : K) - (f i.succ : K)))⁻¹
      else 0 := by rfl

/-- `recipDiffSum B k t = 0` whenever `k + t < 0`. -/
@[simp]
theorem recipDiffSum_of_lt (B : Finset K) {k : ℤ} {t : ℕ} (hk : k + (t : ℤ) < 0) :
    recipDiffSum B k t = 0 := by
  simp [recipDiffSum_def, not_le.mpr hk]

/-- `recipDiffSum B k t = 0` whenever `B.card < t + 1`. -/
theorem recipDiffSum_of_card_lt {B : Finset K} (k : ℤ) {t : ℕ} (hB : B.card < t + 1) :
    recipDiffSum B k t = 0 := by
  rw [recipDiffSum_def]
  split_ifs with hk
  · have hemp : IsEmpty (Fin (t + 1) ↪ B) := ⟨fun f => by
      have hle := Fintype.card_le_of_embedding f
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega⟩
    simp
  · rfl

/-- At `t = 0`, `recipDiffSum B k 0 = if 0 ≤ k then powerSum B k.toNat else 0`. -/
theorem recipDiffSum_zero (B : Finset K) (k : ℤ) :
    recipDiffSum B k 0 = if 0 ≤ k then powerSum B k.toNat else 0 := by
  rw [recipDiffSum_def]
  simp only [Nat.cast_zero, add_zero]
  split_ifs with hk
  · let e : (Fin 1 ↪ B) ≃ B :=
      { toFun := fun f => f 0
        invFun := fun b => ⟨fun _ => b, fun i j _ => Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl⟩
        left_inv := fun f => by ext i; rw [Fin.eq_zero i]; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun b : B => (b : K) ^ k.toNat) (fun _ => by simp [e]),
      Finset.sum_coe_sort B (fun b => b ^ k.toNat), powerSum_def]
  · rfl

/-- At `t = 0` and natural number index `m`, `recipDiffSum B (m : ℤ) 0 = powerSum B m`. -/
@[simp]
theorem recipDiffSum_natCast_zero (B : Finset K) (m : ℕ) :
    recipDiffSum B (m : ℤ) 0 = powerSum B m := by
  simp [recipDiffSum_zero]

private noncomputable def embeddingFinSuccEquiv [DecidableEq K] (B : Finset K) (t : ℕ) :
    (Fin (t + 1) ↪ B) ≃ Σ b₀ : B, Fin t ↪ ↥(B.erase b₀.1) where
  toFun f :=
    ⟨f 0,
      ⟨fun i => ⟨(f i.succ).1, Finset.mem_erase.mpr
        ⟨fun h => Fin.succ_ne_zero i (f.injective (Subtype.ext h)), (f i.succ).2⟩⟩,
        fun i j hij => Fin.succ_injective _ (f.injective (Subtype.ext (Subtype.mk.inj hij)))⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i => ⟨(p.2 i).1, Finset.erase_subset _ _ (p.2 i).2⟩), by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          have hmem := (p.2 j).2
          have hval : p.1.1 = (p.2 j).1 := Subtype.mk.inj hij
          exact absurd hval.symm (Finset.ne_of_mem_erase hmem)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have hmem := (p.2 i).2
          have hval : (p.2 i).1 = p.1.1 := Subtype.mk.inj hij
          exact absurd hval (Finset.ne_of_mem_erase hmem)
        | succ j =>
          have hval : (p.2 i).1 = (p.2 j).1 := Subtype.mk.inj hij
          exact congrArg Fin.succ (p.2.injective (Subtype.ext hval))⟩
  left_inv f := by
    ext i
    induction i using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨b₀, g⟩
    ext <;> rfl

/-- At `t = 1`, `recipDiffSum B k 1` is the weighted sum over `b ∈ B` of
`∑ b' ∈ B.erase b, (b - b')⁻¹` (when `0 ≤ k + 1`). -/
theorem recipDiffSum_one_eq [DecidableEq K] (B : Finset K) (k : ℤ) :
    recipDiffSum B k 1 =
      if 0 ≤ k + 1 then
        ∑ b ∈ B, b ^ (k + 1).toNat * ∑ b' ∈ B.erase b, (b - b')⁻¹
      else 0 := by
  rw [recipDiffSum_def]
  simp only [Nat.cast_one]
  split_ifs with hk
  · rw [Fintype.sum_equiv (embeddingFinSuccEquiv B 1)
      (fun f => (f 0 : K) ^ (k + 1).toNat * (∏ i : Fin 1, ((f 0 : K) - (f i.succ : K)))⁻¹)
      (fun p => (p.1 : K) ^ (k + 1).toNat * (∏ i : Fin 1, ((p.1 : K) - (p.2 i : K)))⁻¹)
      (fun _ => rfl)]
    rw [Fintype.sum_sigma,
      Finset.sum_coe_sort B (fun b => ∑ g : Fin 1 ↪ ↥(B.erase b),
        b ^ (k + 1).toNat * (∏ i : Fin 1, (b - (g i : K)))⁻¹)]
    refine Finset.sum_congr rfl fun b _ => ?_
    let e₁ : (Fin 1 ↪ ↥(B.erase b)) ≃ ↥(B.erase b) :=
      { toFun := fun g => g 0
        invFun := fun b' => ⟨fun _ => b', fun i j _ => Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl⟩
        left_inv := fun g => by ext i; rw [Fin.eq_zero i]; rfl
        right_inv := fun _ => rfl }
    simp_rw [Fin.prod_univ_one]
    rw [Fintype.sum_equiv e₁ _ (fun b' : ↥(B.erase b) =>
      b ^ (k + 1).toNat * (b - (b' : K))⁻¹) (fun _ => by simp [e₁]),
      Finset.sum_coe_sort (B.erase b) (fun b' => b ^ (k + 1).toNat * (b - b')⁻¹),
      Finset.mul_sum]
  · rfl

/-- Relating `recipDiffSum B (m : ℤ) t` to the degree-`t` elementary symmetric sum of the
reciprocals `{(b - b')⁻¹ | b' ∈ B.erase b}`:
`recipDiffSum B m t = t! * ∑ b ∈ B, b ^ (m + t) * elemSymm ((B.erase b).image (b - ·)⁻¹) t`. -/
theorem recipDiffSum_natCast_eq_factorial_mul_elemSymm [DecidableEq K] (B : Finset K) (m t : ℕ) :
    recipDiffSum B (m : ℤ) t =
      (Nat.factorial t : K) * ∑ b ∈ B, b ^ (m + t) *
        elemSymm ((B.erase b).image fun b' => (b - b')⁻¹) t := by
  rw [recipDiffSum_def]
  split_ifs with h
  · have hcast : ((m : ℤ) + (t : ℤ)).toNat = m + t := by omega
    simp_rw [hcast]
    rw [Fintype.sum_equiv (embeddingFinSuccEquiv B t)
      (fun f => (f 0 : K) ^ (m + t) * (∏ i : Fin t, ((f 0 : K) - (f i.succ : K)))⁻¹)
      (fun p => (p.1 : K) ^ (m + t) * (∏ i : Fin t, ((p.1 : K) - (p.2 i : K)))⁻¹)
      (fun _ => rfl)]
    rw [Fintype.sum_sigma,
      Finset.sum_coe_sort B (fun b => ∑ g : Fin t ↪ ↥(B.erase b),
        b ^ (m + t) * (∏ i : Fin t, (b - (g i : K)))⁻¹),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinj : Function.Injective (fun b' : K => (b - b')⁻¹) := by
      intro x y h
      have h' := congrArg Inv.inv h
      simp only [inv_inv] at h'
      exact sub_right_injective h'
    have hterm : ∀ g : Fin t ↪ ↥(B.erase b),
        (b : K) ^ (m + t) * (∏ i : Fin t, (b - (g i : K)))⁻¹ =
          (b : K) ^ (m + t) * ∏ x ∈ (Finset.univ.image fun i : Fin t => (g i : K)), (b - x)⁻¹ := by
      intro g
      congr 1
      rw [Finset.prod_inv_distrib, Finset.prod_image]
      intro i _ j _ hij
      exact g.injective (Subtype.ext hij)
    simp_rw [hterm]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    have himg : ∀ g : Fin t ↪ ↥(B.erase b),
        (Finset.univ.image fun i : Fin t => (g i : K)) ∈ (B.erase b).powersetCard t := by
      intro g
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (g i).2
      · rw [Finset.card_image_of_injective _ (fun i j hij => g.injective (Subtype.ext hij)),
          Finset.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun g : Fin t ↪ ↥(B.erase b) => Finset.univ.image fun i : Fin t => (g i : K))
      (fun g _ => himg g)]
    have helem : elemSymm ((B.erase b).image fun b' => (b - b')⁻¹) t =
        ∑ C ∈ (B.erase b).powersetCard t, ∏ x ∈ C, (b - x)⁻¹ := by
      rw [elemSymm_def]
      refine Finset.sum_nbij' (fun D => D.image fun y => b - y⁻¹)
        (fun C => C.image fun x => (b - x)⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro D hD
        rw [Finset.mem_powersetCard] at hD ⊢
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hy' := hD.1 hy
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy'
          simpa using hb'
        · rw [Finset.card_image_of_injective _ (fun x y h => inv_injective (sub_right_injective h)),
            hD.2]
      · intro C hC
        rw [Finset.mem_powersetCard] at hC ⊢
        refine ⟨Finset.image_subset_image hC.1, ?_⟩
        rw [Finset.card_image_of_injective _ hinj, hC.2]
      · intro D _
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
          simpa using hy'
        · intro hy
          exact ⟨b - y⁻¹, ⟨y, hy, rfl⟩, by simp⟩
      · intro C _
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩
          simpa using hx'
        · intro hx
          exact ⟨(b - x)⁻¹, ⟨x, hx, rfl⟩, by simp⟩
      · intro D _
        rw [Finset.prod_image (fun x _ y _ h => inv_injective (sub_right_injective h))]
        refine Finset.prod_congr rfl fun y _ => ?_
        simp
    rw [helem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCcard : C.card = t := (Finset.mem_powersetCard.mp hC).2
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin t ↪ ↥(B.erase b) =>
        (Finset.univ.image fun i : Fin t => (g i : K)) = C),
        (∏ x ∈ (Finset.univ.image fun i : Fin t => (g i : K)), (b - x)⁻¹) =
          ∏ x ∈ C, (b - x)⁻¹ := fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hCsub : C ⊆ B.erase b := (Finset.mem_powersetCard.mp hC).1
    let eC : {g : Fin t ↪ ↥(B.erase b) // (Finset.univ.image fun i => (g i : K)) = C} ≃
        (Fin t ↪ C) :=
      { toFun := fun g =>
          ⟨fun i => ⟨(g.1 i).1,
            Finset.mem_of_subset (le_of_eq g.2) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
            fun i j hij => g.1.injective (Subtype.ext (Subtype.mk.inj hij))⟩
        invFun := fun h =>
          ⟨⟨fun i => ⟨(h i).1, hCsub (h i).2⟩,
            fun i j hij => h.injective (Subtype.ext (Subtype.mk.inj hij))⟩, by
            have hsurj : Function.Surjective h :=
              (Fintype.bijective_iff_injective_and_card h).mpr
                ⟨h.injective, by simp [hCcard]⟩ |>.2
            refine Finset.ext fun x => ?_
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              exact (h i).2
            · intro hx
              obtain ⟨i, hi⟩ := hsurj ⟨x, hx⟩
              exact ⟨i, congrArg Subtype.val hi⟩⟩
        left_inv := fun _ => by ext i; rfl
        right_inv := fun _ => by ext i; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eC, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe, hCcard, Nat.descFactorial_self]
  · exfalso
    exact h (by positivity)

private theorem partial_fraction_fin_succ {t : ℕ} (f : Fin (t + 2) ↪ K) :
    (∏ i : Fin (t + 1), (f 0 - f i.succ))⁻¹ =
      ∑ m : Fin (t + 1),
        ((f 0 - f m.succ) * ∏ j ∈ Finset.univ.erase m, (f m.succ - f j.succ))⁻¹ := by
  classical
  let S : Finset K := Finset.univ.image f
  have hScard : S.card = t + 2 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hS : S.Nonempty := ⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have h0 := sum_pow_mul_hpCoeff_lt hS (j := 0) (by omega)
  simp only [pow_zero, one_mul] at h0
  rw [Finset.sum_image (fun i _ j _ hij => f.injective hij), Fin.sum_univ_succ] at h0
  have hp0 : hpCoeff S (f 0) = (∏ i : Fin (t + 1), (f 0 - f i.succ))⁻¹ := by
    rw [hpCoeff_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))]
    congr 1
    have her : S.erase (f 0) = Finset.univ.image (fun i : Fin (t + 1) => f i.succ) := by
      ext x
      simp only [S, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx0, j, rfl⟩
        induction j using Fin.cases with
        | zero => exact absurd rfl hx0
        | succ i => exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨fun h => Fin.succ_ne_zero i (f.injective h), i.succ, rfl⟩
    rw [her, Finset.prod_image (fun i _ j _ hij => Fin.succ_injective _ (f.injective hij))]
  have hpm : ∀ m : Fin (t + 1),
      hpCoeff S (f m.succ) =
        -((f 0 - f m.succ) * ∏ j ∈ Finset.univ.erase m, (f m.succ - f j.succ))⁻¹ := by
    intro m
    rw [hpCoeff_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m.succ))]
    have her : S.erase (f m.succ) =
        insert (f 0) ((Finset.univ.erase m).image (fun j : Fin (t + 1) => f j.succ)) := by
      ext x
      simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_univ]
      constructor
      · rintro ⟨hxm, k, -, rfl⟩
        induction k using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j =>
          exact Or.inr ⟨j, ⟨fun h => hxm (congrArg (fun z : Fin (t + 1) => f z.succ) h), trivial⟩,
            rfl⟩
      · rintro (rfl | ⟨j, hjm, -, rfl⟩)
        · exact ⟨fun h => Fin.succ_ne_zero m (f.injective h.symm), 0, trivial, rfl⟩
        · exact ⟨fun h => hjm.1 (Fin.succ_injective _ (f.injective h)), j.succ, trivial, rfl⟩
    have hnotMem : f 0 ∉
        (Finset.univ.erase m).image (fun j : Fin (t + 1) => f j.succ) := by
      simp only [Finset.mem_image, Finset.mem_erase]
      rintro ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j (f.injective hj)
    rw [her, Finset.prod_insert hnotMem,
      Finset.prod_image (fun i _ j _ hij => Fin.succ_injective _ (f.injective hij)),
      show f m.succ - f 0 = -(f 0 - f m.succ) by ring,
      neg_mul, inv_neg]
  rw [hp0] at h0
  simp_rw [hpm, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

private theorem mul_recipDiffSum_aux (B : Finset K) (k : ℤ) (t : ℕ) :
    (t + 1 : K) * recipDiffSum B k t =
      if 0 ≤ k then
        ∑ i ∈ finAntidiagonal (t + 1) k.toNat,
          ∑ f : Fin (t + 1) ↪ B, ∏ j : Fin (t + 1), (f j : K) ^ i j
      else 0 := by
  classical
  induction t generalizing B k with
  | zero =>
    rw [recipDiffSum_zero]
    simp only [Nat.cast_zero, zero_add, one_mul]
    split_ifs with hk
    · have h1 : finAntidiagonal 1 k.toNat = {fun _ => k.toNat} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨by simp, fun i hi => ?_⟩
        ext j
        rw [Fin.eq_zero j]
        simpa using (Finset.mem_finAntidiagonal.mp hi)
      rw [h1, Finset.sum_singleton]
      let e : (Fin 1 ↪ B) ≃ B :=
        { toFun := fun f => f 0
          invFun := fun b => ⟨fun _ => b, fun i j _ => Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl⟩
          left_inv := fun f => by ext i; rw [Fin.eq_zero i]; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e _ (fun b : B => (b : K) ^ k.toNat) (fun _ => by simp [e]),
        Finset.sum_coe_sort B (fun b => b ^ k.toNat), powerSum_def]
    · rfl
  | succ t ih =>
    by_cases hk : 0 ≤ k + ((t + 1 : ℕ) : ℤ)
    · let q : ℕ := (k + ((t + 1 : ℕ) : ℤ)).toNat
      have hq : (q : ℤ) = k + ((t + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hk
      have hrec : recipDiffSum B k (t + 1) =
          ∑ f : Fin (t + 2) ↪ B,
            (f 0 : K) ^ q * (∏ i : Fin (t + 1), ((f 0 : K) - (f i.succ : K)))⁻¹ := by
        rw [recipDiffSum_def]
        split_ifs
        rfl
      have hpf : recipDiffSum B k (t + 1) =
          ∑ m : Fin (t + 1), ∑ f : Fin (t + 2) ↪ B,
            (f 0 : K) ^ q *
              (((f 0 : K) - (f m.succ : K)) *
                ∏ j ∈ Finset.univ.erase m, ((f m.succ : K) - (f j.succ : K)))⁻¹ := by
        rw [hrec]
        have hstep1 : (∑ f : Fin (t + 2) ↪ B,
            (f 0 : K) ^ q * (∏ i : Fin (t + 1), ((f 0 : K) - (f i.succ : K)))⁻¹) =
            ∑ f : Fin (t + 2) ↪ B, ∑ m : Fin (t + 1),
              (f 0 : K) ^ q *
                (((f 0 : K) - (f m.succ : K)) *
                  ∏ j ∈ Finset.univ.erase m, ((f m.succ : K) - (f j.succ : K)))⁻¹ := by
          refine Finset.sum_congr rfl fun f _ => ?_
          have hpf_f : (∏ i : Fin (t + 1), ((f 0 : K) - (f i.succ : K)))⁻¹ =
              ∑ m : Fin (t + 1),
                (((f 0 : K) - (f m.succ : K)) *
                  ∏ j ∈ Finset.univ.erase m, ((f m.succ : K) - (f j.succ : K)))⁻¹ :=
            partial_fraction_fin_succ
              ⟨fun j => (f j : K), fun i j h => f.injective (Subtype.ext h)⟩
          rw [hpf_f, Finset.mul_sum]
        rw [hstep1, Finset.sum_comm]
      have hperm : ∀ m : Fin (t + 1),
          (∑ f : Fin (t + 2) ↪ B,
            (f 0 : K) ^ q *
              (((f 0 : K) - (f m.succ : K)) *
                ∏ j ∈ Finset.univ.erase m, ((f m.succ : K) - (f j.succ : K)))⁻¹) =
          ∑ f : Fin (t + 2) ↪ B,
            (f 0 : K) ^ q *
              (((f 0 : K) - (f 1 : K)) *
                ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ := by
        intro m
        let e0 : Equiv.Perm (Fin (t + 1)) := Equiv.swap 0 m
        let τ : Equiv.Perm (Fin (t + 2)) :=
          { toFun := Fin.cases 0 (fun i => (e0 i).succ)
            invFun := Fin.cases 0 (fun i => (e0.symm i).succ)
            left_inv := fun i => Fin.cases rfl (fun i => by simp) i
            right_inv := fun i => Fin.cases rfl (fun i => by simp) i }
        let E : (Fin (t + 2) ↪ B) ≃ (Fin (t + 2) ↪ B) :=
          { toFun := fun f => τ.toEmbedding.trans f
            invFun := fun f => τ.symm.toEmbedding.trans f
            left_inv := fun f => by ext i; simp
            right_inv := fun f => by ext i; simp }
        refine Fintype.sum_equiv E _ _ fun f => ?_
        have hτ0 : (E f 0 : K) = (f 0 : K) := rfl
        have hτ1 : (E f 1 : K) = (f m.succ : K) := by
          have h1 : τ 1 = m.succ := by
            change Fin.cases (0 : Fin (t + 2)) (fun i => (e0 i).succ)
              (0 : Fin (t + 1)).succ = m.succ
            rw [Fin.cases_succ]
            simp [e0]
          change (f (τ 1) : K) = (f m.succ : K)
          rw [h1]
        have hτprod : ∏ j : Fin t, ((E f 1 : K) - (E f j.succ.succ : K)) =
            ∏ j ∈ Finset.univ.erase m, ((f m.succ : K) - (f j.succ : K)) := by
          rw [hτ1]
          refine Finset.prod_bij (fun (j : Fin t) _ => e0 j.succ) ?_ ?_ ?_ ?_
          · intro j _
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro h
            have h' := congrArg e0.symm h
            rw [Equiv.symm_apply_apply] at h'
            have h0 : e0.symm m = 0 := by simp [e0]
            rw [h0] at h'
            exact Fin.succ_ne_zero j h'
          · intro j₁ _ j₂ _ hij
            exact Fin.succ_injective _ (e0.injective hij)
          · intro i hi
            have hi0 : e0.symm i ≠ 0 := by
              intro h
              have h' := congrArg e0 h
              simp only [Equiv.apply_symm_apply, e0, Equiv.swap_apply_left] at h'
              exact (Finset.mem_erase.mp hi).1 h'
            refine ⟨(e0.symm i).pred hi0, Finset.mem_univ _, ?_⟩
            simp
          · intro j _
            rfl
        rw [hτ0, hτprod, hτ1]
      simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpf
      set S₁ : K := ∑ f : Fin (t + 2) ↪ B,
        (f 0 : K) ^ q *
          (((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹
      set S₂ : K := ∑ f : Fin (t + 2) ↪ B,
        (f 1 : K) ^ q *
          (((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹
      have hS₂ : S₂ = -recipDiffSum B k (t + 1) := by
        let sw : Equiv.Perm (Fin (t + 2)) := Equiv.swap 0 1
        let Esw : (Fin (t + 2) ↪ B) ≃ (Fin (t + 2) ↪ B) :=
          { toFun := fun f => sw.toEmbedding.trans f
            invFun := fun f => sw.toEmbedding.trans f
            left_inv := fun f => by ext i; simp [sw]
            right_inv := fun f => by ext i; simp [sw] }
        rw [hrec, ← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Esw _ _ fun f => ?_
        have hf0 : (Esw f 0 : K) = (f 1 : K) := by
          change (f (sw 0) : K) = (f 1 : K)
          simp [sw]
        have hf1 : (Esw f 1 : K) = (f 0 : K) := by
          change (f (sw 1) : K) = (f 0 : K)
          simp [sw]
        have hf2 : ∀ j : Fin t, (Esw f j.succ.succ : K) = (f j.succ.succ : K) := fun j => by
          change (f (sw j.succ.succ) : K) = (f j.succ.succ : K)
          have hne0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have hne1 : j.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [hf0, Fin.prod_univ_succ]
        change (f 1 : K) ^ q *
            (((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ =
          -((f 1 : K) ^ q * (((f 1 : K) - (Esw f 1 : K)) *
            ∏ j : Fin t, ((f 1 : K) - (Esw f j.succ.succ : K)))⁻¹)
        rw [hf1]
        simp only [hf2]
        have hneg : ((f 1 : K) - (f 0 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)) =
            -(((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K))) := by ring
        rw [hneg, inv_neg, mul_neg, neg_neg]
      have hmulEq : (((t + 1 : ℕ) : K) + 1) * recipDiffSum B k (t + 1) =
          ((t + 1 : ℕ) : K) * (S₁ - S₂) := by
        calc
          (((t + 1 : ℕ) : K) + 1) * recipDiffSum B k (t + 1)
              = ((t + 1 : ℕ) : K) * recipDiffSum B k (t + 1) +
                  recipDiffSum B k (t + 1) := by ring
          _ = ((t + 1 : ℕ) : K) * recipDiffSum B k (t + 1) + ↑(t + 1) * S₁ := by nth_rw 2 [hpf]
          _ = ((t + 1 : ℕ) : K) * (S₁ - (-recipDiffSum B k (t + 1))) := by push_cast; ring
          _ = ((t + 1 : ℕ) : K) * (S₁ - S₂) := by rw [← hS₂]
      have hS12 : S₁ - S₂ = ∑ f : Fin (t + 2) ↪ B,
          ((f 0 : K) ^ q - (f 1 : K) ^ q) *
            (((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rcases eq_or_ne q 0 with hq0 | hqpos
      · have hkneg : ¬ 0 ≤ k := by omega
        have hdiff0 : S₁ - S₂ = 0 := by
          rw [hS12]
          exact Finset.sum_eq_zero fun f _ => by simp [hq0]
        rw [hmulEq, hdiff0, mul_zero]
        split_ifs
        rfl
      · have hqgeom : ∀ f : Fin (t + 2) ↪ B,
            ((f 0 : K) ^ q - (f 1 : K) ^ q) *
              (((f 0 : K) - (f 1 : K)) * ∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ =
            (∑ r ∈ Finset.range q, (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r)) *
              (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ := by
          intro f
          have hne : (f 0 : K) - (f 1 : K) ≠ 0 :=
            sub_ne_zero.mpr (fun h => Fin.zero_ne_one (f.injective (Subtype.ext h)))
          have hpow : ((f 0 : K) ^ q - (f 1 : K) ^ q) = ((f 0 : K) - (f 1 : K)) *
              ∑ r ∈ Finset.range q, (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r) := by
            rw [← geom_sum₂_mul, mul_comm]
          rw [hpow, mul_inv]
          calc
            ((f 0 : K) - (f 1 : K)) *
                (∑ r ∈ Finset.range q, (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r)) *
                (((f 0 : K) - (f 1 : K))⁻¹ * (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹)
                = (((f 0 : K) - (f 1 : K)) * ((f 0 : K) - (f 1 : K))⁻¹) *
                    ((∑ r ∈ Finset.range q, (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r)) *
                      (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹) := by ring
            _ = (∑ r ∈ Finset.range q, (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r)) *
                  (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ := by
                rw [mul_inv_cancel₀ hne, one_mul]
        have hstep : S₁ - S₂ = ∑ r ∈ Finset.range q, ∑ b₀ ∈ B, (b₀ : K) ^ r *
            recipDiffSum (B.erase b₀) (k - r) t := by
          rw [hS12]
          simp_rw [hqgeom, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hkr : 0 ≤ k - (r : ℤ) + (t : ℤ) := by
            have := Finset.mem_range.mp hr
            omega
          have hkrtoNat : (k - (r : ℤ) + (t : ℤ)).toNat = q - 1 - r := by
            have := Finset.mem_range.mp hr
            omega
          rw [Fintype.sum_equiv (embeddingFinSuccEquiv B (t + 1)) _
            (fun p => (p.1 : K) ^ r * ((p.2 0 : K) ^ (q - 1 - r) *
              (∏ j : Fin t, ((p.2 0 : K) - (p.2 j.succ : K)))⁻¹))
            (fun f => by
              change (f 0 : K) ^ r * (f 1 : K) ^ (q - 1 - r) *
                (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹ =
                (f 0 : K) ^ r * ((f 1 : K) ^ (q - 1 - r) *
                  (∏ j : Fin t, ((f 1 : K) - (f j.succ.succ : K)))⁻¹)
              ring),
            Fintype.sum_sigma,
            Finset.sum_coe_sort B (fun b₀ => ∑ g : Fin (t + 1) ↪ ↥(B.erase b₀),
              b₀ ^ r * ((g 0 : K) ^ (q - 1 - r) *
                (∏ j : Fin t, ((g 0 : K) - (g j.succ : K)))⁻¹))]
          refine Finset.sum_congr rfl fun b₀ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [recipDiffSum_def]
          split_ifs
          rw [hkrtoNat]
        rw [hmulEq, hstep, Finset.mul_sum]
        have hIHsum : (∑ r ∈ Finset.range q, ((t + 1 : ℕ) : K) * ∑ b₀ ∈ B, (b₀ : K) ^ r *
              recipDiffSum (B.erase b₀) (k - r) t) =
            ∑ r ∈ Finset.range q, if 0 ≤ k - (r : ℤ) then
              ∑ i' ∈ finAntidiagonal (t + 1) (k - (r : ℤ)).toNat,
                ∑ f : Fin (t + 2) ↪ B, (f 0 : K) ^ r * ∏ j : Fin (t + 1), (f j.succ : K) ^ i' j
            else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          have hinner : ∑ b₀ ∈ B, ((t + 1 : ℕ) : K) * ((b₀ : K) ^ r *
                recipDiffSum (B.erase b₀) (k - r) t) =
              ∑ b₀ ∈ B, (b₀ : K) ^ r *
                (((t + 1 : ℕ) : K) * recipDiffSum (B.erase b₀) (k - r) t) := by
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hinner]
          simp_rw [Nat.cast_add_one t, ih _ (k - r)]
          split_ifs with hkr
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Fintype.sum_equiv (embeddingFinSuccEquiv B (t + 1))
              (fun f => (f 0 : K) ^ r * ∏ j : Fin (t + 1), (f j.succ : K) ^ i' j)
              (fun p => (p.1 : K) ^ r * ∏ j : Fin (t + 1), (p.2 j : K) ^ i' j)
              (fun _ => rfl),
              Fintype.sum_sigma,
              Finset.sum_coe_sort B (fun b₀ => ∑ g : Fin (t + 1) ↪ ↥(B.erase b₀),
                b₀ ^ r * ∏ j : Fin (t + 1), (g j : K) ^ i' j)]
          · simp
        rw [hIHsum]
        split_ifs with hk0
        · let m : ℕ := k.toNat
          have hm : (m : ℤ) = k := Int.toNat_of_nonneg hk0
          have hm_lt : m < q := by dsimp [m, q]; omega
          have hrange : (∑ r ∈ Finset.range q, if 0 ≤ k - (r : ℤ) then
                ∑ i' ∈ finAntidiagonal (t + 1) (k - (r : ℤ)).toNat,
                  ∑ f : Fin (t + 2) ↪ B, (f 0 : K) ^ r *
                    ∏ j : Fin (t + 1), (f j.succ : K) ^ i' j
                else 0) =
              ∑ r ∈ Finset.range (m + 1),
                ∑ i' ∈ finAntidiagonal (t + 1) (m - r),
                  ∑ f : Fin (t + 2) ↪ B, (f 0 : K) ^ r *
                    ∏ j : Fin (t + 1), (f j.succ : K) ^ i' j := by
            have hsub : Finset.range (m + 1) ⊆ Finset.range q := by
              intro r hr
              rw [Finset.mem_range] at hr ⊢
              omega
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hkr : 0 ≤ k - (r : ℤ) := by omega
              have htoNat : (k - (r : ℤ)).toNat = m - r := by omega
              split_ifs
              rw [htoNat]
            · intro r _ hnot
              have hgt : m + 1 ≤ r := Nat.le_of_not_lt (by simpa using hnot)
              have hkr : ¬ 0 ≤ k - (r : ℤ) := by omega
              split_ifs
              rfl
          rw [hrange]
          rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun r => finAntidiagonal (t + 1) (m - r))]
          refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2)
            (fun i => ⟨i 0, Fin.tail i⟩) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_finAntidiagonal] at hp
            rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · intro i hi
            rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ] at hi
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_finAntidiagonal]
            dsimp [m] at hi ⊢
            refine ⟨by omega, ?_⟩
            change ∑ j : Fin (t + 1), i j.succ = k.toNat - i 0
            omega
          · intro _ _
            ext <;> simp
          · intro i _
            exact Fin.cons_self_tail i
          · intro p _
            refine Finset.sum_congr rfl fun f _ => ?_
            simp [Fin.prod_univ_succ]
        · refine Finset.sum_eq_zero fun r _ => ?_
          have hkr : ¬ 0 ≤ k - (r : ℤ) := by omega
          split_ifs
          rfl
    · have hk0 : ¬ 0 ≤ k := by omega
      rw [recipDiffSum_of_lt B (not_le.mp hk), mul_zero]
      split_ifs
      rfl

/-- **Composition-sum formula for `PaperLib.Finset.recipDiffSum`**:
`(t + 1) * recipDiffSum B k t` equals the sum over compositions of `k` into `t + 1`
nonnegative parts of `∑^*_{B^{t+1}} b_0^{i_0} ⋯ b_t^{i_t}` when `k ≥ 0`, and `0` when `k < 0`. -/
theorem mul_recipDiffSum_eq_sum_finAntidiagonal (B : Finset K) (k : ℤ) (t : ℕ) :
    (t + 1 : K) * recipDiffSum B k t =
      if 0 ≤ k then
        ∑ i ∈ finAntidiagonal (t + 1) k.toNat,
          ∑ f : Fin (t + 1) ↪ B, ∏ j : Fin (t + 1), (f j : K) ^ i j
      else 0 :=
  mul_recipDiffSum_aux B k t

/-- Natural-number specialization of `PaperLib.Finset.mul_recipDiffSum_eq_sum_finAntidiagonal`. -/
theorem mul_recipDiffSum_natCast_eq_sum_finAntidiagonal (B : Finset K) (m t : ℕ) :
    (t + 1 : K) * recipDiffSum B (m : ℤ) t =
      ∑ i ∈ finAntidiagonal (t + 1) m,
        ∑ f : Fin (t + 1) ↪ B, ∏ j : Fin (t + 1), (f j : K) ^ i j := by
  simpa using mul_recipDiffSum_eq_sum_finAntidiagonal B (m : ℤ) t

/-- When `k < 0`, `(t + 1 : K) * recipDiffSum B k t = 0`. -/
theorem mul_recipDiffSum_of_neg (B : Finset K) {k : ℤ} (hk : k < 0) (t : ℕ) :
    (t + 1 : K) * recipDiffSum B k t = 0 := by
  rw [mul_recipDiffSum_eq_sum_finAntidiagonal]
  split_ifs with h
  · exact absurd h (not_le.mpr hk)
  · rfl

/-- **Complete-homogeneous formula for `PaperLib.Finset.recipDiffSum`**:
`(t + 1) * recipDiffSum B k t = (t + 1)! * ∑ C ∈ B.powersetCard (t + 1), h_k(C)`. -/
theorem mul_recipDiffSum_eq_sum_completeHomogInt (B : Finset K) (k : ℤ) (t : ℕ) :
    (t + 1 : K) * recipDiffSum B k t =
      (Nat.factorial (t + 1) : K) *
        ∑ C ∈ B.powersetCard (t + 1), completeHomogInt C k := by
  classical
  by_cases hk : k < 0
  · rw [mul_recipDiffSum_of_neg B hk t]
    simp [completeHomogInt_neg _ hk]
  · have hk0 : 0 ≤ k := le_of_not_gt hk
    let m : ℕ := k.toNat
    have hm : (m : ℤ) = k := Int.toNat_of_nonneg hk0
    rw [← hm, mul_recipDiffSum_natCast_eq_sum_finAntidiagonal, Finset.sum_comm]
    have hinner : ∀ f : Fin (t + 1) ↪ B,
        (∑ i ∈ finAntidiagonal (t + 1) m, ∏ j : Fin (t + 1), (f j : K) ^ i j) =
          setCompleteHomog (Finset.univ.image fun j : Fin (t + 1) => (f j : K)) m := by
      intro f
      have hinj : Function.Injective (fun j : Fin (t + 1) => (f j : K)) :=
        fun i j h => f.injective (Subtype.ext h)
      rw [setCompleteHomog_def, Finset.prod_image (fun i _ j _ hij => hinj hij),
        PowerSeries.coeff_prod]
      let eF : (Fin (t + 1) →₀ ℕ) ≃ (Fin (t + 1) → ℕ) := Finsupp.equivFunOnFinite
      refine Finset.sum_nbij' eF.symm eF ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_finsuppAntidiag]
        simpa [eF, Finset.mem_finAntidiagonal] using hi
      · intro l hl
        rw [Finset.mem_finsuppAntidiag] at hl
        rw [Finset.mem_finAntidiagonal]
        simpa [eF] using hl
      · intro i _
        exact eF.apply_symm_apply i
      · intro l _
        exact eF.symm_apply_apply l
      · intro i _
        simp [eF]
    simp_rw [hinner]
    have himg : ∀ f : Fin (t + 1) ↪ B,
        (Finset.univ.image fun j : Fin (t + 1) => (f j : K)) ∈ B.powersetCard (t + 1) := by
      intro f
      have hinj : Function.Injective (fun j : Fin (t + 1) => (f j : K)) :=
        fun i j h => f.injective (Subtype.ext h)
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact (f j).2
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to (fun f _ => himg f), Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCcard : C.card = t + 1 := (Finset.mem_powersetCard.mp hC).2
    have hCsub : C ⊆ B := (Finset.mem_powersetCard.mp hC).1
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin (t + 1) ↪ B =>
        (Finset.univ.image fun j : Fin (t + 1) => (f j : K)) = C),
        setCompleteHomog (Finset.univ.image fun j : Fin (t + 1) => (f j : K)) m =
          setCompleteHomog C m := fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, completeHomogInt_ofNat]
    congr 2
    let eC : {f : Fin (t + 1) ↪ B //
        (Finset.univ.image fun j : Fin (t + 1) => (f j : K)) = C} ≃ (Fin (t + 1) ↪ C) :=
      { toFun := fun f =>
          ⟨fun j => ⟨(f.1 j).1,
            Finset.mem_of_subset (le_of_eq f.2) (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩,
            fun i j hij => f.1.injective (Subtype.ext (Subtype.mk.inj hij))⟩
        invFun := fun g =>
          ⟨⟨fun j => ⟨(g j).1, hCsub (g j).2⟩,
            fun i j hij => g.injective (Subtype.ext (Subtype.mk.inj hij))⟩, by
            have hcardC : Fintype.card C = t + 1 := by rw [Fintype.card_coe, hCcard]
            have hsurj : Function.Surjective g :=
              (Fintype.bijective_iff_injective_and_card g).mpr
                ⟨g.injective, by simp [hcardC]⟩ |>.2
            refine Finset.ext fun x => ?_
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩
              exact (g j).2
            · intro hx
              obtain ⟨j, hj⟩ := hsurj ⟨x, hx⟩
              exact ⟨j, congrArg Subtype.val hj⟩⟩
        left_inv := fun _ => by ext j; rfl
        right_inv := fun _ => by ext j; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eC, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe, hCcard, Nat.descFactorial_self]

private theorem sum_embedding_fin_two (T : Finset K) (a b : ℕ) :
    (∑ f : Fin 2 ↪ T, (f 0 : K) ^ a * (f 1 : K) ^ b) =
      powerSum T a * powerSum T b - powerSum T (a + b) := by
  classical
  let e : (Fin 2 ↪ T) ≃ T.offDiag :=
    { toFun := fun f => ⟨((f 0 : K), (f 1 : K)),
        Finset.mem_offDiag.mpr ⟨(f 0).2, (f 1).2,
          fun h => Fin.zero_ne_one (f.injective (Subtype.ext h))⟩⟩
      invFun := fun p =>
        ⟨Fin.cons ⟨p.1.1, (Finset.mem_offDiag.mp p.2).1⟩
            (Fin.cons ⟨p.1.2, (Finset.mem_offDiag.mp p.2).2.1⟩ Fin.elim0), by
          intro i j hij
          have hne := (Finset.mem_offDiag.mp p.2).2.2
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd (congrArg Subtype.val hij) hne
          · exact absurd (congrArg Subtype.val hij).symm hne
          · rfl⟩
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => by ext <;> rfl }
  refine (Fintype.sum_equiv e _ (fun p : T.offDiag => (p : K × K).1 ^ a * (p : K × K).2 ^ b)
    (fun _ => rfl)).trans ?_
  rw [Finset.sum_coe_sort T.offDiag (fun p => p.1 ^ a * p.2 ^ b)]
  have hprod : powerSum T a * powerSum T b = ∑ p ∈ T ×ˢ T, p.1 ^ a * p.2 ^ b := by
    rw [powerSum_def, powerSum_def, Finset.sum_mul_sum, Finset.sum_product]
  have hsplit : ∑ p ∈ T ×ˢ T, p.1 ^ a * p.2 ^ b =
      (∑ p ∈ T.diag, p.1 ^ a * p.2 ^ b) + ∑ p ∈ T.offDiag, p.1 ^ a * p.2 ^ b := by
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag T), Finset.diag_union_offDiag]
  have hdiag : ∑ p ∈ T.diag, p.1 ^ a * p.2 ^ b = powerSum T (a + b) := by
    rw [Finset.sum_diag]
    simp [powerSum_def, pow_add]
  rw [hprod, hsplit, hdiag, add_sub_cancel_left]

private theorem card_finAntidiagonal_three_filter (m u : ℕ) (hu : u ≤ m) :
    ((finAntidiagonal 3 m).filter (fun i => i 0 + i 1 = u)).card = u + 1 := by
  rw [← Finset.Nat.card_antidiagonal u]
  refine Finset.card_nbij' (fun i => (i 0, i 1)) (fun p => ![p.1, p.2, m - u])
    ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, hi2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hi2)
  · intro p hp
    have hp' : p.1 + p.2 = u := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_finAntidiagonal.mpr (by rw [Fin.sum_univ_three]; simp; omega), by simp [hp']⟩)
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi1
    ext j
    fin_cases j
    · simp
    · simp
    · simp
      omega
  · intro _ _
    simp

/-- **First-order symmetrization identity**:
`2 * recipDiffSum T m 1 =`
`∑ i ∈ range (m + 1), powerSum T (m - i) * powerSum T i - (m + 1) * powerSum T m`. -/
theorem two_mul_recipDiffSum_one (T : Finset K) (m : ℕ) :
    2 * recipDiffSum T (m : ℤ) 1 =
      ∑ i ∈ range (m + 1), powerSum T (m - i) * powerSum T i -
        (m + 1 : K) * powerSum T m := by
  classical
  have hgen := mul_recipDiffSum_natCast_eq_sum_finAntidiagonal T m 1
  rw [show ((1 : ℕ) + 1 : K) = 2 by norm_num] at hgen
  rw [hgen]
  have hanti : ∑ i ∈ finAntidiagonal 2 m,
      ∑ f : Fin 2 ↪ T, (∏ j : Fin 2, (f j : K) ^ i j) =
      ∑ r ∈ range (m + 1), (powerSum T (m - r) * powerSum T r - powerSum T m) := by
    refine Finset.sum_nbij' (fun i => i 1) (fun r => ![m - r, r]) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hi
      rw [Finset.mem_range]
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · intro i hi
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hi
      ext j
      fin_cases j
      · simp; omega
      · simp
    · intro _ _
      simp
    · intro i hi
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_two] at hi
      simp only [Fin.prod_univ_two]
      rw [sum_embedding_fin_two, show i 0 + i 1 = m from hi, show i 0 = m - i 1 by omega]
  rw [hanti, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- Specialized order-`1` reciprocal-difference sum when intermediate power sums vanish:
if `1 ≤ m` and `powerSum T r = 0` for `0 < r < m`, then
`2 * recipDiffSum T m 1 = (2 * T.card - (m + 1)) * powerSum T m`. -/
theorem two_mul_recipDiffSum_one_of_powerSum_eq_zero {T : Finset K} {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ r, 0 < r → r < m → powerSum T r = 0) :
    2 * recipDiffSum T (m : ℤ) 1 = (2 * (T.card : K) - (m + 1 : K)) * powerSum T m := by
  rw [two_mul_recipDiffSum_one]
  rcases m with _ | m'
  · omega
  · have hsum : ∑ i ∈ range (m' + 1 + 1), powerSum T (m' + 1 - i) * powerSum T i =
        2 * (T.card : K) * powerSum T (m' + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.sub_self, powerSum_zero]
      have hmid : ∑ i ∈ range m', powerSum T (m' - i) * powerSum T (i + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i < m' := Finset.mem_range.mp hi
        rw [hzero (i + 1) (Nat.succ_pos i) (by omega), mul_zero]
      rw [hmid]
      ring
    rw [hsum]
    ring

/-- **Order-2 reciprocal-difference sum identity**:
`3 * recipDiffSum T m 2` expanded via power sums over `finAntidiagonal 3 m`. -/
theorem three_mul_recipDiffSum_two (T : Finset K) (m : ℕ) :
    3 * recipDiffSum T (m : ℤ) 2 =
      (∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0) * powerSum T (i 1) * powerSum T (i 2)) -
        3 * ∑ u ∈ range (m + 1), (u + 1 : K) * powerSum T u * powerSum T (m - u) +
        (m + 1 : K) * (m + 2 : K) * powerSum T m := by
  classical
  have hgen := mul_recipDiffSum_natCast_eq_sum_finAntidiagonal T m 2
  rw [show ((2 : ℕ) + 1 : K) = 3 by norm_num] at hgen
  rw [hgen]
  have htriple : ∀ a b c : ℕ,
      (∑ f : Fin 3 ↪ T, (f 0 : K) ^ a * (f 1 : K) ^ b * (f 2 : K) ^ c) =
        powerSum T a * powerSum T b * powerSum T c -
          powerSum T (a + b) * powerSum T c -
          powerSum T (a + c) * powerSum T b -
          powerSum T a * powerSum T (b + c) +
          2 * powerSum T (a + b + c) := by
    intro a b c
    let e3 : (Fin 3 ↪ T) ≃ Σ g : Fin 2 ↪ T, ↥((T.erase (g 0 : K)).erase (g 1 : K)) :=
      { toFun := fun f =>
          ⟨⟨Fin.cons (f 0) (Fin.cons (f 1) Fin.elim0), by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all [f.injective.eq_iff]⟩,
            ⟨(f 2).1, Finset.mem_erase.mpr
              ⟨fun h => (by decide : (2 : Fin 3) ≠ 1) (f.injective (Subtype.ext h)),
                Finset.mem_erase.mpr
                  ⟨fun h => (by decide : (2 : Fin 3) ≠ 0) (f.injective (Subtype.ext h)),
                    (f 2).2⟩⟩⟩⟩
        invFun := fun p =>
          ⟨Fin.cons (p.1 0) (Fin.cons (p.1 1)
              (Fin.cons ⟨p.2.1, Finset.erase_subset _ _ (Finset.erase_subset _ _ p.2.2)⟩
                Fin.elim0)), by
            intro i j hij
            have h01 : (p.1 0 : K) ≠ (p.1 1 : K) :=
              fun h => Fin.zero_ne_one (p.1.injective (Subtype.ext h))
            have h21 : p.2.1 ≠ (p.1 1 : K) := Finset.ne_of_mem_erase p.2.2
            have h20 : p.2.1 ≠ (p.1 0 : K) :=
              Finset.ne_of_mem_erase (Finset.erase_subset _ _ p.2.2)
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd (congrArg Subtype.val hij) h01
            · exact absurd (congrArg Subtype.val hij).symm h20
            · exact absurd (congrArg Subtype.val hij).symm h01
            · rfl
            · exact absurd (congrArg Subtype.val hij).symm h21
            · exact absurd (congrArg Subtype.val hij) h20
            · exact absurd (congrArg Subtype.val hij) h21
            · rfl⟩
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by
          rcases p with ⟨g, z⟩
          ext i
          · fin_cases i <;> rfl
          · rfl }
    rw [Fintype.sum_equiv e3
      (fun f : Fin 3 ↪ T => (f 0 : K) ^ a * (f 1 : K) ^ b * (f 2 : K) ^ c)
      (fun p => (p.1 0 : K) ^ a * (p.1 1 : K) ^ b * (p.2 : K) ^ c)
      (fun _ => rfl), Fintype.sum_sigma]
    have hinner : ∀ g : Fin 2 ↪ T,
        (∑ z : ↥((T.erase (g 0 : K)).erase (g 1 : K)),
          (g 0 : K) ^ a * (g 1 : K) ^ b * (z : K) ^ c) =
        (g 0 : K) ^ a * (g 1 : K) ^ b *
          (powerSum T c - (g 0 : K) ^ c - (g 1 : K) ^ c) := by
      intro g
      rw [← Finset.mul_sum,
        Finset.sum_coe_sort ((T.erase (g 0 : K)).erase (g 1 : K)) (fun z => z ^ c)]
      congr 1
      have hg1 : (g 1 : K) ∈ T.erase (g 0 : K) :=
        Finset.mem_erase.mpr ⟨fun h => Fin.zero_ne_one (g.injective (Subtype.ext h.symm)), (g 1).2⟩
      rw [Finset.sum_erase_eq_sub (f := fun x : K => x ^ c) hg1,
        Finset.sum_erase_eq_sub (f := fun x : K => x ^ c) (g 0).2, powerSum_def]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ g : Fin 2 ↪ T, (g 0 : K) ^ a * (g 1 : K) ^ b * powerSum T c) =
        (powerSum T a * powerSum T b - powerSum T (a + b)) * powerSum T c := by
      rw [← Finset.sum_mul, sum_embedding_fin_two]
    have h2 : (∑ g : Fin 2 ↪ T, (g 0 : K) ^ a * (g 1 : K) ^ b * (g 0 : K) ^ c) =
        powerSum T (a + c) * powerSum T b - powerSum T (a + c + b) := by
      rw [← sum_embedding_fin_two T (a + c) b]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [pow_add]
      ring
    have h3 : (∑ g : Fin 2 ↪ T, (g 0 : K) ^ a * (g 1 : K) ^ b * (g 1 : K) ^ c) =
        powerSum T a * powerSum T (b + c) - powerSum T (a + (b + c)) := by
      rw [← sum_embedding_fin_two T a (b + c)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [pow_add]
      ring
    rw [h1, h2, h3, show a + c + b = a + b + c by omega, show a + (b + c) = a + b + c by omega]
    ring
  have hmain : ∑ i ∈ finAntidiagonal 3 m,
      ∑ f : Fin 3 ↪ T, (∏ j : Fin 3, (f j : K) ^ i j) =
      ∑ i ∈ finAntidiagonal 3 m,
        (powerSum T (i 0) * powerSum T (i 1) * powerSum T (i 2) -
          powerSum T (i 0 + i 1) * powerSum T (i 2) -
          powerSum T (i 0 + i 2) * powerSum T (i 1) -
          powerSum T (i 0) * powerSum T (i 1 + i 2) +
          2 * powerSum T m) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi
    simp_rw [Fin.prod_univ_three]
    rw [htriple, hi]
  rw [hmain]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmid01 : ∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0 + i 1) * powerSum T (i 2) =
      ∑ u ∈ range (m + 1), (u + 1 : K) * powerSum T u * powerSum T (m - u) := by
    let g : (Fin 3 → ℕ) → ℕ := fun i => i 0 + i 1
    have hg : ∀ i ∈ finAntidiagonal 3 m, g i ∈ range (m + 1) := fun i hi => by
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi
      rw [Finset.mem_range]
      dsimp [g]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hg]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hconst : ∀ i ∈ (finAntidiagonal 3 m).filter (fun i => g i = u),
        powerSum T (i 0 + i 1) * powerSum T (i 2) = powerSum T u * powerSum T (m - u) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi1
      dsimp [g] at hi2
      rw [hi2, show i 2 = m - u by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_finAntidiagonal_three_filter m u hu']
    push_cast
    ring
  have hperm02 : ∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0 + i 2) * powerSum T (i 1) =
      ∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0 + i 1) * powerSum T (i 2) := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    refine Finset.sum_nbij' (fun i j => i (sw j)) (fun i j => i (sw j)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_finAntidiagonal] at hi ⊢
      rw [Equiv.sum_comp sw]
      exact hi
    · intro i hi
      rw [Finset.mem_finAntidiagonal] at hi ⊢
      rw [Equiv.sum_comp sw]
      exact hi
    · intro _ _; ext j; simp [sw]
    · intro _ _; ext j; simp [sw]
    · intro i _
      dsimp [sw]
      rfl
  have hperm12 : ∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0) * powerSum T (i 1 + i 2) =
      ∑ i ∈ finAntidiagonal 3 m, powerSum T (i 0 + i 1) * powerSum T (i 2) := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    refine Finset.sum_nbij' (fun i j => i (sw j)) (fun i j => i (sw j)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_finAntidiagonal] at hi ⊢
      rw [Equiv.sum_comp sw]
      exact hi
    · intro i hi
      rw [Finset.mem_finAntidiagonal] at hi ⊢
      rw [Equiv.sum_comp sw]
      exact hi
    · intro _ _; ext j; simp [sw]
    · intro _ _; ext j; simp [sw]
    · intro i _
      dsimp [sw]
      rw [add_comm (i 1), mul_comm]
      rfl
  have hcard3 : (finAntidiagonal 3 m).card * 2 = (m + 1) * (m + 2) := by
    let g : (Fin 3 → ℕ) → ℕ := fun i => i 0 + i 1
    have hg : ∀ i ∈ finAntidiagonal 3 m, g i ∈ range (m + 1) := fun i hi => by
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi
      rw [Finset.mem_range]
      dsimp [g]
      omega
    have hsum : (finAntidiagonal 3 m).card = ∑ u ∈ range (m + 1), (u + 1) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hg]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact card_finAntidiagonal_three_filter m u hu'
    rw [hsum]
    clear hgen hmain hmid01 hperm02 hperm12 hg hsum
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hlast : ∑ _i ∈ finAntidiagonal 3 m, (2 * powerSum T m) =
      (m + 1 : K) * (m + 2 : K) * powerSum T m := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      show ((finAntidiagonal 3 m).card : K) * 2 =
          (((finAntidiagonal 3 m).card * 2 : ℕ) : K) by push_cast; ring,
      hcard3]
    push_cast
    ring
  rw [hperm02, hperm12, hmid01, hlast]
  ring

/-- Specialized order-`2` reciprocal-difference sum when intermediate power sums vanish:
if `1 ≤ m` and `powerSum T r = 0` for `0 < r < m`, then
`3 * recipDiffSum T m 2 = (3 * T.card ^ 2 - 3 * (m + 2) * T.card + (m + 1) * (m + 2)) *`
`powerSum T m`. -/
theorem three_mul_recipDiffSum_two_of_powerSum_eq_zero {T : Finset K} {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ r, 0 < r → r < m → powerSum T r = 0) :
    3 * recipDiffSum T (m : ℤ) 2 =
      (3 * (T.card : K) ^ 2 - 3 * (m + 2 : K) * (T.card : K) +
        (m + 1 : K) * (m + 2 : K)) * powerSum T m := by
  rw [three_mul_recipDiffSum_two]
  have hsum3 : ∑ i ∈ finAntidiagonal 3 m,
      powerSum T (i 0) * powerSum T (i 1) * powerSum T (i 2) =
      3 * (T.card : K) ^ 2 * powerSum T m := by
    let e0 : Fin 3 → ℕ := ![m, 0, 0]
    let e1 : Fin 3 → ℕ := ![0, m, 0]
    let e2 : Fin 3 → ℕ := ![0, 0, m]
    have he0 : e0 ∈ finAntidiagonal 3 m := by simp [e0, Fin.sum_univ_three]
    have he1 : e1 ∈ finAntidiagonal 3 m := by simp [e1, Fin.sum_univ_three]
    have he2 : e2 ∈ finAntidiagonal 3 m := by simp [e2, Fin.sum_univ_three]
    have hne01 : e0 ≠ e1 := fun h => by
      have := congrFun h 0
      simp only [e0, e1, Matrix.cons_val_zero] at this
      omega
    have hne02 : e0 ≠ e2 := fun h => by
      have := congrFun h 0
      simp only [e0, e2, Matrix.cons_val_zero] at this
      omega
    have hne12 : e1 ≠ e2 := fun h => by
      have := congrFun h 1
      simp only [e1, e2, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      omega
    have hsub : {e0, e1, e2} ⊆ finAntidiagonal 3 m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton]
      simp [e0, e1, e2]
      ring
    · intro i hi hnot
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hi
      by_cases h0 : i 0 = 0
      · by_cases h1 : i 1 = 0
        · exfalso
          apply hnot
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_singleton.mpr ?_))))
          ext j
          fin_cases j
          · simp [e2, h0]
          · simp [e2, h1]
          · simp [e2]; omega
        · by_cases h1m : i 1 = m
          · exfalso
            apply hnot
            refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_)))
            ext j
            fin_cases j
            · simp [e1, h0]
            · simp [e1, h1m]
            · simp [e1]; omega
          · rw [hzero (i 1) (Nat.pos_of_ne_zero h1) (by omega), mul_zero, zero_mul]
      · by_cases h0m : i 0 = m
        · exfalso
          apply hnot
          refine Finset.mem_insert.mpr (Or.inl ?_)
          ext j
          fin_cases j
          · simp [e0, h0m]
          · simp [e0]; omega
          · simp [e0]; omega
        · rw [hzero (i 0) (Nat.pos_of_ne_zero h0) (by omega), zero_mul, zero_mul]
  have hsum2 : ∑ u ∈ range (m + 1), (u + 1 : K) * powerSum T u * powerSum T (m - u) =
      (m + 2 : K) * (T.card : K) * powerSum T m := by
    rcases m with _ | m'
    · omega
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.sub_self, powerSum_zero,
        Nat.cast_zero, zero_add, one_mul]
      have hmid : ∑ u ∈ range m',
          ((u + 1 : ℕ) + 1 : K) * powerSum T (u + 1) * powerSum T (m' - u) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu' : u < m' := Finset.mem_range.mp hu
        rw [hzero (u + 1) (Nat.succ_pos u) (by omega), mul_zero, zero_mul]
      rw [hmid]
      push_cast
      ring
  rw [hsum3, hsum2]
  ring

end RecipDiffSum

end PaperLib.Finset

end
