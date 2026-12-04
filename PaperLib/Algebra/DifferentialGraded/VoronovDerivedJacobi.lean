module

public import PaperLib.Algebra.DifferentialGraded.VoronovDerivedOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# One- and Two-Slot Derived-Bracket Jacobi Vanishing

Under `Invertible (2 : R)`, this module establishes the vanishing of the multilinearized higher
Jacobi sum `LInfinity.derivedJacobiSumMultilinear` when either one or two homogeneous inputs belong
to `L'[1]` and all remaining inputs belong to `V.a` (`derivedJacobiSum_one_left` and
`derivedJacobiSum_two_left`).

## Main declarations

* `LInfinity.derivedJacobiSum_one_left`
* `LInfinity.derivedJacobiSum_two_left`
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v

section DerivedJacobiOneTwo

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]
  (V : VoronovQuadruple ℒ bracket)
  (L' : Submodule R L) [hL' : IsGradedLieSubalgebra ℒ bracket L']
  (hΔL' : ∀ ⦃x : L⦄, x ∈ L' → bracket V.delta x ∈ L')

private lemma orderEmb_eq_congr {α : Type*} [LinearOrder α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) {k₁ k₂ : ℕ} (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) (b : Fin k₁) :
    S₁.orderEmbOfFin h₁ b =
      S₂.orderEmbOfFin h₂ (finCongr (by subst hS; exact h₁.symm.trans h₂) b) := by
  subst hS h₁ h₂; rfl

private lemma iterBracket_eq_zero_of_zero :
    ∀ (w : L) {m : ℕ} (x : Fin m → L) (j : Fin m), x j = 0 → iterBracket bracket w x = 0
  | w, _ + 1, x, j, hj => by
    rw [iterBracket_succ]
    cases j using Fin.cases with
    | zero => simp [hj, iterBracket_zero_left]
    | succ j' => exact iterBracket_eq_zero_of_zero (bracket w (x 0)) (Fin.tail x) j' hj

private lemma iterBracket_zero_card {m : ℕ} (hm : m = 0) (w : L) (x : Fin m → L) :
    iterBracket bracket w x = w := by subst hm; exact iterBracket_zero bracket w x

private lemma iterBracket_cast_fin {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : L)
    {x₁ : Fin m₁ → L} {x₂ : Fin m₂ → L} (hx : ∀ r, x₁ r = x₂ (finCongr hm r)) :
    iterBracket bracket w x₁ = iterBracket bracket w x₂ := by
  subst hm; congr 1; exact funext hx

private lemma derivedHomOp_of_card_zero {k : ℕ} (hk : k = 0) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    derivedHomOp V L' hΔL' k d z = 0 := by
  subst hk
  exact congrFun (congrArg DFunLike.coe (derivedHomOp_zero V L' hΔL' d)) z

private lemma fin_one_eq_succ_zero (k : ℕ) : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ :=
  Fin.ext (by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))

private lemma derivedHomOp_of_card_one {k : ℕ} (hk : k = 1) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    ((derivedHomOp V L' hΔL' k d z).1 : L) = -bracket V.delta (z (Fin.cast hk.symm 0)).1.1 ∧
      ((derivedHomOp V L' hΔL' k d z).2 : L) =
        V.proj (bracket V.delta (z (Fin.cast hk.symm 0)).2.1) +
          V.proj (z (Fin.cast hk.symm 0)).1.1 := by
  subst hk; exact derivedHomOp_one_apply V L' hΔL' d z

private lemma derivedHomOp_of_card_two {k : ℕ} (hk : k = 2) (d : Fin k → ℤ)
    (z : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a)) :
    ((derivedHomOp V L' hΔL' k d z).1 : L) =
        (d (Fin.cast hk.symm 0) + 1).negOnePow •
          bracket (z (Fin.cast hk.symm 0)).1.1 (z (Fin.cast hk.symm 1)).1.1 ∧
      ((derivedHomOp V L' hΔL' k d z).2 : L) =
        V.proj (bracket (bracket V.delta (z (Fin.cast hk.symm 0)).2.1)
            (z (Fin.cast hk.symm 1)).2.1) +
          (V.proj (bracket (z (Fin.cast hk.symm 0)).1.1 (z (Fin.cast hk.symm 1)).2.1) +
            (d (Fin.cast hk.symm 1) * d (Fin.cast hk.symm 0)).negOnePow •
              V.proj (bracket (z (Fin.cast hk.symm 1)).1.1 (z (Fin.cast hk.symm 0)).2.1)) := by
  subst hk; exact derivedHomOp_two_apply V L' hΔL' d z

private lemma sum_finset_succ_zero_derived {M : Type*} [AddCommMonoid M] {m : ℕ}
    (F : Finset (Fin (m + 1)) → M) :
    ∑ S' : Finset (Fin (m + 1)), F S' =
      (∑ S : Finset (Fin m), F (insert (0 : Fin (m + 1)) (S.map (Fin.succEmb m)))) +
        ∑ S : Finset (Fin m), F (S.map (Fin.succEmb m)) := by
  classical
  let e : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    ⟨Sum.elim (fun S ↦ insert 0 (S.map (Fin.succEmb m))) (fun S ↦ S.map (Fin.succEmb m)),
     fun S' ↦ if (0 : Fin (m + 1)) ∈ S' then Sum.inl (Finset.univ.filter fun r ↦ r.succ ∈ S')
       else Sum.inr (Finset.univ.filter fun r ↦ r.succ ∈ S'),
     by rintro (S | S) <;> simp [Fin.succ_ne_zero],
     fun S' ↦ by by_cases h : (0 : Fin (m + 1)) ∈ S' <;>
       simp only [h, ↓reduceIte, Sum.elim] <;> ext r <;> cases r using Fin.cases <;>
       simp [h, Fin.succ_ne_zero]⟩
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl

private def shiftTwoEmb (m : ℕ) : Fin m ↪ Fin (2 + m) where
  toFun j := ⟨j.1 + 2, by omega⟩
  inj' a b h := Fin.ext (by
    have h1 : a.1 + 2 = b.1 + 2 := congrArg Fin.val h
    omega)

private lemma shiftTwoEmb_lt {m : ℕ} {a b : Fin m} :
    shiftTwoEmb m a < shiftTwoEmb m b ↔ a < b := by
  rw [Fin.lt_def, Fin.lt_def]
  change a.1 + 2 < b.1 + 2 ↔ a.1 < b.1
  omega

private lemma shiftTwoEmb_ne_zero {m : ℕ} (a : Fin m) : shiftTwoEmb m a ≠ 0 := fun h ↦ by
  have h1 : (shiftTwoEmb m a).1 = (0 : Fin (2 + m)).1 := congrArg Fin.val h
  change a.1 + 2 = 0 at h1; omega

private lemma shiftTwoEmb_ne_one {m : ℕ} (a : Fin m) : shiftTwoEmb m a ≠ 1 := fun h ↦ by
  have h1 : (shiftTwoEmb m a).1 = (1 : Fin (2 + m)).1 := congrArg Fin.val h
  change a.1 + 2 = 1 % (2 + m) at h1
  rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma fin_zero_ne_one (m : ℕ) : (0 : Fin (2 + m)) ≠ 1 := fun h ↦ by
  have h1 : (0 : Fin (2 + m)).1 = (1 : Fin (2 + m)).1 := congrArg Fin.val h
  change (0 : ℕ) = 1 % (2 + m) at h1
  rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma sum_finset_two_add_derived {M : Type*} [AddCommMonoid M] {m : ℕ}
    (F : Finset (Fin (2 + m)) → M) :
    ∑ S : Finset (Fin (2 + m)), F S =
      (∑ T : Finset (Fin m), F (insert 0 (insert 1 (T.map (shiftTwoEmb m))))) +
        (∑ T : Finset (Fin m), F (insert 0 (T.map (shiftTwoEmb m)))) +
        (∑ T : Finset (Fin m), F (insert 1 (T.map (shiftTwoEmb m)))) +
        ∑ T : Finset (Fin m), F (T.map (shiftTwoEmb m)) := by
  classical
  let e : Fin (m + 1 + 1) ≃ Fin (2 + m) := finCongr (by omega)
  let φ : Finset (Fin (m + 1 + 1)) ≃ Finset (Fin (2 + m)) :=
    ⟨fun S ↦ S.map e.toEmbedding, fun S ↦ S.map e.symm.toEmbedding,
     fun S ↦ by ext x; simp, fun S ↦ by ext x; simp⟩
  have h1 : e 0 = 0 := Fin.ext rfl
  have h2 : e (Fin.succEmb (m + 1) 0) = 1 :=
    Fin.ext (by change (1 : ℕ) = 1 % (2 + m); exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h3 : ∀ j : Fin m, e (Fin.succEmb (m + 1) (Fin.succEmb m j)) = shiftTwoEmb m j :=
    fun _ ↦ Fin.ext rfl
  let G : Finset (Fin (m + 1 + 1)) → M := fun S ↦ F (S.map e.toEmbedding)
  rw [← Equiv.sum_comp φ F]
  change ∑ S : Finset (Fin (m + 1 + 1)), G S = _
  rw [sum_finset_succ_zero_derived G,
    sum_finset_succ_zero_derived (fun S : Finset (Fin (m + 1)) ↦
      G (insert 0 (S.map (Fin.succEmb (m + 1))))),
    sum_finset_succ_zero_derived (fun S : Finset (Fin (m + 1)) ↦
      G (S.map (Fin.succEmb (m + 1))))]
  have hm1 : ∀ T : Finset (Fin m),
      ((T.map (Fin.succEmb m)).map (Fin.succEmb (m + 1))).map e.toEmbedding =
        T.map (shiftTwoEmb m) := fun T ↦ by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, hj, (h3 j).symm⟩,
      by rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, h3 j⟩⟩
  simp only [G, Finset.map_insert, Equiv.coe_toEmbedding, h1, h2, hm1, add_assoc]

private lemma koszulPermSign_subsetShuffle_insert_zero {m : ℕ} (d : Fin (m + 1) → ℤ)
    (T : Finset (Fin m)) :
    koszulPermSign (d ∘ finCongr (fin_card_add_sub (insert (0 : Fin (m + 1))
        (T.map (Fin.succEmb m)))))
        (subsetShuffle (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m)))) =
      koszulPermSign ((d ∘ Fin.succ) ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) := by
  classical
  let S := insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))
  have hSc : Sᶜ = Tᶜ.map (Fin.succEmb m) := by
    ext r; cases r using Fin.cases <;> simp [S, Fin.succ_ne_zero]
  have hnot0 : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact Fin.succ_ne_zero a ha
  rw [koszulPermSign_subsetShuffle, koszulPermSign_subsetShuffle]
  change (∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1) = _
  rw [Finset.prod_insert hnot0, hSc, Finset.prod_eq_one (fun t ht ↦ by
    rcases Finset.mem_map.mp ht with ⟨_, _, rfl⟩
    exact ite_eq_right (Fin.not_lt_zero _)), one_mul, Finset.prod_map]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  change (if t.succ < s.succ then (d s.succ * d t.succ).negOnePow else 1) = _
  simp [Fin.succ_lt_succ_iff]

private lemma koszulPermSign_subsetShuffle_map_succ {m : ℕ} (d : Fin (m + 1) → ℤ)
    (T : Finset (Fin m)) :
    koszulPermSign (d ∘ finCongr (fin_card_add_sub (T.map (Fin.succEmb m))))
        (subsetShuffle (T.map (Fin.succEmb m))) =
      ((∑ b ∈ T, d b.succ) * d 0).negOnePow *
        koszulPermSign ((d ∘ Fin.succ) ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) := by
  classical
  let S := T.map (Fin.succEmb m)
  have hSc : Sᶜ = insert (0 : Fin (m + 1)) (Tᶜ.map (Fin.succEmb m)) := by
    ext r; cases r using Fin.cases <;> simp [S, Fin.succ_ne_zero]
  have hnot0 : (0 : Fin (m + 1)) ∉ Tᶜ.map (Fin.succEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact Fin.succ_ne_zero a ha
  rw [koszulPermSign_subsetShuffle, koszulPermSign_subsetShuffle]
  change (∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1) = _
  rw [Finset.prod_map, hSc]
  simp_rw [Finset.prod_insert hnot0, Finset.prod_map]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have hpos : (∏ x ∈ T, if (0 : Fin (m + 1)) < Fin.succEmb m x then
        (d (Fin.succEmb m x) * d 0).negOnePow else 1) =
        ∏ x ∈ T, (d x.succ * d 0).negOnePow :=
      Finset.prod_congr rfl fun x _ ↦ by
        change (if 0 < x.succ then (d x.succ * d 0).negOnePow else 1) = _
        rw [ite_eq_left (Fin.succ_pos x)]
    rw [hpos, ← negOnePow_sum, Finset.sum_mul]
  · refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    change (if t.succ < s.succ then (d s.succ * d t.succ).negOnePow else 1) = _
    simp [Fin.succ_lt_succ_iff]

private lemma compl_insert_shiftTwo {m : ℕ} (a b : Fin (2 + m)) (hab : a ≠ b)
    (ha : ∀ j : Fin m, shiftTwoEmb m j ≠ a) (hb : ∀ j : Fin m, shiftTwoEmb m j ≠ b)
    (hcov : ∀ r : Fin (2 + m), r = a ∨ r = b ∨ ∃ j : Fin m, shiftTwoEmb m j = r)
    (T : Finset (Fin m)) :
    (insert a (T.map (shiftTwoEmb m)))ᶜ = insert b (Tᶜ.map (shiftTwoEmb m)) := by
  ext r; rcases hcov r with rfl | rfl | ⟨j, rfl⟩
  · refine iff_of_false (fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self _ _)) ?_
    rw [Finset.mem_insert, Finset.mem_map]; rintro (h | ⟨j, _, hj⟩)
    · exact hab h
    · exact ha j hj
  · refine iff_of_true ?_ (Finset.mem_insert_self _ _)
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_map]; rintro (h | ⟨j, _, hj⟩)
    · exact hab.symm h
    · exact hb j hj
  · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, not_or]
    refine ⟨fun ⟨_, h⟩ ↦ Or.inr ⟨j, fun hj ↦ h ⟨j, hj, rfl⟩, rfl⟩,
      fun h ↦ ⟨ha j, ?_⟩⟩
    rintro ⟨k, hk, hkj⟩
    rcases h with h' | ⟨l, hl, hl'⟩
    · exact absurd h' (hb j)
    · exact hl (((shiftTwoEmb m).injective (hkj.trans hl'.symm)) ▸ hk)

private lemma fin_two_add_cases {m : ℕ} (r : Fin (2 + m)) :
    r = 0 ∨ r = 1 ∨ ∃ j : Fin m, shiftTwoEmb m j = r := by
  rcases r with ⟨rval, hrlt⟩; rcases rval with _ | _ | r'
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Fin.ext (by change 1 = 1 % (2 + m); exact (Nat.mod_eq_of_lt hrlt).symm)))
  · exact Or.inr (Or.inr ⟨⟨r', by omega⟩, rfl⟩)

private lemma compl_insert_zero_map_shiftTwo {m : ℕ} (T : Finset (Fin m)) :
    (insert (0 : Fin (2 + m)) (T.map (shiftTwoEmb m)))ᶜ =
      insert (1 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
  compl_insert_shiftTwo 0 1 (fin_zero_ne_one m) shiftTwoEmb_ne_zero shiftTwoEmb_ne_one
    fin_two_add_cases T

private lemma compl_insert_one_map_shiftTwo {m : ℕ} (T : Finset (Fin m)) :
    (insert (1 : Fin (2 + m)) (T.map (shiftTwoEmb m)))ᶜ =
      insert (0 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
  compl_insert_shiftTwo 1 0 (fin_zero_ne_one m).symm shiftTwoEmb_ne_one shiftTwoEmb_ne_zero
    (fun r ↦ by rcases fin_two_add_cases r with h | h | h <;> [exact Or.inr (Or.inl h);
      exact Or.inl h; exact Or.inr (Or.inr h)]) T

private lemma koszulPermSign_subsetShuffle_two_zero {m : ℕ} (d : Fin (2 + m) → ℤ)
    (T : Finset (Fin m)) :
    koszulPermSign (d ∘ finCongr (fin_card_add_sub (insert (0 : Fin (2 + m))
        (T.map (shiftTwoEmb m)))))
        (subsetShuffle (insert (0 : Fin (2 + m)) (T.map (shiftTwoEmb m)))) =
      ((∑ b ∈ T, d (shiftTwoEmb m b)) * d 1).negOnePow *
        koszulPermSign ((fun j ↦ d (shiftTwoEmb m j)) ∘ finCongr (fin_card_add_sub T))
          (subsetShuffle T) := by
  classical
  let S := insert (0 : Fin (2 + m)) (T.map (shiftTwoEmb m))
  have hSc : Sᶜ = insert (1 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
    compl_insert_zero_map_shiftTwo T
  have hnot0 : (0 : Fin (2 + m)) ∉ T.map (shiftTwoEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_zero a ha
  have hnot1 : (1 : Fin (2 + m)) ∉ Tᶜ.map (shiftTwoEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_one a ha
  rw [koszulPermSign_subsetShuffle, koszulPermSign_subsetShuffle]
  change (∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1) = _
  rw [Finset.prod_insert hnot0, hSc, Finset.prod_eq_one (fun t _ ↦
    ite_eq_right (Fin.not_lt_zero t)), one_mul, Finset.prod_map]
  simp_rw [Finset.prod_insert hnot1, Finset.prod_map]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have hpos : (∏ x ∈ T, if (1 : Fin (2 + m)) < shiftTwoEmb m x then
        (d (shiftTwoEmb m x) * d 1).negOnePow else 1) =
        ∏ x ∈ T, (d (shiftTwoEmb m x) * d 1).negOnePow :=
      Finset.prod_congr rfl fun s _ ↦
        ite_eq_left (Fin.lt_def.mpr (by
          change (1 : Fin (2 + m)).1 < s.1 + 2
          change 1 % (2 + m) < s.1 + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    rw [hpos, ← negOnePow_sum, Finset.sum_mul]
  · refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    simp [shiftTwoEmb_lt]

private lemma koszulPermSign_subsetShuffle_two_one {m : ℕ} (d : Fin (2 + m) → ℤ)
    (T : Finset (Fin m)) :
    koszulPermSign (d ∘ finCongr (fin_card_add_sub (insert (1 : Fin (2 + m))
        (T.map (shiftTwoEmb m)))))
        (subsetShuffle (insert (1 : Fin (2 + m)) (T.map (shiftTwoEmb m)))) =
      (d 1 * d 0).negOnePow * ((∑ b ∈ T, d (shiftTwoEmb m b)) * d 0).negOnePow *
        koszulPermSign ((fun j ↦ d (shiftTwoEmb m j)) ∘ finCongr (fin_card_add_sub T))
          (subsetShuffle T) := by
  classical
  let S := insert (1 : Fin (2 + m)) (T.map (shiftTwoEmb m))
  have hSc : Sᶜ = insert (0 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
    compl_insert_one_map_shiftTwo T
  have hnot1 : (1 : Fin (2 + m)) ∉ T.map (shiftTwoEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_one a ha
  have hnot0 : (0 : Fin (2 + m)) ∉ Tᶜ.map (shiftTwoEmb m) := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_zero a ha
  rw [koszulPermSign_subsetShuffle, koszulPermSign_subsetShuffle]
  change (∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1) = _
  rw [Finset.prod_insert hnot1, hSc, Finset.prod_insert hnot0,
    ite_eq_left (Fin.lt_def.mpr (by
      change 0 < 1 % (2 + m); rw [Nat.mod_eq_of_lt (by omega)]; omega)),
    Finset.prod_eq_one (fun t ht ↦ ite_eq_right fun h ↦ by
      rcases Finset.mem_map.mp ht with ⟨a, _, rfl⟩
      have h1 : (shiftTwoEmb m a).1 < (1 : Fin (2 + m)).1 := Fin.lt_def.mp h
      change a.1 + 2 < 1 % (2 + m) at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega), mul_one, Finset.prod_map]
  simp_rw [Finset.prod_insert hnot0, Finset.prod_map]
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1; congr 1
  · have hpos : (∏ x ∈ T, if (0 : Fin (2 + m)) < shiftTwoEmb m x then
        (d (shiftTwoEmb m x) * d 0).negOnePow else 1) =
        ∏ x ∈ T, (d (shiftTwoEmb m x) * d 0).negOnePow :=
      Finset.prod_congr rfl fun s _ ↦
        ite_eq_left
          (Fin.lt_def.mpr (by change (0 : Fin (2 + m)).1 < s.1 + 2; change 0 < s.1 + 2; omega))
    rw [hpos, ← negOnePow_sum, Finset.sum_mul]
  · refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    simp [shiftTwoEmb_lt]

private lemma orderEmb_map_emb {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α ↪ β} (hf : ∀ {a₁ a₂}, f a₁ < f a₂ ↔ a₁ < a₂)
    {k : ℕ} (T : Finset α) (hT : T.card = k) (hm : (T.map f).card = k) (j : Fin k) :
    (T.map f).orderEmbOfFin hm j = f (T.orderEmbOfFin hT j) :=
  (congrFun (Finset.orderEmbOfFin_unique hm
    (fun a ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T hT a, rfl⟩)
    (fun _ _ h ↦ hf.mpr ((T.orderEmbOfFin hT).strictMono h))) j).symm

private lemma orderEmb_insert_min_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α ↪ β} (hf : ∀ {a₁ a₂}, f a₁ < f a₂ ↔ a₁ < a₂) (b₀ : β) (hb₀ : ∀ a, b₀ < f a)
    {k : ℕ} (T : Finset α) (hT : T.card = k)
    (hm : (insert b₀ (T.map f)).card = k + 1) (j : Fin (k + 1)) :
    (insert b₀ (T.map f)).orderEmbOfFin hm j =
      Fin.cons (α := fun _ ↦ β) b₀ (fun i ↦ f (T.orderEmbOfFin hT i)) j := by
  subst hT
  have hu : Fin.cons (α := fun _ ↦ β) b₀ (fun i ↦ f (T.orderEmbOfFin rfl i)) =
      (insert b₀ (T.map f)).orderEmbOfFin hm := by
    refine Finset.orderEmbOfFin_unique hm ?_ fun a b hab ↦ ?_
    · exact Fin.cases (Finset.mem_insert_self _ _) fun i ↦
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T rfl i, rfl⟩)
    · cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' => cases a using Fin.cases with
        | zero => exact hb₀ _
        | succ a' => exact hf.mpr ((T.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hab))
  exact (congrFun hu j).symm

/-- Vanishing of `derivedJacobiSumMultilinear` when slot `0` lies in `L'[1]` and all other
slots lie in `V.a`. -/
theorem derivedJacobiSum_one_left [Invertible (2 : R)] {m : ℕ}
    (d : Fin (m + 1) → ℤ) (w : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (h0 : (w 0).2 = 0) (hrest : ∀ j : Fin m, (w j.succ).1 = 0) :
    derivedJacobiSumMultilinear V L' hΔL' (m + 1) d w = 0 := by
  classical
  rw [derivedJacobiSumMultilinear_apply]
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := M) (N := L × L)
    (fun i ↦
      ({ toFun := fun p ↦ (p.1.1, p.2.1)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : M i →ₗ[R] L × L))
    (fun _ a b h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    (derivedHomOp V L' hΔL') (derivedHomOp_zero V L' hΔL') d w ?_
  let F : Finset (Fin (m + 1)) → L × L := fun S ↦
    koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
      ((derivedHomOp V L' hΔL' (m + 1 - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (m + 1 - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1.1,
       (derivedHomOp V L' hΔL' (m + 1 - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (m + 1 - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).2.1)
  change ∑ S : Finset (Fin (m + 1)), F S = 0
  have hnot0 : ∀ T : Finset (Fin m), (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := fun T h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact Fin.succ_ne_zero a ha
  let dy : Fin m → ℤ := d ∘ Fin.succ
  let y : ∀ j : Fin m, ↥(ℒ (dy j) ⊓ V.a) := fun j ↦ (w j.succ).2
  have hins : ∀ T : Finset (Fin m),
      F (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))) =
        (0,
         (if T = ∅ then -V.proj (iterBracket bracket (bracket V.delta (w 0).1.1)
            fun j : Fin m ↦ (y j : L)) else 0) +
          koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
            V.proj (iterBracket bracket V.delta (Fin.cons
              (V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
                (y (T.orderEmbOfFin rfl b) : L)))
              fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L)))) := by
    intro T
    let S := insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))
    have hS_card : S.card = T.card + 1 := by simp [S, hnot0 T]
    have hSc : Sᶜ = Tᶜ.map (Fin.succEmb m) := by
      ext r; cases r using Fin.cases <;> simp [S, Fin.succ_ne_zero]
    have hSc_card : (Tᶜ.map (Fin.succEmb m)).card = m - T.card := by
      simp [fin_card_compl T]
    have hSc_sub : m + 1 - S.card + 1 = m - T.card + 1 := by omega
    have hordS : ∀ a : Fin S.card, S.orderEmbOfFin rfl a =
        Fin.cons (α := fun _ ↦ Fin (m + 1)) (0 : Fin (m + 1))
          (fun b : Fin T.card ↦ (T.orderEmbOfFin rfl b).succ)
          (finCongr hS_card a) := fun a ↦ by
      rw [orderEmb_eq_congr rfl rfl hS_card a,
        orderEmb_insert_min_map Fin.succ_lt_succ_iff 0 (fun _ ↦ Fin.succ_pos _) T rfl hS_card]
      rfl
    have hordSc : ∀ c : Fin (m + 1 - S.card), Sᶜ.orderEmbOfFin (fin_card_compl S) c =
        (Tᶜ.orderEmbOfFin (fin_card_compl T) (finCongr (by omega) c)).succ := fun c ↦ by
      rw [orderEmb_eq_congr hSc (fin_card_compl S) hSc_card c]
      exact orderEmb_map_emb Fin.succ_lt_succ_iff Tᶜ (fin_card_compl T) hSc_card _
    let d_in : Fin (T.card + 1) → ℤ :=
      Fin.cons (d 0) (fun b ↦ dy (T.orderEmbOfFin rfl b))
    let w_in : ∀ a : Fin (T.card + 1), M (d_in a) :=
      Fin.cons (w 0) (fun b ↦ w (T.orderEmbOfFin rfl b).succ)
    have hin_eq := derivedHomOp_cast V L' hΔL' hS_card
      (d₁ := fun b ↦ d (S.orderEmbOfFin rfl b)) (d₂ := d_in)
      (fun a ↦ by rw [hordS a]; cases (finCongr hS_card a) using Fin.cases <;> rfl)
      (z₁ := fun b ↦ w (S.orderEmbOfFin rfl b)) (z₂ := w_in)
      (fun a ↦ by
        have h := hordS a
        generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
      (fun a ↦ by
        have h := hordS a
        generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
    let inner := derivedHomOp V L' hΔL' (T.card + 1) d_in w_in
    let d_out : Fin (m - T.card + 1) → ℤ :=
      Fin.cons ((∑ b : Fin (T.card + 1), d_in b) + 1)
        fun c : Fin (m - T.card) ↦ dy (Tᶜ.orderEmbOfFin (fin_card_compl T) c)
    let w_out : ∀ c : Fin (m - T.card + 1), M (d_out c) :=
      Fin.cons inner fun c : Fin (m - T.card) ↦ w (Tᶜ.orderEmbOfFin (fin_card_compl T) c).succ
    have hsum_in : (∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1 =
        (∑ b : Fin (T.card + 1), d_in b) + 1 := by
      congr 1; rw [← (finCongr hS_card).sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h := hordS b
      generalize finCongr hS_card b = u at h
      rw [h]; cases u using Fin.cases <;> rfl
    have hout_eq := derivedHomOp_cast V L' hΔL' hSc_sub
      (d₁ := Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
        fun c ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (d₂ := d_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hsum_in
        | succ c => simp [d_out, hordSc c, dy])
      (z₁ := Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b)))
        fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (z₂ := w_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.1
        | succ c => exact congrArg (fun r ↦ (w r).1.1) (hordSc c))
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.2
        | succ c => exact congrArg (fun r ↦ (w r).2.1) (hordSc c))
    have hK : koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) =
        koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) :=
      koszulPermSign_subsetShuffle_insert_zero d T
    by_cases hT : T = ∅
    · subst hT
      have hTcard : (∅ : Finset (Fin m)).card + 1 = 1 := by simp
      have hcast0 : Fin.cast hTcard.symm 0 = (0 : Fin ((∅ : Finset (Fin m)).card + 1)) :=
        Fin.ext (by simp)
      have hinner1 : (inner.1 : L) = -bracket V.delta (w 0).1.1 := by
        have h := (derivedHomOp_of_card_one V L' hΔL' hTcard d_in w_in).1
        rw [hcast0] at h; exact h
      have hinner2 : (inner.2 : L) = V.proj (w 0).1.1 := by
        have h := (derivedHomOp_of_card_one V L' hΔL' hTcard d_in w_in).2
        rw [hcast0] at h
        change (inner.2 : L) = V.proj (bracket V.delta (w 0).2.1) + V.proj (w 0).1.1 at h
        rw [h, h0, ZeroMemClass.coe_zero, map_zero, map_zero, zero_add]
      have hout1 : (derivedHomOp V L' hΔL' (m - (∅ : Finset (Fin m)).card + 1) d_out w_out).1 =
          0 := by
        ext; rw [ZeroMemClass.coe_zero]
        rcases m with _ | _ | m'
        · have hm0 : (0 : ℕ) - (∅ : Finset (Fin 0)).card + 1 = 1 := by simp
          have hc0 : Fin.cast hm0.symm 0 = (0 : Fin (0 - (∅ : Finset (Fin 0)).card + 1)) :=
            Fin.ext (by simp)
          have h := (derivedHomOp_of_card_one V L' hΔL' hm0 d_out w_out).1
          rw [hc0] at h
          change ((derivedHomOp V L' hΔL' _ d_out w_out).1 : L) =
            -bracket V.delta (inner.1 : L) at h
          rw [h, hinner1, map_neg, neg_neg, V.bracket_delta_bracket_delta]
        · have hm1 : (1 : ℕ) - (∅ : Finset (Fin 1)).card + 1 = 2 := by simp
          let i0 : Fin (1 - (∅ : Finset (Fin 1)).card) := ⟨0, by simp⟩
          have hc1 : Fin.cast hm1.symm 1 = i0.succ := Fin.ext (by simp [i0])
          have h := (derivedHomOp_of_card_two V L' hΔL' hm1 d_out w_out).1
          rw [hc1] at h
          have hz1 : (w_out i0.succ).1.1 = 0 := congrArg Subtype.val (hrest _)
          rw [h, hz1, map_zero, smul_zero]
        · rw [derivedHomOp_ge_three_fst V L' hΔL' (by simp), ZeroMemClass.coe_zero]
      have hord : ∀ j : Fin m, (∅ : Finset (Fin m))ᶜ.orderEmbOfFin (by simp) j = j := fun j ↦
        (congrFun (Finset.orderEmbOfFin_unique (by simp : (∅ : Finset (Fin m))ᶜ.card = m)
          (fun _ ↦ Finset.mem_compl.mpr (by simp)) strictMono_id) j).symm
      have hout2 : ((derivedHomOp V L' hΔL' (m - (∅ : Finset (Fin m)).card + 1) d_out w_out).2 :
          L) =
          -V.proj (iterBracket bracket (bracket V.delta (w 0).1.1) fun j ↦ (y j : L)) +
            V.proj (iterBracket bracket V.delta (Fin.cons (V.proj (w 0).1.1) fun c ↦
              (y (((∅ : Finset (Fin m))ᶜ.orderEmbOfFin (fin_card_compl ∅)) c) : L))) := by
        rw [derivedHomOp_snd_apply]
        have hV : V.proj (iterBracket bracket V.delta fun r ↦ (w_out r).2.1) =
            V.proj (iterBracket bracket V.delta (Fin.cons (V.proj (w 0).1.1) fun c ↦
              (y (((∅ : Finset (Fin m))ᶜ.orderEmbOfFin (fin_card_compl ∅)) c) : L))) := by
          congr 2; funext r; cases r using Fin.cases with
          | zero => exact hinner2
          | succ c => rfl
        have hsum : ∑ r : Fin (m - (∅ : Finset (Fin m)).card + 1),
            (d_out r * ∑ s ∈ Finset.Iio r, d_out s).negOnePow •
              V.proj (iterBracket bracket (w_out r).1.1 fun j ↦
                (w_out (r.succAbove j)).2.1) =
            -V.proj (iterBracket bracket (bracket V.delta (w 0).1.1)
              fun j : Fin m ↦ (y j : L)) := by
          rw [Finset.sum_eq_single (0 : Fin _) (fun r _ hr ↦ by
            cases r using Fin.cases with
            | zero => exact absurd rfl hr
            | succ c =>
              have hc : (w_out c.succ).1.1 = 0 := congrArg Subtype.val (hrest _)
              rw [hc, iterBracket_zero_left, map_zero, smul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [Finset.eq_empty_of_forall_notMem fun s hs ↦ Fin.not_lt_zero s (Finset.mem_Iio.mp hs),
            Finset.sum_empty, mul_zero, Int.negOnePow_zero, one_smul]
          change V.proj (iterBracket bracket (inner.1 : L) _) = _
          rw [hinner1, iterBracket_neg_left, map_neg]
          congr 1
          refine congrArg V.proj
            (iterBracket_cast_fin (by simp) (bracket V.delta (w 0).1.1) fun j ↦ ?_)
          rw [Fin.succAbove_zero]; exact congrArg (fun r ↦ (y r : L)) (hord _)
        rw [hV, hsum, add_comm]
      have hK1 : koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin m))))
          (subsetShuffle (∅ : Finset (Fin m))) = 1 := by
        rw [koszulPermSign_subsetShuffle]; simp
      dsimp only [F]
      rw [hout_eq.1, hout_eq.2, hout1, ZeroMemClass.coe_zero, hout2, hK, hK1, one_smul]
      ext
      · simp
      · simp only [one_smul]
        refine congrArg (fun u ↦
          -V.proj (iterBracket bracket (bracket V.delta (w 0).1.1) fun j ↦ (y j : L)) +
            V.proj (iterBracket bracket V.delta (Fin.cons u fun c ↦
              (y (((∅ : Finset (Fin m))ᶜ.orderEmbOfFin (fin_card_compl ∅)) c) : L)))) ?_
        exact congrArg V.proj
          (iterBracket_zero_card (R := R) (bracket := bracket)
            Finset.card_empty (w 0).1.1 _).symm
    · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
      have hin12 := derivedHomOp_of_one_left_zero V L' hΔL' hTpos d_in w_in
        h0 (fun b ↦ hrest _)
      have hout := derivedHomOp_of_all_fst_zero V L' hΔL' (Nat.succ_pos _) d_out w_out
        (Fin.cases hin12.1 fun c ↦ hrest _)
      dsimp only [F]
      rw [hout_eq.1, hout_eq.2, hout.1, ZeroMemClass.coe_zero, hout.2, hK]
      ext
      · simp
      · simp only [Prod.smul_snd, ite_eq_right hT, zero_add, Units.smul_def]
        congr 3; funext r; cases r using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact hin12.2
        | succ c => rfl
  have hnot_in : ∀ T : Finset (Fin m),
      F (T.map (Fin.succEmb m)) =
        (0,
         if T = ∅ then 0 else
         koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
           -((d 0 + 1) * 1).negOnePow • V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
             (V.proj (iterBracket bracket V.delta fun b : Fin T.card ↦
               (y (T.orderEmbOfFin rfl b) : L)))
             fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L)))) := by
    intro T; by_cases hT : T = ∅
    · subst hT
      have h0' := derivedHomOp_of_card_zero V L' hΔL' (by simp :
          ((∅ : Finset (Fin m)).map (Fin.succEmb m)).card = 0)
        (fun b ↦ d (((∅ : Finset (Fin m)).map (Fin.succEmb m)).orderEmbOfFin rfl b))
        (fun b ↦ w (((∅ : Finset (Fin m)).map (Fin.succEmb m)).orderEmbOfFin rfl b))
      dsimp only [F]; rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0']; ext <;> simp
    · let S := T.map (Fin.succEmb m)
      have hS_card : S.card = T.card := Finset.card_map _
      have hTle : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
      have hSc : Sᶜ = insert (0 : Fin (m + 1)) (Tᶜ.map (Fin.succEmb m)) := by
        ext r; cases r using Fin.cases <;> simp [S, Fin.succ_ne_zero]
      have hSc_card : (insert (0 : Fin (m + 1)) (Tᶜ.map (Fin.succEmb m))).card =
          m - T.card + 1 := by simp [hnot0 Tᶜ, fin_card_compl T]
      have hSc_sub : m + 1 - S.card + 1 = m - T.card + 2 := by omega
      have hordS : ∀ a : Fin S.card, S.orderEmbOfFin rfl a =
          (T.orderEmbOfFin rfl (finCongr hS_card a)).succ := fun a ↦ by
        rw [orderEmb_eq_congr rfl rfl hS_card a]
        exact orderEmb_map_emb Fin.succ_lt_succ_iff T rfl hS_card _
      have hordSc : ∀ c : Fin (m + 1 - S.card), Sᶜ.orderEmbOfFin (fin_card_compl S) c =
          Fin.cons (α := fun _ ↦ Fin (m + 1)) (0 : Fin (m + 1))
            (fun b : Fin (m - T.card) ↦ (Tᶜ.orderEmbOfFin (fin_card_compl T) b).succ)
            (finCongr (by omega) c) := fun c ↦ by
        rw [orderEmb_eq_congr hSc (fin_card_compl S) hSc_card c,
          orderEmb_insert_min_map Fin.succ_lt_succ_iff 0 (fun _ ↦ Fin.succ_pos _)
            Tᶜ (fin_card_compl T) hSc_card]; rfl
      let d_in : Fin T.card → ℤ := fun b ↦ dy (T.orderEmbOfFin rfl b)
      let w_in : ∀ b : Fin T.card, M (d_in b) := fun b ↦ w (T.orderEmbOfFin rfl b).succ
      have hin_eq := derivedHomOp_cast V L' hΔL' hS_card
        (d₁ := fun b ↦ d (S.orderEmbOfFin rfl b)) (d₂ := d_in)
        (fun a ↦ by simp [hordS a, d_in, dy])
        (z₁ := fun b ↦ w (S.orderEmbOfFin rfl b)) (z₂ := w_in)
        (fun a ↦ congrArg (fun r ↦ (w r).1.1) (hordS a))
        (fun a ↦ congrArg (fun r ↦ (w r).2.1) (hordS a))
      have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
      have hin12 := derivedHomOp_of_all_fst_zero V L' hΔL' hTpos d_in w_in fun b ↦ hrest _
      let inner := derivedHomOp V L' hΔL' T.card d_in w_in
      let d_out : Fin (m - T.card + 2) → ℤ :=
        Fin.cons ((∑ b : Fin T.card, d_in b) + 1)
          (Fin.cons (d 0) fun c : Fin (m - T.card) ↦ dy (Tᶜ.orderEmbOfFin (fin_card_compl T) c))
      let w_out : ∀ c : Fin (m - T.card + 2), M (d_out c) :=
        Fin.cons inner (Fin.cons (w 0) fun c : Fin (m - T.card) ↦
          w (Tᶜ.orderEmbOfFin (fin_card_compl T) c).succ)
      have hsum_in : (∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1 =
          (∑ b : Fin T.card, d_in b) + 1 := by
        congr 1; rw [← (finCongr hS_card).sum_comp]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [hordS b, d_in, dy]
      have hout_eq := derivedHomOp_cast V L' hΔL' hSc_sub
        (d₁ := Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
          fun c ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (d₂ := d_out)
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hsum_in
          | succ c =>
            have h := hordSc c
            change d (Sᶜ.orderEmbOfFin (fin_card_compl S) c) =
              d_out (finCongr (by omega : m + 1 - S.card = m - T.card + 1) c).succ
            generalize finCongr (by omega : m + 1 - S.card = m - T.card + 1) c = b at h ⊢
            rw [h]; cases b using Fin.cases <;> rfl)
        (z₁ := Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
            (fun b ↦ w (S.orderEmbOfFin rfl b)))
          fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (z₂ := w_out)
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hin_eq.1
          | succ c =>
            have h := hordSc c
            change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).1.1 =
              (w_out (finCongr (by omega : m + 1 - S.card = m - T.card + 1) c).succ).1.1
            generalize finCongr (by omega : m + 1 - S.card = m - T.card + 1) c = b at h ⊢
            cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hin_eq.2
          | succ c =>
            have h := hordSc c
            change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).2.1 =
              (w_out (finCongr (by omega : m + 1 - S.card = m - T.card + 1) c).succ).2.1
            generalize finCongr (by omega : m + 1 - S.card = m - T.card + 1) c = b at h ⊢
            cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
      have h1eq : (1 : Fin (m - T.card + 2)) = (0 : Fin (m - T.card + 1)).succ :=
        fin_one_eq_succ_zero (m - T.card)
      have hw1 : (w_out 1).2 = 0 := by
        ext; exact (congrArg (fun r ↦ (w_out r).2.1) h1eq).trans (congrArg Subtype.val h0)
      have hout := derivedHomOp_of_one_left_one V L' hΔL' d_out w_out hw1 hin12.1 (fun j ↦ hrest _)
      have hK := koszulPermSign_subsetShuffle_map_succ d T
      dsimp only [F]
      rw [hout_eq.1, hout_eq.2, hout.1, ZeroMemClass.coe_zero, hout.2, hK, ite_eq_right hT]
      ext
      · simp
      · simp only [Prod.smul_snd, smul_smul]
        have hdeg1 : d_out 1 = d 0 := by rw [h1eq]; rfl
        have hdeg0 : d_out 0 = (∑ b : Fin T.card, d_in b) + 1 := rfl
        have hsum_T : ∑ b : Fin T.card, d_in b = ∑ b ∈ T, d b.succ := by
          simpa [d_in, dy] using sum_orderEmbOfFin T rfl (d ∘ Fin.succ)
        have hsgn : ((∑ b ∈ T, d b.succ) * d 0).negOnePow *
            koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
            (d_out 1 * d_out 0).negOnePow =
            koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
            -((d 0 + 1) * 1).negOnePow := by
          rw [hdeg1, hdeg0, hsum_T,
            show ((∑ b ∈ T, d b.succ) * d 0).negOnePow *
                koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
                (d 0 * (∑ b ∈ T, d b.succ + 1)).negOnePow =
              koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
                (((∑ b ∈ T, d b.succ) * d 0).negOnePow *
                  (d 0 * (∑ b ∈ T, d b.succ + 1)).negOnePow) from by ac_rfl,
            ← Int.negOnePow_add, mul_one, ← neg_one_mul ((d 0 + 1).negOnePow), ← Int.negOnePow_one,
            ← Int.negOnePow_add]
          congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨(∑ b ∈ T, d b.succ) * d 0 - 1, by ring⟩
        rw [hsgn, show (w_out 1).1.1 = (w 0).1.1 from by rw [h1eq]; rfl]
        congr 3; funext r; cases r using Fin.cases with
        | zero => exact hin12.2
        | succ c => rfl
  rw [sum_finset_succ_zero_derived F]
  simp_rw [hins, hnot_in]
  ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hp := proj_iterBracket_bracket V V.delta_mem_one (w 0).1.2.2 dy y
    have h0_vanish : koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin m))))
          (subsetShuffle (∅ : Finset (Fin m))) •
        -((d 0 + 1) * 1).negOnePow • V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
          (V.proj (iterBracket bracket V.delta fun b : Fin (∅ : Finset (Fin m)).card ↦
            (y ((∅ : Finset (Fin m)).orderEmbOfFin rfl b) : L)))
          fun c ↦ (y ((∅ : Finset (Fin m))ᶜ.orderEmbOfFin (fin_card_compl ∅) c) : L))) = 0 := by
      have hid : iterBracket bracket V.delta (fun b : Fin (∅ : Finset (Fin m)).card ↦
          (y ((∅ : Finset (Fin m)).orderEmbOfFin rfl b) : L)) = V.delta :=
        iterBracket_zero_card Finset.card_empty V.delta _
      rw [hid, V.proj_delta, iterBracket_eq_zero_of_zero _ _ 0 rfl,
        map_zero, smul_zero, smul_zero]
    have hsplit : (∑ T : Finset (Fin m), if T = ∅ then (0 : L) else
        (koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
          -((d 0 + 1) * 1).negOnePow • V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
            (V.proj (iterBracket bracket V.delta fun b : Fin T.card ↦
              (y (T.orderEmbOfFin rfl b) : L)))
            fun c ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))))) =
        ∑ T : Finset (Fin m),
          koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
            -((d 0 + 1) * 1).negOnePow • V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
              (V.proj (iterBracket bracket V.delta fun b : Fin T.card ↦
                (y (T.orderEmbOfFin rfl b) : L)))
              fun c ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m))),
        h0_vanish, zero_add, ite_eq_left rfl, zero_add]
      exact Finset.sum_congr rfl fun T hT ↦ (ite_eq_right (Finset.mem_erase.mp hT).1).symm
    rw [hsplit, add_assoc, ← Finset.sum_add_distrib]
    have hp' : ∑ T : Finset (Fin m),
        (koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
          V.proj (iterBracket bracket V.delta (Fin.cons
            (V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
              (y (T.orderEmbOfFin rfl b) : L)))
            fun c ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))) +
        koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
          -((d 0 + 1) * 1).negOnePow • V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
            (V.proj (iterBracket bracket V.delta fun b : Fin T.card ↦
              (y (T.orderEmbOfFin rfl b) : L)))
            fun c ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L)))) =
        V.proj (iterBracket bracket (bracket V.delta (w 0).1.1) fun j ↦ (y j : L)) := by
      rw [hp]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← smul_add, Units.neg_smul]; congr 1; exact add_comm _ _
    rw [hp', neg_add_cancel]

/-- Vanishing of `derivedJacobiSumMultilinear` when slots `0, 1` lie in `L'[1]` and all
remaining slots lie in `V.a`. -/
theorem derivedJacobiSum_two_left {m : ℕ}
    (d : Fin (2 + m) → ℤ) (w : ∀ r, ↥(L' ⊓ ℒ (d r + 1)) × ↥(ℒ (d r) ⊓ V.a))
    (h0 : (w 0).2 = 0) (h1 : (w 1).2 = 0)
    (hrest : ∀ j : Fin m, (w ⟨j.1 + 2, by omega⟩).1 = 0) :
    derivedJacobiSumMultilinear V L' hΔL' (2 + m) d w = 0 := by
  classical
  rw [derivedJacobiSumMultilinear_apply]
  have hrest' : ∀ j : Fin m, (w (shiftTwoEmb m j)).1 = 0 := fun j ↦ hrest j
  clear hrest; rename' hrest' => hrest
  let M : ℤ → Type v := fun i ↦ ↥(L' ⊓ ℒ (i + 1)) × ↥(ℒ i ⊓ V.a)
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := M) (N := L × L)
    (fun i ↦
      ({ toFun := fun p ↦ (p.1.1, p.2.1)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : M i →ₗ[R] L × L))
    (fun _ a b h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    (derivedHomOp V L' hΔL') (derivedHomOp_zero V L' hΔL') d w ?_
  let F : Finset (Fin (2 + m)) → L × L := fun S ↦
    koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
      ((derivedHomOp V L' hΔL' (2 + m - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (2 + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).1.1,
       (derivedHomOp V L' hΔL' (2 + m - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (2 + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ w (S.orderEmbOfFin rfl b)))
            fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))).2.1)
  change ∑ S : Finset (Fin (2 + m)), F S = 0
  have hnot0 : ∀ T : Finset (Fin m), (0 : Fin (2 + m)) ∉ T.map (shiftTwoEmb m) := fun T h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_zero a ha
  have hnot1 : ∀ T : Finset (Fin m), (1 : Fin (2 + m)) ∉ T.map (shiftTwoEmb m) := fun T h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact shiftTwoEmb_ne_one a ha
  let dy : Fin m → ℤ := fun j ↦ d (shiftTwoEmb m j)
  let y : ∀ j : Fin m, ↥(ℒ (dy j) ⊓ V.a) := fun j ↦ (w (shiftTwoEmb m j)).2
  have hboth : ∀ T : Finset (Fin m),
      F (insert 0 (insert 1 (T.map (shiftTwoEmb m)))) =
        if T = ∅ then
          ((if m = 0 then -(d 0 + 1).negOnePow • bracket V.delta (bracket (w 0).1.1 (w 1).1.1)
            else 0),
           (d 0 + 1).negOnePow • V.proj (iterBracket bracket (bracket (w 0).1.1 (w 1).1.1)
             fun j ↦ (y j : L)))
        else 0 := by
    intro T
    by_cases hT : T = ∅
    · subst hT
      have hS_eq : insert (0 : Fin (2 + m)) (insert 1 ((∅ : Finset (Fin m)).map (shiftTwoEmb m))) =
          {0, 1} := by simp
      let S : Finset (Fin (2 + m)) := {0, 1}
      have h0lt1 : (0 : Fin (2 + m)) < 1 := Fin.lt_def.mpr (by
        change (0 : ℕ) < 1 % (2 + m); rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hS_card : S.card = 2 := Finset.card_pair (fin_zero_ne_one m)
      have hSc : Sᶜ = Finset.univ.map (shiftTwoEmb m) := by
        ext ⟨rval, hrlt⟩; rcases rval with _ | _ | r'
        · refine iff_of_false (fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self _ _)) ?_
          rw [Finset.mem_map]; rintro ⟨a, _, ha⟩; exact shiftTwoEmb_ne_zero a ha
        · have h1eq : (⟨1, hrlt⟩ : Fin (2 + m)) = 1 :=
            Fin.ext (by change (1 : ℕ) = 1 % (2 + m); rw [Nat.mod_eq_of_lt hrlt])
          rw [h1eq]
          refine iff_of_false (fun h ↦ Finset.mem_compl.mp h
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
          rw [Finset.mem_map]; rintro ⟨a, _, ha⟩; exact shiftTwoEmb_ne_one a ha
        · have heq : (⟨r' + 2, hrlt⟩ : Fin (2 + m)) = shiftTwoEmb m ⟨r', by omega⟩ := rfl
          rw [heq, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
          refine ⟨fun _ ↦ ⟨⟨r', by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          rintro ⟨_, _, _⟩ (h | h)
          · exact shiftTwoEmb_ne_zero _ h
          · exact shiftTwoEmb_ne_one _ h
      have hSc_card : (Finset.univ.map (shiftTwoEmb m)).card = m := by simp
      have hSc_sub : 2 + m - S.card + 1 = m + 1 := by omega
      have hordS : ⇑(S.orderEmbOfFin hS_card) = (![0, 1] : Fin 2 → Fin (2 + m)) :=
        (Finset.orderEmbOfFin_unique hS_card
          (fun i ↦ by fin_cases i <;> simp [S])
          (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def])).symm
      have hordS0 : S.orderEmbOfFin hS_card 0 = 0 := congrFun hordS 0
      have hordS1 : S.orderEmbOfFin hS_card 1 = 1 := congrFun hordS 1
      have hordSc : ∀ c : Fin (2 + m - S.card), Sᶜ.orderEmbOfFin (fin_card_compl S) c =
          shiftTwoEmb m (finCongr (by omega) c) := fun c ↦ by
        rw [orderEmb_eq_congr hSc (fin_card_compl S) hSc_card c,
          orderEmb_map_emb shiftTwoEmb_lt Finset.univ (Fintype.card_fin m) hSc_card _]
        congr 1; exact (congrFun (Finset.orderEmbOfFin_unique (Fintype.card_fin m)
          (fun _ ↦ Finset.mem_univ _) strictMono_id) _).symm
      let d_in : Fin 2 → ℤ := Fin.cons (d 0) (fun _ ↦ d 1)
      let w_in : ∀ a : Fin 2, M (d_in a) :=
        Fin.cases (motive := fun x ↦ M (d_in x)) (w 0) (fun _ ↦ w 1)
      have h1fin : (1 : Fin 2) = (0 : Fin 1).succ := by decide
      have hin_eq := derivedHomOp_cast V L' hΔL' hS_card
        (d₁ := fun b ↦ d (S.orderEmbOfFin rfl b)) (d₂ := d_in)
        (fun a ↦ by
          rw [orderEmb_eq_congr rfl rfl hS_card a]
          cases finCongr hS_card a using Fin.cases with
          | zero => exact congrArg d hordS0
          | succ b' =>
            have hb : b' = 0 := Fin.ext (by omega)
            subst hb; exact congrArg d hordS1)
        (z₁ := fun b ↦ w (S.orderEmbOfFin rfl b)) (z₂ := w_in)
        (fun a ↦ by
          rw [orderEmb_eq_congr rfl rfl hS_card a]
          cases finCongr hS_card a using Fin.cases with
          | zero => exact congrArg (fun r ↦ (w r).1.1) hordS0
          | succ b' =>
            have hb : b' = 0 := Fin.ext (by omega)
            subst hb; exact congrArg (fun r ↦ (w r).1.1) hordS1)
        (fun a ↦ by
          rw [orderEmb_eq_congr rfl rfl hS_card a]
          cases finCongr hS_card a using Fin.cases with
          | zero => exact congrArg (fun r ↦ (w r).2.1) hordS0
          | succ b' =>
            have hb : b' = 0 := Fin.ext (by omega)
            subst hb; exact congrArg (fun r ↦ (w r).2.1) hordS1)
      let inner := derivedHomOp V L' hΔL' 2 d_in w_in
      have hinner1 : (inner.1 : L) = (d 0 + 1).negOnePow • bracket (w 0).1.1 (w 1).1.1 := by
        dsimp [inner]; rw [(derivedHomOp_two_apply V L' hΔL' d_in w_in).1, h1fin]; rfl
      have hinner2 : inner.2 = 0 :=
        derivedHomOp_snd_eq_zero_of_two_snd_zero V L' hΔL' (by omega) d_in w_in
          (r₁ := 0) (r₂ := 1) Fin.zero_ne_one h0 (by rw [h1fin]; exact h1)
      let d_out : Fin (m + 1) → ℤ := Fin.cons ((∑ r, d_in r) + 1) dy
      let w_out : ∀ c : Fin (m + 1), M (d_out c) := Fin.cons inner fun j ↦ w (shiftTwoEmb m j)
      have hsum_in : (∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1 = (∑ r, d_in r) + 1 := by
        congr 1
        rw [← Equiv.sum_comp (finCongr hS_card).symm (fun b ↦ d (S.orderEmbOfFin rfl b)),
          Fin.sum_univ_two, Fin.sum_univ_two]
        have ha0 := orderEmb_eq_congr rfl rfl hS_card ((finCongr hS_card).symm 0)
        have ha1 := orderEmb_eq_congr rfl rfl hS_card ((finCongr hS_card).symm 1)
        simp only [Equiv.apply_symm_apply, hordS0, hordS1] at ha0 ha1
        rw [ha0, ha1, h1fin]; rfl
      have hout_eq := derivedHomOp_cast V L' hΔL' hSc_sub
        (d₁ := Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
          fun c ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (d₂ := d_out)
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hsum_in
          | succ c => simp [d_out, hordSc c, dy])
        (z₁ := Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
            (fun b ↦ w (S.orderEmbOfFin rfl b)))
          fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (z₂ := w_out)
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hin_eq.1
          | succ c => exact congrArg (fun r ↦ (w r).1.1) (hordSc c))
        (fun a ↦ by
          cases a using Fin.cases with
          | zero => exact hin_eq.2
          | succ c => exact congrArg (fun r ↦ (w r).2.1) (hordSc c))
      have hK : koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) = 1 := by
        rw [koszulPermSign_subsetShuffle]; refine Finset.prod_eq_one fun s hs ↦
          Finset.prod_eq_one fun t ht ↦ ite_eq_right_iff.mpr fun hlt ↦ ?_
        have ht' : ¬ t ∈ S := Finset.mem_compl.mp ht
        have hs' : s = 0 ∨ s = 1 := by simpa [S] using hs
        have hlt1 : t.1 < 2 := by
          rcases hs' with rfl | rfl
          · exact absurd hlt (Fin.not_lt_zero _)
          · have h1 : t.1 < (1 : Fin (2 + m)).1 := Fin.lt_def.mp hlt
            change t.1 < 1 % (2 + m) at h1
            have : 1 % (2 + m) ≤ 1 := Nat.mod_le 1 (2 + m); omega
        rcases t with ⟨tval, _⟩; rcases tval with _ | _ | _
        · exact absurd (Finset.mem_insert_self _ _) ht'
        · have h1eq : (⟨1, by omega⟩ : Fin (2 + m)) = 1 :=
            Fin.ext (by change (1 : ℕ) = 1 % (2 + m); rw [Nat.mod_eq_of_lt (by omega)])
          exact absurd (h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ht'
        · simp only at hlt1; omega
      have hsm : ∀ (c : ℤˣ) (x : L), c • x = ((c : ℤ) : R) • x := fun c x ↦ by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      dsimp only [F]; rw [hS_eq]
      change koszulPermSign _ (subsetShuffle S) • _ = _
      rw [hK, one_smul, hout_eq.1, hout_eq.2, ite_eq_left rfl]
      ext <;> dsimp only
      · rcases m with _ | _ | m'
        · rw [ite_eq_left rfl, (derivedHomOp_one_apply V L' hΔL' d_out w_out).1]
          change -bracket V.delta (inner.1 : L) = _
          rw [hinner1, hsm, map_smul, ← hsm, ← Units.neg_smul]
        · rw [ite_eq_right (by omega), (derivedHomOp_two_apply V L' hΔL' d_out w_out).1]
          have hz1 : (w_out 1).1.1 = 0 := congrArg Subtype.val (hrest 0)
          rw [hz1, map_zero, smul_zero]
        · rw [ite_eq_right (by omega), derivedHomOp_ge_three_fst _ _ _ (by omega)]; rfl
      · rcases m with _ | m'
        · rw [(derivedHomOp_one_apply V L' hΔL' d_out w_out).2]
          change V.proj (bracket V.delta (inner.2 : L)) + V.proj (inner.1 : L) = _
          rw [hinner2, ZeroMemClass.coe_zero, map_zero, map_zero, zero_add, hinner1, hsm,
            map_smul, ← hsm, iterBracket_zero]
        · have h12 := derivedHomOp_of_one_left_zero V L' hΔL' (Nat.succ_pos m') d_out w_out
            hinner2 hrest
          rw [h12.2]
          change V.proj (iterBracket bracket (inner.1 : L) fun j ↦ (y j : L)) = _
          rw [hinner1, hsm, iterBracket_smul_left, map_smul, ← hsm]
    · let S := insert (0 : Fin (2 + m)) (insert 1 (T.map (shiftTwoEmb m)))
      have hS_card : 3 ≤ S.card := by
        have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
        have hmem1 : (1 : Fin (2 + m)) ∉ T.map (shiftTwoEmb m) := hnot1 T
        have hmem0 : (0 : Fin (2 + m)) ∉ insert 1 (T.map (shiftTwoEmb m)) := fun h ↦ by
          rcases Finset.mem_insert.mp h with h' | h'
          · exact absurd h' (fin_zero_ne_one m)
          · exact hnot0 T h'
        rw [Finset.card_insert_of_notMem hmem0, Finset.card_insert_of_notMem hmem1,
          Finset.card_map]; omega
      have h0mem : (0 : Fin (2 + m)) ∈ S := Finset.mem_insert_self _ _
      have h1mem : (1 : Fin (2 + m)) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      let r₀ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨0, h0mem⟩
      let r₁ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨1, h1mem⟩
      have hr0_val : S.orderEmbOfFin rfl r₀ = 0 :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨0, h0mem⟩)
      have hr1_val : S.orderEmbOfFin rfl r₁ = 1 :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨1, h1mem⟩)
      have hr01 : r₀ ≠ r₁ := fun h ↦
        fin_zero_ne_one m (hr0_val.symm.trans ((congrArg (S.orderEmbOfFin rfl) h).trans hr1_val))
      have hin0 : derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b)) = 0 :=
        derivedHomOp_eq_zero_of_ge_three_of_two_snd_zero V L' hΔL' hS_card _ _ hr01
          (Subtype.ext ((congrArg (fun r ↦ (w r).2.1) hr0_val).trans (congrArg Subtype.val h0)))
          (Subtype.ext ((congrArg (fun r ↦ (w r).2.1) hr1_val).trans (congrArg Subtype.val h1)))
      dsimp only [F]
      rw [ite_eq_right hT, MultilinearMap.map_coord_zero _ (0 : Fin _) hin0]; simp
  have hzero_left : ∀ T : Finset (Fin m),
      F (insert 0 (T.map (shiftTwoEmb m))) =
        ((if T = ∅ ∧ m = 0 then (d 0 + 1).negOnePow • bracket (bracket V.delta (w 0).1.1) (w 1).1.1
          else 0),
         koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
           ((d 1 * (d 0 + 1)).negOnePow •
             V.proj (iterBracket bracket (w 1).1.1 (Fin.cons
               (V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
                 (y (T.orderEmbOfFin rfl b) : L)))
               fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))))) := by
    intro T
    let S := insert (0 : Fin (2 + m)) (T.map (shiftTwoEmb m))
    have hS_card : S.card = T.card + 1 := by simp [S, hnot0 T]
    have hTle : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    have hSc : Sᶜ = insert (1 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
      compl_insert_zero_map_shiftTwo T
    have hSc_card : (insert (1 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m))).card = m - T.card + 1 := by
      simp [hnot1 Tᶜ, fin_card_compl T]
    have hSc_sub : 2 + m - S.card + 1 = m - T.card + 2 := by omega
    have hordS : ∀ a : Fin S.card, S.orderEmbOfFin rfl a =
        Fin.cons (α := fun _ ↦ Fin (2 + m)) (0 : Fin (2 + m))
          (fun b : Fin T.card ↦ shiftTwoEmb m (T.orderEmbOfFin rfl b)) (finCongr hS_card a) :=
      fun a ↦ by
        rw [orderEmb_eq_congr rfl rfl hS_card a,
          orderEmb_insert_min_map shiftTwoEmb_lt 0 (fun b ↦ Fin.lt_def.mpr (by
            change (0 : Fin (2 + m)).1 < b.1 + 2; simp only [Fin.val_zero]; omega)) T rfl hS_card]
    have hordSc : ∀ c : Fin (2 + m - S.card), Sᶜ.orderEmbOfFin (fin_card_compl S) c =
        Fin.cons (α := fun _ ↦ Fin (2 + m)) (1 : Fin (2 + m))
          (fun b : Fin (m - T.card) ↦ shiftTwoEmb m (Tᶜ.orderEmbOfFin (fin_card_compl T) b))
          (finCongr (by omega) c) := fun c ↦ by
        rw [orderEmb_eq_congr hSc (fin_card_compl S) hSc_card c,
          orderEmb_insert_min_map shiftTwoEmb_lt 1 (fun b ↦ Fin.lt_def.mpr (by
            change 1 % (2 + m) < b.1 + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega))
            Tᶜ (fin_card_compl T) hSc_card]
    let d_in : Fin (T.card + 1) → ℤ := Fin.cons (d 0) (fun b ↦ dy (T.orderEmbOfFin rfl b))
    let w_in : ∀ a : Fin (T.card + 1), M (d_in a) :=
      Fin.cons (w 0) (fun b ↦ w (shiftTwoEmb m (T.orderEmbOfFin rfl b)))
    have hin_eq := derivedHomOp_cast V L' hΔL' hS_card
      (d₁ := fun b ↦ d (S.orderEmbOfFin rfl b)) (d₂ := d_in)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        rw [h]; cases b using Fin.cases <;> rfl)
      (z₁ := fun b ↦ w (S.orderEmbOfFin rfl b)) (z₂ := w_in)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
    let inner := derivedHomOp V L' hΔL' (T.card + 1) d_in w_in
    let d_out : Fin (m - T.card + 2) → ℤ :=
      Fin.cons ((∑ b : Fin (T.card + 1), d_in b) + 1)
        (Fin.cons (d 1) fun c : Fin (m - T.card) ↦ dy (Tᶜ.orderEmbOfFin (fin_card_compl T) c))
    let w_out : ∀ c : Fin (m - T.card + 2), M (d_out c) :=
      Fin.cons inner (Fin.cons (w 1) fun c : Fin (m - T.card) ↦
        w (shiftTwoEmb m (Tᶜ.orderEmbOfFin (fin_card_compl T) c)))
    have hsum_in : (∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1 =
        (∑ b : Fin (T.card + 1), d_in b) + 1 := by
      congr 1; rw [← (finCongr hS_card).sum_comp]
      exact Finset.sum_congr rfl fun b _ ↦ by
        have h := hordS b; generalize finCongr hS_card b = u at h
        rw [h]; cases u using Fin.cases <;> rfl
    have hout_eq := derivedHomOp_cast V L' hΔL' hSc_sub
      (d₁ := Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
        fun c ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (d₂ := d_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hsum_in
        | succ c =>
          have h := hordSc c
          change d (Sᶜ.orderEmbOfFin (fin_card_compl S) c) =
            d_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          rw [h]; cases b using Fin.cases <;> rfl)
      (z₁ := Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b)))
        fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (z₂ := w_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.1
        | succ c =>
          have h := hordSc c
          change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).1.1 =
            (w_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ).1.1
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.2
        | succ c =>
          have h := hordSc c
          change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).2.1 =
            (w_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ).2.1
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
    have hinner2 : (inner.2 : L) =
        V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
          (y (T.orderEmbOfFin rfl b) : L)) := by
      by_cases hT : T = ∅
      · subst hT
        have hcard1 : (∅ : Finset (Fin m)).card + 1 = 1 := by simp
        have hc0 : Fin.cast hcard1.symm 0 = (0 : Fin ((∅ : Finset (Fin m)).card + 1)) :=
          Fin.ext (by simp)
        have h := (derivedHomOp_of_card_one V L' hΔL' hcard1 d_in w_in).2
        rw [hc0] at h
        change (inner.2 : L) = V.proj (bracket V.delta (w 0).2.1) + V.proj (w 0).1.1 at h
        rw [h, h0, ZeroMemClass.coe_zero, map_zero, map_zero, zero_add]
        exact congrArg V.proj (iterBracket_zero_card Finset.card_empty (w 0).1.1 _).symm
      · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
        exact (derivedHomOp_of_one_left_zero V L' hΔL' hTpos d_in w_in h0 (fun b ↦ hrest _)).2
    have hout1 : ((derivedHomOp V L' hΔL' (m - T.card + 2) d_out w_out).1 : L) =
        if T = ∅ ∧ m = 0 then (d 0 + 1).negOnePow • bracket (bracket V.delta (w 0).1.1) (w 1).1.1
        else 0 := by
      by_cases hTm : T = ∅ ∧ m = 0
      · rcases hTm with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have hcard2 : (0 : ℕ) - (∅ : Finset (Fin 0)).card + 2 = 2 := by simp
        have hc0 : Fin.cast hcard2.symm 0 = (0 : Fin (0 - (∅ : Finset (Fin 0)).card + 2)) :=
          Fin.ext (by simp)
        have hc1 : Fin.cast hcard2.symm 1 =
            (0 : Fin (0 - (∅ : Finset (Fin 0)).card + 1)).succ := Fin.ext (by simp)
        have h := (derivedHomOp_of_card_two V L' hΔL' hcard2 d_out w_out).1
        rw [hc0, hc1] at h
        have hcard1 : (∅ : Finset (Fin 0)).card + 1 = 1 := by simp
        have hc0' : Fin.cast hcard1.symm 0 = (0 : Fin ((∅ : Finset (Fin 0)).card + 1)) :=
          Fin.ext (by simp)
        have hin1 : (inner.1 : L) = -bracket V.delta (w 0).1.1 := by
          have hi := (derivedHomOp_of_card_one V L' hΔL' hcard1 d_in w_in).1
          rw [hc0'] at hi; exact hi
        have hd0 : d_out 0 = d 0 + 1 := by
          have : IsEmpty (Fin (∅ : Finset (Fin 0)).card) :=
            ⟨fun i ↦ by have := i.isLt; simp at this⟩
          change (∑ b : Fin ((∅ : Finset (Fin 0)).card + 1), d_in b) + 1 = d 0 + 1
          rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rfl
        change ((derivedHomOp V L' hΔL' _ d_out w_out).1 : L) =
          (d_out 0 + 1).negOnePow • bracket (inner.1 : L) (w 1).1.1 at h
        rw [h, hin1, hd0, map_neg, LinearMap.neg_apply, smul_neg, ← Units.neg_smul,
          ← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add]
        congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨1, by ring⟩
      · rw [ite_eq_right hTm]
        by_cases hT : T = ∅
        · have hm0 : m ≠ 0 := fun hm' ↦ hTm ⟨hT, hm'⟩
          subst hT
          rw [derivedHomOp_ge_three_fst V L' hΔL' (by simp; omega), ZeroMemClass.coe_zero]
        · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
          have hin1 : inner.1 = 0 :=
            (derivedHomOp_of_one_left_zero V L' hΔL' hTpos d_in w_in h0 (fun b ↦ hrest _)).1
          have h1eq : (1 : Fin (m - T.card + 2)) = (0 : Fin (m - T.card + 1)).succ :=
            fin_one_eq_succ_zero (m - T.card)
          have hw1 : (w_out 1).2 = 0 := by
            ext; exact (congrArg (fun r ↦ (w_out r).2.1) h1eq).trans (congrArg Subtype.val h1)
          exact congrArg Subtype.val
            (derivedHomOp_of_one_left_one V L' hΔL' d_out w_out hw1 hin1 (fun j ↦ hrest _)).1
    have hout2 : ((derivedHomOp V L' hΔL' (m - T.card + 2) d_out w_out).2 : L) =
        (d 1 * ((∑ b : Fin (T.card + 1), d_in b) + 1)).negOnePow •
          V.proj (iterBracket bracket (w 1).1.1 (Fin.cons
            (V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
              (y (T.orderEmbOfFin rfl b) : L)))
            fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))) := by
      have h1eq : (1 : Fin (m - T.card + 2)) = (0 : Fin (m - T.card + 1)).succ :=
        fin_one_eq_succ_zero (m - T.card)
      rw [derivedHomOp_snd_apply]
      have hd : iterBracket bracket V.delta (fun r ↦ (w_out r).2.1) = 0 :=
        iterBracket_eq_zero_of_zero V.delta _ 1
          ((congrArg (fun r ↦ (w_out r).2.1) h1eq).trans (congrArg Subtype.val h1))
      rw [hd, map_zero, zero_add]
      rw [Finset.sum_eq_single (0 : Fin (m - T.card + 1)).succ (fun r _ hr ↦ by
        cases r using Fin.cases with
        | zero =>
          have h0_zero : (w_out ((0 : Fin (m - T.card + 2)).succAbove 0)).2.1 = 0 := by
            change (w_out (0 : Fin (m - T.card + 1)).succ).2.1 = 0; exact congrArg Subtype.val h1
          rw [iterBracket_eq_zero_of_zero _ _ 0 h0_zero, map_zero, smul_zero]
        | succ r' => cases r' using Fin.cases with
          | zero => exact absurd rfl hr
          | succ j =>
            have hj1 : (w_out j.succ.succ).1.1 = 0 := congrArg Subtype.val (hrest _)
            rw [hj1, iterBracket_zero_left, map_zero, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hiio : Finset.Iio (0 : Fin (m - T.card + 1)).succ = {0} := by
        ext s; cases s using Fin.cases <;> simp
      have hsucc : (fun j : Fin (m - T.card + 1) ↦
          (w_out ((0 : Fin (m - T.card + 1)).succ.succAbove j)).2.1) =
          Fin.cons (V.proj (iterBracket bracket (w 0).1.1 fun b : Fin T.card ↦
            (y (T.orderEmbOfFin rfl b) : L)))
          fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L) := by
        funext j; cases j using Fin.cases with
        | zero => rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)]; exact hinner2
        | succ c => rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; rfl
      rw [hiio, Finset.sum_singleton, hsucc, ← h1eq]; rfl
    have hK := koszulPermSign_subsetShuffle_two_zero d T
    have hsum_T : ∑ b : Fin (T.card + 1), d_in b = d 0 + ∑ b ∈ T, dy b := by
      rw [Fin.sum_univ_succ]; congr 1; simpa [d_in, dy] using sum_orderEmbOfFin T rfl dy
    dsimp only [F]; rw [hout_eq.1, hout_eq.2, hout1, hout2, hK]; ext
    · simp only [Prod.smul_fst]; split_ifs with hTm
      · rcases hTm with ⟨rfl, rfl⟩
        simp only [Finset.sum_empty, zero_mul, Int.negOnePow_zero, one_mul]
        change koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin 0))))
            (subsetShuffle (∅ : Finset (Fin 0))) • _ = _
        rw [show koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin 0))))
              (subsetShuffle (∅ : Finset (Fin 0))) = 1 from by
            rw [koszulPermSign_subsetShuffle]; simp, one_smul]
      · simp
    · simp only [Prod.smul_snd, smul_smul]; congr 1
      rw [show ((∑ b ∈ T, d (shiftTwoEmb m b)) * d 1).negOnePow *
          koszulPermSign ((fun b ↦ d (shiftTwoEmb m b)) ∘
              finCongr (fin_card_add_sub T)) (subsetShuffle T) *
            (d 1 * (∑ b : Fin (T.card + 1), d_in b + 1)).negOnePow =
          koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
            (((∑ b ∈ T, d (shiftTwoEmb m b)) * d 1).negOnePow *
              (d 1 * (∑ b : Fin (T.card + 1), d_in b + 1)).negOnePow) from by ac_rfl]
      congr 1; rw [hsum_T, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨(∑ b ∈ T, dy b) * d 1, by ring⟩
  have hzero_right : ∀ T : Finset (Fin m),
      F (insert 1 (T.map (shiftTwoEmb m))) =
        ((if T = ∅ ∧ m = 0 then bracket (w 0).1.1 (bracket V.delta (w 1).1.1) +
            ((d 0 * d 1).negOnePow • (d 1 + 1).negOnePow •
              bracket (bracket V.delta (w 1).1.1) (w 0).1.1 -
             bracket (w 0).1.1 (bracket V.delta (w 1).1.1))
          else 0),
         koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) •
           (-((d 0 + 1).negOnePow •
             V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
               (V.proj (iterBracket bracket (w 1).1.1 fun b : Fin T.card ↦
                 (y (T.orderEmbOfFin rfl b) : L)))
               fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L)))))) := by
    intro T; let S := insert (1 : Fin (2 + m)) (T.map (shiftTwoEmb m))
    have hS_card : S.card = T.card + 1 := by simp [S, hnot1 T]
    have hTle : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    have hSc : Sᶜ = insert (0 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m)) :=
      compl_insert_one_map_shiftTwo T
    have hSc_card : (insert (0 : Fin (2 + m)) (Tᶜ.map (shiftTwoEmb m))).card = m - T.card + 1 := by
      simp [hnot0 Tᶜ, fin_card_compl T]
    have hSc_sub : 2 + m - S.card + 1 = m - T.card + 2 := by omega
    have hordS : ∀ a : Fin S.card, S.orderEmbOfFin rfl a =
        Fin.cons (α := fun _ ↦ Fin (2 + m)) (1 : Fin (2 + m))
          (fun b : Fin T.card ↦ shiftTwoEmb m (T.orderEmbOfFin rfl b)) (finCongr hS_card a) :=
      fun a ↦ by
        rw [orderEmb_eq_congr rfl rfl hS_card a,
          orderEmb_insert_min_map shiftTwoEmb_lt 1 (fun b ↦ Fin.lt_def.mpr (by
            change 1 % (2 + m) < b.1 + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega)) T rfl hS_card]
    have hordSc : ∀ c : Fin (2 + m - S.card), Sᶜ.orderEmbOfFin (fin_card_compl S) c =
        Fin.cons (α := fun _ ↦ Fin (2 + m)) (0 : Fin (2 + m))
          (fun b : Fin (m - T.card) ↦ shiftTwoEmb m (Tᶜ.orderEmbOfFin (fin_card_compl T) b))
          (finCongr (by omega) c) := fun c ↦ by
      rw [orderEmb_eq_congr hSc (fin_card_compl S) hSc_card c,
        orderEmb_insert_min_map shiftTwoEmb_lt 0 (fun b ↦ Fin.lt_def.mpr (by
          change (0 : Fin (2 + m)).1 < b.1 + 2; simp only [Fin.val_zero]; omega))
          Tᶜ (fin_card_compl T) hSc_card]
    let d_in : Fin (T.card + 1) → ℤ := Fin.cons (d 1) (fun b ↦ dy (T.orderEmbOfFin rfl b))
    let w_in : ∀ a : Fin (T.card + 1), M (d_in a) :=
      Fin.cons (w 1) (fun b ↦ w (shiftTwoEmb m (T.orderEmbOfFin rfl b)))
    have hin_eq := derivedHomOp_cast V L' hΔL' hS_card
      (d₁ := fun b ↦ d (S.orderEmbOfFin rfl b)) (d₂ := d_in)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        rw [h]; cases b using Fin.cases <;> rfl)
      (z₁ := fun b ↦ w (S.orderEmbOfFin rfl b)) (z₂ := w_in)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
      (fun a ↦ by
        have h := hordS a; generalize finCongr hS_card a = b at h
        cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
    let inner := derivedHomOp V L' hΔL' (T.card + 1) d_in w_in
    let d_out : Fin (m - T.card + 2) → ℤ :=
      Fin.cons ((∑ b : Fin (T.card + 1), d_in b) + 1)
        (Fin.cons (d 0) fun c : Fin (m - T.card) ↦ dy (Tᶜ.orderEmbOfFin (fin_card_compl T) c))
    let w_out : ∀ c : Fin (m - T.card + 2), M (d_out c) :=
      Fin.cons inner (Fin.cons (w 0) fun c : Fin (m - T.card) ↦
        w (shiftTwoEmb m (Tᶜ.orderEmbOfFin (fin_card_compl T) c)))
    have hsum_in : (∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1 =
        (∑ b : Fin (T.card + 1), d_in b) + 1 := by
      congr 1; rw [← (finCongr hS_card).sum_comp]
      exact Finset.sum_congr rfl fun b _ ↦ by
        have h := hordS b; generalize finCongr hS_card b = u at h
        rw [h]; cases u using Fin.cases <;> rfl
    have hout_eq := derivedHomOp_cast V L' hΔL' hSc_sub
      (d₁ := Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
        fun c ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (d₂ := d_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hsum_in
        | succ c =>
          have h := hordSc c
          change d (Sᶜ.orderEmbOfFin (fin_card_compl S) c) =
            d_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          rw [h]; cases b using Fin.cases <;> rfl)
      (z₁ := Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
          (fun b ↦ w (S.orderEmbOfFin rfl b)))
        fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
      (z₂ := w_out)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.1
        | succ c =>
          have h := hordSc c
          change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).1.1 =
            (w_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ).1.1
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).1.1) h)
      (fun a ↦ by
        cases a using Fin.cases with
        | zero => exact hin_eq.2
        | succ c =>
          have h := hordSc c
          change (w (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).2.1 =
            (w_out (finCongr (by omega : 2 + m - S.card = m - T.card + 1) c).succ).2.1
          generalize finCongr (by omega : 2 + m - S.card = m - T.card + 1) c = b at h ⊢
          cases b using Fin.cases <;> exact congrArg (fun r ↦ (w r).2.1) h)
    have hinner2 : (inner.2 : L) =
        V.proj (iterBracket bracket (w 1).1.1 fun b : Fin T.card ↦
          (y (T.orderEmbOfFin rfl b) : L)) := by
      by_cases hT : T = ∅
      · subst hT
        have hcard1 : (∅ : Finset (Fin m)).card + 1 = 1 := by simp
        have hc0 : Fin.cast hcard1.symm 0 = (0 : Fin ((∅ : Finset (Fin m)).card + 1)) :=
          Fin.ext (by simp)
        have h := (derivedHomOp_of_card_one V L' hΔL' hcard1 d_in w_in).2
        rw [hc0] at h
        change (inner.2 : L) = V.proj (bracket V.delta (w 1).2.1) + V.proj (w 1).1.1 at h
        rw [h, h1, ZeroMemClass.coe_zero, map_zero, map_zero, zero_add]
        exact congrArg V.proj (iterBracket_zero_card Finset.card_empty (w 1).1.1 _).symm
      · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
        exact (derivedHomOp_of_one_left_zero V L' hΔL' hTpos d_in w_in h1 (fun b ↦ hrest _)).2
    have hout1 : ((derivedHomOp V L' hΔL' (m - T.card + 2) d_out w_out).1 : L) =
        if T = ∅ ∧ m = 0 then (d 1 + 1).negOnePow • bracket (bracket V.delta (w 1).1.1) (w 0).1.1
        else 0 := by
      by_cases hTm : T = ∅ ∧ m = 0
      · rcases hTm with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩]
        have hcard2 : (0 : ℕ) - (∅ : Finset (Fin 0)).card + 2 = 2 := by simp
        have hc0 : Fin.cast hcard2.symm 0 = (0 : Fin (0 - (∅ : Finset (Fin 0)).card + 2)) :=
          Fin.ext (by simp)
        have hc1 : Fin.cast hcard2.symm 1 =
            (0 : Fin (0 - (∅ : Finset (Fin 0)).card + 1)).succ := Fin.ext (by simp)
        have h := (derivedHomOp_of_card_two V L' hΔL' hcard2 d_out w_out).1
        rw [hc0, hc1] at h
        have hcard1 : (∅ : Finset (Fin 0)).card + 1 = 1 := by simp
        have hc0' : Fin.cast hcard1.symm 0 = (0 : Fin ((∅ : Finset (Fin 0)).card + 1)) :=
          Fin.ext (by simp)
        have hin1 : (inner.1 : L) = -bracket V.delta (w 1).1.1 := by
          have hi := (derivedHomOp_of_card_one V L' hΔL' hcard1 d_in w_in).1
          rw [hc0'] at hi; exact hi
        have hd0 : d_out 0 = d 1 + 1 := by
          have : IsEmpty (Fin (∅ : Finset (Fin 0)).card) :=
            ⟨fun i ↦ by have := i.isLt; simp at this⟩
          change (∑ b : Fin ((∅ : Finset (Fin 0)).card + 1), d_in b) + 1 = d 1 + 1
          rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rfl
        change ((derivedHomOp V L' hΔL' _ d_out w_out).1 : L) =
          (d_out 0 + 1).negOnePow • bracket (inner.1 : L) (w 0).1.1 at h
        rw [h, hin1, hd0, map_neg, LinearMap.neg_apply, smul_neg, ← Units.neg_smul,
          ← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add]
        congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨1, by ring⟩
      · rw [ite_eq_right hTm]; by_cases hT : T = ∅
        · have hm0 : m ≠ 0 := fun hm' ↦ hTm ⟨hT, hm'⟩; subst hT
          rw [derivedHomOp_ge_three_fst V L' hΔL' (by simp; omega), ZeroMemClass.coe_zero]
        · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero (fun h ↦ hT (Finset.card_eq_zero.mp h))
          have hin1 : inner.1 = 0 :=
            (derivedHomOp_of_one_left_zero V L' hΔL' hTpos d_in w_in h1 (fun b ↦ hrest _)).1
          have h1eq : (1 : Fin (m - T.card + 2)) = (0 : Fin (m - T.card + 1)).succ :=
            fin_one_eq_succ_zero (m - T.card)
          have hw1 : (w_out 1).2 = 0 := by
            ext; exact (congrArg (fun r ↦ (w_out r).2.1) h1eq).trans (congrArg Subtype.val h0)
          exact congrArg Subtype.val
            (derivedHomOp_of_one_left_one V L' hΔL' d_out w_out hw1 hin1 (fun j ↦ hrest _)).1
    have hout2 : ((derivedHomOp V L' hΔL' (m - T.card + 2) d_out w_out).2 : L) =
        (d 0 * ((∑ b : Fin (T.card + 1), d_in b) + 1)).negOnePow •
          V.proj (iterBracket bracket (w 0).1.1 (Fin.cons
            (V.proj (iterBracket bracket (w 1).1.1 fun b : Fin T.card ↦
              (y (T.orderEmbOfFin rfl b) : L)))
            fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L))) := by
      have h1eq : (1 : Fin (m - T.card + 2)) = (0 : Fin (m - T.card + 1)).succ :=
        fin_one_eq_succ_zero (m - T.card)
      rw [derivedHomOp_snd_apply]
      have hd : iterBracket bracket V.delta (fun r ↦ (w_out r).2.1) = 0 :=
        iterBracket_eq_zero_of_zero V.delta _ 1
          ((congrArg (fun r ↦ (w_out r).2.1) h1eq).trans (congrArg Subtype.val h0))
      rw [hd, map_zero, zero_add]
      rw [Finset.sum_eq_single (0 : Fin (m - T.card + 1)).succ (fun r _ hr ↦ by
        cases r using Fin.cases with
        | zero =>
          have h0_zero : (w_out ((0 : Fin (m - T.card + 2)).succAbove 0)).2.1 = 0 := by
            change (w_out (0 : Fin (m - T.card + 1)).succ).2.1 = 0; exact congrArg Subtype.val h0
          rw [iterBracket_eq_zero_of_zero _ _ 0 h0_zero, map_zero, smul_zero]
        | succ r' => cases r' using Fin.cases with
          | zero => exact absurd rfl hr
          | succ j =>
            have hj1 : (w_out j.succ.succ).1.1 = 0 := congrArg Subtype.val (hrest _)
            rw [hj1, iterBracket_zero_left, map_zero, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hiio : Finset.Iio (0 : Fin (m - T.card + 1)).succ = {0} := by
        ext s; cases s using Fin.cases <;> simp
      have hsucc : (fun j : Fin (m - T.card + 1) ↦
          (w_out ((0 : Fin (m - T.card + 1)).succ.succAbove j)).2.1) =
          Fin.cons (V.proj (iterBracket bracket (w 1).1.1 fun b : Fin T.card ↦
            (y (T.orderEmbOfFin rfl b) : L)))
          fun c : Fin (m - T.card) ↦ (y (Tᶜ.orderEmbOfFin (fin_card_compl T) c) : L) := by
        funext j; cases j using Fin.cases with
        | zero => rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)]; exact hinner2
        | succ c => rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; rfl
      rw [hiio, Finset.sum_singleton, hsucc, ← h1eq]; rfl
    have hK := koszulPermSign_subsetShuffle_two_one d T
    have hsum_T : ∑ b : Fin (T.card + 1), d_in b = d 1 + ∑ b ∈ T, dy b := by
      rw [Fin.sum_univ_succ]; congr 1; simpa [d_in, dy] using sum_orderEmbOfFin T rfl dy
    dsimp only [F]; rw [hout_eq.1, hout_eq.2, hout1, hout2, hK]; ext
    · simp only [Prod.smul_fst]; split_ifs with hTm
      · rcases hTm with ⟨rfl, rfl⟩
        simp only [Finset.sum_empty, zero_mul, Int.negOnePow_zero]
        change ((d 1 * d 0).negOnePow * 1 *
            koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin 0))))
              (subsetShuffle (∅ : Finset (Fin 0)))) • _ = _
        rw [show koszulPermSign (dy ∘ finCongr (fin_card_add_sub (∅ : Finset (Fin 0))))
              (subsetShuffle (∅ : Finset (Fin 0))) = 1 from by
            rw [koszulPermSign_subsetShuffle]; simp, mul_one, mul_one, mul_comm (d 0) (d 1)]
        abel
      · simp
    · simp only [Prod.smul_snd, ← Units.neg_smul, smul_smul]
      rw [mul_assoc ((d 1 * d 0).negOnePow * _),
        show (d 1 * d 0).negOnePow * ((∑ b ∈ T, d (shiftTwoEmb m b)) * d 0).negOnePow *
            (koszulPermSign ((fun b ↦ d (shiftTwoEmb m b)) ∘
                finCongr (fin_card_add_sub T)) (subsetShuffle T) *
              (d 0 * (∑ b : Fin (T.card + 1), d_in b + 1)).negOnePow) =
          koszulPermSign (dy ∘ finCongr (fin_card_add_sub T)) (subsetShuffle T) *
            ((d 1 * d 0).negOnePow * ((∑ b ∈ T, d (shiftTwoEmb m b)) * d 0).negOnePow *
              (d 0 * (∑ b : Fin (T.card + 1), d_in b + 1)).negOnePow) from by ac_rfl]
      congr 2; rw [hsum_T, ← Int.negOnePow_add, ← Int.negOnePow_add,
        ← neg_one_mul (d 0 + 1).negOnePow, ← Int.negOnePow_one, ← Int.negOnePow_add,
        Int.negOnePow_eq_iff]
      exact ⟨d 0 * d 1 + (∑ b ∈ T, dy b) * d 0 - 1, by dsimp only [dy]; ring⟩
  have hnone : ∀ T : Finset (Fin m), F (T.map (shiftTwoEmb m)) = 0 := by
    intro T; by_cases hT : T = ∅
    · subst hT
      have h0' := derivedHomOp_of_card_zero V L' hΔL' (by simp :
          ((∅ : Finset (Fin m)).map (shiftTwoEmb m)).card = 0)
        (fun b ↦ d (((∅ : Finset (Fin m)).map (shiftTwoEmb m)).orderEmbOfFin rfl b))
        (fun b ↦ w (((∅ : Finset (Fin m)).map (shiftTwoEmb m)).orderEmbOfFin rfl b))
      dsimp only [F]; rw [MultilinearMap.map_coord_zero _ (0 : Fin _) h0']; simp
    · let S := T.map (shiftTwoEmb m)
      have h0mem : (0 : Fin (2 + m)) ∈ Sᶜ := by rw [Finset.mem_compl]; exact hnot0 T
      have h1mem : (1 : Fin (2 + m)) ∈ Sᶜ := by rw [Finset.mem_compl]; exact hnot1 T
      let c0 : Fin (2 + m - S.card) := (Sᶜ.orderIsoOfFin (fin_card_compl S)).symm ⟨0, h0mem⟩
      let c1 : Fin (2 + m - S.card) := (Sᶜ.orderIsoOfFin (fin_card_compl S)).symm ⟨1, h1mem⟩
      have hc0_val : Sᶜ.orderEmbOfFin (fin_card_compl S) c0 = 0 :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin (fin_card_compl S)).apply_symm_apply ⟨0, h0mem⟩)
      have hc1_val : Sᶜ.orderEmbOfFin (fin_card_compl S) c1 = 1 :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin (fin_card_compl S)).apply_symm_apply ⟨1, h1mem⟩)
      have hc01 : c0 ≠ c1 := fun h ↦ fin_zero_ne_one m
        (hc0_val.symm.trans ((congrArg (Sᶜ.orderEmbOfFin (fin_card_compl S)) h).trans hc1_val))
      have har : 3 ≤ 2 + m - S.card + 1 := by
        have : S.card ≤ m := by
          simpa [S] using (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
        omega
      have hout0 := derivedHomOp_eq_zero_of_ge_three_of_two_snd_zero V L' hΔL' har
        (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
          fun c : Fin (2 + m - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (Fin.cons (derivedHomOp V L' hΔL' S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
            (fun b ↦ w (S.orderEmbOfFin rfl b)))
          fun c ↦ w (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
        (Fin.succ_inj.ne.mpr hc01)
        (Subtype.ext ((congrArg (fun r ↦ (w r).2.1) hc0_val).trans (congrArg Subtype.val h0)))
        (Subtype.ext ((congrArg (fun r ↦ (w r).2.1) hc1_val).trans (congrArg Subtype.val h1)))
      dsimp only [F]; rw [hout0]; simp
  rw [sum_finset_two_add_derived F]
  simp_rw [hboth, hzero_left, hzero_right, hnone, Finset.sum_const_zero, add_zero]
  ext
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Prod.fst_zero]
    by_cases hm : m = 0
    · subst hm
      have hSub : Subsingleton (Finset (Fin 0)) := ⟨fun A B ↦ by ext i; exact Fin.elim0 i⟩
      have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hSub.elim S ∅
      simp only [huniv0, Finset.sum_singleton, and_self, ↓reduceIte]
      have hj := congrArg (fun u : L ↦ (d 0 + 1).negOnePow • u)
        (hL.jacobi V.delta_mem_one (w 0).1.2.2 (w 1).1.2.2)
      have hmem1 : bracket V.delta (w 1).1.1 ∈ ℒ (d 1 + 1 + 1) := by
        simpa only [add_comm (1 : ℤ) (d 1 + 1), add_zero] using
          hL.bracket_mem V.delta_mem_one (w 1).1.2.2
      have hsk := hL.skew hmem1 (w 0).1.2.2
      simp only [add_zero, one_mul, smul_add, smul_smul, ← Int.negOnePow_add] at hj hsk
      rw [hsk, smul_neg, ← Units.neg_smul, ← neg_one_mul, ← Int.negOnePow_one,
        ← Int.negOnePow_add] at hj
      have hsk_exp :
          (1 + (d 0 + 1 + (d 0 + 1)) + ((d 1 + 1 + 1) * (d 0 + 1))).negOnePow =
            (d 0 * d 1 + (d 1 + 1)).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨2 + 2 * d 0, by ring⟩
      rw [Units.neg_smul, hj]
      simp only [smul_smul, ← Int.negOnePow_add, hsk_exp]
      abel
    · simp [hm]
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Prod.snd_zero]
    have hp := congrArg (fun u : L ↦ (d 0 + 1).negOnePow • u)
      (proj_iterBracket_bracket V (w 0).1.2.2 (w 1).1.2.2 dy y)
    rw [Finset.smul_sum] at hp
    rw [hp, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [smul_comm (d 0 + 1).negOnePow (koszulPermSign _ _), smul_add, smul_add,
      ← smul_add, ← smul_add]
    simp only [smul_add, smul_neg, smul_smul, ← Int.negOnePow_add]
    have hs1 : (d 0 + 1 + (d 1 + 1) * (d 0 + 1)).negOnePow = (d 1 * (d 0 + 1)).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨d 0 + 1, by ring⟩
    rw [hs1]; abel

end DerivedJacobiOneTwo

end LInfinity
