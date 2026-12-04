module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.OrthogonalBraid
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidSurviving
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidSplit


/-!
# Global Yang–Baxter Invariance of Alcove-Path Walk Sums

Assembles the simply-laced Yang–Baxter invariance of alcove-path decorated walk sums under
standard Lean axioms:

1. **Simply-laced `(YB)` dichotomy**: any `AlcovePath.YangBaxterStep` on a root pairing with
   symmetric `P.pairingIn ℤ` has pairing `0` (length `2`, `[α, β] ↦ [β, α]`) or `-1` (length `3`,
   `[α, s_α(β), β] ↦ [β, s_α(β), α]`).
2. **Global Yang–Baxter theorem**:
   - `exists_yangBaxter_A2_equiv_and_involution`: patches Cases 1, 2–3, 5, and 4/6 into a single
     `S₁ ≃ S₂` preserving all six invariants and fixed-point-free sign-reversing involutions on
     `S₁ᶜ` and `S₂ᶜ`.
   - `exists_yangBaxter_equiv_and_involution`: unified bijection and involutions for arbitrary
     `AlcovePath.YangBaxterStep P Γ Ξ`.
   - `walkSum_eq_of_yangBaxterStep`: invariance of `walkSum` under any simply-laced `(YB)` move.

## Main declarations

* `RootPairing.SemiInfiniteFlag.pairingIn_eq_zero_or_neg_one_of_yangBaxterStep`
* `RootPairing.SemiInfiniteFlag.exists_yangBaxter_A2_equiv_and_involution`
* `RootPairing.SemiInfiniteFlag.exists_yangBaxter_equiv_and_involution`
* `RootPairing.SemiInfiniteFlag.walkSum_eq_of_yangBaxterStep`
-/

public section

namespace RootPairing.SemiInfiniteFlag

open PaperLib.SemiInfiniteFlag
open RootPairing.weylGroup (ofIdx)

/-! ### Simply-laced Yang–Baxter dichotomy -/

section YBDichotomy

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- **Simply-laced Yang–Baxter dichotomy**: if `P.pairingIn ℤ` is symmetric and `α, β` satisfy
`P.pairingIn ℤ α β ≤ 0` with dihedral order `2 ≤ m`, then either
`(P.pairingIn ℤ α β = 0 ∧ m = 2)` (type $A_1 \times A_1$) or
`(P.pairingIn ℤ α β = -1 ∧ m = 3)` (type $A_2$). -/
theorem pairingIn_eq_zero_or_neg_one_of_yangBaxterStep
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {α β : ι}
    (hnonpos : P.pairingIn ℤ α β ≤ 0) {m : ℕ} (hm : 2 ≤ m)
    (hord : orderOf (ofIdx P α * ofIdx P β) = m) :
    (P.pairingIn ℤ α β = 0 ∧ m = 2) ∨ (P.pairingIn ℤ α β = -1 ∧ m = 3) := by
  have hne : P.root α ≠ P.root β := by
    intro h
    obtain rfl : α = β := P.root.injective h
    rw [P.pairingIn_same] at hnonpos; omega
  have hneg : P.root α ≠ -P.root β := by
    intro h
    have hα : α = negRoot P β := P.root.injective (by rw [root_negRoot, h])
    subst hα
    rw [ofIdx_negRoot, RootPairing.weylGroup.ofIdx_mul_self, orderOf_one] at hord
    omega
  have hmem := TauCeti.pairingIn_mem_neg_one_zero_one_of_comm P hcomm hne hneg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hm1 | h0 | hp1
  · right
    have hp : P.pairing α β * P.pairing β α = 1 := by
      rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, hcomm β α, hm1]; norm_num
    exact ⟨hm1, hord.symm.trans
      (RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P α β hp (by norm_num))⟩
  · left
    have hc : Commute (ofIdx P α) (ofIdx P β) :=
      RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal P ⟨by
        rw [← P.algebraMap_pairingIn ℤ, h0, map_zero], by
        rw [← P.algebraMap_pairingIn ℤ, hcomm β α, h0, map_zero]⟩
    have hsq : (ofIdx P α * ofIdx P β) ^ 2 = 1 := by
      rw [hc.mul_pow, pow_two, pow_two, RootPairing.weylGroup.ofIdx_mul_self,
        RootPairing.weylGroup.ofIdx_mul_self, one_mul]
    have hdvd : m ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hsq
    exact ⟨h0, le_antisymm (Nat.le_of_dvd (by decide) hdvd) hm⟩
  · omega

end YBDichotomy

/-! ### Global type-$A_2$ patching and Yang–Baxter invariance -/

section GlobalYBPartition

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [P.IsCrystallographic] [P.IsReduced]

private lemma yb_partition_five {Γ : List ι} {w : P.weylGroup} {s : ℕ} (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) :
    IsWindowAllStay P b s hs d ∨ IsWindowFirstMove P b s hs d ∨ IsWindowLastMove P b s hs d ∨
      IsYBCase5 P s hs d.1.1 ∨ IsYBCase4Or6 P b s hs d := by
  set w₀ := d.1.1 ⟨s, by omega⟩; set w₁ := d.1.1 ⟨s + 1, by omega⟩
  set w₂ := d.1.1 ⟨s + 2, by omega⟩; set w₃ := d.1.1 ⟨s + 3, by omega⟩
  by_cases h10 : w₁ = w₀ <;> by_cases h21 : w₂ = w₁ <;> by_cases h32 : w₃ = w₂
  · exact Or.inl
      ((isWindowAllStay_iff P b s hs d).mpr ⟨h10, h21.trans h10, h32.trans (h21.trans h10)⟩)
  · exact Or.inr <| Or.inr <| Or.inl ((isWindowLastMove_iff P b s hs d).mpr
      ⟨h10, h21.trans h10, fun h ↦ h32 (h.trans (h21.trans h10).symm)⟩)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| (isYBCase4Or6_iff P b s hs d).mpr <|
      Or.inl ((isWindowMiddleMove_iff P b s hs d).mpr ⟨h10, fun h ↦ h21 (h.trans h10.symm), h32⟩)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| (isYBCase5_iff P s hs d.1.1).mpr <|
      Or.inr <| Or.inl ⟨h10, h21, h32⟩
  · exact Or.inr <| Or.inl ((isWindowFirstMove_iff P b s hs d).mpr ⟨h10, h21, h32.trans h21⟩)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| (isYBCase5_iff P s hs d.1.1).mpr <|
      Or.inr <| Or.inr ⟨h10, h21, h32⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| (isYBCase5_iff P s hs d.1.1).mpr <|
      Or.inl ⟨h10, h21, h32⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| (isYBCase4Or6_iff P b s hs d).mpr <|
      Or.inr ((isWindowAllMove_iff P b s hs d).mpr ⟨h10, h21, h32⟩)

private lemma not_case1_case2 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h1 : IsWindowAllStay P b s hs d)
    (h2 : IsWindowFirstMove P b s hs d) :
    False := by
  rw [isWindowAllStay_iff] at h1; rw [isWindowFirstMove_iff] at h2; exact h2.1 h1.1

private lemma not_case1_case3 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h1 : IsWindowAllStay P b s hs d)
    (h3 : IsWindowLastMove P b s hs d) :
    False := by
  rw [isWindowAllStay_iff] at h1; rw [isWindowLastMove_iff] at h3; exact h3.2.2 h1.2.2

private lemma not_case1_case5 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h1 : IsWindowAllStay P b s hs d) (h5 : IsYBCase5 P s hs d.1.1) :
    False := by
  rw [isWindowAllStay_iff] at h1; rw [isYBCase5_iff] at h5
  rcases h5 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
  · exact h h1.1
  · exact h (h1.2.1.trans h1.1.symm)
  · exact h h1.1

private lemma not_case1_case46 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h1 : IsWindowAllStay P b s hs d) (h46 : IsYBCase4Or6 P b s hs d) :
    False := by
  rw [isWindowAllStay_iff] at h1; rw [isYBCase4Or6_iff] at h46
  rcases h46 with h4 | h6
  · rw [isWindowMiddleMove_iff] at h4; exact h4.2.1 h1.2.1
  · rw [isWindowAllMove_iff] at h6; exact h6.1 h1.1

private lemma not_case2_case3 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h2 : IsWindowFirstMove P b s hs d)
    (h3 : IsWindowLastMove P b s hs d) :
    False := by
  rw [isWindowFirstMove_iff] at h2; rw [isWindowLastMove_iff] at h3; exact h2.1 h3.1

private lemma not_case2_case5 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h2 : IsWindowFirstMove P b s hs d) (h5 : IsYBCase5 P s hs d.1.1) :
    False := by
  rw [isWindowFirstMove_iff] at h2; rw [isYBCase5_iff] at h5
  rcases h5 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
  · exact h h2.2.1
  · exact h2.1 h
  · exact h (h2.2.2.trans h2.2.1.symm)

private lemma not_case2_case46 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h2 : IsWindowFirstMove P b s hs d)
    (h46 : IsYBCase4Or6 P b s hs d) :
    False := by
  rw [isWindowFirstMove_iff] at h2; rw [isYBCase4Or6_iff] at h46
  rcases h46 with h4 | h6
  · rw [isWindowMiddleMove_iff] at h4; exact h2.1 h4.1
  · rw [isWindowAllMove_iff] at h6; exact h6.2.1 h2.2.1

private lemma not_case3_case5 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h3 : IsWindowLastMove P b s hs d) (h5 : IsYBCase5 P s hs d.1.1) :
    False := by
  rw [isWindowLastMove_iff] at h3; rw [isYBCase5_iff] at h5
  rcases h5 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
  · exact h h3.1
  · exact h (h3.2.1.trans h3.1.symm)
  · exact h h3.1

private lemma not_case3_case46 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h3 : IsWindowLastMove P b s hs d) (h46 : IsYBCase4Or6 P b s hs d) :
    False := by
  rw [isWindowLastMove_iff] at h3; rw [isYBCase4Or6_iff] at h46
  rcases h46 with h4 | h6
  · rw [isWindowMiddleMove_iff] at h4; exact h4.2.1 h3.2.1
  · rw [isWindowAllMove_iff] at h6; exact h6.1 h3.1

private lemma not_case5_case46 {Γ : List ι} {w : P.weylGroup} {s : ℕ} {hs : s + 3 ≤ Γ.length}
    {d : DecoratedWalk P b Γ w} (h5 : IsYBCase5 P s hs d.1.1) (h46 : IsYBCase4Or6 P b s hs d) :
    False := by
  rw [isYBCase5_iff] at h5; rw [isYBCase4Or6_iff] at h46
  rcases h46 with h4 | h6
  · rw [isWindowMiddleMove_iff] at h4
    rcases h5 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
    · exact h h4.1
    · exact h h4.2.2
    · exact h h4.1
  · rw [isWindowAllMove_iff] at h6
    rcases h5 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
    · exact h6.2.2 h
    · exact h6.1 h
    · exact h6.2.1 h

private lemma ybCase46CancelInv_on_compl [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β γ : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (hγ : γ = P.reflectionPerm α β)
    (hL : AlcovePath.IsAlcovePath P b lam (pre ++ [α, γ, β] ++ suf)) (w : P.weylGroup) :
    let L := pre ++ [α, γ, β] ++ suf
    let hs : pre.length + 3 ≤ L.length := by simp [L]
    ∃ f : {d : DecoratedWalk P b L w // IsYBCase46Cancel P b pre.length hs d} →
        {d : DecoratedWalk P b L w // IsYBCase46Cancel P b pre.length hs d},
      ∀ x, f (f x) = x ∧ f x ≠ x ∧ YBOppInv P b lam x.1 (f x).1 := by
  subst hγ
  refine ⟨ybCase46CancelInv P b hcomm pre suf hαβ w, fun x ↦ ⟨
    ybCase46CancelInv_involutive P b hcomm pre suf hαβ w x,
    ybCase46CancelInv_ne P b hcomm pre suf hαβ w x,
    ybCase46CancelInv_oppInv P b hcomm hlam pre suf hαβ hL w x⟩⟩

end GlobalYBPartition

section GlobalYBA2

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
  [P.IsCrystallographic] [P.IsReduced]

private def ybA2S₁ (pre suf : List ι) (α β : ι) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) :
    Set (DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w) :=
  { d | IsWindowAllStay P b pre.length (by simp) d ∨
    IsWindowFirstMove P b pre.length (by simp) d ∨
    IsWindowLastMove P b pre.length (by simp) d ∨
    (∃ h5 : IsYBCase5 P pre.length (by simp) d.1.1, ⟨d, h5⟩ ∈ S5₁) ∨
    IsYBCase46Surviving P b pre.length (by simp) d }

private def ybA2S₂ (pre suf : List ι) (α β : ι) (w : P.weylGroup)
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) :
    Set (DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w) :=
  { d | IsWindowAllStay P b pre.length (by simp) d ∨
    IsWindowFirstMove P b pre.length (by simp) d ∨
    IsWindowLastMove P b pre.length (by simp) d ∨
    (∃ h5 : IsYBCase5 P pre.length (by simp) d.1.1, ⟨d, h5⟩ ∈ S5₂) ∨
    IsYBCase46Surviving P b pre.length (by simp) d }

private lemma ybA2_h46_1 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (hs : IsYBCase46Surviving P b pre.length (by simp) d) :
    IsYBCase4Or6 P b pre.length (by simp) d :=
  (isYBCase4Or6_iff P b pre.length (by simp) d).mpr <|
    (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl d).mpr (Or.inl hs)

private lemma ybA2_h46_2 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w)
    (hs : IsYBCase46Surviving P b pre.length (by simp) d) :
    IsYBCase4Or6 P b pre.length (by simp) d :=
  (isYBCase4Or6_iff P b pre.length (by simp) d).mpr <|
    (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm ((hcomm β α).trans hαβ)
      (TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ) d).mpr (Or.inl hs)

private lemma ybA2_mem_S₁_case5_iff (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (h5 : IsYBCase5 P pre.length (by simp) d.1.1) :
    d ∈ ybA2S₁ P b pre suf α β w S5₁ ↔ ⟨d, h5⟩ ∈ S5₁ := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h5, hm⟩⟩
  rcases hm with h1 | h2 | h3 | ⟨_, hm⟩ | hs
  · exact False.elim (not_case1_case5 P b h1 h5)
  · exact False.elim (not_case2_case5 P b h2 h5)
  · exact False.elim (not_case3_case5 P b h3 h5)
  · exact hm
  · exact False.elim (not_case5_case46 P b h5 (ybA2_h46_1 P b hcomm pre suf hαβ w d hs))

private lemma ybA2_mem_S₂_case5_iff (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w)
    (h5 : IsYBCase5 P pre.length (by simp) d.1.1) :
    d ∈ ybA2S₂ P b pre suf α β w S5₂ ↔ ⟨d, h5⟩ ∈ S5₂ := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h5, hm⟩⟩
  rcases hm with h1 | h2 | h3 | ⟨_, hm⟩ | hs
  · exact False.elim (not_case1_case5 P b h1 h5)
  · exact False.elim (not_case2_case5 P b h2 h5)
  · exact False.elim (not_case3_case5 P b h3 h5)
  · exact hm
  · exact False.elim (not_case5_case46 P b h5 (ybA2_h46_2 P b hcomm pre suf hαβ w d hs))

private lemma ybA2_surv₁ {pre suf : List ι} {α β : ι} {w : P.weylGroup}
    {S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}}
    (d : ybA2S₁ P b pre suf α β w S5₁)
    (hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1)
    (hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1)
    (hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1)
    (hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1) :
    IsYBCase46Surviving P b pre.length (by simp) d.1 := by
  rcases d.2 with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · exact False.elim (hn1 h1)
  · exact False.elim (hn2 h2)
  · exact False.elim (hn3 h3)
  · exact False.elim (hn5 h5)
  · exact hs

private lemma ybA2_surv₂ {pre suf : List ι} {α β : ι} {w : P.weylGroup}
    {S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}}
    (d : ybA2S₂ P b pre suf α β w S5₂)
    (hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1)
    (hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1)
    (hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1)
    (hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1) :
    IsYBCase46Surviving P b pre.length (by simp) d.1 := by
  rcases d.2 with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · exact False.elim (hn1 h1)
  · exact False.elim (hn2 h2)
  · exact False.elim (hn3 h3)
  · exact False.elim (hn5 h5)
  · exact hs

private noncomputable def ybA2ToFun
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (e5 : S5₁ ≃ S5₂) (d : ybA2S₁ P b pre suf α β w S5₁) :
    ybA2S₂ P b pre suf α β w S5₂ := by
  classical
  exact
    if h1 : IsWindowAllStay P b pre.length (by simp) d.1 then
      let r := windowAllStayEquiv P b pre suf α β w ⟨d.1, h1⟩
      ⟨r.1, Or.inl r.2⟩
    else if h2 : IsWindowFirstMove P b pre.length (by simp) d.1 then
      let r := windowFirstToLastMoveEquiv P b pre suf α β w ⟨d.1, h2⟩
      ⟨r.1, Or.inr <| Or.inr <| Or.inl r.2⟩
    else if h3 : IsWindowLastMove P b pre.length (by simp) d.1 then
      let r := windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w ⟨d.1, h3⟩
      ⟨r.1, Or.inr <| Or.inl r.2⟩
    else if h5 : IsYBCase5 P pre.length (by simp) d.1.1.1 then
      let r := e5 ⟨⟨d.1, h5⟩, (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mp d.2⟩
      ⟨r.1.1, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨r.1.2, r.2⟩⟩
    else
      let r := ybCase46Equiv P b hcomm pre suf hαβ w ⟨d.1, ybA2_surv₁ P b d h1 h2 h3 h5⟩
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr r.2⟩

private noncomputable def ybA2InvFun
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (e5 : S5₁ ≃ S5₂) (d : ybA2S₂ P b pre suf α β w S5₂) :
    ybA2S₁ P b pre suf α β w S5₁ := by
  classical
  exact
    if h1 : IsWindowAllStay P b pre.length (by simp) d.1 then
      let r := (windowAllStayEquiv P b pre suf α β w).symm ⟨d.1, h1⟩
      ⟨r.1, Or.inl r.2⟩
    else if h2 : IsWindowFirstMove P b pre.length (by simp) d.1 then
      let r := (windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w).symm ⟨d.1, h2⟩
      ⟨r.1, Or.inr <| Or.inr <| Or.inl r.2⟩
    else if h3 : IsWindowLastMove P b pre.length (by simp) d.1 then
      let r := (windowFirstToLastMoveEquiv P b pre suf α β w).symm ⟨d.1, h3⟩
      ⟨r.1, Or.inr <| Or.inl r.2⟩
    else if h5 : IsYBCase5 P pre.length (by simp) d.1.1.1 then
      let r := e5.symm
        ⟨⟨d.1, h5⟩, (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ d.1 h5).mp d.2⟩
      ⟨r.1.1, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨r.1.2, r.2⟩⟩
    else
      let r := (ybCase46Equiv P b hcomm pre suf hαβ w).symm ⟨d.1, ybA2_surv₂ P b d h1 h2 h3 h5⟩
      ⟨r.1, Or.inr <| Or.inr <| Or.inr <| Or.inr r.2⟩

private lemma ybA2ToFun_case1
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) (h1 : IsWindowAllStay P b pre.length (by simp) d.1) :
    (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (windowAllStayEquiv P b pre suf α β w ⟨d.1, h1⟩).1 := by
  simp only [ybA2ToFun, h1, ↓reduceDIte]

private lemma ybA2ToFun_case2
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) (h2 : IsWindowFirstMove P b pre.length (by simp) d.1) :
    (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (windowFirstToLastMoveEquiv P b pre suf α β w ⟨d.1, h2⟩).1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case2 P b h1 h2
  simp only [ybA2ToFun, hn1, h2, ↓reduceDIte]

private lemma ybA2ToFun_case3
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) (h3 : IsWindowLastMove P b pre.length (by simp) d.1) :
    (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w ⟨d.1, h3⟩).1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case3 P b h1 h3
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case3 P b h2 h3
  simp only [ybA2ToFun, hn1, hn2, h3, ↓reduceDIte]

private lemma ybA2ToFun_case5
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) (h5 : IsYBCase5 P pre.length (by simp) d.1.1.1) :
    (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (e5 ⟨⟨d.1, h5⟩, (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mp d.2⟩).1.1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case5 P b h1 h5
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case5 P b h2 h5
  have hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1 := fun h3 ↦ not_case3_case5 P b h3 h5
  simp only [ybA2ToFun, hn1, hn2, hn3, h5, ↓reduceDIte]

private lemma ybA2ToFun_case46
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) (hs : IsYBCase46Surviving P b pre.length (by simp) d.1) :
    (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (ybCase46Equiv P b hcomm pre suf hαβ w ⟨d.1, hs⟩).1 := by
  have h46 := ybA2_h46_1 P b hcomm pre suf hαβ w d.1 hs
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 :=
    fun h1 ↦ not_case1_case46 P b h1 h46
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case46 P b h2 h46
  have hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1 :=
    fun h3 ↦ not_case3_case46 P b h3 h46
  have hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1 := fun h5 ↦ not_case5_case46 P b h5 h46
  simp only [ybA2ToFun, hn1, hn2, hn3, hn5, ↓reduceDIte]

private lemma ybA2InvFun_case1
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) (h1 : IsWindowAllStay P b pre.length (by simp) d.1) :
    (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      ((windowAllStayEquiv P b pre suf α β w).symm ⟨d.1, h1⟩).1 := by
  simp only [ybA2InvFun, h1, ↓reduceDIte]

private lemma ybA2InvFun_case2
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) (h2 : IsWindowFirstMove P b pre.length (by simp) d.1) :
    (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      ((windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w).symm ⟨d.1, h2⟩).1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case2 P b h1 h2
  simp only [ybA2InvFun, hn1, h2, ↓reduceDIte]

private lemma ybA2InvFun_case3
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) (h3 : IsWindowLastMove P b pre.length (by simp) d.1) :
    (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      ((windowFirstToLastMoveEquiv P b pre suf α β w).symm ⟨d.1, h3⟩).1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case3 P b h1 h3
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case3 P b h2 h3
  simp only [ybA2InvFun, hn1, hn2, h3, ↓reduceDIte]

private lemma ybA2InvFun_case5
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) (h5 : IsYBCase5 P pre.length (by simp) d.1.1.1) :
    (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      (e5.symm
        ⟨⟨d.1, h5⟩, (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ d.1 h5).mp d.2⟩).1.1 := by
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 := fun h1 ↦ not_case1_case5 P b h1 h5
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case5 P b h2 h5
  have hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1 := fun h3 ↦ not_case3_case5 P b h3 h5
  simp only [ybA2InvFun, hn1, hn2, hn3, h5, ↓reduceDIte]

private lemma ybA2InvFun_case46
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) (hs : IsYBCase46Surviving P b pre.length (by simp) d.1) :
    (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 =
      ((ybCase46Equiv P b hcomm pre suf hαβ w).symm ⟨d.1, hs⟩).1 := by
  have h46 := ybA2_h46_2 P b hcomm pre suf hαβ w d.1 hs
  have hn1 : ¬ IsWindowAllStay P b pre.length (by simp) d.1 :=
    fun h1 ↦ not_case1_case46 P b h1 h46
  have hn2 : ¬ IsWindowFirstMove P b pre.length (by simp) d.1 :=
    fun h2 ↦ not_case2_case46 P b h2 h46
  have hn3 : ¬ IsWindowLastMove P b pre.length (by simp) d.1 :=
    fun h3 ↦ not_case3_case46 P b h3 h46
  have hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1 := fun h5 ↦ not_case5_case46 P b h5 h46
  simp only [ybA2InvFun, hn1, hn2, hn3, hn5, ↓reduceDIte]

private lemma ybA2InvFun_toFun
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₁ P b pre suf α β w S5₁) :
    ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) = d := by
  rcases d.2 with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · let r := windowAllStayEquiv P b pre suf α β w ⟨d.1, h1⟩
    have hto := ybA2ToFun_case1 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h1
    have hinv := ybA2InvFun_case1 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hto ▸ r.2)
    refine Subtype.ext (hinv.trans ?_)
    have hsub : (⟨(ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hto ▸ r.2⟩ :
        {d : _ // IsWindowAllStay P b pre.length (by simp) d}) = r := Subtype.ext hto
    rw [hsub]
    exact congrArg Subtype.val ((windowAllStayEquiv P b pre suf α β w).symm_apply_apply ⟨d.1, h1⟩)
  · let r := windowFirstToLastMoveEquiv P b pre suf α β w ⟨d.1, h2⟩
    have hto := ybA2ToFun_case2 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h2
    have hinv := ybA2InvFun_case3 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hto ▸ r.2)
    refine Subtype.ext (hinv.trans ?_)
    have hsub : (⟨(ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hto ▸ r.2⟩ :
        {d : _ // IsWindowLastMove P b pre.length (by simp) d}) = r := Subtype.ext hto
    rw [hsub]
    exact congrArg Subtype.val
      ((windowFirstToLastMoveEquiv P b pre suf α β w).symm_apply_apply ⟨d.1, h2⟩)
  · let r := windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w ⟨d.1, h3⟩
    have hto := ybA2ToFun_case3 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h3
    have hinv := ybA2InvFun_case2 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hto ▸ r.2)
    refine Subtype.ext (hinv.trans ?_)
    have hsub : (⟨(ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hto ▸ r.2⟩ :
        {d : _ // IsWindowFirstMove P b pre.length (by simp) d}) = r := Subtype.ext hto
    rw [hsub]
    exact congrArg Subtype.val
      ((windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w).symm_apply_apply ⟨d.1, h3⟩)
  · let x : S5₁ := ⟨⟨d.1, h5⟩, (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mp d.2⟩
    let r := e5 x
    have hto := ybA2ToFun_case5 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h5
    have hinv := ybA2InvFun_case5 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hto ▸ r.1.2)
    refine Subtype.ext (hinv.trans ?_)
    have hsub : (⟨⟨(ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hto ▸ r.1.2⟩,
        (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ _ (hto ▸ r.1.2)).mp
          (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).2⟩ : S5₂) = r :=
      Subtype.ext (Subtype.ext hto)
    rw [hsub]
    exact congrArg (fun z : S5₁ ↦ z.1.1) (e5.symm_apply_apply x)
  · let r := ybCase46Equiv P b hcomm pre suf hαβ w ⟨d.1, hs⟩
    have hto := ybA2ToFun_case46 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d hs
    have hinv := ybA2InvFun_case46 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hto ▸ r.2)
    refine Subtype.ext (hinv.trans ?_)
    have hsub : (⟨(ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hto ▸ r.2⟩ :
        {d : _ // IsYBCase46Surviving P b pre.length (by simp) d}) = r := Subtype.ext hto
    rw [hsub]
    exact congrArg Subtype.val
      ((ybCase46Equiv P b hcomm pre suf hαβ w).symm_apply_apply ⟨d.1, hs⟩)

private lemma ybA2ToFun_invFun
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (d : ybA2S₂ P b pre suf α β w S5₂) :
    ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) = d := by
  rcases d.2 with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · let r := (windowAllStayEquiv P b pre suf α β w).symm ⟨d.1, h1⟩
    have hinv := ybA2InvFun_case1 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h1
    have hto := ybA2ToFun_case1 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hinv ▸ r.2)
    refine Subtype.ext (hto.trans ?_)
    have hsub : (⟨(ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hinv ▸ r.2⟩ :
        {d : _ // IsWindowAllStay P b pre.length (by simp) d}) = r := Subtype.ext hinv
    rw [hsub]
    exact congrArg Subtype.val ((windowAllStayEquiv P b pre suf α β w).apply_symm_apply ⟨d.1, h1⟩)
  · let r := (windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w).symm ⟨d.1, h2⟩
    have hinv := ybA2InvFun_case2 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h2
    have hto := ybA2ToFun_case3 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hinv ▸ r.2)
    refine Subtype.ext (hto.trans ?_)
    have hsub : (⟨(ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hinv ▸ r.2⟩ :
        {d : _ // IsWindowLastMove P b pre.length (by simp) d}) = r := Subtype.ext hinv
    rw [hsub]
    exact congrArg Subtype.val
      ((windowLastToFirstMoveEquiv P b pre suf hαβ (hcomm α β ▸ hαβ) w).apply_symm_apply ⟨d.1, h2⟩)
  · let r := (windowFirstToLastMoveEquiv P b pre suf α β w).symm ⟨d.1, h3⟩
    have hinv := ybA2InvFun_case3 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h3
    have hto := ybA2ToFun_case2 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hinv ▸ r.2)
    refine Subtype.ext (hto.trans ?_)
    have hsub : (⟨(ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hinv ▸ r.2⟩ :
        {d : _ // IsWindowFirstMove P b pre.length (by simp) d}) = r := Subtype.ext hinv
    rw [hsub]
    exact congrArg Subtype.val
      ((windowFirstToLastMoveEquiv P b pre suf α β w).apply_symm_apply ⟨d.1, h3⟩)
  · let y : S5₂ := ⟨⟨d.1, h5⟩, (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ d.1 h5).mp d.2⟩
    let r := e5.symm y
    have hinv := ybA2InvFun_case5 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h5
    have hto := ybA2ToFun_case5 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hinv ▸ r.1.2)
    refine Subtype.ext (hto.trans ?_)
    have hsub : (⟨⟨(ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hinv ▸ r.1.2⟩,
        (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ _ (hinv ▸ r.1.2)).mp
          (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).2⟩ : S5₁) = r :=
      Subtype.ext (Subtype.ext hinv)
    rw [hsub]
    exact congrArg (fun z : S5₂ ↦ z.1.1) (e5.apply_symm_apply y)
  · let r := (ybCase46Equiv P b hcomm pre suf hαβ w).symm ⟨d.1, hs⟩
    have hinv := ybA2InvFun_case46 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d hs
    have hto := ybA2ToFun_case46 P b hcomm pre suf hαβ w S5₁ S5₂ e5
      (ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d) (hinv ▸ r.2)
    refine Subtype.ext (hto.trans ?_)
    have hsub : (⟨(ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1, hinv ▸ r.2⟩ :
        {d : _ // IsYBCase46Surviving P b pre.length (by simp) d}) = r := Subtype.ext hinv
    rw [hsub]
    exact congrArg Subtype.val
      ((ybCase46Equiv P b hcomm pre suf hαβ w).apply_symm_apply ⟨d.1, hs⟩)

private lemma ybA2ToFun_sameInv [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1}) (e5 : S5₁ ≃ S5₂)
    (he5 : ∀ x : S5₁, YBPairInvariants P b lam 1 x.1.1 (e5 x).1.1)
    (d : ybA2S₁ P b pre suf α β w S5₁) :
    YBSameInv P b lam d.1 (ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 d).1 := by
  rcases d.2 with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · rw [ybA2ToFun_case1 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h1]
    exact windowAllStayEquiv_sameInv P b hlam pre suf hαβ (hcomm α β ▸ hαβ) hΓ ⟨d.1, h1⟩
  · rw [ybA2ToFun_case2 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h2]
    exact windowFirstToLastMoveEquiv_sameInv P b hlam pre suf hαβ (hcomm α β ▸ hαβ) hΓ ⟨d.1, h2⟩
  · rw [ybA2ToFun_case3 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h3]
    exact windowLastToFirstMoveEquiv_sameInv P b hlam pre suf hαβ (hcomm α β ▸ hαβ) hΓ ⟨d.1, h3⟩
  · rw [ybA2ToFun_case5 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d h5]
    simpa only [ybSameInv_iff, ybPairInvariants_iff, one_mul] using
      he5 ⟨⟨d.1, h5⟩, (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mp d.2⟩
  · rw [ybA2ToFun_case46 P b hcomm pre suf hαβ w S5₁ S5₂ e5 d hs]
    exact ybCase46Equiv_sameInv P b hcomm hlam pre suf hαβ hΓ w ⟨d.1, hs⟩

private lemma ybA2_not_mem_S₁_of_cancel
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w)
    (hc : IsYBCase46Cancel P b pre.length (by simp) d) :
    d ∉ ybA2S₁ P b pre suf α β w S5₁ := fun hmem ↦ by
  have h46 : IsYBCase4Or6 P b pre.length (by simp) d :=
    (isYBCase4Or6_iff P b pre.length (by simp) d).mpr <|
      (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl d).mpr (Or.inr hc)
  rcases hmem with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · exact not_case1_case46 P b h1 h46
  · exact not_case2_case46 P b h2 h46
  · exact not_case3_case46 P b h3 h46
  · exact not_case5_case46 P b h5 h46
  · exact not_isYBCase46Surviving_and_cancel P b hcomm hαβ rfl hs hc

private lemma ybA2_not_mem_S₂_of_cancel
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w)
    (hc : IsYBCase46Cancel P b pre.length (by simp) d) :
    d ∉ ybA2S₂ P b pre suf α β w S5₂ := fun hmem ↦ by
  have hβα := (hcomm β α).trans hαβ
  have hγ' := TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  have h46 : IsYBCase4Or6 P b pre.length (by simp) d :=
    (isYBCase4Or6_iff P b pre.length (by simp) d).mpr <|
      (isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hβα hγ' d).mpr (Or.inr hc)
  rcases hmem with h1 | h2 | h3 | ⟨h5, _⟩ | hs
  · exact not_case1_case46 P b h1 h46
  · exact not_case2_case46 P b h2 h46
  · exact not_case3_case46 P b h3 h46
  · exact not_case5_case46 P b h5 h46
  · exact not_isYBCase46Surviving_and_cancel P b hcomm hβα hγ' hs hc

private lemma ybA2_cancel_of_compl₁
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : ↑(ybA2S₁ P b pre suf α β w S5₁)ᶜ)
    (hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1) :
    IsYBCase46Cancel P b pre.length (by simp) d.1 := by
  rcases yb_partition_five P b (s := pre.length) (by simp) d.1 with h1 | h2 | h3 | h5 | h46
  · exact False.elim (d.2 (Or.inl h1))
  · exact False.elim (d.2 (Or.inr <| Or.inl h2))
  · exact False.elim (d.2 (Or.inr <| Or.inr <| Or.inl h3))
  · exact False.elim (hn5 h5)
  · rw [isYBCase4Or6_iff] at h46
    exact ((isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl d.1).mp
      h46).resolve_left fun hs ↦ d.2 (Or.inr <| Or.inr <| Or.inr <| Or.inr hs)

private lemma ybA2_cancel_of_compl₂
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (pre suf : List ι) {α β : ι}
    (hαβ : P.pairingIn ℤ α β = -1) (w : P.weylGroup)
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (d : ↑(ybA2S₂ P b pre suf α β w S5₂)ᶜ)
    (hn5 : ¬ IsYBCase5 P pre.length (by simp) d.1.1.1) :
    IsYBCase46Cancel P b pre.length (by simp) d.1 := by
  have hβα := (hcomm β α).trans hαβ
  have hγ' := TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  rcases yb_partition_five P b (s := pre.length) (by simp) d.1 with h1 | h2 | h3 | h5 | h46
  · exact False.elim (d.2 (Or.inl h1))
  · exact False.elim (d.2 (Or.inr <| Or.inl h2))
  · exact False.elim (d.2 (Or.inr <| Or.inr <| Or.inl h3))
  · exact False.elim (hn5 h5)
  · rw [isYBCase4Or6_iff] at h46
    exact ((isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hβα hγ' d.1).mp
      h46).resolve_left fun hs ↦ d.2 (Or.inr <| Or.inr <| Or.inr <| Or.inr hs)

private lemma ybA2_exists_compl_inv₁ [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup)
    (S5₁ : Set {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (f5₁ : ↑S5₁ᶜ → ↑S5₁ᶜ)
    (hf5₁ : ∀ x : ↑S5₁ᶜ,
      f5₁ (f5₁ x) = x ∧ f5₁ x ≠ x ∧ YBPairInvariants P b lam (-1) x.1.1 (f5₁ x).1.1) :
    ∃ f₁ : ↑(ybA2S₁ P b pre suf α β w S5₁)ᶜ → ↑(ybA2S₁ P b pre suf α β w S5₁)ᶜ,
      ∀ d, f₁ (f₁ d) = d ∧ f₁ d ≠ d ∧ YBOppInv P b lam d.1 (f₁ d).1 := by
  classical
  obtain ⟨g₁, hg₁⟩ := ybCase46CancelInv_on_compl P b hcomm hlam pre suf hαβ rfl hΓ w
  let f₁ : ↑(ybA2S₁ P b pre suf α β w S5₁)ᶜ → ↑(ybA2S₁ P b pre suf α β w S5₁)ᶜ := fun d ↦
    if h5 : IsYBCase5 P pre.length (by simp) d.1.1.1 then
      let r := f5₁ ⟨⟨d.1, h5⟩,
        mt (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mpr d.2⟩
      ⟨r.1.1, mt (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ r.1.1 r.1.2).mp r.2⟩
    else
      let r := g₁ ⟨d.1, ybA2_cancel_of_compl₁ P b hcomm pre suf hαβ w S5₁ d h5⟩
      ⟨r.1, ybA2_not_mem_S₁_of_cancel P b hcomm pre suf hαβ w S5₁ r.1 r.2⟩
  refine ⟨f₁, fun d ↦ ?_⟩
  by_cases h5 : IsYBCase5 P pre.length (by simp) d.1.1.1
  · let x : ↑S5₁ᶜ :=
      ⟨⟨d.1, h5⟩, mt (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ d.1 h5).mpr d.2⟩
    have hf₁_d : f₁ d =
        ⟨(f5₁ x).1.1, mt (ybA2_mem_S₁_case5_iff P b hcomm pre suf hαβ w S5₁ _ (f5₁ x).1.2).mp
          (f5₁ x).2⟩ := by
      simp only [f₁, h5, ↓reduceDIte, x]
    have hf₁_fd : (f₁ (f₁ d)).1 = (f5₁ (f5₁ x)).1.1 := by
      rw [hf₁_d]; simp only [f₁, (f5₁ x).1.2, ↓reduceDIte]
    obtain ⟨hinv, hne, hpi⟩ := hf5₁ x
    have hopp : YBOppInv P b lam d.1 (f₁ d).1 := by
      rw [hf₁_d]; simpa only [ybOppInv_iff, ybPairInvariants_iff, neg_one_mul] using hpi
    exact ⟨Subtype.ext (hf₁_fd.trans (congrArg (fun z : ↑S5₁ᶜ ↦ z.1.1) hinv)),
      fun heq ↦ hne (Subtype.ext (Subtype.ext (by
        have hv := congrArg Subtype.val heq; rw [hf₁_d] at hv; exact hv))),
      hopp⟩
  · let x : {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w //
        IsYBCase46Cancel P b pre.length (by simp) d} :=
      ⟨d.1, ybA2_cancel_of_compl₁ P b hcomm pre suf hαβ w S5₁ d h5⟩
    have hf₁_d : f₁ d = ⟨(g₁ x).1, ybA2_not_mem_S₁_of_cancel P b hcomm pre suf hαβ w S5₁
        (g₁ x).1 (g₁ x).2⟩ := by
      simp only [f₁, h5, ↓reduceDIte, x]
    have hn5' : ¬ IsYBCase5 P pre.length (by simp) (g₁ x).1.1.1 := fun h5' ↦
      not_case5_case46 P b h5' <| (isYBCase4Or6_iff P b pre.length (by simp) (g₁ x).1).mpr <|
        ((isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hαβ rfl (g₁ x).1).mpr
          (Or.inr (g₁ x).2))
    have hf₁_fd : (f₁ (f₁ d)).1 = (g₁ (g₁ x)).1 := by
      rw [hf₁_d]; simp only [f₁, hn5', ↓reduceDIte]
    obtain ⟨hinv, hne, hopp⟩ := hg₁ x
    exact ⟨Subtype.ext (hf₁_fd.trans (congrArg Subtype.val hinv)),
      fun heq ↦ hne (Subtype.ext (by
        have hv := congrArg Subtype.val heq; rw [hf₁_d] at hv; exact hv)),
      by rw [hf₁_d]; exact hopp⟩

private lemma ybA2_exists_compl_inv₂ [Archimedean R] [Nonempty ι] [P.IsIrreducible]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΞ : AlcovePath.IsAlcovePath P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf))
    (w : P.weylGroup)
    (S5₂ : Set {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
      IsYBCase5 P pre.length (by simp) d.1.1})
    (f5₂ : ↑S5₂ᶜ → ↑S5₂ᶜ)
    (hf5₂ : ∀ y : ↑S5₂ᶜ,
      f5₂ (f5₂ y) = y ∧ f5₂ y ≠ y ∧ YBPairInvariants P b lam (-1) y.1.1 (f5₂ y).1.1) :
    ∃ f₂ : ↑(ybA2S₂ P b pre suf α β w S5₂)ᶜ → ↑(ybA2S₂ P b pre suf α β w S5₂)ᶜ,
      ∀ d, f₂ (f₂ d) = d ∧ f₂ d ≠ d ∧ YBOppInv P b lam d.1 (f₂ d).1 := by
  classical
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ' : P.reflectionPerm α β = P.reflectionPerm β α :=
    TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨g₂, hg₂⟩ := ybCase46CancelInv_on_compl P b hcomm hlam pre suf hβα hγ' hΞ w
  let f₂ : ↑(ybA2S₂ P b pre suf α β w S5₂)ᶜ → ↑(ybA2S₂ P b pre suf α β w S5₂)ᶜ := fun d ↦
    if h5 : IsYBCase5 P pre.length (by simp) d.1.1.1 then
      let r := f5₂ ⟨⟨d.1, h5⟩,
        mt (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ d.1 h5).mpr d.2⟩
      ⟨r.1.1, mt (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ r.1.1 r.1.2).mp r.2⟩
    else
      let r := g₂ ⟨d.1, ybA2_cancel_of_compl₂ P b hcomm pre suf hαβ w S5₂ d h5⟩
      ⟨r.1, ybA2_not_mem_S₂_of_cancel P b hcomm pre suf hαβ w S5₂ r.1 r.2⟩
  refine ⟨f₂, fun d ↦ ?_⟩
  by_cases h5 : IsYBCase5 P pre.length (by simp) d.1.1.1
  · let y : ↑S5₂ᶜ :=
      ⟨⟨d.1, h5⟩, mt (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ d.1 h5).mpr d.2⟩
    have hf₂_d : f₂ d =
        ⟨(f5₂ y).1.1, mt (ybA2_mem_S₂_case5_iff P b hcomm pre suf hαβ w S5₂ _ (f5₂ y).1.2).mp
          (f5₂ y).2⟩ := by
      simp only [f₂, h5, ↓reduceDIte, y]
    have hf₂_fd : (f₂ (f₂ d)).1 = (f5₂ (f5₂ y)).1.1 := by
      rw [hf₂_d]; simp only [f₂, (f5₂ y).1.2, ↓reduceDIte]
    obtain ⟨hinv, hne, hpi⟩ := hf5₂ y
    have hopp : YBOppInv P b lam d.1 (f₂ d).1 := by
      rw [hf₂_d]; simpa only [ybOppInv_iff, ybPairInvariants_iff, neg_one_mul] using hpi
    exact ⟨Subtype.ext (hf₂_fd.trans (congrArg (fun z : ↑S5₂ᶜ ↦ z.1.1) hinv)),
      fun heq ↦ hne (Subtype.ext (Subtype.ext (by
        have hv := congrArg Subtype.val heq; rw [hf₂_d] at hv; exact hv))),
      hopp⟩
  · let y : {d : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w //
        IsYBCase46Cancel P b pre.length (by simp) d} :=
      ⟨d.1, ybA2_cancel_of_compl₂ P b hcomm pre suf hαβ w S5₂ d h5⟩
    have hf₂_d : f₂ d = ⟨(g₂ y).1, ybA2_not_mem_S₂_of_cancel P b hcomm pre suf hαβ w S5₂
        (g₂ y).1 (g₂ y).2⟩ := by
      simp only [f₂, h5, ↓reduceDIte, y]
    have hn5' : ¬ IsYBCase5 P pre.length (by simp) (g₂ y).1.1.1 := fun h5' ↦
      not_case5_case46 P b h5' <| (isYBCase4Or6_iff P b pre.length (by simp) (g₂ y).1).mpr <|
        ((isYBCase4_or_threeStep_iff_surviving_or_cancel P b hcomm hβα hγ' (g₂ y).1).mpr
          (Or.inr (g₂ y).2))
    have hf₂_fd : (f₂ (f₂ d)).1 = (g₂ (g₂ y)).1 := by
      rw [hf₂_d]; simp only [f₂, hn5', ↓reduceDIte]
    obtain ⟨hinv, hne, hopp⟩ := hg₂ y
    exact ⟨Subtype.ext (hf₂_fd.trans (congrArg Subtype.val hinv)),
      fun heq ↦ hne (Subtype.ext (by
        have hv := congrArg Subtype.val heq; rw [hf₂_d] at hv; exact hv)),
      by rw [hf₂_d]; exact hopp⟩

end GlobalYBA2

section GlobalYB

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem]

omit [P.IsRootSystem] in
/-- **Global type-$A_2$ Yang–Baxter theorem**: patches Cases 1, 2–3, 5, and 4/6 on
`Γ = pre ++ [α, s_α(β), β] ++ suf` and `Ξ = pre ++ [β, s_α(β), α] ++ suf` into subsets `S₁, S₂`,
a bijection `e : S₁ ≃ S₂` satisfying `YBSameInv`, and fixed-point-free involutions on `S₁ᶜ` and
`S₂ᶜ` satisfying `YBOppInv`. -/
theorem exists_yangBaxter_A2_equiv_and_involution
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) (pre suf : List ι) {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    (w : P.weylGroup) :
    let γ := P.reflectionPerm α β
    let L₁ := pre ++ [α, γ, β] ++ suf
    let L₂ := pre ++ [β, γ, α] ++ suf
    ∃ (S₁ : Set (DecoratedWalk P b L₁ w)) (S₂ : Set (DecoratedWalk P b L₂ w))
      (e : S₁ ≃ S₂) (f₁ : ↑S₁ᶜ → ↑S₁ᶜ) (f₂ : ↑S₂ᶜ → ↑S₂ᶜ),
      (∀ d : S₁, YBSameInv P b lam d.1 (e d).1) ∧
      (∀ d : ↑S₁ᶜ, f₁ (f₁ d) = d ∧ f₁ d ≠ d ∧ YBOppInv P b lam d.1 (f₁ d).1) ∧
      (∀ d : ↑S₂ᶜ, f₂ (f₂ d) = d ∧ f₂ d ≠ d ∧ YBOppInv P b lam d.1 (f₂ d).1) := by
  have hΞ : AlcovePath.IsAlcovePath P b lam (pre ++ [β, P.reflectionPerm α β, α] ++ suf) :=
    hΓ.of_yangBaxterStep P b (yangBaxterStep_ybA2 P pre suf hαβ (hcomm α β ▸ hαβ))
  obtain ⟨S5₁, S5₂, e5, f5₁, f5₂, he5, hf5₁, hf5₂⟩ :=
    ybCase5_exists_bij_and_involutions P b hcomm hlam hαβ hΓ w
  obtain ⟨f₁, hf₁⟩ := ybA2_exists_compl_inv₁ P b hcomm hlam pre suf hαβ hΓ w S5₁ f5₁ hf5₁
  obtain ⟨f₂, hf₂⟩ := ybA2_exists_compl_inv₂ P b hcomm hlam pre suf hαβ hΞ w S5₂ f5₂ hf5₂
  exact ⟨ybA2S₁ P b pre suf α β w S5₁, ybA2S₂ P b pre suf α β w S5₂,
    { toFun := ybA2ToFun P b hcomm pre suf hαβ w S5₁ S5₂ e5
      invFun := ybA2InvFun P b hcomm pre suf hαβ w S5₁ S5₂ e5
      left_inv := ybA2InvFun_toFun P b hcomm pre suf hαβ w S5₁ S5₂ e5
      right_inv := ybA2ToFun_invFun P b hcomm pre suf hαβ w S5₁ S5₂ e5 },
    f₁, f₂, ybA2ToFun_sameInv P b hcomm hlam pre suf hαβ hΓ w S5₁ S5₂ e5 he5, hf₁, hf₂⟩

/-- **Global Yang–Baxter theorem**: on a simply-laced irreducible root system, for any `Γ ∈ AP(λ)`
and any Yang–Baxter move `Ξ` obtained from `Γ` via `AlcovePath.YangBaxterStep`, there exist
subsets `S₁ ⊆ DecoratedWalk P b Γ w` and `S₂ ⊆ DecoratedWalk P b Ξ w`, a bijection `e : S₁ ≃ S₂`
preserving all six invariants (`YBSameInv`), and fixed-point-free sign-reversing involutions on
`S₁ᶜ` and `S₂ᶜ` preserving the remaining five invariants (`YBOppInv`). -/
theorem exists_yangBaxter_equiv_and_involution
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hyb : AlcovePath.YangBaxterStep P Γ Ξ) (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (w : P.weylGroup) :
    ∃ (S₁ : Set (DecoratedWalk P b Γ w)) (S₂ : Set (DecoratedWalk P b Ξ w))
      (e : S₁ ≃ S₂) (f₁ : ↑S₁ᶜ → ↑S₁ᶜ) (f₂ : ↑S₂ᶜ → ↑S₂ᶜ),
      (∀ d : S₁, YBSameInv P b lam d.1 (e d).1) ∧
      (∀ d : ↑S₁ᶜ, f₁ (f₁ d) = d ∧ f₁ d ≠ d ∧ YBOppInv P b lam d.1 (f₁ d).1) ∧
      (∀ d : ↑S₂ᶜ, f₂ (f₂ d) = d ∧ f₂ d ≠ d ∧ YBOppInv P b lam d.1 (f₂ d).1) := by
  have hcomm := TauCeti.pairingIn_comm_of_isSimplyLaced P b hsl
  cases hyb with
  | mk pre suf α β m hnonpos hm hord =>
    rcases pairingIn_eq_zero_or_neg_one_of_yangBaxterStep P hcomm hnonpos hm hord with
      ⟨hαβ, rfl⟩ | ⟨hαβ, rfl⟩
    · rw [yangBaxterSeq_two_of_pairingIn_zero P hcomm hαβ] at hΓ ⊢
      rw [yangBaxterSeq_two_of_pairingIn_zero P hcomm (hcomm α β ▸ hαβ)]
      obtain ⟨e, he⟩ := exists_yangBaxter_A1A1_equiv P b hcomm hlam hαβ hΓ w
      refine ⟨Set.univ, Set.univ, (_root_.Equiv.Set.univ _).trans (e.trans
          (_root_.Equiv.Set.univ _).symm),
        fun d ↦ False.elim (d.2 trivial), fun d ↦ False.elim (d.2 trivial),
        fun d ↦ he d.1, fun d ↦ False.elim (d.2 trivial), fun d ↦ False.elim (d.2 trivial)⟩
    · rw [yangBaxterSeq_three_of_pairingIn_neg_one P hαβ (hcomm α β ▸ hαβ)] at hΓ ⊢
      rw [yangBaxterSeq_three_of_pairingIn_neg_one P (hcomm α β ▸ hαβ) hαβ,
        ← TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ]
      exact exists_yangBaxter_A2_equiv_and_involution P b hcomm hlam pre suf hαβ hΓ w

/-- **Yang–Baxter invariance of `walkSum`**: on a simply-laced irreducible root system, applying a
Yang–Baxter move to an alcove path `Γ ∈ AP(λ)` leaves `walkSum` invariant. -/
theorem walkSum_eq_of_yangBaxterStep
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hyb : AlcovePath.YangBaxterStep P Γ Ξ) (hΓ : AlcovePath.IsAlcovePath P b lam Γ)
    (w : P.weylGroup) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w := by
  obtain ⟨S₁, S₂, e, f₁, f₂, he, hf₁, hf₂⟩ :=
    exists_yangBaxter_equiv_and_involution P b hsl hlam hyb hΓ w
  have he' := fun d : S₁ ↦ (ybSameInv_iff P b lam d.1 (e d).1).mp (he d)
  have hf₁' := fun d : ↑S₁ᶜ ↦ (ybOppInv_iff P b lam d.1 (f₁ d).1).mp (hf₁ d).2.2
  have hf₂' := fun d : ↑S₂ᶜ ↦ (ybOppInv_iff P b lam d.1 (f₂ d).1).mp (hf₂ d).2.2
  exact walkSum_eq_of_bij_and_involutions P b hlam S₁ S₂ e
    (fun d ↦ (he' d).1) (fun d ↦ (he' d).2.1) (fun d ↦ (he' d).2.2.1) (fun d ↦ (he' d).2.2.2.1)
    (fun d ↦ (he' d).2.2.2.2.1) (fun d ↦ (he' d).2.2.2.2.2)
    f₁ (fun d ↦ (hf₁ d).1)
    (fun d ↦ (hf₁' d).1) (fun d ↦ (hf₁' d).2.1) (fun d ↦ (hf₁' d).2.2.1)
    (fun d ↦ (hf₁' d).2.2.2.1) (fun d ↦ (hf₁' d).2.2.2.2.1) (fun d ↦ (hf₁' d).2.2.2.2.2)
    f₂ (fun d ↦ (hf₂ d).1)
    (fun d ↦ (hf₂' d).1) (fun d ↦ (hf₂' d).2.1) (fun d ↦ (hf₂' d).2.2.1)
    (fun d ↦ (hf₂' d).2.2.2.1) (fun d ↦ (hf₂' d).2.2.2.2.1) (fun d ↦ (hf₂' d).2.2.2.2.2)

end GlobalYB

end RootPairing.SemiInfiniteFlag
