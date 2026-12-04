module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

/-!
# Pure-Finite Chernoff Lower Tail and Uniform-to-Biased Coupling

This module establishes the finite $p$-biased lower tail and uniform-to-biased coupling estimates
on `Finset X`:

1. **Pure-finite Chernoff lower tail**: `BooleanFunction.exists_pBiasedMeasure_card_lt_half_lt`
   proves that for `0 < γ ≤ 1` and `0 < ε`, there exists `N` depending only on `(γ, ε)` such that
   on every finite carrier `X : Type u` with `N ≤ Fintype.card X`, the `γ`-biased measure of sets of
   size `< γ * |X| / 2` is `< ε`.
2. **Uniform-to-biased coupling**: `BooleanFunction.pBiasedMeasure_ge_of_upperSet_of_card_eq`
   upgrades a uniform density bound on `s₀`-subsets (`s₀ ≤ min |X| (γ |X| / 2)`) outside an upper
   set `𝒰` together with the Chernoff tail bound to `1 - ε ≤ μ_γ(𝒰)`.

## Main declarations

- `BooleanFunction.exists_pBiasedMeasure_card_lt_half_lt`
- `BooleanFunction.pBiasedMeasure_ge_of_upperSet_of_card_eq`
-/

@[expose] public section

namespace BooleanFunction

open Finset

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp one_ne_zero]

/-- **Pure-finite Chernoff lower tail**: for any `0 < γ ≤ 1` and `0 < ε`, there exists `N : ℕ`
depending only on `(γ, ε)` such that on every finite type `X : Type u` with `N ≤ Fintype.card X`,
`μ_γ({A : Finset X | (#A : ℝ) < γ * Fintype.card X / 2}) < ε`. -/
theorem exists_pBiasedMeasure_card_lt_half_lt.{u} {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X : Type u) [Fintype X], N ≤ Fintype.card X →
      pBiasedMeasure γ {A : Finset X | (#A : ℝ) < γ * (Fintype.card X : ℝ) / 2} < ε := by
  have hCoefPos : 0 < (1 - Real.log 2) * γ / 2 := mul_pos (mul_pos (sub_pos.mpr log_two_lt_one)
    hγ0) (by norm_num)
  let q : ℝ := Real.exp (-((1 - Real.log 2) * γ / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hCoefPos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq1
  refine ⟨N, fun X _ hCard ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card X
  let ℰ : Set (Finset X) := {A : Finset X | (#A : ℝ) < γ * (n : ℝ) / 2}
  let α : ℝ := Real.exp (-Real.log 2 * γ / 2)
  have hα0 : 0 < α := Real.exp_pos _
  have hPowTilt : ∑ A : Finset X, pBiasedWeight γ A * (1 / 2 : ℝ) ^ #A = (1 - γ / 2) ^ n := by
    have hProd := Finset.prod_add (fun _ : X ↦ γ / 2) (fun _ : X ↦ 1 - γ) Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] at hProd
    calc ∑ A : Finset X, pBiasedWeight γ A * (1 / 2 : ℝ) ^ #A
        = ∑ A : Finset X, (∏ _x ∈ A, γ / 2) * ∏ _x ∈ Finset.univ \ A, (1 - γ) :=
          Finset.sum_congr rfl fun A _ ↦ by
            rw [Finset.prod_const, Finset.prod_const,
              Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
              pBiasedWeight_def]; ring
      _ = (γ / 2 + (1 - γ)) ^ n := hProd.symm
      _ = (1 - γ / 2) ^ n := by ring_nf
  have hPoint : ∀ A ∈ ℰ, α ^ n ≤ (1 / 2 : ℝ) ^ #A := fun A hA ↦ by
    have hHalf : (1 / 2 : ℝ) ^ #A = Real.exp (-Real.log 2 * (#A : ℝ)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div], ← Real.exp_nat_mul]; ring_nf
    rw [hHalf, show α ^ n = Real.exp (-Real.log 2 * γ / 2 * (n : ℝ)) by
      dsimp [α]; rw [← Real.exp_nat_mul]; ring_nf, Real.exp_le_exp]
    have hA_lt : (#A : ℝ) < γ * (n : ℝ) / 2 := hA
    nlinarith [Real.log_pos one_lt_two]
  have hMeasMul : pBiasedMeasure γ ℰ * α ^ n ≤ (1 - γ / 2) ^ n := by
    rw [pBiasedMeasure_def, Finset.sum_mul]
    calc (∑ A : Finset X, (if A ∈ ℰ then pBiasedWeight γ A else 0) * α ^ n)
        ≤ ∑ A : Finset X, if A ∈ ℰ then pBiasedWeight γ A * (1 / 2 : ℝ) ^ #A else 0 := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          split_ifs with hA
          · exact mul_le_mul_of_nonneg_left (hPoint A hA) (pBiasedWeight_nonneg ⟨hγ0.le, hγ1⟩ A)
          · simp
      _ ≤ ∑ A : Finset X, pBiasedWeight γ A * (1 / 2 : ℝ) ^ #A := Finset.sum_le_sum fun A _ ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (pBiasedWeight_nonneg ⟨hγ0.le, hγ1⟩ A) (by positivity)
      _ = (1 - γ / 2) ^ n := hPowTilt
  have hExpBound : (1 - γ / 2) ^ n ≤ (Real.exp (-γ / 2)) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ / 2)]) n
  have hQ : Real.exp (-γ / 2) / α = q := by
    dsimp [α, q]; rw [← Real.exp_sub]; congr 1; ring
  calc pBiasedMeasure γ ℰ
      ≤ (Real.exp (-γ / 2)) ^ n / α ^ n :=
        (le_div_iff₀ (pow_pos hα0 n)).mpr (hMeasMul.trans hExpBound)
    _ = q ^ n := by rw [← div_pow, hQ]
    _ ≤ q ^ N := pow_le_pow_of_le_one hq0.le hq1.le hCard
    _ < ε := hN

/-- **Uniform-to-biased coupling**: for an upper set `𝒰` on a finite ground type `X` (`n = |X|`),
if `s₀ ≤ min n (γ n / 2)`, the Chernoff tail is `< ε / 2`, and `ℬ₀` covers every `s₀`-subset
outside `𝒰` with `(#ℬ₀ : ℝ) ≤ (ε / 2) * (n.choose s₀ : ℝ)`, then `1 - ε ≤ μ_γ(𝒰)`. -/
theorem pBiasedMeasure_ge_of_upperSet_of_card_eq {X : Type*} [Fintype X]
    {𝒰 : Set (Finset X)} (h𝒰 : IsUpperSet 𝒰) {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s₀ : ℕ} (hs₀_le : s₀ ≤ Fintype.card X)
    (hs₀_half : (s₀ : ℝ) ≤ γ * (Fintype.card X : ℝ) / 2)
    (hCh : pBiasedMeasure γ {A : Finset X | (#A : ℝ) < γ * (Fintype.card X : ℝ) / 2} < ε / 2)
    {ℬ₀ : Finset (Finset X)}
    (hcov : ∀ B : Finset X, #B = s₀ → B ∉ 𝒰 → B ∈ ℬ₀)
    (hℬ₀ : (#ℬ₀ : ℝ) ≤ (ε / 2) * ((Fintype.card X).choose s₀ : ℝ)) :
    1 - ε ≤ pBiasedMeasure γ 𝒰 := by
  classical
  let n : ℕ := Fintype.card X
  let ℬ : Set (Finset X) := 𝒰ᶜ
  have hℬ_lower : ∀ ⦃A B : Finset X⦄, A ⊆ B → B ∈ ℬ → A ∈ ℬ :=
    fun _ _ hAB hB hAU ↦ hB (h𝒰 hAB hAU)
  let layer : ℕ → Finset (Finset X) :=
    fun s ↦ ((Finset.univ : Finset X).powersetCard s).filter (· ∈ ℬ)
  have hℬs₀_sub : layer s₀ ⊆ ℬ₀ := fun B hB ↦ by
    rw [mem_filter, mem_powersetCard] at hB; exact hcov B hB.1.2 hB.2
  have hLayer_bound : ∀ s : ℕ, s₀ ≤ s → s ≤ n →
      (#(layer s) : ℝ) ≤ (ε / 2) * (n.choose s : ℝ) := by
    intro s hs₀ hs_n
    let P := (layer s).sigma fun A ↦ A.powersetCard s₀
    let Q := (layer s₀).sigma fun B ↦ ((Finset.univ : Finset X) \ B).powersetCard (s - s₀)
    have hInj : Set.InjOn (fun p : Σ A : Finset X, Finset X ↦
        (⟨p.2, p.1 \ p.2⟩ : Σ B : Finset X, Finset X)) P := by
      rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
      rw [mem_coe, Finset.mem_sigma, mem_powersetCard] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have hB : B₁ = B₂ := congrArg Sigma.fst hEq
      have hDiff : A₁ \ B₁ = A₂ \ B₂ := by simpa [hB] using (Sigma.ext_iff.mp hEq).2
      have hA : A₁ = A₂ := by
        rw [← sdiff_union_of_subset hp₁.2.1, ← sdiff_union_of_subset hp₂.2.1, hDiff, hB]
      subst hA hB; rfl
    have hMaps : Set.MapsTo (fun p : Σ A : Finset X, Finset X ↦
        (⟨p.2, p.1 \ p.2⟩ : Σ B : Finset X, Finset X)) P Q := by
      rintro ⟨A, B⟩ hp
      rw [mem_coe, Finset.mem_sigma, mem_filter, mem_powersetCard, mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨_, hAs⟩, hAB⟩, ⟨hBA, hBs₀⟩⟩
      refine mem_coe.mpr (Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, hBs₀⟩, hℬ_lower hBA hAB⟩, mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff (subset_univ A) le_rfl, by rw [card_sdiff_of_subset hBA, hAs, hBs₀]⟩⟩)
    have hCardL : #P = #(layer s) * s.choose s₀ := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun A hA ↦ by
        rw [Finset.card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hA).1).2],
        Finset.sum_const, smul_eq_mul]
    have hCardQ : #Q = #(layer s₀) * (n - s₀).choose (s - s₀) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun B hB ↦ by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ B),
          Finset.card_univ, (mem_powersetCard.mp (mem_filter.mp hB).1).2],
        Finset.sum_const, smul_eq_mul]
    have hNatMul : #(layer s) * s.choose s₀ * n.choose s₀ ≤
        #(layer s₀) * (n.choose s * s.choose s₀) := by
      calc #(layer s) * s.choose s₀ * n.choose s₀
          ≤ #(layer s₀) * (n - s₀).choose (s - s₀) * n.choose s₀ :=
            Nat.mul_le_mul_right _ (hCardL ▸ hCardQ ▸ Finset.card_le_card_of_injOn _ hMaps hInj)
        _ = #(layer s₀) * (n.choose s₀ * (n - s₀).choose (s - s₀)) := by ring
        _ = #(layer s₀) * (n.choose s * s.choose s₀) := by rw [Nat.choose_mul hs₀]
    have hNat : #(layer s) * n.choose s₀ ≤ #(layer s₀) * n.choose s :=
      Nat.le_of_mul_le_mul_right (by linarith [hNatMul]) (Nat.choose_pos hs₀)
    have hChoosePos : (0 : ℝ) < (n.choose s₀ : ℝ) := by exact_mod_cast Nat.choose_pos hs₀_le
    have hSub : (#(layer s₀) : ℝ) ≤ (#ℬ₀ : ℝ) := by exact_mod_cast card_le_card hℬs₀_sub
    have hCast : (#(layer s) : ℝ) * (n.choose s₀ : ℝ) ≤ (#(layer s₀) : ℝ) * (n.choose s : ℝ) := by
      exact_mod_cast hNat
    have hMul : (#(layer s) : ℝ) * (n.choose s₀ : ℝ) ≤
        ((ε / 2) * (n.choose s : ℝ)) * (n.choose s₀ : ℝ) := by
      calc (#(layer s) : ℝ) * (n.choose s₀ : ℝ) ≤ (#(layer s₀) : ℝ) * (n.choose s : ℝ) := hCast
        _ ≤ (#ℬ₀ : ℝ) * (n.choose s : ℝ) := mul_le_mul_of_nonneg_right hSub (Nat.cast_nonneg _)
        _ ≤ ((ε / 2) * (n.choose s₀ : ℝ)) * (n.choose s : ℝ) :=
            mul_le_mul_of_nonneg_right hℬ₀ (Nat.cast_nonneg _)
        _ = ((ε / 2) * (n.choose s : ℝ)) * (n.choose s₀ : ℝ) := by ring
    exact le_of_mul_le_mul_right hMul hChoosePos
  let ℰ_tail : Set (Finset X) := {A : Finset X | (#A : ℝ) < γ * (n : ℝ) / 2}
  let ℬ_big : Set (Finset X) := {A : Finset X | A ∈ ℬ ∧ s₀ ≤ #A}
  have hSubCov : ℬ ⊆ ℰ_tail ∪ ℬ_big := fun A hA ↦ by
    by_cases hs : s₀ ≤ #A
    · exact Or.inr ⟨hA, hs⟩
    · exact Or.inl ((show (#A : ℝ) < (s₀ : ℝ) by exact_mod_cast not_le.mp hs).trans_le hs₀_half)
  have hBigEq :
      pBiasedMeasure γ ℬ_big =
        ∑ s ∈ Finset.Icc s₀ n, (#(layer s) : ℝ) * (γ ^ s * (1 - γ) ^ (n - s)) := by
    rw [pBiasedMeasure_def, ← Finset.sum_filter]
    have hPart : Finset.univ.filter (· ∈ ℬ_big) = (Finset.Icc s₀ n).biUnion layer := by
      ext A; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, mem_powersetCard,
        subset_univ, ℬ_big, layer]
      exact ⟨fun ⟨hA, hs⟩ ↦ ⟨#A, ⟨hs, card_le_univ A⟩, rfl, hA⟩,
        fun ⟨_, ⟨hs, _⟩, rfl, hA⟩ ↦ ⟨hA, hs⟩⟩
    rw [hPart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show ∑ A ∈ layer s, pBiasedWeight γ A = ∑ _A ∈ layer s, γ ^ s * (1 - γ) ^ (n - s) from
        Finset.sum_congr rfl fun A hA ↦ by
          rw [mem_filter, mem_powersetCard] at hA; rw [pBiasedWeight_def, hA.1.2],
        Finset.sum_const, nsmul_eq_mul]
    · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [disjoint_left]
      intro A h₁ h₂; rw [mem_filter, mem_powersetCard] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hBigBound : pBiasedMeasure γ ℬ_big ≤ ε / 2 := by
    rw [hBigEq]
    have hεPos : 0 ≤ ε := by have := pBiasedMeasure_nonneg ⟨hγ0, hγ1⟩ ℰ_tail; linarith
    calc ∑ s ∈ Finset.Icc s₀ n, (#(layer s) : ℝ) * (γ ^ s * (1 - γ) ^ (n - s))
        ≤ ∑ s ∈ Finset.Icc s₀ n, ((ε / 2) * (n.choose s : ℝ)) * (γ ^ s * (1 - γ) ^ (n - s)) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right
            (hLayer_bound s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2)
            (mul_nonneg (pow_nonneg hγ0 s) (pow_nonneg (sub_nonneg.mpr hγ1) _))
      _ ≤ ∑ s ∈ Finset.range (n + 1),
            ((ε / 2) * (n.choose s : ℝ)) * (γ ^ s * (1 - γ) ^ (n - s)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_range.mpr
            (by have := Finset.mem_Icc.mp hs; omega)) fun s _ _ ↦ mul_nonneg
            (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (mul_nonneg (pow_nonneg hγ0 s) (pow_nonneg (sub_nonneg.mpr hγ1) _))
      _ = (ε / 2) * (γ + (1 - γ)) ^ n := by
          rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ε / 2 := by simp
  have hℬ_le : pBiasedMeasure γ ℬ ≤ pBiasedMeasure γ ℰ_tail + pBiasedMeasure γ ℬ_big := by
    have hp : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0, hγ1⟩
    calc pBiasedMeasure γ ℬ
        ≤ pBiasedMeasure γ (ℰ_tail ∪ ℬ_big) := pBiasedMeasure_mono hp hSubCov
      _ ≤ pBiasedMeasure γ ℰ_tail + pBiasedMeasure γ ℬ_big := by
          rw [pBiasedMeasure_def, pBiasedMeasure_def, pBiasedMeasure_def, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun A _ ↦ ?_
          have hw := pBiasedWeight_nonneg hp A
          by_cases h1 : A ∈ ℰ_tail <;> by_cases h2 : A ∈ ℬ_big <;> simp [h1, h2, hw]
  have hCompl := pBiasedMeasure_compl γ 𝒰
  change pBiasedMeasure γ ℬ = 1 - pBiasedMeasure γ 𝒰 at hCompl
  linarith

end BooleanFunction

end
