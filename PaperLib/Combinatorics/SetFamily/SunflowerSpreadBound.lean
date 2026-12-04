module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import PaperLib.Combinatorics.BooleanFunction.ParkPham

/-!
# The Bell–Chueluecha–Warnke Improved Sunflower Bound

This module proves the **Bell–Chueluecha–Warnke sunflower bound** (2021) under standard Lean axioms
by combining the Park–Pham spread threshold theorem with uniform random `2k`-coloring expectation:

1. **Disjoint petals in `R`-spread families (`Finset.exists_disjoint_petals_of_isRSpread`)**:
   for an absolute constant `C₀ > 0` (explicitly `C₀ = 128`), every `R`-spread finite family `𝒜` of
   nonempty finite subsets of `α` of cardinality at most `w` (`1 ≤ k`, `1 ≤ w`,
   `C₀ * k * max 1 (Real.logb 2 w) ≤ R`) contains `k` pairwise disjoint members, proved by
   restricting to `U = 𝒜.biUnion id`, handling `w = 1` on singletons, and for `2 ≤ w` combining
   `BooleanFunction.park_pham_measure_ge_half` at `q = R⁻¹` with exact `p`-biased marginal averaging
   over uniform colorings `χ : ↥U → Fin (2 * k)`.
2. **Bell–Chueluecha–Warnke sunflower theorem (`Finset.exists_sunflower_of_card_ge_bcw`)**:
   for an absolute constant `C > 0` (explicitly `C = 512`), every finite family `ℱ` of sets of
   cardinality at most `w` with `(C * k * max 1 (Real.logb 2 w)) ^ w ≤ (#ℱ : ℝ)` (`1 ≤ k`, `1 ≤ w`)
   contains a `k`-sunflower (`Finset.exists_sunflower_of_card_ge_bcw_max`), specializing for `2 ≤ w`
   to `(C * k * Real.logb 2 w) ^ w ≤ (#ℱ : ℝ)`, while at `w = 1` and `2 ≤ k` the unguarded bound
   `(C * k * Real.logb 2 1) ^ 1 = 0` fails on `{{0}}` over `Fin 1`
   (`Finset.not_exists_sunflower_bcw_unguarded_w_eq_one`).

## Main declarations

- `Finset.exists_disjoint_petals_of_isRSpread`: disjoint-petal existence in `R`-spread families for
  `C₀ * k * max 1 (Real.logb 2 w) ≤ R`.
- `Finset.exists_sunflower_of_card_ge_bcw_max`, `Finset.exists_sunflower_of_card_ge_bcw`:
  Bell–Chueluecha–Warnke sunflower theorems for `1 ≤ w` and `2 ≤ w`.
- `Finset.not_exists_sunflower_bcw_unguarded_w_eq_one`,
  `Finset.not_exists_const_sunflower_bcw_unguarded`: sharpness of the `2 ≤ w` / `max 1 (log₂ w)`
  guard at `w = 1`.
-/

public section

open PaperLib

namespace Finset

section BellChueluechaWarnke

private def colorFiber {X : Type*} [Fintype X] {m : ℕ} (χ : X → Fin m) (i : Fin m) : Finset X :=
  univ.filter fun x ↦ χ x = i

private lemma mem_colorFiber {X : Type*} [Fintype X] {m : ℕ} {χ : X → Fin m} {i : Fin m} {x : X} :
    x ∈ colorFiber χ i ↔ χ x = i := by
  simp [colorFiber]

private lemma disjoint_colorFiber {X : Type*} [Fintype X] {m : ℕ} (χ : X → Fin m)
    {i j : Fin m} (hij : i ≠ j) : Disjoint (colorFiber χ i) (colorFiber χ j) :=
  disjoint_left.mpr fun _ hxi hxj ↦ hij ((mem_colorFiber.mp hxi).symm.trans (mem_colorFiber.mp hxj))

private lemma card_filter_colorFiber_eq {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (i : Fin m) (W : Finset X) :
    #(univ.filter fun χ : X → Fin m ↦ colorFiber χ i = W) =
      (m - 1) ^ (Fintype.card X - #W) := by
  let S : Finset (X → Fin m) := univ.filter fun χ ↦ colorFiber χ i = W
  let C : Finset (Fin m) := univ.erase i
  let e : {χ : X → Fin m // χ ∈ S} ≃ ({x : X // x ∈ Wᶜ} → {j : Fin m // j ∈ C}) :=
    { toFun := fun ⟨χ, hχ⟩ ⟨x, hx⟩ ↦
        ⟨χ x, mem_erase.mpr ⟨fun hci ↦ (mem_compl.mp hx)
          ((mem_filter.mp hχ).2 ▸ mem_colorFiber.mpr hci), mem_univ _⟩⟩
      invFun := fun g ↦
        ⟨fun x ↦ if hx : x ∈ W then i else (g ⟨x, mem_compl.mpr hx⟩).1, by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          ext x
          rw [mem_colorFiber]
          by_cases hx : x ∈ W
          · simp [hx]
          · simp only [hx, ↓reduceDIte, iff_false]
            exact (mem_erase.mp (g ⟨x, mem_compl.mpr hx⟩).2).1⟩
      left_inv := fun ⟨χ, hχ⟩ ↦ Subtype.ext <| funext fun x ↦ by
        dsimp only
        by_cases hx : x ∈ W
        · simp only [hx, ↓reduceDIte]
          exact (mem_colorFiber.mp ((mem_filter.mp hχ).2.symm ▸ hx)).symm
        · simp only [hx, ↓reduceDIte]
      right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hxW : x ∉ W := mem_compl.mp hx
        simp only [hxW, ↓reduceDIte] }
  calc #S = Fintype.card {χ : X → Fin m // χ ∈ S} := (Fintype.card_coe S).symm
    _ = Fintype.card ({x : X // x ∈ Wᶜ} → {j : Fin m // j ∈ C}) := Fintype.card_congr e
    _ = (Fintype.card {j : Fin m // j ∈ C}) ^ Fintype.card {x : X // x ∈ Wᶜ} := Fintype.card_fun
    _ = #C ^ #(Wᶜ) := by rw [Fintype.card_coe, Fintype.card_coe]
    _ = (m - 1) ^ (Fintype.card X - #W) := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, card_compl]

private lemma cast_card_filter_colorFiber_eq {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (W : Finset X) :
    (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i = W) : ℝ) =
      (m : ℝ) ^ Fintype.card X * BooleanFunction.pBiasedWeight (1 / (m : ℝ)) W := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1sub : 1 - 1 / (m : ℝ) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp
  have hpow : (m : ℝ) ^ Fintype.card X = (m : ℝ) ^ #W * (m : ℝ) ^ (Fintype.card X - #W) := by
    rw [← pow_add, Nat.add_sub_of_le (card_le_univ W)]
  rw [card_filter_colorFiber_eq i W, Nat.cast_pow, BooleanFunction.pBiasedWeight_def, h1sub, hpow]
  have h1 : (m : ℝ) ^ #W * (1 / (m : ℝ)) ^ #W = 1 := by
    rw [← mul_pow, mul_one_div_cancel hm_ne, one_pow]
  have h2 : (m : ℝ) ^ (Fintype.card X - #W) *
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (Fintype.card X - #W) =
      ((m - 1 : ℕ) : ℝ) ^ (Fintype.card X - #W) := by
    rw [← mul_pow, mul_div_cancel₀ _ hm_ne]
  calc ((m - 1 : ℕ) : ℝ) ^ (Fintype.card X - #W)
      = 1 * ((m - 1 : ℕ) : ℝ) ^ (Fintype.card X - #W) := (one_mul _).symm
    _ = ((m : ℝ) ^ #W * (1 / (m : ℝ)) ^ #W) *
          ((m : ℝ) ^ (Fintype.card X - #W) *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (Fintype.card X - #W)) := by rw [h1, h2]
    _ = (m : ℝ) ^ #W * (m : ℝ) ^ (Fintype.card X - #W) *
          ((1 / (m : ℝ)) ^ #W * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (Fintype.card X - #W)) := by ring

private lemma cast_card_filter_colorFiber_mem_eq {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i ∈ ℱ) : ℝ) =
      (m : ℝ) ^ Fintype.card X * BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) ℱ := by
  have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset (X → Fin m)))
    (t := (univ : Finset (Finset X))) (g := fun χ ↦ colorFiber χ i)
    (fun _ _ ↦ mem_univ _) (fun χ ↦ if colorFiber χ i ∈ ℱ then (1 : ℝ) else 0)
  have hR : (∑ χ : X → Fin m, if colorFiber χ i ∈ ℱ then (1 : ℝ) else 0) =
      (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i ∈ ℱ) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [← hR, ← hfib, BooleanFunction.pBiasedMeasure_def, mul_sum]
  refine sum_congr rfl fun W _ ↦ ?_
  have hcongr : (∑ χ ∈ univ.filter (fun χ : X → Fin m ↦ colorFiber χ i = W),
        (if colorFiber χ i ∈ ℱ then (1 : ℝ) else 0)) =
      if W ∈ ℱ then (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i = W) : ℝ) else 0 := by
    by_cases hW : W ∈ ℱ
    · simp only [hW, ↓reduceIte]
      rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun χ hχ ↦ by
          simp only [(mem_filter.mp hχ).2, hW, ↓reduceIte],
        sum_const, nsmul_eq_mul, mul_one]
    · simp only [hW, ↓reduceIte]
      exact sum_eq_zero fun χ hχ ↦ by simp only [(mem_filter.mp hχ).2, hW, ↓reduceIte]
  rw [hcongr, cast_card_filter_colorFiber_eq hm i W]
  split_ifs <;> ring

private lemma exists_disjoint_of_pBiasedMeasure_ge_half {X : Type*} [Fintype X]
    {ℋ : Finset (Finset X)} {k : ℕ} (hk : 1 ≤ k) (hne : ∀ S ∈ ℋ, S.Nonempty)
    (hmeas : (1 / 2 : ℝ) ≤ BooleanFunction.pBiasedMeasure (1 / (2 * k : ℝ))
      {W : Finset X | ∃ S ∈ ℋ, S ⊆ W}) :
    ∃ 𝒮 ⊆ ℋ, #𝒮 = k ∧ (𝒮 : Set (Finset X)).Pairwise Disjoint := by
  classical
  let m : ℕ := 2 * k
  have hm : 1 ≤ m := by omega
  let 𝒰 : Set (Finset X) := {W : Finset X | ∃ S ∈ ℋ, S ⊆ W}
  have hm_cast : (m : ℝ) = 2 * (k : ℝ) := by simp [m]
  have hmeas' : (1 / 2 : ℝ) ≤ BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) 𝒰 := by
    simpa [hm_cast] using hmeas
  have hsum_i : (k : ℝ) * (m : ℝ) ^ Fintype.card X ≤
      ∑ i : Fin m, (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i ∈ 𝒰) : ℝ) := by
    have hpow_nonneg : 0 ≤ (m : ℝ) ^ Fintype.card X := by positivity
    calc (k : ℝ) * (m : ℝ) ^ Fintype.card X
        = (m : ℝ) * ((m : ℝ) ^ Fintype.card X * (1 / 2 : ℝ)) := by rw [hm_cast]; ring
      _ ≤ (m : ℝ) * ((m : ℝ) ^ Fintype.card X *
            BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) 𝒰) := by gcongr
      _ = ∑ _i : Fin m, (m : ℝ) ^ Fintype.card X *
            BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) 𝒰 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin m, (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i ∈ 𝒰) : ℝ) :=
            sum_congr rfl fun i _ ↦ (cast_card_filter_colorFiber_mem_eq hm i 𝒰).symm
  have hswap : (∑ i : Fin m, (#(univ.filter fun χ : X → Fin m ↦ colorFiber χ i ∈ 𝒰) : ℝ)) =
      ∑ χ : X → Fin m, (#(univ.filter fun i : Fin m ↦ colorFiber χ i ∈ 𝒰) : ℝ) := by
    simp_rw [card_filter, Nat.cast_sum]
    exact sum_comm
  rw [hswap] at hsum_i
  have hex_χ : ∃ χ : X → Fin m, k ≤ #(univ.filter fun i : Fin m ↦ colorFiber χ i ∈ 𝒰) := by
    by_contra! hall
    have hne_univ : (univ : Finset (X → Fin m)).Nonempty :=
      ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
    have hlt_sum : (∑ χ : X → Fin m, (#(univ.filter fun i : Fin m ↦ colorFiber χ i ∈ 𝒰) : ℝ)) <
        ∑ _χ : X → Fin m, (k : ℝ) :=
      sum_lt_sum_of_nonempty hne_univ fun χ _ ↦ by exact_mod_cast hall χ
    have hrhs : (∑ _χ : X → Fin m, (k : ℝ)) = (k : ℝ) * (m : ℝ) ^ Fintype.card X := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        mul_comm]
    linarith
  obtain ⟨χ₀, hχ₀⟩ := hex_χ
  obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq hχ₀
  have hI_mem : ∀ i : {i // i ∈ I}, ∃ S ∈ ℋ, S ⊆ colorFiber χ₀ i.1 :=
    fun i ↦ (mem_filter.mp (hI_sub i.2)).2
  choose pick hpick_mem hpick_sub using hI_mem
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    by_contra hne_ab
    have hdisj : Disjoint (pick a) (pick b) :=
      (disjoint_colorFiber χ₀ (Subtype.ext_iff.not.mp hne_ab)).mono (hpick_sub a) (hpick_sub b)
    rw [hab, disjoint_self] at hdisj
    exact (hne (pick b) (hpick_mem b)).ne_empty hdisj
  refine ⟨I.attach.image pick, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨a, -, rfl⟩ := mem_image.mp hS
    exact hpick_mem a
  · rw [card_image_of_injective _ hpick_inj, card_attach, hI_card]
  · intro S₁ hS₁ S₂ hS₂ hne₁₂
    obtain ⟨a, -, rfl⟩ := mem_image.mp (mem_coe.mp hS₁)
    obtain ⟨b, -, rfl⟩ := mem_image.mp (mem_coe.mp hS₂)
    have hab : a.1 ≠ b.1 := fun h ↦ hne₁₂ (congrArg pick (Subtype.ext h))
    exact (disjoint_colorFiber χ₀ hab).mono (hpick_sub a) (hpick_sub b)

private lemma exists_disjoint_petals_finite {X : Type*} [Finite X] [DecidableEq X]
    {ℋ : Finset (Finset X)} {R : ℝ} {k w : ℕ}
    (hℋ : ℋ.IsRSpread R) (hA : ∀ S ∈ ℋ, S.Nonempty ∧ #S ≤ w)
    (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hR : 128 * (k : ℝ) * max 1 (Real.logb 2 (w : ℝ)) ≤ R) :
    ∃ 𝒮 ⊆ ℋ, #𝒮 = k ∧ (𝒮 : Set (Finset X)).Pairwise Disjoint := by
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨hRpos, hℋne, hSpread⟩ := isRSpread_iff.mp hℋ
  rcases eq_or_lt_of_le hw with rfl | hw2
  · obtain ⟨S₀, hS₀⟩ := hℋne
    obtain ⟨x₀, hx₀⟩ := (hA S₀ hS₀).1
    have h1le : (1 : ℝ) ≤ (#(ℋ.starAt {x₀}) : ℝ) := by
      have hpos : 1 ≤ #(ℋ.starAt {x₀}) :=
        card_pos.mpr ⟨S₀, mem_starAt.mpr ⟨hS₀, singleton_subset_iff.mpr hx₀⟩⟩
      exact_mod_cast hpos
    have hstar := h1le.trans (hSpread {x₀})
    rw [card_singleton, pow_one] at hstar
    have hRle : R ≤ (#ℋ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hstar hRpos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul] at hmul
    have hmax1 : (1 : ℝ) ≤ max 1 (Real.logb 2 ((1 : ℕ) : ℝ)) := le_max_left _ _
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkle : k ≤ #ℋ := by
      have hkR : (k : ℝ) ≤ (#ℋ : ℝ) := by nlinarith
      exact_mod_cast hkR
    obtain ⟨𝒮, h𝒮ℋ, h𝒮k⟩ := exists_subset_card_eq hkle
    refine ⟨𝒮, h𝒮ℋ, h𝒮k, fun S₁ hS₁ S₂ hS₂ hne₁₂ ↦ ?_⟩
    by_contra hnd
    obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.mp hnd
    have h1 : S₁ = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx₁)
        (by simpa using (hA S₁ (h𝒮ℋ (mem_coe.mp hS₁))).2)).symm
    have h2 : S₂ = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx₂)
        (by simpa using (hA S₂ (h𝒮ℋ (mem_coe.mp hS₂))).2)).symm
    exact hne₁₂ (h1.trans h2.symm)
  · have hw_ge2 : 2 ≤ w := hw2
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hw_ge2)
    have hR' : 128 * (k : ℝ) * Real.logb 2 (w : ℝ) ≤ R := by
      rwa [max_eq_right hlog_ge1] at hR
    set p₀ : ℝ := (64 / Real.log 2) * R⁻¹ * Real.log (w : ℝ)
    have hp₀_eq : p₀ = 64 * Real.logb 2 (w : ℝ) / R := by
      dsimp only [p₀, Real.logb]
      ring
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hp₀_le_target : p₀ ≤ 1 / (2 * (k : ℝ)) := by
      rw [hp₀_eq, div_le_div_iff₀ hRpos (by positivity)]
      linarith
    have htarget_le1 : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hNotSmall : ∀ 𝒢 : Finset (Finset X),
        (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) → (1 / 2 : ℝ) < ∑ T ∈ 𝒢, (R⁻¹) ^ #T := by
      intro 𝒢 hCov
      have hSub : ℋ ⊆ ℋ.starUnion 𝒢 := fun S hS ↦
        let ⟨T, hT, hTS⟩ := hCov S hS
        mem_starUnion.mpr ⟨hS, T, hT, hTS⟩
      have hCardPos : (0 : ℝ) < (#ℋ : ℝ) := by exact_mod_cast hℋne.card_pos
      have hLe : (#ℋ : ℝ) ≤ (∑ T ∈ 𝒢, (R⁻¹) ^ #T) * (#ℋ : ℝ) := calc
        (#ℋ : ℝ) ≤ ∑ T ∈ 𝒢, (#(ℋ.starAt T) : ℝ) := by
          exact_mod_cast (card_le_card hSub).trans (card_starUnion_le_sum ℋ 𝒢)
        _ ≤ ∑ T ∈ 𝒢, (R⁻¹) ^ #T * (#ℋ : ℝ) := sum_le_sum fun T _ ↦ hSpread T
        _ = (∑ T ∈ 𝒢, (R⁻¹) ^ #T) * (#ℋ : ℝ) := (sum_mul ..).symm
      have hOneLe : (1 : ℝ) ≤ ∑ T ∈ 𝒢, (R⁻¹) ^ #T := by nlinarith
      linarith
    have hp₀_nonneg : 0 ≤ p₀ := by
      rw [hp₀_eq]
      positivity
    have hpp := BooleanFunction.park_pham_measure_ge_half ℋ w R⁻¹ hw_ge2 (inv_pos.mpr hRpos)
      (fun S hS ↦ (hA S hS).2) hNotSmall (hp₀_le_target.trans htarget_le1)
    have hUp : IsUpperSet {W : Finset X | ∃ S ∈ ℋ, S ⊆ W} :=
      fun _ _ hSub ⟨S, hS, hSW⟩ ↦ ⟨S, hS, hSW.trans hSub⟩
    have hmeas := hpp.trans (BooleanFunction.monotoneOn_pBiasedMeasure hUp
      ⟨hp₀_nonneg, hp₀_le_target.trans htarget_le1⟩ ⟨by positivity, htarget_le1⟩ hp₀_le_target)
    exact exists_disjoint_of_pBiasedMeasure_ge_half hk (fun S hS ↦ (hA S hS).1)
      (by simpa using hmeas)

private lemma exists_disjoint_petals_of_isRSpread_128 {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {R : ℝ} {k w : ℕ}
    (h𝒜 : 𝒜.IsRSpread R) (hA : ∀ A ∈ 𝒜, A.Nonempty ∧ #A ≤ w)
    (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hR : 128 * (k : ℝ) * max 1 (Real.logb 2 (w : ℝ)) ≤ R) :
    ∃ 𝒮 ⊆ 𝒜, #𝒮 = k ∧ (𝒮 : Set (Finset α)).Pairwise Disjoint := by
  obtain ⟨hRpos, h𝒜ne, hSpread⟩ := isRSpread_iff.mp h𝒜
  let U : Finset α := 𝒜.biUnion id
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let pull : Finset α → Finset {x // x ∈ U} := fun A ↦ A.preimage emb emb.injective.injOn
  have hU : ∀ {A : Finset α}, A ∈ 𝒜 → A ⊆ U :=
    fun hA𝒜 _ hx ↦ mem_biUnion.mpr ⟨_, hA𝒜, hx⟩
  have hmap_pull : ∀ {A : Finset α}, A ∈ 𝒜 → (pull A).map emb = A := by
    intro A hA𝒜
    ext x
    simp only [pull, emb, mem_map, mem_preimage, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hU hA𝒜 hx, hx⟩⟩
  have hinj : Set.InjOn pull ↑𝒜 := fun A hA₁ B hB₁ hEq ↦ by
    rw [← hmap_pull (mem_coe.mp hA₁), ← hmap_pull (mem_coe.mp hB₁), hEq]
  let ℋ : Finset (Finset {x // x ∈ U}) := 𝒜.image pull
  have hℋ_sp : ℋ.IsRSpread R := by
    rw [isRSpread_iff]
    refine ⟨hRpos, h𝒜ne.image pull, fun Z ↦ ?_⟩
    have hstar : #(ℋ.starAt Z) = #(𝒜.starAt (Z.map emb)) := by
      refine card_nbij' (·.map emb) pull ?_ ?_ ?_ ?_
      · intro P hP
        obtain ⟨hPm, hZP⟩ := mem_starAt.mp (mem_coe.mp hP)
        obtain ⟨A, hA𝒜, rfl⟩ := mem_image.mp hPm
        dsimp only
        rw [hmap_pull hA𝒜]
        exact mem_coe.mpr (mem_starAt.mpr ⟨hA𝒜, hmap_pull hA𝒜 ▸ map_subset_map.mpr hZP⟩)
      · intro A hAm
        obtain ⟨hA𝒜, hZA⟩ := mem_starAt.mp (mem_coe.mp hAm)
        exact mem_coe.mpr (mem_starAt.mpr ⟨mem_image_of_mem pull hA𝒜,
          fun x hx ↦ mem_preimage.mpr (hZA (mem_map_of_mem emb hx))⟩)
      · intro P hP
        obtain ⟨A, hA𝒜, rfl⟩ := mem_image.mp (mem_starAt.mp (mem_coe.mp hP)).1
        dsimp only
        rw [hmap_pull hA𝒜]
      · intro A hAm
        exact hmap_pull (mem_starAt.mp (mem_coe.mp hAm)).1
    rw [card_image_of_injOn hinj, hstar, ← card_map emb]
    exact hSpread (Z.map emb)
  have hℋ_A : ∀ S ∈ ℋ, S.Nonempty ∧ #S ≤ w := by
    intro S hS
    obtain ⟨A, hA𝒜, rfl⟩ := mem_image.mp hS
    have hmap := hmap_pull hA𝒜
    obtain ⟨hneA, hleA⟩ := hA A hA𝒜
    refine ⟨?_, ?_⟩
    · rw [← map_nonempty]
      exact hmap.symm ▸ hneA
    · rw [← card_map emb, hmap]
      exact hleA
  obtain ⟨𝒮₀, h𝒮₀ℋ, h𝒮₀k, h𝒮₀disj⟩ := exists_disjoint_petals_finite hℋ_sp hℋ_A hk hw hR
  refine ⟨𝒮₀.image (·.map emb), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨S, hS𝒮₀, rfl⟩ := mem_image.mp hB
    obtain ⟨A, hA𝒜, rfl⟩ := mem_image.mp (h𝒮₀ℋ hS𝒮₀)
    rwa [hmap_pull hA𝒜]
  · rw [card_image_of_injective _ (map_injective emb), h𝒮₀k]
  · intro B₁ hB₁ B₂ hB₂ hne₁₂
    obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp (mem_coe.mp hB₁)
    obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp (mem_coe.mp hB₂)
    have hneS : S₁ ≠ S₂ := fun h ↦ hne₁₂ (congrArg (·.map emb) h)
    refine disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx₁
    obtain ⟨b, hb, hEq⟩ := mem_map.mp hx₂
    exact disjoint_left.mp (h𝒮₀disj (mem_coe.mpr hS₁) (mem_coe.mpr hS₂) hneS) ha
      (emb.injective hEq ▸ hb)

/-- **Disjoint petals in `R`-spread families** (Bell–Chueluecha–Warnke, *Discrete Mathematics*
344 (2021), 112340): there exists an absolute constant `C₀ > 0` such that whenever `𝒜` is an
`R`-spread finite family of nonempty finite subsets of `α` of cardinality at most `w` with `1 ≤ k`,
`1 ≤ w`, and `C₀ * k * max 1 (Real.logb 2 w) ≤ R`, `𝒜` contains `k` pairwise disjoint sets. -/
theorem exists_disjoint_petals_of_isRSpread.{u} :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {α : Type u} [DecidableEq α] {𝒜 : Finset (Finset α)} {R : ℝ} {k w : ℕ},
        𝒜.IsRSpread R →
        (∀ A ∈ 𝒜, A.Nonempty ∧ #A ≤ w) →
        1 ≤ k → 1 ≤ w →
        C₀ * (k : ℝ) * max 1 (Real.logb 2 (w : ℝ)) ≤ R →
        ∃ 𝒮 ⊆ 𝒜, #𝒮 = k ∧ (𝒮 : Set (Finset α)).Pairwise Disjoint :=
  ⟨128, by norm_num, fun h𝒜 hA hk hw hR ↦ exists_disjoint_petals_of_isRSpread_128 h𝒜 hA hk hw hR⟩

private lemma exists_max_heavy_core_link {α : Type*} [DecidableEq α]
    {R : ℝ} (hR : 0 < R) {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    ∃ X : Finset α,
      R⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ) ∧
      (ℱ.starAt X).Nonempty ∧
      (ℱ.linkAt X).IsRSpread R := by
  let U : Finset α := ℱ.biUnion id
  let 𝒞 : Finset (Finset α) :=
    U.powerset.filter fun X ↦ R⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ)
  obtain ⟨X, hXmem, hXmax⟩ := exists_max_image 𝒞 card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), by simp⟩⟩
  have hXheavy : R⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ) := (mem_filter.mp hXmem).2
  have hℱpos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱ.card_pos
  have hXstar_ne : (ℱ.starAt X).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have h0 : R⁻¹ ^ #X * (#ℱ : ℝ) ≤ 0 := by simpa [hemp] using hXheavy
    have hpos : 0 < R⁻¹ ^ #X * (#ℱ : ℝ) := mul_pos (pow_pos (inv_pos.mpr hR) #X) hℱpos
    linarith
  refine ⟨X, hXheavy, hXstar_ne, isRSpread_iff.mpr ⟨hR, ?_, fun Y ↦ ?_⟩⟩
  · rw [← card_pos, card_linkAt]
    exact hXstar_ne.card_pos
  · by_cases hY : Y = ∅
    · subst hY; simp
    · by_cases hdisj : Disjoint X Y
      · have hlt : #X < #(X ∪ Y) := by
          rw [card_union_of_disjoint hdisj]
          exact Nat.lt_add_of_pos_right (nonempty_iff_ne_empty.mpr hY).card_pos
        have hle_XY : (#(ℱ.starAt (X ∪ Y)) : ℝ) ≤ R⁻¹ ^ #(X ∪ Y) * (#ℱ : ℝ) := by
          by_cases hsubU : X ∪ Y ⊆ U
          · have hnot : X ∪ Y ∉ 𝒞 := fun hm ↦ not_lt_of_ge (hXmax (X ∪ Y) hm) hlt
            simp only [𝒞, mem_filter, mem_powerset, hsubU, true_and, not_le] at hnot
            exact hnot.le
          · have hemp : ℱ.starAt (X ∪ Y) = ∅ := eq_empty_iff_forall_notMem.mpr fun A hAm ↦
              hsubU ((mem_starAt.mp hAm).2.trans fun _ hx ↦
                mem_biUnion.mpr ⟨A, (mem_starAt.mp hAm).1, hx⟩)
            rw [hemp, card_empty, Nat.cast_zero]
            exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _) (Nat.cast_nonneg _)
        rw [card_starAt_linkAt_of_disjoint ℱ hdisj, card_linkAt]
        calc (#(ℱ.starAt (X ∪ Y)) : ℝ) ≤ R⁻¹ ^ #(X ∪ Y) * (#ℱ : ℝ) := hle_XY
          _ = R⁻¹ ^ #Y * (R⁻¹ ^ #X * (#ℱ : ℝ)) := by
                rw [card_union_of_disjoint hdisj, pow_add]; ring
          _ ≤ R⁻¹ ^ #Y * (#(ℱ.starAt X) : ℝ) :=
                mul_le_mul_of_nonneg_left hXheavy (pow_nonneg (inv_nonneg.mpr hR.le) #Y)
      · have hemp : (ℱ.linkAt X).starAt Y = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
          hdisj ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
        rw [hemp, card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) #Y) (Nat.cast_nonneg _)

private lemma exists_sunflower_of_card_ge_bcw_max_512 {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k w : ℕ}
    (hk : 1 ≤ k) (hw : 1 ≤ w) (hA : ∀ A ∈ ℱ, #A ≤ w)
    (hcard : (512 * (k : ℝ) * max 1 (Real.logb 2 (w : ℝ))) ^ w ≤ (#ℱ : ℝ)) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  set L : ℝ := max 1 (Real.logb 2 (w : ℝ))
  have hL_ge1 : (1 : ℝ) ≤ L := le_max_left _ _
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set R : ℝ := 256 * (k : ℝ) * L
  have hR_ge1 : (1 : ℝ) ≤ R := by
    dsimp only [R]
    nlinarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have h2w : (2 : ℝ) ≤ 2 ^ w := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hw
  have h2Rw_le : 2 * R ^ w ≤ (#ℱ : ℝ) := by
    have hEq : (512 * (k : ℝ) * L) ^ w = (2 : ℝ) ^ w * R ^ w := by
      dsimp only [R]
      rw [← mul_pow]
      ring_nf
    calc 2 * R ^ w ≤ (2 : ℝ) ^ w * R ^ w :=
          mul_le_mul_of_nonneg_right h2w (pow_nonneg hR_pos.le w)
      _ = (512 * (k : ℝ) * L) ^ w := hEq.symm
      _ ≤ (#ℱ : ℝ) := hcard
  have hℱ_ne : ℱ.Nonempty := by
    have hpos : (0 : ℝ) < (#ℱ : ℝ) := lt_of_lt_of_le (by positivity) h2Rw_le
    exact card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨X, hXheavy, hXstar_ne, hlink_sp⟩ := exists_max_heavy_core_link hR_pos hℱ_ne
  obtain ⟨A₀, hA₀⟩ := hXstar_ne
  have hXw : #X ≤ w :=
    (card_le_card (mem_starAt.mp hA₀).2).trans (hA A₀ (mem_starAt.mp hA₀).1)
  have hinv_pow : R⁻¹ ^ w ≤ R⁻¹ ^ #X :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR_ge1) hXw
  have hlink_ge2 : 2 ≤ #(ℱ.linkAt X) := by
    have hcancel : R⁻¹ ^ w * R ^ w = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hR_pos.ne', one_pow]
    have hreal : (2 : ℝ) ≤ (#(ℱ.linkAt X) : ℝ) := by
      rw [card_linkAt]
      calc (2 : ℝ) = 2 * (R⁻¹ ^ w * R ^ w) := by rw [hcancel, mul_one]
        _ = R⁻¹ ^ w * (2 * R ^ w) := by ring
        _ ≤ R⁻¹ ^ #X * (#ℱ : ℝ) :=
              mul_le_mul hinv_pow h2Rw_le (by positivity) (pow_nonneg (inv_nonneg.mpr hR_pos.le) #X)
        _ ≤ (#(ℱ.starAt X) : ℝ) := hXheavy
    exact_mod_cast hreal
  let 𝒜 : Finset (Finset α) := (ℱ.linkAt X).erase ∅
  have h𝒜_erase_le : #(ℱ.linkAt X) ≤ #𝒜 + 1 := by
    by_cases hemp : ∅ ∈ ℱ.linkAt X
    · exact (card_erase_add_one hemp).ge
    · dsimp only [𝒜]
      rw [erase_eq_of_notMem hemp]
      omega
  have h𝒜_ne : 𝒜.Nonempty := card_pos.mp (by omega)
  have h𝒜_half : (#(ℱ.linkAt X) : ℝ) ≤ 2 * (#𝒜 : ℝ) := by
    have hnat : #(ℱ.linkAt X) ≤ 2 * #𝒜 := by omega
    exact_mod_cast hnat
  have h𝒜_sp : 𝒜.IsRSpread (R / 2) :=
    hlink_sp.half_subfamily (erase_subset ∅ _) h𝒜_ne h𝒜_half
  have h𝒜_prop : ∀ P ∈ 𝒜, P.Nonempty ∧ #P ≤ w := by
    intro P hP
    obtain ⟨hPne, hPlink⟩ := mem_erase.mp hP
    obtain ⟨_, hPUX⟩ := mem_linkAt.mp hPlink
    exact ⟨nonempty_iff_ne_empty.mpr hPne,
      (card_le_card subset_union_left).trans (hA (P ∪ X) hPUX)⟩
  have hR_half : 128 * (k : ℝ) * L ≤ R / 2 := by
    dsimp only [R]
    linarith
  obtain ⟨𝒢, h𝒢𝒜, h𝒢k, h𝒢disj⟩ :=
    exists_disjoint_petals_of_isRSpread_128 h𝒜_sp h𝒜_prop hk hw hR_half
  refine ⟨𝒢.image (X ∪ ·), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨P, hP𝒢, rfl⟩ := mem_image.mp hB
    have hPlink : P ∈ ℱ.linkAt X := mem_of_mem_erase (h𝒢𝒜 hP𝒢)
    rw [union_comm]
    exact (mem_linkAt.mp hPlink).2
  · rw [← h𝒢k]
    refine card_image_of_injOn fun P₁ hP₁ P₂ hP₂ hEq ↦ ?_
    have hd₁ : Disjoint X P₁ :=
      (disjoint_of_mem_linkAt (mem_of_mem_erase (h𝒢𝒜 (mem_coe.mp hP₁)))).symm
    have hd₂ : Disjoint X P₂ :=
      (disjoint_of_mem_linkAt (mem_of_mem_erase (h𝒢𝒜 (mem_coe.mp hP₂)))).symm
    have hs₁ : (X ∪ P₁) \ X = P₁ := union_sdiff_cancel_left hd₁
    have hs₂ : (X ∪ P₂) \ X = P₂ := union_sdiff_cancel_left hd₂
    exact hs₁.symm.trans ((congrArg (· \ X) hEq).trans hs₂)
  · rw [coe_image]
    exact (PaperLib.Sunflower.Pairwise.isSunflower h𝒢disj).image_sup_left X

/-- **Bell–Chueluecha–Warnke sunflower bound (`max 1 (log₂ w)` form for all `w ≥ 1`)**
(Bell, Chueluecha, and Warnke, *Discrete Mathematics* 344 (2021), 112340): there exists an absolute
constant `C > 0` such that for all `1 ≤ k`, `1 ≤ w`, and every finite family `ℱ` of finite subsets
of `α` of cardinality at most `w` satisfying `(C * k * max 1 (Real.logb 2 w)) ^ w ≤ (#ℱ : ℝ)`, `ℱ`
contains a `k`-sunflower. -/
theorem exists_sunflower_of_card_ge_bcw_max.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} [DecidableEq α] {ℱ : Finset (Finset α)} {k w : ℕ},
        1 ≤ k → 1 ≤ w →
        (∀ A ∈ ℱ, #A ≤ w) →
        (C * (k : ℝ) * max 1 (Real.logb 2 (w : ℝ))) ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) :=
  ⟨512, by norm_num, fun hk hw hA hcard ↦ exists_sunflower_of_card_ge_bcw_max_512 hk hw hA hcard⟩

/-- **Bell–Chueluecha–Warnke sunflower bound** (Bell, Chueluecha, and Warnke,
*Discrete Mathematics* 344 (2021), 112340): there exists an absolute constant `C > 0` such that for
all `1 ≤ k`, `2 ≤ w`, and every finite family `ℱ` of finite subsets of `α` of cardinality at most
`w` satisfying `(C * k * Real.logb 2 w) ^ w ≤ (#ℱ : ℝ)`, `ℱ` contains a `k`-sunflower. -/
theorem exists_sunflower_of_card_ge_bcw.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} [DecidableEq α] {ℱ : Finset (Finset α)} {k w : ℕ},
        1 ≤ k → 2 ≤ w →
        (∀ A ∈ ℱ, #A ≤ w) →
        (C * (k : ℝ) * Real.logb 2 (w : ℝ)) ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  obtain ⟨C, hC, hmax⟩ := exists_sunflower_of_card_ge_bcw_max.{u}
  refine ⟨C, hC, fun {α} _ {ℱ} {k w} hk hw hA hcard ↦ ?_⟩
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hw)
  exact hmax hk (by omega) hA (by rwa [max_eq_right hlog_ge1])

/-- **Sharpness of `2 ≤ w` (or `max 1 (log₂ w)`) at `w = 1`**: for any `2 ≤ k` and any `C : ℝ`, on
`Fin 1` at `w = 1` the family `{{0}}` has member size `≤ 1` and satisfies the unguarded inequality
`(C * k * Real.logb 2 1) ^ 1 = 0 ≤ 1 = #({{0}})`, yet contains no `k`-sunflower. -/
theorem not_exists_sunflower_bcw_unguarded_w_eq_one {k : ℕ} (hk : 2 ≤ k) (C : ℝ) :
    (∀ A ∈ ({{(0 : Fin 1)}} : Finset (Finset (Fin 1))), #A ≤ 1) ∧
      (C * (k : ℝ) * Real.logb 2 (1 : ℝ)) ^ 1 ≤
        (#({{(0 : Fin 1)}} : Finset (Finset (Fin 1))) : ℝ) ∧
      ¬ ∃ 𝒮 ⊆ ({{(0 : Fin 1)}} : Finset (Finset (Fin 1))),
        #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin 1))) := by
  refine ⟨fun A hA ↦ by simp [mem_singleton.mp hA], by simp, ?_⟩
  rintro ⟨𝒮, h𝒮, hcard, -⟩
  have hle : #𝒮 ≤ 1 := (card_le_card h𝒮).trans (card_singleton _).le
  omega

/-- Consequently, for `2 ≤ k`, no constant `C > 0` can make the unguarded bound
`(C * k * Real.logb 2 w) ^ w ≤ (#ℱ : ℝ)` valid down to `w = 1` on `Fin 1`. -/
theorem not_exists_const_sunflower_bcw_unguarded {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (ℱ : Finset (Finset (Fin 1))) (w : ℕ),
        1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) →
        (C * (k : ℝ) * Real.logb 2 (w : ℝ)) ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin 1))) := by
  rintro ⟨C, -, hall⟩
  obtain ⟨hA, -, hno⟩ := not_exists_sunflower_bcw_unguarded_w_eq_one hk C
  exact hno (hall {{0}} 1 le_rfl hA (by simp))

end BellChueluechaWarnke

end Finset

end
