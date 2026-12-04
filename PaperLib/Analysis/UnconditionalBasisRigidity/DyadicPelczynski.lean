module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicDecomposition
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

/-!
# Combinatorial Pełczyński Decomposition for `dyadicSquareNorm`

This module proves `PolydiscHardy.pelczynski_equiv_of_embeddings`: any quasi-unconditional basis
`(x, ex)` that embeds into a `dyadicSquareNorm p`-equivalent basis `u` (`x ~ u ∘ ι`) and contains
a copy of `u` (`x ∘ η ~ u`) is permutatively equivalent to `u`.
-/

public section

open Finset Function

namespace PolydiscHardy

/-- **Combinatorial Pełczyński bijection theorem for `dyadicSquareNorm p`**:
if `(x, ex)` is a quasi-unconditional basis of a quasi-normed space `X`, `u : DyadicRect d → X`
is quasi-equivalent to `dyadicSquareNorm p` (`0 < p ≤ 2`, `1 ≤ d`), `ι : ℕ ↪ DyadicRect d`
satisfies `x ~ u ∘ ι`, and `η : DyadicRect d ↪ ℕ` satisfies `x ∘ η ~ u`, then there exists a
bijection `π : DyadicRect d ≃ ℕ` such that `u ~ x ∘ π`. -/
theorem pelczynski_equiv_of_embeddings {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    {x : ℕ → X} {ex : ℕ → (X →L[𝕜] 𝕜)} (hx : NormedSpace.IsQuasiUnconditionalBasis x ex)
    (u : DyadicRect d → X)
    (hu_eq : ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c₁ * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u R‖ ∧
      ‖∑ R ∈ F, a R • u R‖ ≤ C₁ * dyadicSquareNorm p F (fun R ↦ ‖a R‖))
    (ι : ℕ ↪ DyadicRect d)
    (hι_eq : ∃ c₂ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c₂ * ‖∑ n ∈ s, a n • u (ι n)‖ ≤ ‖∑ n ∈ s, a n • x n‖ ∧
      ‖∑ n ∈ s, a n • x n‖ ≤ C₂ * ‖∑ n ∈ s, a n • u (ι n)‖)
    (η : DyadicRect d ↪ ℕ)
    (hη_eq : ∃ c₃ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c₃ * ‖∑ R ∈ F, a R • u R‖ ≤ ‖∑ R ∈ F, a R • x (η R)‖ ∧
      ‖∑ R ∈ F, a R • x (η R)‖ ≤ C₃ * ‖∑ R ∈ F, a R • u R‖) :
    ∃ π : DyadicRect d ≃ ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
        c * ‖∑ R ∈ F, a R • x (π R)‖ ≤ ‖∑ R ∈ F, a R • u R‖ ∧
        ‖∑ R ∈ F, a R • u R‖ ≤ C * ‖∑ R ∈ F, a R • x (π R)‖ := by
  classical
  obtain ⟨c₁, hc₁, C₁, hC₁, hu⟩ := hu_eq
  obtain ⟨c₂, hc₂, C₂, hC₂, hι⟩ := hι_eq
  obtain ⟨c₃, hc₃, C₃, hC₃, hη⟩ := hη_eq
  obtain ⟨_, _, K_u, hKu1, hmult⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff x ex).mp hx
  have hKX_pos : 0 < KX := zero_lt_one.trans_le hX.one_le
  have hKu_pos : 0 < K_u := zero_lt_one.trans_le hKu1
  -- Auxiliary: unconditional splitting of finite x-sums across disjoint subsets
  have hsplit_x : ∀ (s₁ s₂ : Finset ℕ) (a : ℕ → 𝕜), Disjoint s₁ s₂ →
      (2 * K_u ^ p)⁻¹ * (‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p) ≤
        ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ ^ p ∧
      ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ ^ p ≤
        (2 * KX) ^ p * (‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p) := by
    intro s₁ s₂ a hdisj
    have hsum_eq : ∑ n ∈ s₁ ∪ s₂, a n • x n = (∑ n ∈ s₁, a n • x n) + (∑ n ∈ s₂, a n • x n) :=
      sum_union hdisj
    have hproj : ∀ t : Finset ℕ, t ⊆ s₁ ∪ s₂ →
        ‖∑ n ∈ t, a n • x n‖ ≤ K_u * ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ := fun t ht ↦ by
      let y := ∑ n ∈ s₁ ∪ s₂, a n • x n
      let β : ℕ → 𝕜 := fun n ↦ if n ∈ t then 1 else 0
      have hβ : ∀ n ∈ s₁ ∪ s₂, ‖β n‖ ≤ 1 := fun n _ ↦ by dsimp [β]; split_ifs <;> simp
      have hrew : ∑ n ∈ s₁ ∪ s₂, (β n * ex n y) • x n = ∑ n ∈ t, a n • x n := by
        rw [← sum_subset ht]
        · refine sum_congr rfl fun n hn ↦ ?_
          have hmem : n ∈ s₁ ∪ s₂ := ht hn
          dsimp only [β]; simp only [hn, ↓reduceIte, one_mul]
          rw [hx.eval_sum (s₁ ∪ s₂) a n]; simp only [hmem, ↓reduceIte]
        · intro n _ hnt; dsimp only [β]; simp [hnt]
      rw [← hrew]; exact hmult y (s₁ ∪ s₂) β hβ
    have hp1 := Real.rpow_le_rpow (hX.norm_nonneg _) (hproj s₁ subset_union_left) hp.le
    have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) (hproj s₂ subset_union_right) hp.le
    rw [Real.mul_rpow hKu_pos.le (hX.norm_nonneg _)] at hp1 hp2'
    have hlow : (2 * K_u ^ p)⁻¹ * (‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p) ≤
        ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ ^ p := by
      have hadd : ‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p ≤
          (2 * K_u ^ p) * ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ ^ p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ (2 * K_u ^ p)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    have hup : ‖∑ n ∈ s₁ ∪ s₂, a n • x n‖ ^ p ≤
        (2 * KX) ^ p * (‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p) := by
      rw [hsum_eq]
      have htri := hX.norm_add_le (∑ n ∈ s₁, a n • x n) (∑ n ∈ s₂, a n • x n)
      have hmax : ‖∑ n ∈ s₁, a n • x n‖ + ‖∑ n ∈ s₂, a n • x n‖ ≤
          2 * max ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖ := by
        linarith [le_max_left ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖,
          le_max_right ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖]
      have hle : ‖(∑ n ∈ s₁, a n • x n) + (∑ n ∈ s₂, a n • x n)‖ ≤
          (2 * KX) * max ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖ := by
        calc ‖(∑ n ∈ s₁, a n • x n) + (∑ n ∈ s₂, a n • x n)‖
            ≤ KX * (‖∑ n ∈ s₁, a n • x n‖ + ‖∑ n ∈ s₂, a n • x n‖) := htri
          _ ≤ KX * (2 * max ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖) :=
              mul_le_mul_of_nonneg_left hmax hKX_pos.le
          _ = (2 * KX) * max ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖ := by ring
      have hpow := Real.rpow_le_rpow (hX.norm_nonneg _) hle hp.le
      rw [Real.mul_rpow (by positivity) (le_trans (hX.norm_nonneg _) (le_max_left _ _))] at hpow
      have hmax_p : (max ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖) ^ p ≤
          ‖∑ n ∈ s₁, a n • x n‖ ^ p + ‖∑ n ∈ s₂, a n • x n‖ ^ p := by
        rcases le_total ‖∑ n ∈ s₁, a n • x n‖ ‖∑ n ∈ s₂, a n • x n‖ with h12 | h21
        · rw [max_eq_right h12]
          linarith [Real.rpow_nonneg (hX.norm_nonneg (∑ n ∈ s₁, a n • x n)) p]
        · rw [max_eq_left h21]
          linarith [Real.rpow_nonneg (hX.norm_nonneg (∑ n ∈ s₂, a n • x n)) p]
      exact hpow.trans (mul_le_mul_of_nonneg_left hmax_p (by positivity))
    exact ⟨hlow, hup⟩
  -- Construct the explicit Pełczyński bijection π : DyadicRect d ≃ ℕ
  let V := {n : ℕ // n ∉ Set.range η}
  let α : DyadicRect d ⊕ V ≃ ℕ :=
    { toFun := fun s ↦ match s with | .inl R => η R | .inr v => v.1
      invFun := fun n ↦ if h : n ∈ Set.range η then .inl (Classical.choose h) else .inr ⟨n, h⟩
      left_inv := fun s ↦ by
        cases s with
        | inl R =>
          have hmem : η R ∈ Set.range η := ⟨R, rfl⟩
          dsimp only; simp only [hmem, ↓reduceDIte]
          congr 1; exact η.injective (Classical.choose_spec hmem)
        | inr v => dsimp only; simp [v.2]
      right_inv := fun n ↦ by
        dsimp only; by_cases h : n ∈ Set.range η
        · simp only [h, ↓reduceDIte]; exact Classical.choose_spec h
        · simp [h] }
  let β : DyadicRect d ⊕ DyadicRect d ≃ DyadicRect d := binarySplitEquiv hd
  let δ : DyadicRect d ⊕ ℕ ≃ DyadicRect d := absorbEquiv hd ι
  let π : DyadicRect d ≃ ℕ :=
    δ.symm.trans (((Equiv.refl (DyadicRect d)).sumCongr α.symm).trans
      ((Equiv.sumAssoc (DyadicRect d) (DyadicRect d) V).symm.trans
        ((β.sumCongr (Equiv.refl V)).trans α)))
  -- Helper: p-th power equivalence between u and dyadicSquarePow
  have hu_pow : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c₁ ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u R‖ ^ p ∧
      ‖∑ R ∈ F, a R • u R‖ ^ p ≤ C₁ ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) := fun F a ↦ by
    rcases hu F a with ⟨h1, h2⟩
    have hp1 := Real.rpow_le_rpow (mul_nonneg hc₁.le (dyadicSquareNorm_nonneg _ _ _)) h1 hp.le
    have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) h2 hp.le
    rw [Real.mul_rpow hc₁.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp1
    rw [Real.mul_rpow hC₁.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp2'
    exact ⟨hp1, hp2'⟩
  have hι_pow : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      (c₂ * c₁) ^ p * dyadicSquarePow p (s.image ι) (fun Q ↦ ‖a (Function.invFun ι Q)‖) ≤
          ‖∑ n ∈ s, a n • x n‖ ^ p ∧
      ‖∑ n ∈ s, a n • x n‖ ^ p ≤
        (C₂ * C₁) ^ p * dyadicSquarePow p (s.image ι) (fun Q ↦ ‖a (Function.invFun ι Q)‖) := by
    intro s a
    let b : DyadicRect d → 𝕜 := fun Q ↦ a (Function.invFun ι Q)
    have hbu : ∑ n ∈ s, a n • u (ι n) = ∑ Q ∈ s.image ι, b Q • u Q := by
      rw [sum_image fun _ _ _ _ h ↦ ι.injective h]
      refine sum_congr rfl fun n _ ↦ ?_
      dsimp only [b]; rw [Function.leftInverse_invFun ι.injective n]
    rcases hι s a with ⟨h1, h2⟩
    rcases hu (s.image ι) b with ⟨h3, h4⟩
    rw [hbu] at h1 h2
    have hlow := (mul_le_mul_of_nonneg_left h3 hc₂.le).trans h1
    have hup := h2.trans (mul_le_mul_of_nonneg_left h4 hC₂.le)
    rw [← mul_assoc] at hlow hup
    have hp1 := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg hc₂.le hc₁.le) (dyadicSquareNorm_nonneg _ _ _))
      hlow hp.le
    have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) hup hp.le
    rw [Real.mul_rpow (mul_nonneg hc₂.le hc₁.le) (dyadicSquareNorm_nonneg _ _ _),
      dyadicSquareNorm_rpow hp] at hp1
    rw [Real.mul_rpow (mul_nonneg hC₂.le hC₁.le) (dyadicSquareNorm_nonneg _ _ _),
      dyadicSquareNorm_rpow hp] at hp2'
    exact ⟨hp1, hp2'⟩
  have hη_pow : ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      (c₃ * c₁) ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • x (η R)‖ ^ p ∧
      ‖∑ R ∈ F, a R • x (η R)‖ ^ p ≤ (C₃ * C₁) ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) := by
    intro F a
    rcases hη F a with ⟨h1, h2⟩
    rcases hu F a with ⟨h3, h4⟩
    have hlow := (mul_le_mul_of_nonneg_left h3 hc₃.le).trans h1
    have hup := h2.trans (mul_le_mul_of_nonneg_left h4 hC₃.le)
    rw [← mul_assoc] at hlow hup
    have hp1 := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg hc₃.le hc₁.le) (dyadicSquareNorm_nonneg _ _ _))
      hlow hp.le
    have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) hup hp.le
    rw [Real.mul_rpow (mul_nonneg hc₃.le hc₁.le) (dyadicSquareNorm_nonneg _ _ _),
      dyadicSquareNorm_rpow hp] at hp1
    rw [Real.mul_rpow (mul_nonneg hC₃.le hC₁.le) (dyadicSquareNorm_nonneg _ _ _),
      dyadicSquareNorm_rpow hp] at hp2'
    exact ⟨hp1, hp2'⟩
  -- Explicit positive constants for the p-th power chain (independent of F, a)
  let L₁ : ℝ := c₁ ^ p * (12 : ℝ)⁻¹
  let U₁ : ℝ := C₁ ^ p * 12
  let M_L : ℝ := min 1 ((C₂ * C₁) ^ p)⁻¹
  let M_U : ℝ := max 1 ((c₂ * c₁) ^ p)⁻¹
  let S_L : ℝ := min 1 (2 * K_u ^ p)⁻¹
  let S_U : ℝ := max 1 ((2 * KX) ^ p)
  let N_L : ℝ := min 1 ((c₃ * c₁) ^ p)
  let N_U : ℝ := max 1 ((C₃ * C₁) ^ p)
  let P_L : ℝ := min (4 : ℝ)⁻¹ 1
  let P_U : ℝ := max 4 1
  let Q_L : ℝ := min ((C₃ * C₁) ^ p)⁻¹ 1
  let Q_U : ℝ := max ((c₃ * c₁) ^ p)⁻¹ 1
  let cPow : ℝ := L₁ * M_L * S_L * N_L * P_L * Q_L * (2 * KX) ^ (-p)
  let CPow : ℝ := U₁ * M_U * S_U * N_U * P_U * Q_U * (2 * K_u ^ p)
  have hcPow : 0 < cPow := by
    dsimp only [cPow, L₁, M_L, S_L, N_L, P_L, Q_L]; positivity
  have hCPow : 0 < CPow := by
    dsimp only [CPow, U₁, M_U, S_U, N_U, P_U, Q_U]; positivity
  refine ⟨π, cPow ^ (1 / p), Real.rpow_pos_of_pos hcPow _,
    CPow ^ (1 / p), Real.rpow_pos_of_pos hCPow _, fun F a ↦ ?_⟩
  -- Decompose F along δ⁻¹ and α⁻¹ into F₁, F₂ ⊆ DyadicRect d and W ⊆ V
  let F₁ : Finset (DyadicRect d) :=
    (F.filter fun R ↦ (δ.symm R).isLeft).image fun R ↦
      match δ.symm R with | .inl Q => Q | .inr _ => R
  let S₂ : Finset ℕ :=
    (F.filter fun R ↦ (δ.symm R).isRight).image fun R ↦
      match δ.symm R with | .inl _ => 0 | .inr n => n
  have hF_split : F = F₁.image (fun R ↦ δ (.inl R)) ∪ S₂.image (fun n ↦ δ (.inr n)) := by
    ext R; simp only [F₁, S₂, mem_union, mem_image, mem_filter]
    constructor
    · intro hR
      rcases hδ : δ.symm R with Q | n
      · refine Or.inl ⟨Q, ⟨R, ⟨hR, by simp [hδ]⟩, by simp [hδ]⟩, ?_⟩
        rw [← hδ]; simp
      · refine Or.inr ⟨n, ⟨R, ⟨hR, by simp [hδ]⟩, by simp [hδ]⟩, ?_⟩
        rw [← hδ]; simp
    · rintro (⟨Q, ⟨R', ⟨hR', hL⟩, hQ⟩, rfl⟩ | ⟨n, ⟨R', ⟨hR', hR⟩, hn⟩, rfl⟩)
      · rcases hδ : δ.symm R' with Q' | m
        · simp only [hδ] at hQ; subst hQ; rw [← hδ]; simpa using hR'
        · simp [hδ] at hL
      · rcases hδ : δ.symm R' with Q' | m
        · simp [hδ] at hR
        · simp only [hδ] at hn; subst hn; rw [← hδ]; simpa using hR'
  let S₂_η : Finset ℕ := S₂.filter fun n ↦ n ∈ Set.range η
  let S₂_V : Finset ℕ := S₂.filter fun n ↦ n ∉ Set.range η
  have hS₂_disj : Disjoint S₂_η S₂_V := disjoint_filter.mpr fun _ _ h hn ↦ hn h
  have hS₂_eq : S₂ = S₂_η ∪ S₂_V := (filter_union_filter_not_eq _ S₂).symm
  let F₂' : Finset (DyadicRect d) :=
    S₂_η.image fun n ↦
      if h : n ∈ Set.range η then Classical.choose h else fun _ ↦ DyadicInterval.root
  have hS₂_η_eq : S₂_η = F₂'.image η := by
    ext n; simp only [F₂', S₂_η, mem_image, mem_filter]
    constructor
    · rintro ⟨hnS, hηn⟩
      exact ⟨Classical.choose hηn, ⟨n, ⟨hnS, hηn⟩, by simp [hηn]⟩, Classical.choose_spec hηn⟩
    · rintro ⟨R, ⟨m, ⟨hmS, hηm⟩, hR⟩, rfl⟩
      simp only [hηm, ↓reduceDIte] at hR
      rw [← hR, Classical.choose_spec hηm]; exact ⟨hmS, hηm⟩
  -- Step 1: ‖∑_{R ∈ F} a R • u R‖^p ≍ D₁ + D_B
  let D₁ : ℝ := dyadicSquarePow p F₁ (fun R ↦ ‖a (δ (.inl R))‖)
  let D_B : ℝ := dyadicSquarePow p (S₂.image ι) (fun Q ↦ ‖a (δ (.inr (Function.invFun ι Q)))‖)
  have hstep1 := dyadicSquarePow_absorbEquiv hd hp hp2 ι F₁ S₂ (fun R ↦ ‖a R‖)
  rw [← hF_split] at hstep1
  have huF := hu_pow F a
  have h1_lo : L₁ * (D₁ + D_B) ≤ ‖∑ R ∈ F, a R • u R‖ ^ p := by
    calc L₁ * (D₁ + D_B) = c₁ ^ p * ((12 : ℝ)⁻¹ * (D₁ + D_B)) := by dsimp [L₁]; ring
      _ ≤ c₁ ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) :=
          mul_le_mul_of_nonneg_left hstep1.1 (by positivity)
      _ ≤ ‖∑ R ∈ F, a R • u R‖ ^ p := huF.1
  have h1_hi : ‖∑ R ∈ F, a R • u R‖ ^ p ≤ U₁ * (D₁ + D_B) := by
    calc ‖∑ R ∈ F, a R • u R‖ ^ p
        ≤ C₁ ^ p * dyadicSquarePow p F (fun R ↦ ‖a R‖) := huF.2
      _ ≤ C₁ ^ p * (12 * (D₁ + D_B)) := mul_le_mul_of_nonneg_left hstep1.2 (by positivity)
      _ = U₁ * (D₁ + D_B) := by dsimp [U₁]; ring
  -- Step 2: D_B ≍ ‖∑_{n ∈ S₂} a (δ (inr n)) • x n‖^p
  let X_S₂ : ℝ := ‖∑ n ∈ S₂, a (δ (.inr n)) • x n‖ ^ p
  have hιS₂ := hι_pow S₂ (fun n ↦ a (δ (.inr n)))
  have h2_lo : M_L * (D₁ + X_S₂) ≤ D₁ + D_B := by
    have hB : ((C₂ * C₁) ^ p)⁻¹ * X_S₂ ≤ D_B := by
      have hmul := mul_le_mul_of_nonneg_left hιS₂.2 (by positivity : (0 : ℝ) ≤ ((C₂ * C₁) ^ p)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    have hD1_nn : 0 ≤ D₁ := dyadicSquarePow_nonneg _ _ _
    have hXS_nn : 0 ≤ X_S₂ := Real.rpow_nonneg (hX.norm_nonneg _) _
    calc M_L * (D₁ + X_S₂) = M_L * D₁ + M_L * X_S₂ := by ring
      _ ≤ 1 * D₁ + ((C₂ * C₁) ^ p)⁻¹ * X_S₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hD1_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hXS_nn)
      _ ≤ D₁ + D_B := by linarith
  have h2_hi : D₁ + D_B ≤ M_U * (D₁ + X_S₂) := by
    have hB : D_B ≤ ((c₂ * c₁) ^ p)⁻¹ * X_S₂ := by
      have hmul := mul_le_mul_of_nonneg_left hιS₂.1 (by positivity : (0 : ℝ) ≤ ((c₂ * c₁) ^ p)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    have hD1_nn : 0 ≤ D₁ := dyadicSquarePow_nonneg _ _ _
    have hXS_nn : 0 ≤ X_S₂ := Real.rpow_nonneg (hX.norm_nonneg _) _
    calc D₁ + D_B ≤ 1 * D₁ + ((c₂ * c₁) ^ p)⁻¹ * X_S₂ := by linarith
      _ ≤ M_U * D₁ + M_U * X_S₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD1_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hXS_nn)
      _ = M_U * (D₁ + X_S₂) := by ring
  -- Step 3: X_S₂ ≍ X_η + X_V
  let X_η : ℝ := ‖∑ n ∈ S₂_η, a (δ (.inr n)) • x n‖ ^ p
  let X_V : ℝ := ‖∑ n ∈ S₂_V, a (δ (.inr n)) • x n‖ ^ p
  have hspS₂ := hsplit_x S₂_η S₂_V (fun n ↦ a (δ (.inr n))) hS₂_disj
  rw [← hS₂_eq] at hspS₂
  have hD1_nn : 0 ≤ D₁ := dyadicSquarePow_nonneg _ _ _
  have hXη_nn : 0 ≤ X_η := Real.rpow_nonneg (hX.norm_nonneg _) _
  have hXV_nn : 0 ≤ X_V := Real.rpow_nonneg (hX.norm_nonneg _) _
  have h3_lo : S_L * (D₁ + X_η + X_V) ≤ D₁ + X_S₂ := by
    calc S_L * (D₁ + X_η + X_V) = S_L * D₁ + S_L * (X_η + X_V) := by ring
      _ ≤ 1 * D₁ + (2 * K_u ^ p)⁻¹ * (X_η + X_V) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hD1_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg hXη_nn hXV_nn))
      _ ≤ D₁ + X_S₂ := by linarith [hspS₂.1]
  have h3_hi : D₁ + X_S₂ ≤ S_U * (D₁ + X_η + X_V) := by
    calc D₁ + X_S₂ ≤ 1 * D₁ + (2 * KX) ^ p * (X_η + X_V) := by linarith [hspS₂.2]
      _ ≤ S_U * D₁ + S_U * (X_η + X_V) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD1_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hXη_nn hXV_nn))
      _ = S_U * (D₁ + X_η + X_V) := by ring
  -- Step 4: X_η ≍ D₂ := dyadicSquarePow p F₂' (fun R ↦ ‖a (δ (inr (η R)))‖)
  let D₂ : ℝ := dyadicSquarePow p F₂' (fun R ↦ ‖a (δ (.inr (η R)))‖)
  have hD2_nn : 0 ≤ D₂ := dyadicSquarePow_nonneg _ _ _
  have hXη_eq : ∑ n ∈ S₂_η, a (δ (.inr n)) • x n = ∑ R ∈ F₂', a (δ (.inr (η R))) • x (η R) := by
    rw [hS₂_η_eq, sum_image fun _ _ _ _ h ↦ η.injective h]
  have hηF₂ := hη_pow F₂' (fun R ↦ a (δ (.inr (η R))))
  rw [← hXη_eq] at hηF₂
  have h4_lo : N_L * (D₁ + D₂ + X_V) ≤ D₁ + X_η + X_V := by
    calc N_L * (D₁ + D₂ + X_V) = N_L * (D₁ + X_V) + N_L * D₂ := by ring
      _ ≤ 1 * (D₁ + X_V) + (c₃ * c₁) ^ p * D₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg hD1_nn hXV_nn))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hD2_nn)
      _ ≤ D₁ + X_η + X_V := by linarith [hηF₂.1]
  have h4_hi : D₁ + X_η + X_V ≤ N_U * (D₁ + D₂ + X_V) := by
    calc D₁ + X_η + X_V ≤ 1 * (D₁ + X_V) + (C₃ * C₁) ^ p * D₂ := by linarith [hηF₂.2]
      _ ≤ N_U * (D₁ + X_V) + N_U * D₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hD1_nn hXV_nn))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hD2_nn)
      _ = N_U * (D₁ + D₂ + X_V) := by ring
  -- Step 5: D₁ + D₂ ≍ D₁₂ via β = binarySplitEquiv hd
  let F₁₂ : Finset (DyadicRect d) :=
    F₁.image (fun R ↦ β (.inl R)) ∪ F₂'.image (fun R ↦ β (.inr R))
  let a₁₂ : DyadicRect d → 𝕜 := fun Q ↦
    match β.symm Q with
    | .inl R => a (δ (.inl R))
    | .inr R => a (δ (.inr (η R)))
  let D₁₂ : ℝ := dyadicSquarePow p F₁₂ (fun Q ↦ ‖a₁₂ Q‖)
  have hD12_nn : 0 ≤ D₁₂ := dyadicSquarePow_nonneg _ _ _
  have hβ12 := dyadicSquarePow_binarySplitEquiv hd hp hp2 F₁ F₂' (fun Q ↦ ‖a₁₂ Q‖)
  have ha12_inl : ∀ R, a₁₂ (binarySplitEquiv hd (.inl R)) = a (δ (.inl R)) := fun R ↦ by
    dsimp [a₁₂, β]; simp
  have ha12_inr : ∀ R, a₁₂ (binarySplitEquiv hd (.inr R)) = a (δ (.inr (η R))) := fun R ↦ by
    dsimp [a₁₂, β]; simp
  simp_rw [ha12_inl, ha12_inr] at hβ12
  have h5_lo : P_L * (D₁₂ + X_V) ≤ D₁ + D₂ + X_V := by
    have hD12 : (4 : ℝ)⁻¹ * D₁₂ ≤ D₁ + D₂ := by linarith [hβ12.2]
    calc P_L * (D₁₂ + X_V) = P_L * D₁₂ + P_L * X_V := by ring
      _ ≤ (4 : ℝ)⁻¹ * D₁₂ + 1 * X_V :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hD12_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hXV_nn)
      _ ≤ D₁ + D₂ + X_V := by linarith
  have h5_hi : D₁ + D₂ + X_V ≤ P_U * (D₁₂ + X_V) := by
    have hD12 : D₁ + D₂ ≤ 4 * D₁₂ := by linarith [hβ12.1]
    calc D₁ + D₂ + X_V ≤ 4 * D₁₂ + 1 * X_V := by linarith
      _ ≤ P_U * D₁₂ + P_U * X_V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD12_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hXV_nn)
      _ = P_U * (D₁₂ + X_V) := by ring
  -- Step 6: D₁₂ ≍ X₁₂ := ‖∑ Q ∈ F₁₂, a₁₂ Q • x (η Q)‖^p
  let X₁₂ : ℝ := ‖∑ Q ∈ F₁₂, a₁₂ Q • x (η Q)‖ ^ p
  have hX12_nn : 0 ≤ X₁₂ := Real.rpow_nonneg (hX.norm_nonneg _) _
  have hη12 := hη_pow F₁₂ a₁₂
  have h6_lo : Q_L * (X₁₂ + X_V) ≤ D₁₂ + X_V := by
    have h12 : ((C₃ * C₁) ^ p)⁻¹ * X₁₂ ≤ D₁₂ := by
      have hmul := mul_le_mul_of_nonneg_left hη12.2 (by positivity : (0 : ℝ) ≤ ((C₃ * C₁) ^ p)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    calc Q_L * (X₁₂ + X_V) = Q_L * X₁₂ + Q_L * X_V := by ring
      _ ≤ ((C₃ * C₁) ^ p)⁻¹ * X₁₂ + 1 * X_V :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hX12_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hXV_nn)
      _ ≤ D₁₂ + X_V := by linarith
  have h6_hi : D₁₂ + X_V ≤ Q_U * (X₁₂ + X_V) := by
    have h12 : D₁₂ ≤ ((c₃ * c₁) ^ p)⁻¹ * X₁₂ := by
      have hmul := mul_le_mul_of_nonneg_left hη12.1 (by positivity : (0 : ℝ) ≤ ((c₃ * c₁) ^ p)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    calc D₁₂ + X_V ≤ ((c₃ * c₁) ^ p)⁻¹ * X₁₂ + 1 * X_V := by linarith
      _ ≤ Q_U * X₁₂ + Q_U * X_V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hX12_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hXV_nn)
      _ = Q_U * (X₁₂ + X_V) := by ring
  -- Step 7: X₁₂ + X_V ≍ ‖∑ R ∈ F, a R • x (π R)‖^p
  have hdisj_final : Disjoint (F₁₂.image η) S₂_V := by
    rw [disjoint_left]; intro n h1 h2
    obtain ⟨Q, _, rfl⟩ := mem_image.mp h1
    exact (mem_filter.mp h2).2 ⟨Q, rfl⟩
  have hπ_inl : ∀ R, π (δ (.inl R)) = η (β (.inl R)) := fun R ↦ by
    dsimp only [π]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl]; rfl
  have hπ_inr_η : ∀ R, π (δ (.inr (η R))) = η (β (.inr R)) := fun R ↦ by
    have hα : α.symm (η R) = .inl R := α.symm_apply_apply (.inl R)
    dsimp only [π]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr, hα, Equiv.sumAssoc_symm_apply_inr_inl, Sum.map_inl]; rfl
  have hπ_inr_V : ∀ m (hm : m ∉ Set.range η), π (δ (.inr m)) = m := fun m hm ↦ by
    have hα : α.symm m = .inr ⟨m, hm⟩ := α.symm_apply_apply (.inr ⟨m, hm⟩)
    dsimp only [π]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr, hα, Equiv.sumAssoc_symm_apply_inr_inr, Equiv.refl_apply]; rfl
  let aπ : ℕ → 𝕜 := fun n ↦ a (π.symm n)
  have hFπ_eq : F.image π = F₁₂.image η ∪ S₂_V := by
    ext n; simp only [mem_image, mem_union, F₁₂, mem_image, S₂_V, mem_filter]
    constructor
    · rintro ⟨R, hR, rfl⟩
      rw [hF_split, mem_union] at hR
      rcases hR with h1 | h2
      · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp h1
        exact Or.inl ⟨β (.inl Q), Or.inl ⟨Q, hQ, rfl⟩, (hπ_inl Q).symm⟩
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp h2
        by_cases hmη : m ∈ Set.range η
        · have hmSη : m ∈ S₂_η := mem_filter.mpr ⟨hm, hmη⟩
          rw [hS₂_η_eq] at hmSη
          obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hmSη
          exact Or.inl ⟨β (.inr Q), Or.inr ⟨Q, hQ, rfl⟩, (hπ_inr_η Q).symm⟩
        · refine Or.inr ?_
          rw [hπ_inr_V m hmη]; exact ⟨hm, hmη⟩
    · rintro (⟨Q, (⟨R₁, hR₁, rfl⟩ | ⟨R₂, hR₂, rfl⟩), rfl⟩ | ⟨hm, hmη⟩)
      · refine ⟨δ (.inl R₁), ?_, hπ_inl R₁⟩
        rw [hF_split]; exact mem_union_left _ (mem_image_of_mem _ hR₁)
      · refine ⟨δ (.inr (η R₂)), ?_, hπ_inr_η R₂⟩
        rw [hF_split]; refine mem_union_right _ (mem_image_of_mem _ ?_)
        have : η R₂ ∈ S₂_η := by rw [hS₂_η_eq]; exact mem_image_of_mem _ hR₂
        exact (mem_filter.mp this).1
      · refine ⟨δ (.inr n), ?_, hπ_inr_V n hmη⟩
        rw [hF_split]; exact mem_union_right _ (mem_image_of_mem _ hm)
  have hsum_final : ∑ R ∈ F, a R • x (π R) = ∑ n ∈ F₁₂.image η ∪ S₂_V, aπ n • x n := by
    rw [← hFπ_eq, sum_image fun _ _ _ _ h ↦ π.injective h]
    exact sum_congr rfl fun R _ ↦ by simp [aπ]
  have hsum_12 : ∑ n ∈ F₁₂.image η, aπ n • x n = ∑ Q ∈ F₁₂, a₁₂ Q • x (η Q) := by
    rw [sum_image fun _ _ _ _ h ↦ η.injective h]
    refine sum_congr rfl fun Q _ ↦ ?_
    congr 1; dsimp only [aπ, a₁₂]
    rcases hβQ : β.symm Q with R₁ | R₂
    · have hQ : Q = β (.inl R₁) := by rw [← hβQ]; simp
      have hπ : π (δ (.inl R₁)) = η Q := by rw [hQ, hπ_inl]
      rw [← hπ, π.symm_apply_apply]
    · have hQ : Q = β (.inr R₂) := by rw [← hβQ]; simp
      have hπ : π (δ (.inr (η R₂))) = η Q := by rw [hQ, hπ_inr_η]
      rw [← hπ, π.symm_apply_apply]
  have hsum_V : ∑ n ∈ S₂_V, aπ n • x n = ∑ n ∈ S₂_V, a (δ (.inr n)) • x n := by
    refine sum_congr rfl fun n hn ↦ ?_
    have hnη : n ∉ Set.range η := (mem_filter.mp hn).2
    have hπ : π (δ (.inr n)) = n := hπ_inr_V n hnη
    congr 1; dsimp only [aπ]; conv_lhs => rw [← hπ, π.symm_apply_apply]
  have hsp7 := hsplit_x (F₁₂.image η) S₂_V aπ hdisj_final
  rw [← hsum_final, hsum_12, hsum_V] at hsp7
  -- Combine all 7 steps and take (1/p)-th roots
  have hpow_lo : cPow * ‖∑ R ∈ F, a R • x (π R)‖ ^ p ≤ ‖∑ R ∈ F, a R • u R‖ ^ p := by
    have h7 : (2 * KX) ^ (-p) * ‖∑ R ∈ F, a R • x (π R)‖ ^ p ≤ X₁₂ + X_V := by
      have hmul := mul_le_mul_of_nonneg_left hsp7.2 (by positivity : (0 : ℝ) ≤ (2 * KX) ^ (-p))
      rwa [← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel,
        Real.rpow_zero, one_mul] at hmul
    have hML : 0 < M_L := by dsimp [M_L]; positivity
    have hSL : 0 < S_L := by dsimp [S_L]; positivity
    have hNL : 0 < N_L := by dsimp [N_L]; positivity
    have hPL : 0 < P_L := by dsimp [P_L]; positivity
    have hQL : 0 < Q_L := by dsimp [Q_L]; positivity
    have hL1 : 0 < L₁ := by dsimp [L₁]; positivity
    calc cPow * ‖∑ R ∈ F, a R • x (π R)‖ ^ p
        = L₁ * (M_L * (S_L * (N_L * (P_L * (Q_L *
            ((2 * KX) ^ (-p) * ‖∑ R ∈ F, a R • x (π R)‖ ^ p)))))) := by dsimp [cPow]; ring
      _ ≤ L₁ * (M_L * (S_L * (N_L * (P_L * (Q_L * (X₁₂ + X_V)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h7 hQL.le) hPL.le) hNL.le) hSL.le) hML.le) hL1.le
      _ ≤ L₁ * (M_L * (S_L * (N_L * (P_L * (D₁₂ + X_V))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6_lo hPL.le)
              hNL.le) hSL.le) hML.le) hL1.le
      _ ≤ L₁ * (M_L * (S_L * (N_L * (D₁ + D₂ + X_V)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h5_lo hNL.le) hSL.le) hML.le) hL1.le
      _ ≤ L₁ * (M_L * (S_L * (D₁ + X_η + X_V))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4_lo hSL.le) hML.le) hL1.le
      _ ≤ L₁ * (M_L * (D₁ + X_S₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3_lo hML.le) hL1.le
      _ ≤ L₁ * (D₁ + D_B) := mul_le_mul_of_nonneg_left h2_lo hL1.le
      _ ≤ ‖∑ R ∈ F, a R • u R‖ ^ p := h1_lo
  have hpow_hi : ‖∑ R ∈ F, a R • u R‖ ^ p ≤ CPow * ‖∑ R ∈ F, a R • x (π R)‖ ^ p := by
    have h7 : X₁₂ + X_V ≤ (2 * K_u ^ p) * ‖∑ R ∈ F, a R • x (π R)‖ ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hsp7.1 (by positivity : (0 : ℝ) ≤ 2 * K_u ^ p)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    have hMU : 0 < M_U := by dsimp [M_U]; positivity
    have hSU : 0 < S_U := by dsimp [S_U]; positivity
    have hNU : 0 < N_U := by dsimp [N_U]; positivity
    have hPU : 0 < P_U := by dsimp [P_U]; positivity
    have hQU : 0 < Q_U := by dsimp [Q_U]; positivity
    have hU1 : 0 < U₁ := by dsimp [U₁]; positivity
    calc ‖∑ R ∈ F, a R • u R‖ ^ p
        ≤ U₁ * (D₁ + D_B) := h1_hi
      _ ≤ U₁ * (M_U * (D₁ + X_S₂)) := mul_le_mul_of_nonneg_left h2_hi hU1.le
      _ ≤ U₁ * (M_U * (S_U * (D₁ + X_η + X_V))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3_hi hMU.le) hU1.le
      _ ≤ U₁ * (M_U * (S_U * (N_U * (D₁ + D₂ + X_V)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4_hi hSU.le) hMU.le) hU1.le
      _ ≤ U₁ * (M_U * (S_U * (N_U * (P_U * (D₁₂ + X_V))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h5_hi hNU.le) hSU.le) hMU.le) hU1.le
      _ ≤ U₁ * (M_U * (S_U * (N_U * (P_U * (Q_U * (X₁₂ + X_V)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6_hi hPU.le)
              hNU.le) hSU.le) hMU.le) hU1.le
      _ ≤ U₁ * (M_U * (S_U * (N_U * (P_U * (Q_U *
            ((2 * K_u ^ p) * ‖∑ R ∈ F, a R • x (π R)‖ ^ p)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h7 hQU.le) hPU.le) hNU.le) hSU.le) hMU.le) hU1.le
      _ = CPow * ‖∑ R ∈ F, a R • x (π R)‖ ^ p := by dsimp [CPow]; ring
  constructor
  · have hr := Real.rpow_le_rpow
      (mul_nonneg hcPow.le (Real.rpow_nonneg (hX.norm_nonneg _) _)) hpow_lo (one_div_pos.mpr hp).le
    rwa [Real.mul_rpow hcPow.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
      ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
  · have hr := Real.rpow_le_rpow
      (Real.rpow_nonneg (hX.norm_nonneg _) _) hpow_hi (one_div_pos.mpr hp).le
    rwa [Real.mul_rpow hCPow.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
      ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr

end PolydiscHardy

end
