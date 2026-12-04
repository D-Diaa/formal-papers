module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.RookCoupling

/-!
# Uniform Word-Pair Block Expectations via Rook-Matrix Coupling

This module transfers the permutation-LIS asymptotics (`TauCeti.rookLcsMean_le_six_sqrt`,
`TauCeti.rookLcsMean_sandwich`) from rook grids to uniform random word pairs
`(u, v) ∈ (Fin H → α) × (Fin W → α)` over any finite nonempty alphabet `α` of cardinality
`k = Fintype.card α`:

1. **Pinned-coordinate fiber cardinalities (`card_wordPair_pin1`, `card_wordPair_pin2_uv`,
   `card_wordPair_pin2_uu`, `card_wordPair_pin3_uv`)**: computes exact `k ^ (H + W - d)` match-fiber
   sizes via `Function.update` product bijections without subtraction preconditions.
2. **Pairwise-independent match statistics and non-rook collision bounds
   (`wordPair_matchCount_mean_var`, `wordPair_nonRook_prob_le`, `wordPair_nonRook_count_le`)**:
   proves `𝔼[X] = H * W / k`, `Var(X) ≤ H * W / k`, and bounds `𝔼[X · 1_{¬ IsRookGrid}]` by
   `H * W * (H + W) / k ^ 2 + H ^ 2 * W ^ 2 * (H + W) / k ^ 3`.
3. **Rectangular upper and square lower block expectation bounds
   (`TauCeti.wordLcs_block_expected_le`, `TauCeti.wordLcs_block_expected_square_ge`)**: derives
   universal rectangular upper bounds and macro-block square `(2 - ε) * L / √k` lower bounds for
   `𝔼[wordLcsLen u v]`.

## Main declarations

- `TauCeti.wordLcs_block_expected_le`
- `TauCeti.wordLcs_block_expected_square_ge`
-/

@[expose] public section

open Finset Function Set

namespace TauCeti

section WordPairBlockBounds

private noncomputable def wordPairAvg {α : Type*} [Fintype α] {H W : ℕ}
    (f : (Fin H → α) → (Fin W → α) → ℝ) : ℝ :=
  (∑ u : Fin H → α, ∑ v : Fin W → α, f u v) /
    ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W)

private lemma wordPairAvg_nonneg {α : Type*} [Fintype α] {H W : ℕ}
    {f : (Fin H → α) → (Fin W → α) → ℝ} (hf : ∀ u v, 0 ≤ f u v) :
    0 ≤ wordPairAvg f :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hf u v) (by positivity)

private lemma wordPairAvg_mono {α : Type*} [Fintype α] {H W : ℕ}
    {f g : (Fin H → α) → (Fin W → α) → ℝ} (hfg : ∀ u v, f u v ≤ g u v) :
    wordPairAvg f ≤ wordPairAvg g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hfg u v) (by positivity)

private lemma wordPairAvg_add {α : Type*} [Fintype α] {H W : ℕ}
    (f g : (Fin H → α) → (Fin W → α) → ℝ) :
    wordPairAvg (fun u v ↦ f u v + g u v) = wordPairAvg f + wordPairAvg g := by
  unfold wordPairAvg
  simp_rw [Finset.sum_add_distrib]
  rw [add_div]

private lemma wordPairAvg_const {α : Type*} [Fintype α] [Nonempty α] {H W : ℕ} (c : ℝ) :
    wordPairAvg (fun (_ : Fin H → α) (_ : Fin W → α) ↦ c) = c := by
  unfold wordPairAvg
  have hk : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  field_simp [hk.ne']

private lemma wordPairAvg_sum {α ι : Type*} [Fintype α] {H W : ℕ} (s : Finset ι)
    (f : ι → (Fin H → α) → (Fin W → α) → ℝ) :
    wordPairAvg (fun u v ↦ ∑ x ∈ s, f x u v) = ∑ x ∈ s, wordPairAvg (f x) := by
  unfold wordPairAvg
  have hswap : (∑ u : Fin H → α, ∑ v : Fin W → α, ∑ x ∈ s, f x u v) =
      ∑ x ∈ s, ∑ u : Fin H → α, ∑ v : Fin W → α, f x u v :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private lemma wordPairAvg_filter_card {α : Type*} [Fintype α] {H W : ℕ}
    (P : (Fin H → α) × (Fin W → α) → Prop) [DecidablePred P] :
    wordPairAvg (fun u v ↦ if P (u, v) then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) /
        ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W) := by
  unfold wordPairAvg
  congr 1
  dsimp only
  rw [← Fintype.sum_prod_type (f := fun p ↦ if P p then (1 : ℝ) else 0), Finset.card_filter,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

private lemma card_wordPair_pin1 {α : Type*} [Fintype α] [DecidableEq α] {H W : ℕ}
    (i : Fin H) (j : Fin W) :
    (Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i = uv.2 j)).card *
        Fintype.card α =
      (Fintype.card α) ^ H * (Fintype.card α) ^ W := by
  let S := Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i = uv.2 j)
  let e : S × α ≃ (Fin H → α) × (Fin W → α) :=
    { toFun := fun p ↦ (Function.update p.1.1.1 i p.2, p.1.1.2)
      invFun := fun uv ↦
        (⟨(Function.update uv.1 i (uv.2 j), uv.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i (uv.2 j) uv.1⟩⟩,
          uv.1 i)
      left_inv := fun ⟨⟨⟨u, v⟩, huv⟩, x⟩ ↦ by
        have hij : u i = v j := (Finset.mem_filter.mp huv).2
        ext1
        · apply Subtype.ext; apply Prod.ext
          · ext idx; by_cases h : idx = i <;> simp [h, hij]
          · rfl
        · simp
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · ext idx; by_cases h : idx = i <;> simp [h]
        · rfl }
  have hc := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

private lemma card_wordPair_pin2_uv {α : Type*} [Fintype α] [DecidableEq α] {H W : ℕ}
    (i : Fin H) {j c' : Fin W} (hc' : c' ≠ j) :
    (Finset.univ.filter
        (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i = uv.2 j ∧ uv.2 c' = uv.2 j)).card *
        (Fintype.card α) ^ 2 =
      (Fintype.card α) ^ H * (Fintype.card α) ^ W := by
  let S := Finset.univ.filter
    (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i = uv.2 j ∧ uv.2 c' = uv.2 j)
  let e : S × (α × α) ≃ (Fin H → α) × (Fin W → α) :=
    { toFun := fun p ↦ (Function.update p.1.1.1 i p.2.1, Function.update p.1.1.2 c' p.2.2)
      invFun := fun uv ↦
        (⟨(Function.update uv.1 i (uv.2 j), Function.update uv.2 c' (uv.2 j)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Function.update_of_ne hc'.symm]⟩⟩,
          (uv.1 i, uv.2 c'))
      left_inv := fun ⟨⟨⟨u, v⟩, huv⟩, ⟨x, y⟩⟩ ↦ by
        rcases (Finset.mem_filter.mp huv).2 with ⟨h1, h2⟩
        dsimp only at h1 h2
        have hne : j ≠ c' := hc'.symm
        ext1
        · apply Subtype.ext; apply Prod.ext
          · ext idx
            by_cases h : idx = i
            · subst h; simp [hne, h1.symm]
            · simp [h]
          · ext idx
            by_cases h : idx = c'
            · subst h; simp [hne, h2.symm]
            · simp [h]
        · simp
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · ext idx; by_cases h : idx = i <;> simp [h]
        · ext idx; by_cases h : idx = c' <;> simp [h] }
  have hc := Fintype.card_congr e
  simpa only [sq, mul_assoc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] using hc

private lemma card_wordPair_pin2_uu {α : Type*} [Fintype α] [DecidableEq α] {H W : ℕ}
    {i₁ i₂ : Fin H} (hi : i₁ ≠ i₂) (j₁ j₂ : Fin W) :
    (Finset.univ.filter
        (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i₁ = uv.2 j₁ ∧ uv.1 i₂ = uv.2 j₂)).card *
        (Fintype.card α) ^ 2 =
      (Fintype.card α) ^ H * (Fintype.card α) ^ W := by
  let S := Finset.univ.filter
    (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i₁ = uv.2 j₁ ∧ uv.1 i₂ = uv.2 j₂)
  let e : S × (α × α) ≃ (Fin H → α) × (Fin W → α) :=
    { toFun := fun p ↦ (Function.update (Function.update p.1.1.1 i₁ p.2.1) i₂ p.2.2, p.1.1.2)
      invFun := fun uv ↦
        (⟨(Function.update (Function.update uv.1 i₁ (uv.2 j₁)) i₂ (uv.2 j₂), uv.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Function.update_of_ne hi]⟩⟩,
          (uv.1 i₁, uv.1 i₂))
      left_inv := fun ⟨⟨⟨u, v⟩, huv⟩, ⟨x, y⟩⟩ ↦ by
        rcases (Finset.mem_filter.mp huv).2 with ⟨h1, h2⟩
        dsimp only at h1 h2
        ext1
        · apply Subtype.ext; apply Prod.ext
          · ext idx
            by_cases ha : idx = i₂
            · subst ha; simp [h2.symm]
            · by_cases hb : idx = i₁
              · subst hb; simp [Function.update_of_ne hi, h1.symm]
              · simp [ha, hb]
          · rfl
        · simp [Function.update_of_ne hi]
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · ext idx
          by_cases ha : idx = i₂
          · subst ha; simp
          · by_cases hb : idx = i₁
            · subst hb; simp [Function.update_of_ne hi]
            · simp [ha, hb]
        · rfl }
  have hc := Fintype.card_congr e
  simpa only [sq, mul_assoc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] using hc

private lemma card_wordPair_pin3_uv {α : Type*} [Fintype α] [DecidableEq α] {H W : ℕ}
    {i r : Fin H} (hr : r ≠ i) {j c' c'' : Fin W} (hc'j : c' ≠ j) (hc'c'' : c' ≠ c'') :
    (Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
        uv.1 i = uv.2 j ∧ uv.1 r = uv.2 c'' ∧ uv.2 c' = uv.2 c'')).card *
        (Fintype.card α) ^ 3 =
      (Fintype.card α) ^ H * (Fintype.card α) ^ W := by
  let S := Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
    uv.1 i = uv.2 j ∧ uv.1 r = uv.2 c'' ∧ uv.2 c' = uv.2 c'')
  let e : S × (α × α × α) ≃ (Fin H → α) × (Fin W → α) :=
    { toFun := fun p ↦
        (Function.update (Function.update p.1.1.1 i p.2.1) r p.2.2.1,
          Function.update p.1.1.2 c' p.2.2.2)
      invFun := fun uv ↦
        (⟨(Function.update (Function.update uv.1 i (uv.2 j)) r (uv.2 c''),
            Function.update uv.2 c' (uv.2 c'')),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Function.update_of_ne hr.symm, Function.update_of_ne hc'j.symm,
              Function.update_of_ne hc'c''.symm]⟩⟩,
          (uv.1 i, uv.1 r, uv.2 c'))
      left_inv := fun ⟨⟨⟨u, v⟩, huv⟩, ⟨x, y, z⟩⟩ ↦ by
        rcases (Finset.mem_filter.mp huv).2 with ⟨h1, h2, h3⟩
        dsimp only at h1 h2 h3
        ext1
        · apply Subtype.ext; apply Prod.ext
          · ext idx
            by_cases ha : idx = r
            · subst ha; simp [Function.update_of_ne hc'c''.symm, h2.symm]
            · by_cases hb : idx = i
              · subst hb; simp [Function.update_of_ne hr.symm, Function.update_of_ne hc'j.symm,
                  h1.symm]
              · simp [ha, hb]
          · ext idx
            by_cases ha : idx = c'
            · subst ha; simp [Function.update_of_ne hc'c''.symm, h3.symm]
            · simp [ha]
        · simp [Function.update_of_ne hr.symm]
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · ext idx
          by_cases ha : idx = r
          · subst ha; simp
          · by_cases hb : idx = i
            · subst hb; simp [Function.update_of_ne hr.symm]
            · simp [ha, hb]
        · ext idx; by_cases ha : idx = c' <;> simp [ha] }
  have hc := Fintype.card_congr e
  have hp3 : (Fintype.card α) ^ 3 = Fintype.card α * (Fintype.card α * Fintype.card α) := by ring
  rw [hp3, ← mul_assoc, ← mul_assoc]
  simpa only [mul_assoc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] using hc

private lemma wordPair_swap_filter_card {α : Type*} [Fintype α] {H W : ℕ}
    (P : (Fin H → α) × (Fin W → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun vu : (Fin W → α) × (Fin H → α) ↦ P (vu.2, vu.1))).card := by
  refine Finset.card_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_
  · intro uv huv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2⟩
  · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro vu hvu
    exact ⟨(vu.2, vu.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvu).2⟩,
      rfl⟩

private lemma wordPair_matchCount_mean_var {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (H W : ℕ) :
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ (boolGridCount (matchGrid u v) : ℝ)) =
        (H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ) ∧
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        ((boolGridCount (matchGrid u v) : ℝ) -
          (H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) ^ 2) ≤
        (H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ) := by
  set k : ℕ := Fintype.card α
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcnt : ∀ (u : Fin H → α) (v : Fin W → α),
      (boolGridCount (matchGrid u v) : ℝ) =
        ∑ q : Fin H × Fin W, if u q.1 = v q.2 then (1 : ℝ) else 0 := by
    intro u v
    rw [boolGridCount_def, Fintype.sum_prod_type]
    simp_rw [boolVecCount_def, matchGrid_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : u i = v j <;> simp [h]
  have hpin1_avg : ∀ q : Fin H × Fin W,
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ if u q.1 = v q.2 then (1 : ℝ) else 0) =
        1 / (k : ℝ) := by
    intro q
    rw [wordPairAvg_filter_card (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 q.1 = uv.2 q.2)]
    have hc : (((Finset.univ.filter
          (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 q.1 = uv.2 q.2)).card : ℝ) * (k : ℝ)) =
        (k : ℝ) ^ H * (k : ℝ) ^ W := by exact_mod_cast card_wordPair_pin1 q.1 q.2
    rw [div_eq_div_iff (by positivity) hk_pos.ne']
    linarith [hc]
  have hmean : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      (boolGridCount (matchGrid u v) : ℝ)) = (H : ℝ) * (W : ℝ) / (k : ℝ) := by
    simp_rw [hcnt]
    rw [wordPairAvg_sum]
    simp_rw [hpin1_avg]
    simp [div_eq_mul_inv, mul_assoc]
  refine ⟨hmean, ?_⟩
  set μ : ℝ := (H : ℝ) * (W : ℝ) / (k : ℝ)
  have hpin2_avg : ∀ q₁ q₂ : Fin H × Fin W, q₁ ≠ q₂ →
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if u q₁.1 = v q₁.2 ∧ u q₂.1 = v q₂.2 then (1 : ℝ) else 0) = 1 / (k : ℝ) ^ 2 := by
    intro q₁ q₂ hne
    rw [wordPairAvg_filter_card
      (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 q₁.1 = uv.2 q₁.2 ∧ uv.1 q₂.1 = uv.2 q₂.2)]
    by_cases hi : q₁.1 = q₂.1
    · have hj : q₂.2 ≠ q₁.2 := fun hj_eq ↦ hne (Prod.ext hi hj_eq.symm)
      have heq_f : Finset.univ.filter
          (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 q₁.1 = uv.2 q₁.2 ∧ uv.1 q₂.1 = uv.2 q₂.2) =
          Finset.univ.filter
            (fun uv : (Fin H → α) × (Fin W → α) ↦
              uv.1 q₁.1 = uv.2 q₁.2 ∧ uv.2 q₂.2 = uv.2 q₁.2) := by
        ext uv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm.trans h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2.symm⟩⟩
      rw [heq_f]
      have hc : (((Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
            uv.1 q₁.1 = uv.2 q₁.2 ∧ uv.2 q₂.2 = uv.2 q₁.2)).card : ℝ) * (k : ℝ) ^ 2) =
          (k : ℝ) ^ H * (k : ℝ) ^ W := by exact_mod_cast card_wordPair_pin2_uv q₁.1 hj
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith [hc]
    · have hc : (((Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
            uv.1 q₁.1 = uv.2 q₁.2 ∧ uv.1 q₂.1 = uv.2 q₂.2)).card : ℝ) * (k : ℝ) ^ 2) =
          (k : ℝ) ^ H * (k : ℝ) ^ W := by exact_mod_cast card_wordPair_pin2_uu hi q₁.2 q₂.2
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith [hc]
  have hsq_le : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      (boolGridCount (matchGrid u v) : ℝ) ^ 2) ≤ μ + μ ^ 2 := by
    have hexp : ∀ (u : Fin H → α) (v : Fin W → α),
        (boolGridCount (matchGrid u v) : ℝ) ^ 2 =
          ∑ q₁ : Fin H × Fin W, ((if u q₁.1 = v q₁.2 then (1 : ℝ) else 0) +
            ∑ q₂ ∈ Finset.univ.erase q₁,
              if u q₁.1 = v q₁.2 ∧ u q₂.1 = v q₂.2 then (1 : ℝ) else 0) := by
      intro u v
      rw [sq, hcnt u v, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
      congr 1
      · by_cases h : u q₁.1 = v q₁.2 <;> simp [h]
      · refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
        by_cases h1 : u q₁.1 = v q₁.2 <;> by_cases h2 : u q₂.1 = v q₂.2 <;> simp [h1, h2]
    simp_rw [hexp]
    rw [wordPairAvg_sum]
    have hinner : ∀ q₁ : Fin H × Fin W,
        wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          (if u q₁.1 = v q₁.2 then (1 : ℝ) else 0) +
            ∑ q₂ ∈ Finset.univ.erase q₁,
              if u q₁.1 = v q₁.2 ∧ u q₂.1 = v q₂.2 then (1 : ℝ) else 0) ≤
          1 / (k : ℝ) + ((H : ℝ) * (W : ℝ)) / (k : ℝ) ^ 2 := by
      intro q₁
      rw [wordPairAvg_add, hpin1_avg q₁, wordPairAvg_sum]
      have hs : (∑ x ∈ Finset.univ.erase q₁,
            wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
              if u q₁.1 = v q₁.2 ∧ u x.1 = v x.2 then (1 : ℝ) else 0)) ≤
          ((H : ℝ) * (W : ℝ)) / (k : ℝ) ^ 2 := by
        refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 2) fun q₂ hq₂ ↦
          (hpin2_avg q₁ q₂ (Finset.mem_erase.mp hq₂).1.symm).le).trans ?_
        rw [nsmul_eq_mul, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hcard : ((Finset.univ.erase q₁).card : ℝ) ≤ (H : ℝ) * (W : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
        exact hcard
      linarith
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun q₁ _ ↦ hinner q₁).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, μ]
    push_cast; ring
  have hvar_eq : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2) =
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ (boolGridCount (matchGrid u v) : ℝ) ^ 2) -
        2 * μ * wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          (boolGridCount (matchGrid u v) : ℝ)) +
        μ ^ 2 := by
    unfold wordPairAvg
    have h1 : (∑ u : Fin H → α, ∑ v : Fin W → α, ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2) =
        (∑ u : Fin H → α, ∑ v : Fin W → α, (boolGridCount (matchGrid u v) : ℝ) ^ 2) -
          2 * μ * (∑ u : Fin H → α, ∑ v : Fin W → α, (boolGridCount (matchGrid u v) : ℝ)) +
          μ ^ 2 * ((k : ℝ) ^ H * (k : ℝ) ^ W) := by
      have hc : (∑ _ : Fin H → α, ∑ _ : Fin W → α, μ ^ 2) =
          μ ^ 2 * ((k : ℝ) ^ H * (k : ℝ) ^ W) := by
        simp [k]; ring
      rw [← hc]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [h1]
    field_simp [hk_pos.ne']
    dsimp only [k]
  rw [hvar_eq, hmean]
  linarith

private lemma wordPair_nonRook_prob_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (H W : ℕ) :
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      if ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) ≤
      ((H : ℝ) * (W : ℝ) ^ 2 + (H : ℝ) ^ 2 * (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 := by
  set k : ℕ := Fintype.card α
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hpt : ∀ (u : Fin H → α) (v : Fin W → α),
      (if ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) ≤
        (∑ r : Fin H, ∑ c₁ : Fin W, ∑ c₂ ∈ Finset.univ.erase c₁,
          if u r = v c₁ ∧ v c₂ = v c₁ then (1 : ℝ) else 0) +
        (∑ c : Fin W, ∑ r₁ : Fin H, ∑ r₂ ∈ Finset.univ.erase r₁,
          if v c = u r₁ ∧ u r₂ = u r₁ then (1 : ℝ) else 0) := by
    intro u v
    have hnn1 : (0 : ℝ) ≤ ∑ r : Fin H, ∑ c₁ : Fin W, ∑ c₂ ∈ Finset.univ.erase c₁,
        if u r = v c₁ ∧ v c₂ = v c₁ then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ ∑ c : Fin W, ∑ r₁ : Fin H, ∑ r₂ ∈ Finset.univ.erase r₁,
        if v c = u r₁ ∧ u r₂ = u r₁ then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hR : IsRookGrid (matchGrid u v)
    · simp only [hR, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [hR, not_false_eq_true, ↓reduceIte]
      rw [isRookGrid_def, not_and_or] at hR
      rcases hR with hrow | hcol
      · push Not at hrow
        rcases hrow with ⟨r, c₁, c₂, h1, h2, hne⟩
        simp only [matchGrid_def, decide_eq_true_eq] at h1 h2
        have hge : (1 : ℝ) ≤ ∑ r' : Fin H, ∑ c₁' : Fin W, ∑ c₂' ∈ Finset.univ.erase c₁',
            if u r' = v c₁' ∧ v c₂' = v c₁' then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ r))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ c₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩))
          simp [h1, h2.symm.trans h1]
        linarith
      · push Not at hcol
        rcases hcol with ⟨r₁, r₂, c, h1, h2, hne⟩
        simp only [matchGrid_def, decide_eq_true_eq] at h1 h2
        have hge : (1 : ℝ) ≤ ∑ c' : Fin W, ∑ r₁' : Fin H, ∑ r₂' ∈ Finset.univ.erase r₁',
            if v c' = u r₁' ∧ u r₂' = u r₁' then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ c))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_univ r₁))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩))
          simp [h1.symm, h2.trans h1.symm]
        linarith
  refine (wordPairAvg_mono hpt).trans ?_
  rw [wordPairAvg_add]
  have hs1 : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        ∑ r : Fin H, ∑ c₁ : Fin W, ∑ c₂ ∈ Finset.univ.erase c₁,
          if u r = v c₁ ∧ v c₂ = v c₁ then (1 : ℝ) else 0) ≤
      ((H : ℝ) * (W : ℝ) ^ 2) / (k : ℝ) ^ 2 := by
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((W : ℝ) ^ 2 / (k : ℝ) ^ 2)
      fun r _ ↦ ?_).trans_eq (by simp; ring)
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((W : ℝ) / (k : ℝ) ^ 2)
      fun c₁ _ ↦ ?_).trans_eq (by simp; ring)
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 2) fun c₂ hc₂ ↦ ?_).trans ?_
    · rw [wordPairAvg_filter_card
        (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 r = uv.2 c₁ ∧ uv.2 c₂ = uv.2 c₁)]
      have hc : (((Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
            uv.1 r = uv.2 c₁ ∧ uv.2 c₂ = uv.2 c₁)).card : ℝ) * (k : ℝ) ^ 2) =
          (k : ℝ) ^ H * (k : ℝ) ^ W := by
        exact_mod_cast card_wordPair_pin2_uv r (Finset.mem_erase.mp hc₂).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [k] at hc ⊢
      linarith [hc]
    · rw [nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin W)
  have hs2 : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        ∑ c : Fin W, ∑ r₁ : Fin H, ∑ r₂ ∈ Finset.univ.erase r₁,
          if v c = u r₁ ∧ u r₂ = u r₁ then (1 : ℝ) else 0) ≤
      ((H : ℝ) ^ 2 * (W : ℝ)) / (k : ℝ) ^ 2 := by
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((H : ℝ) ^ 2 / (k : ℝ) ^ 2)
      fun c _ ↦ ?_).trans_eq (by simp; ring)
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((H : ℝ) / (k : ℝ) ^ 2)
      fun r₁ _ ↦ ?_).trans_eq (by simp; ring)
    rw [wordPairAvg_sum]
    refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 2) fun r₂ hr₂ ↦ ?_).trans ?_
    · rw [wordPairAvg_filter_card
        (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.2 c = uv.1 r₁ ∧ uv.1 r₂ = uv.1 r₁)]
      rw [wordPair_swap_filter_card
        (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.2 c = uv.1 r₁ ∧ uv.1 r₂ = uv.1 r₁)]
      have hc : (((Finset.univ.filter (fun vu : (Fin W → α) × (Fin H → α) ↦
            vu.1 c = vu.2 r₁ ∧ vu.2 r₂ = vu.2 r₁)).card : ℝ) * (k : ℝ) ^ 2) =
          (k : ℝ) ^ W * (k : ℝ) ^ H := by
        exact_mod_cast card_wordPair_pin2_uv c (Finset.mem_erase.mp hr₂).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [k, Prod.fst, Prod.snd] at hc ⊢
      linarith [hc, mul_comm ((Fintype.card α : ℝ) ^ W) ((Fintype.card α : ℝ) ^ H)]
    · rw [nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin H)
  linarith [add_div ((H : ℝ) * (W : ℝ) ^ 2) ((H : ℝ) ^ 2 * (W : ℝ)) ((k : ℝ) ^ 2)]

private lemma wordPair_nonRook_cell_pt {α : Type*} [DecidableEq α] {H W : ℕ}
    (i : Fin H) (j : Fin W) (u : Fin H → α) (v : Fin W → α) :
    (if u i = v j ∧ ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) ≤
      (∑ c' ∈ Finset.univ.erase j, if u i = v j ∧ v c' = v j then (1 : ℝ) else 0) +
      (∑ r' ∈ Finset.univ.erase i, if v j = u i ∧ u r' = u i then (1 : ℝ) else 0) +
      (∑ r ∈ Finset.univ.erase i, ∑ c' ∈ Finset.univ.erase j, ∑ c'' ∈ Finset.univ.erase c',
        if u i = v j ∧ u r = v c'' ∧ v c' = v c'' then (1 : ℝ) else 0) +
      (∑ c ∈ Finset.univ.erase j, ∑ r' ∈ Finset.univ.erase i, ∑ r'' ∈ Finset.univ.erase r',
        if v j = u i ∧ v c = u r'' ∧ u r' = u r'' then (1 : ℝ) else 0) := by
  have hnn_a : (0 : ℝ) ≤ ∑ c' ∈ Finset.univ.erase j,
      if u i = v j ∧ v c' = v j then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_b : (0 : ℝ) ≤ ∑ r' ∈ Finset.univ.erase i,
      if v j = u i ∧ u r' = u i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_c : (0 : ℝ) ≤ ∑ r ∈ Finset.univ.erase i, ∑ c' ∈ Finset.univ.erase j,
      ∑ c'' ∈ Finset.univ.erase c',
        if u i = v j ∧ u r = v c'' ∧ v c' = v c'' then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hnn_d : (0 : ℝ) ≤ ∑ c ∈ Finset.univ.erase j, ∑ r' ∈ Finset.univ.erase i,
      ∑ r'' ∈ Finset.univ.erase r',
        if v j = u i ∧ v c = u r'' ∧ u r' = u r'' then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  by_cases hij : u i = v j ∧ ¬ IsRookGrid (matchGrid u v)
  · have hite : (if u i = v j ∧ ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) = 1 := by
      simp [hij]
    rw [hite]
    rcases hij with ⟨huivj, hR⟩
    rw [isRookGrid_def, not_and_or] at hR
    rcases hR with hrow | hcol
    · push Not at hrow
      rcases hrow with ⟨r, c₁, c₂, h1, h2, hne⟩
      simp only [matchGrid_def, decide_eq_true_eq] at h1 h2
      have hex : ∃ c' c'', c' ≠ j ∧ c' ≠ c'' ∧ u r = v c'' ∧ v c' = v c'' := by
        by_cases hcj : c₁ = j
        · exact ⟨c₂, c₁, fun h ↦ hne (hcj.trans h.symm), hne.symm, h1, h2.symm.trans h1⟩
        · exact ⟨c₁, c₂, hcj, hne, h2, h1.symm.trans h2⟩
      rcases hex with ⟨c', c'', hc'j, hc'c'', hur, hvc⟩
      by_cases hri : r = i
      · subst hri
        have hge : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase j,
            if u r = v j ∧ v x = v j then (1 : ℝ) else 0 :=
          le_trans (by simp [huivj, hvc.trans (hur.symm.trans huivj)])
            (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
              (Finset.mem_erase.mpr ⟨hc'j, Finset.mem_univ c'⟩))
        linarith
      · have hge : (1 : ℝ) ≤ ∑ r₀ ∈ Finset.univ.erase i, ∑ c'₀ ∈ Finset.univ.erase j,
            ∑ c''₀ ∈ Finset.univ.erase c'₀,
              if u i = v j ∧ u r₀ = v c''₀ ∧ v c'₀ = v c''₀ then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_erase.mpr ⟨hc'j, Finset.mem_univ c'⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hc'c''.symm, Finset.mem_univ c''⟩))
          simp [huivj, hur, hvc]
        linarith
    · push Not at hcol
      rcases hcol with ⟨r₁, r₂, c, h1, h2, hne⟩
      simp only [matchGrid_def, decide_eq_true_eq] at h1 h2
      have hex : ∃ r' r'', r' ≠ i ∧ r' ≠ r'' ∧ v c = u r'' ∧ u r' = u r'' := by
        by_cases hri : r₁ = i
        · exact ⟨r₂, r₁, fun h ↦ hne (hri.trans h.symm), hne.symm, h1.symm, h2.trans h1.symm⟩
        · exact ⟨r₁, r₂, hri, hne, h2.symm, h1.trans h2.symm⟩
      rcases hex with ⟨r', r'', hr'i, hr'r'', hvcu, hur⟩
      by_cases hcj : c = j
      · subst hcj
        have hge : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase i,
            if v c = u i ∧ u x = u i then (1 : ℝ) else 0 :=
          le_trans (by simp [huivj.symm, hur.trans (hvcu.symm.trans huivj.symm)])
            (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
              (Finset.mem_erase.mpr ⟨hr'i, Finset.mem_univ r'⟩))
        linarith
      · have hge : (1 : ℝ) ≤ ∑ c₀ ∈ Finset.univ.erase j, ∑ r'₀ ∈ Finset.univ.erase i,
            ∑ r''₀ ∈ Finset.univ.erase r'₀,
              if v j = u i ∧ v c₀ = u r''₀ ∧ u r'₀ = u r''₀ then (1 : ℝ) else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hcj, Finset.mem_univ c⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            by split_ifs <;> norm_num) (Finset.mem_erase.mpr ⟨hr'i, Finset.mem_univ r'⟩))
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hr'r''.symm, Finset.mem_univ r''⟩))
          simp [huivj.symm, hvcu, hur]
        linarith
  · simp only [hij, ↓reduceIte]; linarith

private lemma wordPair_nonRook_count_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (H W : ℕ) :
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      if ¬ IsRookGrid (matchGrid u v) then (boolGridCount (matchGrid u v) : ℝ) else 0) ≤
      (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 +
        (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 3 := by
  set k : ℕ := Fintype.card α
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcell : ∀ (i : Fin H) (j : Fin W),
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if u i = v j ∧ ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) ≤
        ((H : ℝ) + (W : ℝ)) / (k : ℝ) ^ 2 +
          (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (k : ℝ) ^ 3 := by
    intro i j
    refine (wordPairAvg_mono (wordPair_nonRook_cell_pt i j)).trans ?_
    simp only [wordPairAvg_add]
    have ha : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          ∑ c' ∈ Finset.univ.erase j, if u i = v j ∧ v c' = v j then (1 : ℝ) else 0) ≤
        (W : ℝ) / (k : ℝ) ^ 2 := by
      rw [wordPairAvg_sum]
      refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 2) fun c' hc' ↦ ?_).trans ?_
      · rw [wordPairAvg_filter_card
          (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.1 i = uv.2 j ∧ uv.2 c' = uv.2 j)]
        have hc : (((Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
              uv.1 i = uv.2 j ∧ uv.2 c' = uv.2 j)).card : ℝ) * (k : ℝ) ^ 2) =
            (k : ℝ) ^ H * (k : ℝ) ^ W := by
          exact_mod_cast card_wordPair_pin2_uv i (Finset.mem_erase.mp hc').1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [k] at hc ⊢; linarith [hc]
      · rw [nsmul_eq_mul, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin W)
    have hb : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          ∑ r' ∈ Finset.univ.erase i, if v j = u i ∧ u r' = u i then (1 : ℝ) else 0) ≤
        (H : ℝ) / (k : ℝ) ^ 2 := by
      rw [wordPairAvg_sum]
      refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 2) fun r' hr' ↦ ?_).trans ?_
      · rw [wordPairAvg_filter_card
          (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.2 j = uv.1 i ∧ uv.1 r' = uv.1 i),
          wordPair_swap_filter_card
            (fun uv : (Fin H → α) × (Fin W → α) ↦ uv.2 j = uv.1 i ∧ uv.1 r' = uv.1 i)]
        have hc : (((Finset.univ.filter (fun vu : (Fin W → α) × (Fin H → α) ↦
              vu.1 j = vu.2 i ∧ vu.2 r' = vu.2 i)).card : ℝ) * (k : ℝ) ^ 2) =
            (k : ℝ) ^ W * (k : ℝ) ^ H := by
          exact_mod_cast card_wordPair_pin2_uv j (Finset.mem_erase.mp hr').1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [k, Prod.fst, Prod.snd] at hc ⊢
        linarith [hc, mul_comm ((Fintype.card α : ℝ) ^ W) ((Fintype.card α : ℝ) ^ H)]
      · rw [nsmul_eq_mul, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin H)
    have hc : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          ∑ r ∈ Finset.univ.erase i, ∑ c' ∈ Finset.univ.erase j, ∑ c'' ∈ Finset.univ.erase c',
            if u i = v j ∧ u r = v c'' ∧ v c' = v c'' then (1 : ℝ) else 0) ≤
        ((H : ℝ) * (W : ℝ) ^ 2) / (k : ℝ) ^ 3 := by
      rw [wordPairAvg_sum]
      refine (Finset.sum_le_card_nsmul _ _ ((W : ℝ) ^ 2 / (k : ℝ) ^ 3) fun r hr ↦ ?_).trans ?_
      · rw [wordPairAvg_sum]
        refine (Finset.sum_le_card_nsmul _ _ ((W : ℝ) / (k : ℝ) ^ 3) fun c' hc' ↦ ?_).trans ?_
        · rw [wordPairAvg_sum]
          refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 3) fun c'' hc'' ↦ ?_).trans ?_
          · rw [wordPairAvg_filter_card (fun uv : (Fin H → α) × (Fin W → α) ↦
                uv.1 i = uv.2 j ∧ uv.1 r = uv.2 c'' ∧ uv.2 c' = uv.2 c'')]
            have hcard : (((Finset.univ.filter (fun uv : (Fin H → α) × (Fin W → α) ↦
                  uv.1 i = uv.2 j ∧ uv.1 r = uv.2 c'' ∧ uv.2 c' = uv.2 c'')).card : ℝ) *
                (k : ℝ) ^ 3) = (k : ℝ) ^ H * (k : ℝ) ^ W := by
              exact_mod_cast card_wordPair_pin3_uv (Finset.mem_erase.mp hr).1
                (Finset.mem_erase.mp hc').1 (Finset.mem_erase.mp hc'').1.symm
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp only [k] at hcard ⊢; linarith [hcard]
          · rw [nsmul_eq_mul, mul_one_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin W)
        · rw [nsmul_eq_mul]
          have hcj : ((Finset.univ.erase j).card : ℝ) ≤ (W : ℝ) := by
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j)).trans_eq (Fintype.card_fin W)
          exact (mul_le_mul_of_nonneg_right hcj (by positivity)).trans_eq (by ring)
      · rw [nsmul_eq_mul]
        have hri : ((Finset.univ.erase i).card : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin H)
        exact (mul_le_mul_of_nonneg_right hri (by positivity)).trans_eq (by ring)
    have hd : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          ∑ c ∈ Finset.univ.erase j, ∑ r' ∈ Finset.univ.erase i, ∑ r'' ∈ Finset.univ.erase r',
            if v j = u i ∧ v c = u r'' ∧ u r' = u r'' then (1 : ℝ) else 0) ≤
        ((H : ℝ) ^ 2 * (W : ℝ)) / (k : ℝ) ^ 3 := by
      rw [wordPairAvg_sum]
      refine (Finset.sum_le_card_nsmul _ _ ((H : ℝ) ^ 2 / (k : ℝ) ^ 3) fun c hc0 ↦ ?_).trans ?_
      · rw [wordPairAvg_sum]
        refine (Finset.sum_le_card_nsmul _ _ ((H : ℝ) / (k : ℝ) ^ 3) fun r' hr' ↦ ?_).trans ?_
        · rw [wordPairAvg_sum]
          refine (Finset.sum_le_card_nsmul _ _ (1 / (k : ℝ) ^ 3) fun r'' hr'' ↦ ?_).trans ?_
          · rw [wordPairAvg_filter_card (fun uv : (Fin H → α) × (Fin W → α) ↦
                uv.2 j = uv.1 i ∧ uv.2 c = uv.1 r'' ∧ uv.1 r' = uv.1 r''),
              wordPair_swap_filter_card (fun uv : (Fin H → α) × (Fin W → α) ↦
                uv.2 j = uv.1 i ∧ uv.2 c = uv.1 r'' ∧ uv.1 r' = uv.1 r'')]
            have hcard : (((Finset.univ.filter (fun vu : (Fin W → α) × (Fin H → α) ↦
                  vu.1 j = vu.2 i ∧ vu.1 c = vu.2 r'' ∧ vu.2 r' = vu.2 r'')).card : ℝ) *
                (k : ℝ) ^ 3) = (k : ℝ) ^ W * (k : ℝ) ^ H := by
              exact_mod_cast card_wordPair_pin3_uv (Finset.mem_erase.mp hc0).1
                (Finset.mem_erase.mp hr').1 (Finset.mem_erase.mp hr'').1.symm
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp only [k, Prod.fst, Prod.snd] at hcard ⊢
            linarith [hcard, mul_comm ((Fintype.card α : ℝ) ^ W) ((Fintype.card α : ℝ) ^ H)]
          · rw [nsmul_eq_mul, mul_one_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin H)
        · rw [nsmul_eq_mul]
          have hri : ((Finset.univ.erase i).card : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin H)
          exact (mul_le_mul_of_nonneg_right hri (by positivity)).trans_eq (by ring)
      · rw [nsmul_eq_mul]
        have hcj : ((Finset.univ.erase j).card : ℝ) ≤ (W : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j)).trans_eq (Fintype.card_fin W)
        exact (mul_le_mul_of_nonneg_right hcj (by positivity)).trans_eq (by ring)
    have hsum_ab : (W : ℝ) / (k : ℝ) ^ 2 + (H : ℝ) / (k : ℝ) ^ 2 =
        ((H : ℝ) + (W : ℝ)) / (k : ℝ) ^ 2 := by ring
    have hsum_cd : ((H : ℝ) * (W : ℝ) ^ 2) / (k : ℝ) ^ 3 +
        ((H : ℝ) ^ 2 * (W : ℝ)) / (k : ℝ) ^ 3 =
        (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (k : ℝ) ^ 3 := by ring
    linarith
  have hdecomp : ∀ (u : Fin H → α) (v : Fin W → α),
      (if ¬ IsRookGrid (matchGrid u v) then (boolGridCount (matchGrid u v) : ℝ) else 0) =
        ∑ q : Fin H × Fin W,
          if u q.1 = v q.2 ∧ ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0 := by
    intro u v
    rw [boolGridCount_def, Fintype.sum_prod_type]
    simp_rw [boolVecCount_def, matchGrid_def, Nat.cast_sum]
    by_cases hR : IsRookGrid (matchGrid u v)
    · simp [hR]
    · simp only [hR, not_false_eq_true, ↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : u i = v j <;> simp [hij]
  simp_rw [hdecomp]
  rw [wordPairAvg_sum]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ ↦ hcell q.1 q.2).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, k]
  push_cast; ring

private lemma wordPair_rook_slice_eq {α : Type*} [Fintype α] [DecidableEq α] {H W : ℕ} (t : ℕ) :
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
        then (wordLcsLen u v : ℝ) else 0) =
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t then (1 : ℝ) else 0) *
      rookLcsMean t := by
  let w (η : Fin H → Fin W → Bool) : ℝ :=
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ if matchGrid u v = η then (1 : ℝ) else 0)
  have hw_inv : ∀ (σ : Equiv.Perm (Fin H)) (τ : Equiv.Perm (Fin W)) (η : Fin H → Fin W → Bool),
      w (fun r c ↦ η (σ r) (τ c)) = w η := by
    intro σ τ η
    dsimp [w]; unfold wordPairAvg
    congr 1
    let eH : (Fin H → α) ≃ (Fin H → α) :=
      { toFun := fun u ↦ u ∘ σ
        invFun := fun u ↦ u ∘ σ.symm
        left_inv := fun u ↦ by ext r; simp
        right_inv := fun u ↦ by ext r; simp }
    let eW : (Fin W → α) ≃ (Fin W → α) :=
      { toFun := fun v ↦ v ∘ τ
        invFun := fun v ↦ v ∘ τ.symm
        left_inv := fun v ↦ by ext c; simp
        right_inv := fun v ↦ by ext c; simp }
    rw [← Equiv.sum_comp eH]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hm : (matchGrid (eH u) (eW v) = fun r c ↦ η (σ r) (τ c)) ↔ matchGrid u v = η := by
      constructor
      · intro h; ext r c
        have hrc := congrFun (congrFun h (σ.symm r)) (τ.symm c)
        simpa [eH, eW, matchGrid_def] using hrc
      · intro h; subst h; ext r c; simp [eH, eW, matchGrid_def]
    simp [hm]
  have hlhs : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
          then (wordLcsLen u v : ℝ) else 0) =
      ∑ η ∈ rookFinset H W t, w η * (gridLcsLen η : ℝ) := by
    have hpt : ∀ (u : Fin H → α) (v : Fin W → α),
        (if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
          then (wordLcsLen u v : ℝ) else 0) =
        ∑ η ∈ rookFinset H W t,
          (if matchGrid u v = η then (1 : ℝ) else 0) * (gridLcsLen η : ℝ) := by
      intro u v
      rw [wordLcsLen_eq_gridLcsLen]
      by_cases hm : matchGrid u v ∈ rookFinset H W t
      · rw [Finset.sum_eq_single (matchGrid u v)]
        · simp [mem_rookFinset.mp hm]
        · intro η _ hne; simp [hne.symm]
        · intro h; exact absurd hm h
      · have hnot : ¬ (IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t) :=
          fun h ↦ hm (mem_rookFinset.mpr h)
        rw [Finset.sum_eq_zero fun η hη ↦ ?_]
        · simp [hnot]
        · have hne : matchGrid u v ≠ η := fun heq ↦ hm (heq ▸ hη)
          simp [hne]
    simp_rw [hpt]
    rw [wordPairAvg_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp [w]; unfold wordPairAvg; dsimp only
    simp_rw [← Finset.sum_mul]
    ring
  have hrhs : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t then (1 : ℝ) else 0) =
      ∑ η ∈ rookFinset H W t, w η := by
    have hpt : ∀ (u : Fin H → α) (v : Fin W → α),
        (if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t then (1 : ℝ) else 0) =
        ∑ η ∈ rookFinset H W t, if matchGrid u v = η then (1 : ℝ) else 0 := by
      intro u v
      by_cases hm : matchGrid u v ∈ rookFinset H W t
      · rw [Finset.sum_eq_single (matchGrid u v)]
        · simp [mem_rookFinset.mp hm]
        · intro η _ hne; simp [hne.symm]
        · intro h; exact absurd hm h
      · have hnot : ¬ (IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t) :=
          fun h ↦ hm (mem_rookFinset.mpr h)
        rw [Finset.sum_eq_zero fun η hη ↦ ?_]
        · simp [hnot]
        · have hne : matchGrid u v ≠ η := fun heq ↦ hm (heq ▸ hη)
          simp [hne]
    simp_rw [hpt]; rw [wordPairAvg_sum]
  rw [hlhs, hrhs, sum_rookFinset_mul_gridLcsLen t w hw_inv]

private lemma boolGridCount_matchGrid_le {α : Type*} [DecidableEq α] {H W : ℕ}
    (u : Fin H → α) (v : Fin W → α) :
    boolGridCount (matchGrid u v) ≤ H * W := by
  rw [boolGridCount_def]
  refine (Finset.sum_le_card_nsmul Finset.univ _ W fun _ _ ↦ ?_).trans_eq (by simp)
  rw [boolVecCount_def]
  exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ ↦ by split_ifs <;> omega).trans_eq
    (by simp)

private lemma wordPair_rook_sqrt_amgm_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (H W : ℕ) {ε C_ε : ℝ} (hε : 0 < ε) (hC : 0 < C_ε) :
    wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
      (2 + ε) * Real.sqrt (boolGridCount (matchGrid u v) : ℝ) + C_ε) ≤
      (2 + ε) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε := by
  set μ : ℝ := (H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)
  by_cases hHW : H * W = 0
  · have h0 : ∀ (u : Fin H → α) (v : Fin W → α), boolGridCount (matchGrid u v) = 0 := by
      rcases Nat.mul_eq_zero.mp hHW with rfl | rfl <;> intro u v <;>
        simp [boolGridCount_def, boolVecCount_def]
    have hμ0 : μ = 0 := by
      rcases Nat.mul_eq_zero.mp hHW with rfl | rfl <;> simp [μ]
    simp_rw [h0, hμ0, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
    rw [wordPairAvg_const]
  · have hμ_pos : 0 < μ := by
      have hk_pos : (0 : ℝ) < Fintype.card α := by
        exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
      have hHW_pos : (0 : ℝ) < (H : ℝ) * (W : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hHW
      dsimp [μ]; positivity
    have hsμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    have hamgm : ∀ (u : Fin H → α) (v : Fin W → α),
        (2 + ε) * Real.sqrt (boolGridCount (matchGrid u v) : ℝ) + C_ε ≤
          (2 + ε) * (Real.sqrt μ / 2 +
            (boolGridCount (matchGrid u v) : ℝ) / (2 * Real.sqrt μ)) + C_ε := by
      intro u v
      set X : ℝ := (boolGridCount (matchGrid u v) : ℝ)
      have hX_nn : 0 ≤ X := Nat.cast_nonneg _
      have hsq : 0 ≤ (Real.sqrt X - Real.sqrt μ) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt X ≤ Real.sqrt μ / 2 + X / (2 * Real.sqrt μ) := by
        have h2 : 2 * (Real.sqrt X * Real.sqrt μ) ≤ μ + X := by
          nlinarith [hsq, Real.sq_sqrt hX_nn, Real.sq_sqrt hμ_pos.le]
        rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt hμ_pos.le]
      nlinarith
    refine (wordPairAvg_mono hamgm).trans_eq ?_
    have hlin : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
          (2 + ε) * (Real.sqrt μ / 2 +
            (boolGridCount (matchGrid u v) : ℝ) / (2 * Real.sqrt μ)) + C_ε) =
        (2 + ε) * (Real.sqrt μ / 2 +
          wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
            (boolGridCount (matchGrid u v) : ℝ)) / (2 * Real.sqrt μ)) +
          C_ε := by
      unfold wordPairAvg
      have hk_pos : (0 : ℝ) < Fintype.card α := by
        exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
      have hconst_sum : ∀ c : ℝ, (∑ _ : Fin H → α, ∑ _ : Fin W → α, c) =
          c * ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W) := by
        intro c; simp; ring
      have hsplit_sum : (∑ u : Fin H → α, ∑ v : Fin W → α,
            ((2 + ε) * (Real.sqrt μ / 2 +
              (boolGridCount (matchGrid u v) : ℝ) / (2 * Real.sqrt μ)) + C_ε)) =
          (∑ _ : Fin H → α, ∑ _ : Fin W → α, ((2 + ε) * (Real.sqrt μ / 2) + C_ε)) +
            ((2 + ε) / (2 * Real.sqrt μ)) *
              (∑ u : Fin H → α, ∑ v : Fin W → α, (boolGridCount (matchGrid u v) : ℝ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hsplit_sum, hconst_sum]
      field_simp [hk_pos.ne', hsμ_pos.ne']; ring
    rw [hlin, (wordPair_matchCount_mean_var H W).1]
    change (2 + ε) * (Real.sqrt μ / 2 + μ / (2 * Real.sqrt μ)) + C_ε =
      (2 + ε) * Real.sqrt μ + C_ε
    have hdiv_μ : μ / (2 * Real.sqrt μ) = Real.sqrt μ / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith [Real.sq_sqrt hμ_pos.le]
    have _ := hC
    rw [hdiv_μ]; ring

private lemma wordLcs_block_expected_le_dec {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > 0, ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (H W : ℕ),
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ (wordLcsLen u v : ℝ)) ≤
        (2 + ε) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε +
          (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 +
          (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 3 := by
  rcases rookLcsMean_sandwich hε with ⟨T₀, hT₀⟩
  set C_ε : ℝ := 6 * Real.sqrt (T₀ : ℝ) + 1
  have hC_pos : 0 < C_ε := by positivity
  refine ⟨C_ε, hC_pos, ?_⟩
  intro α _ _ _ H W
  have hmean_ub : ∀ t : ℕ, rookLcsMean t ≤ (2 + ε) * Real.sqrt (t : ℝ) + C_ε := by
    intro t
    by_cases ht : T₀ ≤ t
    · linarith [(hT₀ t ht).2, hC_pos.le]
    · have hle : rookLcsMean t ≤ 6 * Real.sqrt (T₀ : ℝ) :=
        (rookLcsMean_le_six_sqrt t).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp ht).le)) (by norm_num))
      have hnn : 0 ≤ (2 + ε) * Real.sqrt (t : ℝ) := by positivity
      dsimp [C_ε]; linarith
  have hsplit : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦ (wordLcsLen u v : ℝ)) ≤
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if IsRookGrid (matchGrid u v) then (wordLcsLen u v : ℝ) else 0) +
      wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if ¬ IsRookGrid (matchGrid u v) then (boolGridCount (matchGrid u v) : ℝ) else 0) := by
    rw [← wordPairAvg_add]
    refine wordPairAvg_mono fun u v ↦ ?_
    by_cases hR : IsRookGrid (matchGrid u v)
    · simp [hR]
    · simp only [hR, ↓reduceIte, not_false_eq_true, zero_add]
      rw [wordLcsLen_eq_gridLcsLen]
      exact_mod_cast gridLcsLen_le_boolGridCount (matchGrid u v)
  have hrook_ub : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
        if IsRookGrid (matchGrid u v) then (wordLcsLen u v : ℝ) else 0) ≤
      (2 + ε) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε := by
    have hpart : ∀ (u : Fin H → α) (v : Fin W → α),
        (if IsRookGrid (matchGrid u v) then (wordLcsLen u v : ℝ) else 0) =
          ∑ t ∈ Finset.Icc 0 (H * W),
            if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
              then (wordLcsLen u v : ℝ) else 0 := by
      intro u v
      by_cases hR : IsRookGrid (matchGrid u v)
      · rw [Finset.sum_eq_single (boolGridCount (matchGrid u v))]
        · simp [hR]
        · intro t _ hne; simp [hR, hne.symm]
        · intro hm
          exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, boolGridCount_matchGrid_le u v⟩) hm
      · simp [hR]
    simp_rw [hpart]; rw [wordPairAvg_sum]; simp_rw [wordPair_rook_slice_eq]
    have hstep_sum : (∑ t ∈ Finset.Icc 0 (H * W),
          wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
            if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
              then (1 : ℝ) else 0) * rookLcsMean t) ≤
        ∑ t ∈ Finset.Icc 0 (H * W),
          wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
            (if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
              then (1 : ℝ) else 0) * ((2 + ε) * Real.sqrt (t : ℝ) + C_ε)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hmul : wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
            (if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
              then (1 : ℝ) else 0) * ((2 + ε) * Real.sqrt (t : ℝ) + C_ε)) =
          wordPairAvg (fun (u : Fin H → α) (v : Fin W → α) ↦
            if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
              then (1 : ℝ) else 0) * ((2 + ε) * Real.sqrt (t : ℝ) + C_ε) := by
        unfold wordPairAvg; dsimp only; simp_rw [← Finset.sum_mul]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (hmean_ub t)
        (wordPairAvg_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    refine (hstep_sum.trans ?_).trans (wordPair_rook_sqrt_amgm_le H W hε hC_pos)
    rw [← wordPairAvg_sum]
    refine wordPairAvg_mono fun u v ↦ ?_
    by_cases hR : IsRookGrid (matchGrid u v)
    · rw [Finset.sum_eq_single (boolGridCount (matchGrid u v))]
      · simp [hR]
      · intro t _ hne; simp [hR, hne.symm]
      · intro hm
        exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, boolGridCount_matchGrid_le u v⟩) hm
    · simp only [hR, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      positivity
  have hnr := wordPair_nonRook_count_le (α := α) H W
  linarith

/-- **Rectangular Word-Pair Block Upper Bound**: for every `ε > 0`, there exists `C_ε > 0` such
that for every finite nonempty alphabet `α` (`k = Fintype.card α`) and all block lengths `H, W : ℕ`,
the uniform average of `wordLcsLen u v` over `(u, v) ∈ (Fin H → α) × (Fin W → α)` is at most
`(2 + ε) * √(H * W / k) + C_ε + H * W * (H + W) / k ^ 2 + H ^ 2 * W ^ 2 * (H + W) / k ^ 3`. -/
theorem wordLcs_block_expected_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > 0, ∀ {α : Type*} [Fintype α] [Nonempty α] (H W : ℕ),
      (∑ u : Fin H → α, ∑ v : Fin W → α, (wordLcsLen u v : ℝ)) /
          ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W) ≤
        (2 + ε) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε +
          (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 +
          (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 3 := by
  rcases wordLcs_block_expected_le_dec hε with ⟨C_ε, hC, hbound⟩
  exact ⟨C_ε, hC, fun {α} _ _ H W ↦ @hbound α _ (Classical.decEq α) _ H W⟩

private lemma wordPair_good_rook_lcs_ge {α : Type*} [Fintype α] [DecidableEq α] (L t₀ : ℕ) :
    wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
      if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
        then (1 : ℝ) else 0) * rookLcsMean t₀ ≤
      wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦ (wordLcsLen u v : ℝ)) := by
  have hsub : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
        if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then (wordLcsLen u v : ℝ) else 0) ≤
      wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦ (wordLcsLen u v : ℝ)) :=
    wordPairAvg_mono fun u v ↦ by
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
  refine le_trans ?_ hsub
  have hpart_gen : ∀ (f : (Fin L → α) → (Fin L → α) → ℝ) (u : Fin L → α) (v : Fin L → α),
      (if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v) then f u v else 0) =
      ∑ t ∈ Finset.Icc t₀ (L * L),
        if IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t
          then f u v else 0 := by
    intro f u v
    by_cases hg : IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
    · rw [Finset.sum_eq_single (boolGridCount (matchGrid u v))]
      · simp [hg]
      · intro t _ hne; simp [hg.1, hne.symm]
      · intro hm
        exact absurd (Finset.mem_Icc.mpr ⟨hg.2, boolGridCount_matchGrid_le u v⟩) hm
    · have hite0 : (if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then f u v else 0) = 0 := by simp [hg]
      rw [hite0, Finset.sum_eq_zero fun t ht ↦ ?_]
      have hnot : ¬ (IsRookGrid (matchGrid u v) ∧ boolGridCount (matchGrid u v) = t) := by
        rintro ⟨hR, rfl⟩; exact hg ⟨hR, (Finset.mem_Icc.mp ht).1⟩
      simp [hnot]
  simp_rw [hpart_gen (fun u v ↦ (wordLcsLen u v : ℝ)), hpart_gen (fun _ _ ↦ (1 : ℝ))]
  rw [wordPairAvg_sum, wordPairAvg_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [wordPair_rook_slice_eq]
  exact mul_le_mul_of_nonneg_left (rookLcsMean_mono (Finset.mem_Icc.mp ht).1)
    (wordPairAvg_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma wordPair_good_rook_prob_ge {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {L : ℕ} {δ A₁ : ℝ} (hδ_pos : 0 < δ) (hA₁_pos : 0 < A₁)
    (hK₁ : 8 * A₁ ^ 3 / δ + 1 ≤ Real.sqrt (Fintype.card α : ℝ))
    (hhi_A : (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) ≤ A₁)
    (hμ_ge_δ : 4 / δ ^ 3 ≤ (L : ℝ) * (L : ℝ) / (Fintype.card α : ℝ)) :
    1 - δ / 2 ≤ wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
      if IsRookGrid (matchGrid u v) ∧
          Nat.ceil ((1 - δ) * ((L : ℝ) * (L : ℝ) / (Fintype.card α : ℝ))) ≤
            boolGridCount (matchGrid u v)
        then (1 : ℝ) else 0) := by
  set k : ℕ := Fintype.card α
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set A : ℝ := (L : ℝ) / Real.sqrt (k : ℝ)
  set μ : ℝ := (L : ℝ) * (L : ℝ) / (k : ℝ)
  set t₀ : ℕ := Nat.ceil ((1 - δ) * μ)
  have ht₀_lt : ∀ n : ℕ, n < t₀ → (n : ℝ) < (1 - δ) * μ := by
    intro n hn
    by_contra hge; push Not at hge
    exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hn)
  have hμ_pos : 0 < μ := (show 0 < 4 / δ ^ 3 by positivity).trans_le hμ_ge_δ
  have hsq_pos : 0 < (δ * μ) ^ 2 := by positivity
  have hpt_bad : ∀ (u : Fin L → α) (v : Fin L → α),
      1 - (if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then (1 : ℝ) else 0) ≤
        (if ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) +
          ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2 / ((δ * μ) ^ 2) := by
    intro u v
    have hnn : 0 ≤ ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2 / ((δ * μ) ^ 2) := by positivity
    by_cases hR : IsRookGrid (matchGrid u v)
    · by_cases hge : t₀ ≤ boolGridCount (matchGrid u v)
      · simp only [hR, hge, and_self, not_true_eq_false, ↓reduceIte, sub_self, zero_add]
        exact hnn
      · simp only [hR, hge, and_false, not_true_eq_false, ↓reduceIte, sub_zero, zero_add]
        rw [one_le_div hsq_pos]
        have hlt := ht₀_lt _ (not_le.mp hge)
        have hgap : δ * μ ≤ μ - (boolGridCount (matchGrid u v) : ℝ) := by linarith
        nlinarith [hgap, mul_pos hδ_pos hμ_pos]
    · simp only [hR, false_and, not_false_eq_true, ↓reduceIte, sub_zero]; linarith
  have hlhs : 1 - wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
        if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then (1 : ℝ) else 0) =
      wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦ 1 -
        if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then (1 : ℝ) else 0) := by
    have h1 := wordPairAvg_add (H := L) (W := L) (α := α)
      (fun u v ↦ 1 - if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
        then (1 : ℝ) else 0)
      (fun u v ↦ if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
        then (1 : ℝ) else 0)
    simp only [sub_add_cancel, wordPairAvg_const] at h1
    linarith
  have hbad_le : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦ 1 -
        if IsRookGrid (matchGrid u v) ∧ t₀ ≤ boolGridCount (matchGrid u v)
          then (1 : ℝ) else 0) ≤ δ / 2 := by
    refine (wordPairAvg_mono hpt_bad).trans ?_
    rw [wordPairAvg_add]
    have hnr : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
          if ¬ IsRookGrid (matchGrid u v) then (1 : ℝ) else 0) ≤ δ / 4 := by
      refine (wordPair_nonRook_prob_le L L).trans ?_
      have hL_eq : (L : ℝ) = A * Real.sqrt (k : ℝ) := by dsimp [A]; field_simp [hsk_pos.ne']
      have hnr_eq : ((L : ℝ) * (L : ℝ) ^ 2 + (L : ℝ) ^ 2 * (L : ℝ)) / (k : ℝ) ^ 2 =
          2 * A ^ 3 / Real.sqrt (k : ℝ) := by
        rw [div_eq_div_iff (by positivity) hsk_pos.ne', hL_eq,
          show (k : ℝ) ^ 2 = (Real.sqrt (k : ℝ) ^ 2) ^ 2 by rw [Real.sq_sqrt hk_pos.le]]
        ring
      rw [hnr_eq, div_le_iff₀ hsk_pos]
      have hA_nn : 0 ≤ A := by positivity
      have hA3 : A ^ 3 ≤ A₁ ^ 3 := by
        have hA2 : A ^ 2 ≤ A₁ ^ 2 := by nlinarith [hA_nn, hhi_A]
        nlinarith [mul_le_mul hA2 hhi_A hA_nn (sq_nonneg A₁)]
      have hK : 8 * A₁ ^ 3 / δ ≤ Real.sqrt (k : ℝ) := by linarith
      have := (div_le_iff₀ hδ_pos).mp hK
      linarith
    have hchev : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
          ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2 / ((δ * μ) ^ 2)) ≤ δ / 4 := by
      have hscale : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
            ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2 / ((δ * μ) ^ 2)) =
          wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
            ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2) / ((δ * μ) ^ 2) := by
        unfold wordPairAvg
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        ring
      rw [hscale]
      have hv := (wordPair_matchCount_mean_var (α := α) L L).2
      have hdiv : wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦
            ((boolGridCount (matchGrid u v) : ℝ) - μ) ^ 2) / ((δ * μ) ^ 2) ≤
          μ / ((δ * μ) ^ 2) :=
        div_le_div_of_nonneg_right hv hsq_pos.le
      refine hdiv.trans ?_
      rw [div_le_iff₀ hsq_pos]
      have := (div_le_iff₀ (by positivity : 0 < δ ^ 3)).mp hμ_ge_δ
      nlinarith
    linarith
  linarith

private lemma wordLcs_block_expected_square_ge_dec {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ > 0, ∀ {A₁ : ℝ}, A₀ ≤ A₁ →
      ∃ K₁ > 0, ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (L : ℕ),
        K₁ ≤ Real.sqrt (Fintype.card α : ℝ) →
        A₀ ≤ (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) →
        (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) ≤ A₁ →
        (2 - ε) * ((L : ℝ) / Real.sqrt (Fintype.card α : ℝ)) ≤
          wordPairAvg (fun (u : Fin L → α) (v : Fin L → α) ↦ (wordLcsLen u v : ℝ)) := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have h4δ_le : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith
  rcases rookLcsMean_sandwich hδ_pos with ⟨T₀, hT₀⟩
  set A₀ : ℝ := max (Real.sqrt (2 * (T₀ : ℝ) + 2)) (4 / (δ ^ 2) + 2)
  refine ⟨A₀, by positivity, fun {A₁} hA₁ ↦ ?_⟩
  have hA₀_pos : 0 < A₀ := by positivity
  have hA₁_pos : 0 < A₁ := hA₀_pos.trans_le hA₁
  refine ⟨8 * A₁ ^ 3 / δ + 1, by positivity, ?_⟩
  intro α _ _ _ L hK₁ hlo_A hhi_A
  set k : ℕ := Fintype.card α
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  set A : ℝ := (L : ℝ) / Real.sqrt (k : ℝ)
  have hA_pos : 0 < A := hA₀_pos.trans_le hlo_A
  set μ : ℝ := (L : ℝ) * (L : ℝ) / (k : ℝ)
  have hμ_eq : μ = A ^ 2 := by dsimp [μ, A]; rw [div_pow, Real.sq_sqrt hk_pos.le, sq]
  have hμ_ge_T₀ : (T₀ : ℝ) ≤ (1 - δ) * μ := by
    have h1 : Real.sqrt (2 * (T₀ : ℝ) + 2) ≤ A := (le_max_left _ _).trans hlo_A
    have h2 : 2 * (T₀ : ℝ) + 2 ≤ A ^ 2 := by
      have := mul_self_le_mul_self (by positivity) h1
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    rw [hμ_eq]; nlinarith
  have hμ_ge_δ : 4 / δ ^ 3 ≤ μ := by
    have h1 : 4 / δ ^ 2 + 2 ≤ A := (le_max_right _ _).trans hlo_A
    have hsq4 : (4 / δ ^ 2) ^ 2 = 16 / δ ^ 4 := by ring
    have h2 : 16 / δ ^ 4 ≤ A ^ 2 := by
      rw [← hsq4]; nlinarith [show 0 ≤ 4 / δ ^ 2 by positivity]
    have h3 : 4 / δ ^ 3 ≤ 16 / δ ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hd4 : δ ^ 4 = δ ^ 3 * δ := by ring
      rw [hd4]
      nlinarith [show 0 < δ ^ 3 by positivity, hδ_le_q]
    rw [hμ_eq]; linarith
  set t₀ : ℕ := Nat.ceil ((1 - δ) * μ)
  have ht₀_ge_T₀ : T₀ ≤ t₀ := by exact_mod_cast hμ_ge_T₀.trans (Nat.le_ceil _)
  have hmean_ge : (2 - δ) * ((1 - δ) * A) ≤ rookLcsMean t₀ := by
    have h1 := (hT₀ t₀ ht₀_ge_T₀).1
    have h2 : (1 - δ) * A ≤ Real.sqrt (t₀ : ℝ) := by
      rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (1 - δ) * A)]
      refine Real.sqrt_le_sqrt ?_
      have hceil : (1 - δ) * μ ≤ (t₀ : ℝ) := Nat.le_ceil _
      rw [hμ_eq] at hceil; nlinarith
    exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans h1
  have hgood_lb := wordPair_good_rook_lcs_ge (α := α) L t₀
  have hprob_ge := wordPair_good_rook_prob_ge (α := α) hδ_pos hA₁_pos hK₁ hhi_A hμ_ge_δ
  have hprod : (2 - ε) * A ≤ (1 - δ / 2) * ((2 - δ) * ((1 - δ) * A)) := by
    have hid : (1 - δ / 2) * ((2 - δ) * (1 - δ)) = 2 - 4 * δ + δ ^ 2 * (5 / 2 - δ / 2) := by ring
    have hfac : 2 - ε ≤ (1 - δ / 2) * ((2 - δ) * (1 - δ)) := by
      rw [hid]
      have hnn : 0 ≤ δ ^ 2 * (5 / 2 - δ / 2) :=
        mul_nonneg (sq_nonneg δ) (by linarith [hδ_le_q])
      linarith [h4δ_le, hnn]
    exact (mul_le_mul_of_nonneg_right hfac hA_pos.le).trans_eq (by ring)
  have hmean_nn : 0 ≤ (2 - δ) * ((1 - δ) * A) :=
    mul_nonneg (by linarith [hδ_le_q]) (mul_nonneg (by linarith [hδ_le_q]) hA_pos.le)
  exact hprod.trans ((mul_le_mul hprob_ge hmean_ge hmean_nn
    (wordPairAvg_nonneg fun _ _ ↦ by split_ifs <;> norm_num)).trans hgood_lb)

/-- **Square Word-Pair Block Lower Bound**: for every `ε > 0`, there exists `A₀ > 0` such that for
every `A₁ ≥ A₀`, there exists `K₁ > 0` such that for every finite nonempty alphabet `α` with
`K₁ ≤ √(Fintype.card α)` and every `L : ℕ` with `A₀ ≤ L / √(Fintype.card α) ≤ A₁`, the uniform
average of `wordLcsLen u v` over `(u, v) ∈ (Fin L → α) × (Fin L → α)` is at least
`(2 - ε) * (L / √(Fintype.card α))`. -/
theorem wordLcs_block_expected_square_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ > 0, ∀ {A₁ : ℝ}, A₀ ≤ A₁ →
      ∃ K₁ > 0, ∀ {α : Type*} [Fintype α] [Nonempty α] (L : ℕ),
        K₁ ≤ Real.sqrt (Fintype.card α : ℝ) →
        A₀ ≤ (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) →
        (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) ≤ A₁ →
        (2 - ε) * ((L : ℝ) / Real.sqrt (Fintype.card α : ℝ)) ≤
          (∑ u : Fin L → α, ∑ v : Fin L → α, (wordLcsLen u v : ℝ)) /
            ((Fintype.card α : ℝ) ^ L * (Fintype.card α : ℝ) ^ L) := by
  rcases wordLcs_block_expected_square_ge_dec hε with ⟨A₀, hA₀, hbound⟩
  exact ⟨A₀, hA₀, fun {A₁} hA₁ ↦
    let ⟨K₁, hK₁, hb⟩ := hbound hA₁
    ⟨K₁, hK₁, fun {α} _ _ L hk hlo hhi ↦ @hb α _ (Classical.decEq α) _ L hk hlo hhi⟩⟩

end WordPairBlockBounds

end TauCeti
