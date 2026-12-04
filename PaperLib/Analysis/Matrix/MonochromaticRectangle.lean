module

public import PaperLib.Analysis.Matrix.GrothendieckFactorization
public import PaperLib.Analysis.Matrix.IdempotentSchurMultiplier

/-!
# Constant-Value Rectangles and Near-Contractive Blocky Rigidity

For a matrix `A : Matrix m n R`, a combinatorial rectangle `S × T` (`S : Finset m`, `T : Finset n`)
is a *`b`-rectangle* (`Matrix.IsConstRect A S T b`) if `A i j = b` for all `i ∈ S` and `j ∈ T`, and
is monochromatic (`∃ b : R, A.IsConstRect S T b`) if it is a `b`-rectangle for some `b : R`.

This unconditional module develops:
1. The structural API for `Matrix.IsConstRect` (empty/singleton cases, pairwise-equality
   characterization `Matrix.exists_isConstRect_iff_forall_eq`, monotonicity, transposition,
   entrywise maps, injective submatrix transport, and linear combinations).
2. Near-contractive boolean rigidity (`Matrix.isBlocky_of_gammaTwoNorm_lt_two_div_sqrt_three`):
   every `{0, 1}`-valued matrix over `[RCLike 𝕜]` with `γ₂(A) < 2 / √3` is blocky, yielding
   unconditional `100%` `1`-entry retention (`B = A`) across `γ < 2 / √3`.
3. Sharp majority constant-rectangle bounds for blocky matrices
   (`Matrix.exists_majority_isConstRect_of_isBlocky`): density `> 1 / 4` `1`-rectangles when
   `2 * #ones > |m| * |n|` and density `≥ 1 / 9` `0`-rectangles otherwise, establishing both
   branches of the monochromatic-rectangle theorem across `γ < 2 / √3`.
4. Hambardzumyan–Hatami–Hatami Lemma 3.5
   (`Matrix.exists_isConstRect_of_blockComplexity_le`): every finite integer matrix `A`
   with `A.blockComplexity ≤ L` contains a constant-value rectangle of size
   `|S| * |T| ≥ |m| * |n| / 9 ^ L`, whence `Matrix.IdempotentSchurMultiplierConjectureAt γ`
   implies dimension-free constant-value rectangles
   (`Matrix.exists_isConstRect_of_idempotentSchurMultiplierConjectureAt`).
5. Explicit infinite families of boolean matrices (`1 : Matrix (Fin n) (Fin n) ℤ` and the
   `n × 2 ^ n` boolean evaluation matrix `Matrix.boolEvalMatrix n`) proving hypothesis sharpness of
   both the strict `1`-majority threshold and the `γ₂` norm bound for constant-value rectangles and
   blocky `1`-entry retention.

## Main declarations

- **Constant rectangles**: `Matrix.IsConstRect`, `Matrix.isConstRect_def`,
  `Matrix.exists_isConstRect_iff_forall_eq`, `Matrix.isConstRect_empty_left`,
  `Matrix.isConstRect_empty_right`, `Matrix.isConstRect_singleton`, `Matrix.IsConstRect.mono`,
  `Matrix.IsConstRect.transpose`, `Matrix.IsConstRect.map`, `Matrix.IsConstRect.submatrix_map`,
  `Matrix.isConstRect_sum_smul`.
- **Near-contractive rigidity and blocky base cases**:
  `Matrix.isBlocky_of_schurMultiplierNorm_lt_two_div_sqrt_three`,
  `Matrix.isBlocky_of_gammaTwoNorm_lt_two_div_sqrt_three`,
  `Matrix.isBlocky_int_of_gammaTwoNorm_lt_two_div_sqrt_three`,
  `Matrix.exists_isBlocky_le_ones_of_gammaTwoNorm_lt_two_div_sqrt_three`,
  `Matrix.exists_one_isConstRect_gt_quarter_of_isBlocky`,
  `Matrix.exists_zero_isConstRect_ge_ninth_of_isBlocky`,
  `Matrix.exists_majority_isConstRect_of_isBlocky`,
  `Matrix.exists_majority_isConstRect_nonempty_of_isBlocky`,
  `Matrix.exists_isConstRect_of_isBlocky`,
  `Matrix.exists_majority_isConstRect_of_gammaTwoNorm_lt_two_div_sqrt_three`.
- **Block complexity to constant rectangles (`[HHH23, Lemma 3.5]`)**:
  `Matrix.exists_isConstRect_of_forall_isBlocky`,
  `Matrix.exists_isConstRect_of_blockComplexity_le`,
  `Matrix.exists_isConstRect_nonempty_of_blockComplexity_le`,
  `Matrix.exists_isConstRect_of_idempotentSchurMultiplierConjectureAt`.
- **Hypothesis-sharpness counterexamples**:
  `Matrix.card_mul_le_one_of_isConstRect_one_matrix`,
  `Matrix.not_exists_pos_density_one_rect_of_gammaTwoNorm_le_one`,
  `Matrix.boolEvalMatrix`, `Matrix.boolEvalMatrix_apply`,
  `Matrix.card_ones_boolEvalMatrix`,
  `Matrix.card_mul_le_of_isConstRect_boolEvalMatrix`,
  `Matrix.not_exists_pos_density_isConstRect_unbounded`,
  `Matrix.card_ones_mul_two_pow_le_of_isBlocky_le_boolEvalMatrix`,
  `Matrix.card_ones_le_of_isBlocky_le_boolEvalMatrix`,
  `Matrix.card_ones_le_of_isBlocky_le_boolEvalMatrix_real`,
  `Matrix.not_exists_pos_fraction_isBlocky_le_ones_unbounded`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Constant-Value `b`-Rectangles -/

section Definitions

/-- A combinatorial rectangle `S × T` (`S : Finset m`, `T : Finset n`) is a *`b`-rectangle* in
`A : Matrix m n R` if `A i j = b` for every `i ∈ S` and `j ∈ T`. -/
def IsConstRect {m n R : Type*} (A : Matrix m n R) (S : Finset m) (T : Finset n) (b : R) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, A i j = b

/-- Definitional unfolding of `Matrix.IsConstRect`. -/
theorem isConstRect_def {m n R : Type*} (A : Matrix m n R) (S : Finset m) (T : Finset n) (b : R) :
    A.IsConstRect S T b ↔ ∀ i ∈ S, ∀ j ∈ T, A i j = b :=
  Iff.rfl

/-- Over a nonempty value type `R`, existence of `b : R` making `S × T` a `b`-rectangle in `A` is
equivalent to pairwise equality of entries across `S × T`. -/
theorem exists_isConstRect_iff_forall_eq {m n R : Type*} [Nonempty R]
    (A : Matrix m n R) (S : Finset m) (T : Finset n) :
    (∃ b : R, A.IsConstRect S T b) ↔
      ∀ i₁ ∈ S, ∀ j₁ ∈ T, ∀ i₂ ∈ S, ∀ j₂ ∈ T, A i₁ j₁ = A i₂ j₂ := by
  constructor
  · rintro ⟨b, hb⟩ i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂
    rw [hb i₁ hi₁ j₁ hj₁, hb i₂ hi₂ j₂ hj₂]
  · intro hall
    by_cases hS : S.Nonempty
    · by_cases hT : T.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hS
        obtain ⟨j₀, hj₀⟩ := hT
        exact ⟨A i₀ j₀, fun i hi j hj ↦ hall i hi j hj i₀ hi₀ j₀ hj₀⟩
      · obtain ⟨b₀⟩ := ‹Nonempty R›
        rw [Finset.not_nonempty_iff_eq_empty] at hT
        exact ⟨b₀, by simp [IsConstRect, hT]⟩
    · obtain ⟨b₀⟩ := ‹Nonempty R›
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨b₀, by simp [IsConstRect, hS]⟩

/-- A rectangle with empty row set is a `b`-rectangle for every `b`. -/
@[simp] theorem isConstRect_empty_left {m n R : Type*} (A : Matrix m n R) (T : Finset n) (b : R) :
    A.IsConstRect ∅ T b := by
  simp [IsConstRect]

/-- A rectangle with empty column set is a `b`-rectangle for every `b`. -/
@[simp] theorem isConstRect_empty_right {m n R : Type*} (A : Matrix m n R) (S : Finset m) (b : R) :
    A.IsConstRect S ∅ b := by
  simp [IsConstRect]

/-- Every `1 × 1` singleton rectangle `{i} × {j}` is an `(A i j)`-rectangle. -/
@[simp] theorem isConstRect_singleton {m n R : Type*} (A : Matrix m n R) (i : m) (j : n) :
    A.IsConstRect {i} {j} (A i j) := by
  intro i' hi' j' hj'
  rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']

/-- Hereditary monotonicity of `Matrix.IsConstRect` under subset inclusion. -/
theorem IsConstRect.mono {m n R : Type*} {A : Matrix m n R}
    {S S' : Finset m} {T T' : Finset n} {b : R}
    (h : A.IsConstRect S T b) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    A.IsConstRect S' T' b :=
  fun i hi j hj ↦ h i (hS hi) j (hT hj)

/-- Transposing `A` swaps `S` and `T` in `Matrix.IsConstRect`. -/
theorem IsConstRect.transpose {m n R : Type*} {A : Matrix m n R}
    {S : Finset m} {T : Finset n} {b : R} (h : A.IsConstRect S T b) :
    Aᵀ.IsConstRect T S b :=
  fun j hj i hi ↦ h i hi j hj

/-- Entrywise maps send a `b`-rectangle to a `(φ b)`-rectangle. -/
theorem IsConstRect.map {m n R R' : Type*} {A : Matrix m n R}
    {S : Finset m} {T : Finset n} {b : R} (h : A.IsConstRect S T b) (φ : R → R') :
    (A.map φ).IsConstRect S T (φ b) :=
  fun i hi j hj ↦ by simp [h i hi j hj]

/-- Pushing a `b`-rectangle of `A.submatrix f g` forward along embeddings `f` and `g` yields a
`b`-rectangle of `A` of the same dimensions. -/
theorem IsConstRect.submatrix_map {m n m' n' R : Type*} {A : Matrix m n R}
    (f : m' ↪ m) (g : n' ↪ n) {S' : Finset m'} {T' : Finset n'} {b : R}
    (h : (A.submatrix f g).IsConstRect S' T' b) :
    A.IsConstRect (S'.map f) (T'.map g) b := by
  intro i hi j hj
  obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
  exact h i' hi' j' hj'

/-- If `S × T` is a `(c k)`-rectangle in each matrix `B k`, then `S × T` is a
`(∑ k ∈ I, σ k • c k)`-rectangle in `∑ k ∈ I, σ k • B k`. -/
theorem isConstRect_sum_smul {m n ι α R : Type*} [AddCommMonoid R] [DistribSMul α R]
    (I : Finset ι) (σ : ι → α) (B : ι → Matrix m n R) (c : ι → R)
    {S : Finset m} {T : Finset n} (hB : ∀ k ∈ I, (B k).IsConstRect S T (c k)) :
    (∑ k ∈ I, σ k • B k).IsConstRect S T (∑ k ∈ I, σ k • c k) := by
  intro i hi j hj
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [hB k hk i hi j hj]

end Definitions

/-! ### 2. Near-Contractive Boolean Rigidity (`γ₂(A) < 2 / √3`) -/

section NearContractive

/-- Any `{0, 1}`-valued finite matrix over `[RCLike 𝕜]` whose Schur multiplier norm is strictly
less than `2 / Real.sqrt 3` is blocky. -/
theorem isBlocky_of_schurMultiplierNorm_lt_two_div_sqrt_three {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hnorm : A.schurMultiplierNorm < 2 / Real.sqrt 3) :
    A.IsBlocky := by
  refine (isBlocky_iff_not_exists_corner (one_ne_zero : (1 : 𝕜) ≠ 0) A).mpr ⟨h01, ?_⟩
  rintro ⟨i₁, i₂, j₁, j₂, h₁₁, h₁₂, h₂₁, h₂₂⟩
  let f : Fin 2 → m := ![i₂, i₁]
  let g : Fin 2 → n := ![j₁, j₂]
  have hsub : A.submatrix f g = livshitsCornerMatrix 𝕜 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [f, g, h₁₁, h₁₂, h₂₁, h₂₂]
  have hge : 2 / Real.sqrt 3 ≤ A.schurMultiplierNorm := by
    calc 2 / Real.sqrt 3
        ≤ (livshitsCornerMatrix 𝕜).schurMultiplierNorm :=
          two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix
      _ = (A.submatrix f g).schurMultiplierNorm := by rw [hsub]
      _ ≤ A.schurMultiplierNorm := schurMultiplierNorm_submatrix_le A f g
  linarith

/-- Any `{0, 1}`-valued finite matrix over `[RCLike 𝕜]` whose `γ₂` factorization norm is strictly
less than `2 / Real.sqrt 3` is blocky. -/
theorem isBlocky_of_gammaTwoNorm_lt_two_div_sqrt_three {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] {A : Matrix m n 𝕜}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hγ : A.gammaTwoNorm < 2 / Real.sqrt 3) :
    A.IsBlocky := by
  classical
  exact isBlocky_of_schurMultiplierNorm_lt_two_div_sqrt_three h01
    ((schurMultiplierNorm_eq_gammaTwoNorm A).trans_lt hγ)

/-- Any `{0, 1}`-valued finite integer matrix `A : Matrix m n ℤ` whose real `γ₂` factorization
norm is strictly less than `2 / Real.sqrt 3` is blocky. -/
theorem isBlocky_int_of_gammaTwoNorm_lt_two_div_sqrt_three {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm < 2 / Real.sqrt 3) :
    A.IsBlocky := by
  have h01_real : ∀ i j, A.map (Int.cast : ℤ → ℝ) i j = 0 ∨ A.map (Int.cast : ℤ → ℝ) i j = 1 := by
    intro i j
    rcases h01 i j with h | h <;> simp [h]
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsBlocky :=
    isBlocky_of_gammaTwoNorm_lt_two_div_sqrt_three h01_real hγ
  refine IsBlocky.of_eq_zero_or_one h01 fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_
  have hc := hB.corner (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂)
    (by simp [h₁₁]) (by simp [h₁₂]) (by simp [h₂₁])
  simpa using hc

/-- **Unconditional near-contractive base case for blocky `1`-entry retention**: every
`{0, 1}`-valued finite integer matrix `A : Matrix m n ℤ` with
`(A.map Int.cast).gammaTwoNorm < 2 / Real.sqrt 3` admits the blocky submatrix `B = A` retaining
`100%` of its `1`-entries. -/
theorem exists_isBlocky_le_ones_of_gammaTwoNorm_lt_two_div_sqrt_three
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm < 2 / Real.sqrt 3) :
    ∃ B : Matrix m n ℤ,
      B.IsBlocky ∧
      (∀ i j, B i j = 1 → A i j = 1) ∧
      (Finset.univ.filter fun p : m × n ↦ B p.1 p.2 = 1).card =
        (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card :=
  ⟨A, isBlocky_int_of_gammaTwoNorm_lt_two_div_sqrt_three h01 hγ, fun _ _ h ↦ h, rfl⟩

end NearContractive

/-! ### 3. Majority Constant-Value Rectangles in Blocky Matrices -/

section BlockyRectangles

private lemma two_mul_sqrt_mul_le_div_add_div {r c M₀ N₀ : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hM₀ : 0 < M₀) (hN₀ : 0 < N₀) :
    2 * Real.sqrt (r * c) ≤ (r / M₀ + c / N₀) * Real.sqrt (M₀ * N₀) := by
  have h1 : 2 * (Real.sqrt (r / M₀) * Real.sqrt (c / N₀)) ≤ r / M₀ + c / N₀ := by
    have hsq := two_mul_le_add_sq (Real.sqrt (r / M₀)) (Real.sqrt (c / N₀))
    rw [Real.sq_sqrt (div_nonneg hr hM₀.le), Real.sq_sqrt (div_nonneg hc hN₀.le)] at hsq
    linarith
  have hprod :
      Real.sqrt (r / M₀) * Real.sqrt (c / N₀) * Real.sqrt (M₀ * N₀) = Real.sqrt (r * c) := by
    rw [← Real.sqrt_mul (div_nonneg hr hM₀.le), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hM₀.ne', hN₀.ne']
  calc 2 * Real.sqrt (r * c)
      = (2 * (Real.sqrt (r / M₀) * Real.sqrt (c / N₀))) * Real.sqrt (M₀ * N₀) := by
        rw [← hprod]; ring
    _ ≤ (r / M₀ + c / N₀) * Real.sqrt (M₀ * N₀) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)

/-- **Strict `1`-majority constant-rectangle bound in blocky matrices**: if a blocky matrix
`A : Matrix m n ℤ` on finite index sets `m, n` satisfies
`Fintype.card m * Fintype.card n < 2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card`,
then there exist nonempty subsets `S : Finset m` and `T : Finset n` forming a `1`-rectangle in `A`
with strict `1 / 4` density `(Fintype.card m * Fintype.card n : ℝ) / 4 < (S.card * T.card : ℝ)`
(equivalently `Fintype.card m * Fintype.card n < 4 * (S.card * T.card)`). -/
theorem exists_one_isConstRect_gt_quarter_of_isBlocky {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsBlocky)
    (hmaj : Fintype.card m * Fintype.card n <
      2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card) :
    ∃ (S : Finset m) (T : Finset n),
      S.Nonempty ∧ T.Nonempty ∧
      A.IsConstRect S T 1 ∧
      (Fintype.card m * Fintype.card n : ℝ) / 4 < (S.card * T.card : ℝ) ∧
      Fintype.card m * Fintype.card n < 4 * (S.card * T.card) := by
  classical
  obtain ⟨k, R_set, C_set, hR, hC, hA_eq⟩ :=
    (isBlocky_iff_exists_disjoint_rectangles (by decide : (1 : ℤ) ≠ 0) A).mp hA
  set F_set : Finset (m × n) := Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1
  have hF_biUnion : F_set = Finset.univ.biUnion fun a : Fin k ↦ R_set a ×ˢ C_set a := by
    ext ⟨i, j⟩
    simp only [F_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, hA_eq i j]
    split_ifs with hex <;> simp [hex]
  have hRC_disj :
      Pairwise fun a b : Fin k ↦ Disjoint (R_set a ×ˢ C_set a) (R_set b ×ˢ C_set b) := by
    intro a b hab
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp (hR hab) (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have hF_card : F_set.card = ∑ a : Fin k, (R_set a).card * (C_set a).card := by
    rw [hF_biUnion, Finset.card_biUnion fun a _ b _ hab ↦ hRC_disj hab]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.card_product (R_set a) (C_set a)
  have hR_sum_le : ∑ a : Fin k, (R_set a).card ≤ Fintype.card m := by
    rw [← Finset.card_biUnion fun a _ b _ hab ↦ hR hab]
    exact Finset.card_le_univ _
  have hC_sum_le : ∑ a : Fin k, (C_set a).card ≤ Fintype.card n := by
    rw [← Finset.card_biUnion fun a _ b _ hab ↦ hC hab]
    exact Finset.card_le_univ _
  set M₀ : ℕ := Fintype.card m
  set N₀ : ℕ := Fintype.card n
  have hF_le_MN : F_set.card ≤ M₀ * N₀ :=
    (Finset.card_le_univ F_set).trans_eq (Fintype.card_prod m n)
  have hMN_pos : 0 < M₀ * N₀ := by omega
  have hM₀_pos : 0 < M₀ := Nat.pos_of_mul_pos_right hMN_pos
  have hN₀_pos : 0 < N₀ := Nat.pos_of_mul_pos_left hMN_pos
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_cases hk0 : k = 0
    · subst hk0
      have hF0 : F_set.card = 0 := by rw [hF_card]; simp
      omega
    · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0)
      exact Finset.univ_nonempty
  obtain ⟨a₀, _, ha₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun a : Fin k ↦ (R_set a).card * (C_set a).card) hk_ne
  set μ : ℝ := ((R_set a₀).card : ℝ) * ((C_set a₀).card : ℝ)
  have hμ_nonneg : 0 ≤ μ := by positivity
  have h1_rect : A.IsConstRect (R_set a₀) (C_set a₀) 1 := by
    intro i hi j hj
    rw [hA_eq i j]
    have hex : ∃ a, i ∈ R_set a ∧ j ∈ C_set a := ⟨a₀, hi, hj⟩
    simp [hex]
  have hM₀r : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
  have hN₀r : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀_pos
  have hterm_le (a : Fin k) :
      2 * ((R_set a).card * (C_set a).card : ℝ) ≤
        Real.sqrt (μ * (M₀ * N₀ : ℝ)) *
          (((R_set a).card : ℝ) / M₀ + ((C_set a).card : ℝ) / N₀) := by
    set r : ℝ := ((R_set a).card : ℝ)
    set c : ℝ := ((C_set a).card : ℝ)
    have hrc_le : r * c ≤ μ := by
      dsimp only [r, c, μ]
      exact_mod_cast ha₀_max a (Finset.mem_univ a)
    have hsqrt_le : Real.sqrt (r * c) ≤ Real.sqrt μ := Real.sqrt_le_sqrt hrc_le
    have hamgm := two_mul_sqrt_mul_le_div_add_div (r := r) (c := c)
      (by positivity) (by positivity) hM₀r hN₀r
    have hrc_eq : 2 * (r * c) = Real.sqrt (r * c) * (2 * Real.sqrt (r * c)) := by
      have hsq := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg (R_set a).card)
        (Nat.cast_nonneg (C_set a).card))
      linarith
    calc 2 * (r * c)
        = Real.sqrt (r * c) * (2 * Real.sqrt (r * c)) := hrc_eq
      _ ≤ Real.sqrt μ * ((r / M₀ + c / N₀) * Real.sqrt (M₀ * N₀)) :=
          mul_le_mul hsqrt_le hamgm (by positivity) (Real.sqrt_nonneg _)
      _ = Real.sqrt (μ * (M₀ * N₀ : ℝ)) * (r / M₀ + c / N₀) := by
          rw [Real.sqrt_mul hμ_nonneg]
          ring
  have hsum_div :
      ∑ a : Fin k, (((R_set a).card : ℝ) / M₀ + ((C_set a).card : ℝ) / N₀) ≤ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h1 : (∑ a : Fin k, ((R_set a).card : ℝ)) / M₀ ≤ 1 := by
      rw [div_le_one hM₀r]
      exact_mod_cast hR_sum_le
    have h2 : (∑ a : Fin k, ((C_set a).card : ℝ)) / N₀ ≤ 1 := by
      rw [div_le_one hN₀r]
      exact_mod_cast hC_sum_le
    linarith
  have hlt_sqrt : (M₀ * N₀ : ℝ) < 2 * Real.sqrt (μ * (M₀ * N₀ : ℝ)) := by
    have hmaj_r : (M₀ * N₀ : ℝ) < 2 * (F_set.card : ℝ) := by exact_mod_cast hmaj
    have hF_r :
        2 * (F_set.card : ℝ) = ∑ a : Fin k, 2 * ((R_set a).card * (C_set a).card : ℝ) := by
      rw [hF_card, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
    calc (M₀ * N₀ : ℝ)
        < ∑ a : Fin k, 2 * ((R_set a).card * (C_set a).card : ℝ) := hmaj_r.trans_eq hF_r
      _ ≤ ∑ a : Fin k, Real.sqrt (μ * (M₀ * N₀ : ℝ)) *
            (((R_set a).card : ℝ) / M₀ + ((C_set a).card : ℝ) / N₀) :=
          Finset.sum_le_sum fun a _ ↦ hterm_le a
      _ = Real.sqrt (μ * (M₀ * N₀ : ℝ)) *
            ∑ a : Fin k, (((R_set a).card : ℝ) / M₀ + ((C_set a).card : ℝ) / N₀) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt (μ * (M₀ * N₀ : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hsum_div (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (μ * (M₀ * N₀ : ℝ)) := by ring
  have hsq_lt : (M₀ * N₀ : ℝ) ^ 2 < 4 * (μ * (M₀ * N₀ : ℝ)) := by
    have hpow := pow_lt_pow_left₀ hlt_sqrt (by positivity) two_ne_zero
    calc (M₀ * N₀ : ℝ) ^ 2
        < (2 * Real.sqrt (μ * (M₀ * N₀ : ℝ))) ^ 2 := hpow
      _ = 4 * (Real.sqrt (μ * (M₀ * N₀ : ℝ))) ^ 2 := by ring
      _ = 4 * (μ * (M₀ * N₀ : ℝ)) := by
          rw [Real.sq_sqrt (mul_nonneg hμ_nonneg (by positivity))]
  have hμ_gt : (M₀ * N₀ : ℝ) / 4 < μ := by
    have hpos : (0 : ℝ) < M₀ * N₀ := mul_pos hM₀r hN₀r
    nlinarith
  have hnat_lt : M₀ * N₀ < 4 * ((R_set a₀).card * (C_set a₀).card) := by
    have hr : (M₀ * N₀ : ℝ) < 4 * μ := by linarith
    dsimp only [μ] at hr
    exact_mod_cast hr
  have hRC_pos : 0 < (R_set a₀).card * (C_set a₀).card := by omega
  have hR_ne : (R_set a₀).Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hRC_pos)
  have hC_ne : (C_set a₀).Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hRC_pos)
  exact ⟨R_set a₀, C_set a₀, hR_ne, hC_ne, h1_rect, hμ_gt, hnat_lt⟩

/-- **Majority constant-value rectangles in blocky matrices**: for any blocky matrix
`A : Matrix m n ℤ` on finite index sets `m, n` with
`F = (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card`:
- if `|m| * |n| < 2 * F`, there exists a `1`-rectangle `S × T` with
  `|m| * |n| / 4 < |S| * |T|` (hence `|m| * |n| / 9 ≤ |S| * |T|`);
- otherwise (`2 * F ≤ |m| * |n|`), there exists a `0`-rectangle `S × T` with
  `|m| * |n| / 9 ≤ |S| * |T|`. -/
theorem exists_majority_isConstRect_of_isBlocky {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsBlocky) :
    ∃ (S : Finset m) (T : Finset n),
      A.IsConstRect S T
        (if Fintype.card m * Fintype.card n <
            2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card
          then 1 else 0) ∧
      (Fintype.card m * Fintype.card n : ℝ) / 9 ≤ (S.card * T.card : ℝ) := by
  classical
  obtain ⟨k, R_set, C_set, hR, hC, hA_eq⟩ :=
    (isBlocky_iff_exists_disjoint_rectangles (by decide : (1 : ℤ) ≠ 0) A).mp hA
  set F_set : Finset (m × n) := Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1
  have hF_biUnion : F_set = Finset.univ.biUnion fun a : Fin k ↦ R_set a ×ˢ C_set a := by
    ext ⟨i, j⟩
    simp only [F_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, hA_eq i j]
    split_ifs with hex <;> simp [hex]
  have hRC_disj :
      Pairwise fun a b : Fin k ↦ Disjoint (R_set a ×ˢ C_set a) (R_set b ×ˢ C_set b) := by
    intro a b hab
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp (hR hab) (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have hF_card : F_set.card = ∑ a : Fin k, (R_set a).card * (C_set a).card := by
    rw [hF_biUnion, Finset.card_biUnion fun a _ b _ hab ↦ hRC_disj hab]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.card_product (R_set a) (C_set a)
  set M₀ : ℕ := Fintype.card m
  set N₀ : ℕ := Fintype.card n
  by_cases hmaj : M₀ * N₀ < 2 * F_set.card
  · simp only [hmaj, ↓reduceIte]
    obtain ⟨S, T, _, _, hrect, hgt, _⟩ := exists_one_isConstRect_gt_quarter_of_isBlocky hA hmaj
    refine ⟨S, T, hrect, ?_⟩
    have hnn : (0 : ℝ) ≤ M₀ * N₀ := by positivity
    linarith
  · simp only [hmaj, ↓reduceIte]
    have hle_half : 2 * F_set.card ≤ M₀ * N₀ := Nat.le_of_not_lt hmaj
    by_cases hMN0 : M₀ = 0 ∨ N₀ = 0
    · refine ⟨∅, ∅, isConstRect_empty_left A ∅ 0, ?_⟩
      rcases hMN0 with h0 | h0 <;> simp [h0]
    push Not at hMN0
    obtain ⟨hM₀_ne, hN₀_ne⟩ := hMN0
    have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero hM₀_ne
    have hN₀_pos : 0 < N₀ := Nat.pos_of_ne_zero hN₀_ne
    have h0_rect_left (I : Finset (Fin k)) :
        A.IsConstRect (I.biUnion R_set) (Finset.univ \ I.biUnion C_set) 0 := by
      intro i hi j hj
      obtain ⟨a, haI, hiR⟩ := Finset.mem_biUnion.mp hi
      have hj_not : j ∉ I.biUnion C_set := (Finset.mem_sdiff.mp hj).2
      rw [hA_eq i j]
      split_ifs with hex
      · obtain ⟨a', hiR', hjC'⟩ := hex
        have haa' : a = a' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hR hne) hiR hiR'
        exact (hj_not (Finset.mem_biUnion.mpr ⟨a, haI, haa' ▸ hjC'⟩)).elim
      · rfl
    have h0_rect_right (I : Finset (Fin k)) :
        A.IsConstRect (Finset.univ \ I.biUnion R_set) (I.biUnion C_set) 0 := by
      intro i hi j hj
      obtain ⟨a, haI, hjC⟩ := Finset.mem_biUnion.mp hj
      have hi_not : i ∉ I.biUnion R_set := (Finset.mem_sdiff.mp hi).2
      rw [hA_eq i j]
      split_ifs with hex
      · obtain ⟨a', hiR', hjC'⟩ := hex
        have haa' : a = a' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hC hne) hjC hjC'
        exact (hi_not (Finset.mem_biUnion.mpr ⟨a, haI, haa' ▸ hiR'⟩)).elim
      · rfl
    set R_all : Finset m := Finset.univ.biUnion R_set
    set R_out : Finset m := Finset.univ \ R_all
    have hR_out_univ : A.IsConstRect R_out Finset.univ 0 := by
      intro i hi j _
      have hi_not : i ∉ R_all := (Finset.mem_sdiff.mp hi).2
      rw [hA_eq i j]
      split_ifs with hex
      · obtain ⟨a, hiR, _⟩ := hex
        exact (hi_not (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hiR⟩)).elim
      · rfl
    by_cases hCase1 : M₀ ≤ 3 * R_out.card
    · refine ⟨R_out, Finset.univ, hR_out_univ, ?_⟩
      have hr : (M₀ : ℝ) ≤ 3 * (R_out.card : ℝ) := by exact_mod_cast hCase1
      have hn_eq : (Finset.univ : Finset n).card = N₀ := Finset.card_univ
      rw [hn_eq]
      have hN₀r : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
      nlinarith
    · push Not at hCase1
      by_cases hCase2 : ∃ a : Fin k, M₀ ≤ 3 * (R_set a).card
      · obtain ⟨a, ha_heavy⟩ := hCase2
        let I : Finset (Fin k) := {a}
        have hRI : I.biUnion R_set = R_set a := Finset.singleton_biUnion
        have hCI : I.biUnion C_set = C_set a := Finset.singleton_biUnion
        by_cases hCa : 3 * (C_set a).card ≤ 2 * N₀
        · refine ⟨R_set a, Finset.univ \ C_set a, ?_, ?_⟩
          · simpa [hRI, hCI] using h0_rect_left I
          · have hC_le : (C_set a).card ≤ N₀ := Finset.card_le_univ _
            have hdiff_card : (Finset.univ \ C_set a).card = N₀ - (C_set a).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            have hdiff_ge : N₀ ≤ 3 * (Finset.univ \ C_set a).card := by omega
            have h1 : (M₀ : ℝ) ≤ 3 * ((R_set a).card : ℝ) := by exact_mod_cast ha_heavy
            have h2 : (N₀ : ℝ) ≤ 3 * ((Finset.univ \ C_set a).card : ℝ) := by
              exact_mod_cast hdiff_ge
            nlinarith
        · push Not at hCa
          refine ⟨Finset.univ \ R_set a, C_set a, ?_, ?_⟩
          · simpa [hRI, hCI] using h0_rect_right I
          · have hblock_le : (R_set a).card * (C_set a).card ≤ F_set.card := by
              rw [hF_card]
              exact Finset.single_le_sum
                (f := fun b : Fin k ↦ (R_set b).card * (C_set b).card)
                (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a)
            have h2block : 2 * ((R_set a).card * (C_set a).card) ≤ M₀ * N₀ :=
              (Nat.mul_le_mul_left 2 hblock_le).trans hle_half
            have hRa_pos : 0 < (R_set a).card := by omega
            have h4R_lt : 4 * (R_set a).card * N₀ < 3 * M₀ * N₀ := by
              calc 4 * (R_set a).card * N₀
                  = 2 * (R_set a).card * (2 * N₀) := by ring
                _ < 2 * (R_set a).card * (3 * (C_set a).card) :=
                    Nat.mul_lt_mul_of_pos_left hCa (by omega)
                _ = 3 * (2 * ((R_set a).card * (C_set a).card)) := by ring
                _ ≤ 3 * (M₀ * N₀) := Nat.mul_le_mul_left 3 h2block
                _ = 3 * M₀ * N₀ := by ring
            have h4R_le : 4 * (R_set a).card < 3 * M₀ := by
              by_contra hge
              push Not at hge
              have := Nat.mul_le_mul_right N₀ hge
              omega
            have hR_le : (R_set a).card ≤ M₀ := Finset.card_le_univ _
            have hdiff_card : (Finset.univ \ R_set a).card = M₀ - (R_set a).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            have hdiff_ge : M₀ ≤ 4 * (Finset.univ \ R_set a).card := by omega
            have h1 : (M₀ : ℝ) ≤ 4 * ((Finset.univ \ R_set a).card : ℝ) := by
              exact_mod_cast hdiff_ge
            have h2 : 2 * (N₀ : ℝ) ≤ 3 * ((C_set a).card : ℝ) := by exact_mod_cast hCa.le
            nlinarith
      · push Not at hCase2
        have hR_all_card : R_all.card = ∑ a : Fin k, (R_set a).card :=
          Finset.card_biUnion fun a _ b _ hab ↦ hR hab
        have hR_part : R_out.card + R_all.card = M₀ := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have hle : R_all.card ≤ M₀ := Finset.card_le_univ _
          omega
        let prefI (r : ℕ) : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ a.1 < r
        let prefSum (r : ℕ) : ℕ := (prefI r).biUnion R_set |>.card
        have hpref_zero : prefSum 0 = 0 := by
          have hemp : prefI 0 = ∅ := by ext a; simp [prefI]
          simp [prefSum, hemp]
        have hpref_k : prefSum k = R_all.card := by
          have huniv : prefI k = Finset.univ := by ext a; simp [prefI]
          simp [prefSum, huniv, R_all]
        have hpref_succ {r : ℕ} (hr : r < k) :
            prefSum (r + 1) = prefSum r + (R_set ⟨r, hr⟩).card := by
          have hins : prefI (r + 1) = insert ⟨r, hr⟩ (prefI r) := by
            ext a
            simp only [prefI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot_mem : (⟨r, hr⟩ : Fin k) ∉ prefI r := by simp [prefI]
          have hdisj : Disjoint (R_set ⟨r, hr⟩) ((prefI r).biUnion R_set) := by
            rw [Finset.disjoint_biUnion_right]
            intro a ha
            have hne : (⟨r, hr⟩ : Fin k) ≠ a := fun heq ↦ hnot_mem (heq ▸ ha)
            exact hR hne
          dsimp only [prefSum]
          rw [hins, Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj]
          omega
        have hex : ∃ r, r ≤ k ∧ M₀ ≤ 3 * prefSum r := ⟨k, le_rfl, by omega⟩
        let rStar : ℕ := Nat.find hex
        have hrStar_spec : rStar ≤ k ∧ M₀ ≤ 3 * prefSum rStar := Nat.find_spec hex
        have hrStar_pos : 0 < rStar := by
          by_contra h0
          have hr0 : rStar = 0 := by omega
          have hle0 := hrStar_spec.2
          rw [hr0, hpref_zero] at hle0
          omega
        set r₀ : ℕ := rStar - 1
        have hrStar_eq : rStar = r₀ + 1 := (Nat.succ_pred_eq_of_pos hrStar_pos).symm
        have hr₀_lt_k : r₀ < k := by omega
        have hr₀_min : ¬ (r₀ ≤ k ∧ M₀ ≤ 3 * prefSum r₀) :=
          Nat.find_min hex (by omega : r₀ < rStar)
        have hr₀_lt : 3 * prefSum r₀ < M₀ := by
          by_contra hge
          exact hr₀_min ⟨hr₀_lt_k.le, Nat.le_of_not_lt hge⟩
        have hrStar_upper : 3 * prefSum rStar < 2 * M₀ := by
          rw [hrStar_eq, hpref_succ hr₀_lt_k]
          have hstep := hCase2 ⟨r₀, hr₀_lt_k⟩
          omega
        set I : Finset (Fin k) := prefI rStar
        set RI : Finset m := I.biUnion R_set
        set CI : Finset n := I.biUnion C_set
        have hRI_ge : M₀ ≤ 3 * RI.card := hrStar_spec.2
        have hRI_compl_ge : M₀ ≤ 3 * (Finset.univ \ RI).card := by
          have hle : RI.card ≤ M₀ := Finset.card_le_univ _
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have hlt2 : 3 * RI.card < 2 * M₀ := hrStar_upper
          omega
        by_cases hCI : 2 * CI.card ≤ N₀
        · refine ⟨RI, Finset.univ \ CI, h0_rect_left I, ?_⟩
          have hCI_le : CI.card ≤ N₀ := Finset.card_le_univ _
          have hdiff_ge : N₀ ≤ 2 * (Finset.univ \ CI).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            omega
          have h1 : (M₀ : ℝ) ≤ 3 * (RI.card : ℝ) := by exact_mod_cast hRI_ge
          have h2 : (N₀ : ℝ) ≤ 2 * ((Finset.univ \ CI).card : ℝ) := by exact_mod_cast hdiff_ge
          nlinarith
        · push Not at hCI
          refine ⟨Finset.univ \ RI, CI, h0_rect_right I, ?_⟩
          have h1 : (M₀ : ℝ) ≤ 3 * ((Finset.univ \ RI).card : ℝ) := by
            exact_mod_cast hRI_compl_ge
          have h2 : (N₀ : ℝ) ≤ 2 * (CI.card : ℝ) := by exact_mod_cast hCI.le
          nlinarith

/-- **Complementary `0`-branch constant-rectangle bound in blocky matrices**: if a blocky matrix
`A : Matrix m n ℤ` on finite index sets `m, n` satisfies
`2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card ≤ Fintype.card m * Fintype.card n`,
then there exist subsets `S : Finset m` and `T : Finset n` forming a `0`-rectangle in `A` with
`(Fintype.card m * Fintype.card n : ℝ) / 9 ≤ (S.card * T.card : ℝ)`. -/
theorem exists_zero_isConstRect_ge_ninth_of_isBlocky {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsBlocky)
    (hle : 2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card ≤
      Fintype.card m * Fintype.card n) :
    ∃ (S : Finset m) (T : Finset n),
      A.IsConstRect S T 0 ∧
      (Fintype.card m * Fintype.card n : ℝ) / 9 ≤ (S.card * T.card : ℝ) := by
  obtain ⟨S, T, hrect, hcard⟩ := exists_majority_isConstRect_of_isBlocky hA
  have hnot_lt :
      ¬ Fintype.card m * Fintype.card n <
        2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card :=
    not_lt_of_ge hle
  simp only [hnot_lt, ↓reduceIte] at hrect
  exact ⟨S, T, hrect, hcard⟩

/-- Every blocky matrix `B : Matrix m n ℤ` on finite index sets `m, n` contains a `b`-rectangle
(`b ∈ {0, 1}`) of size `|S| * |T| ≥ |m| * |n| / 9`. -/
theorem exists_isConstRect_of_isBlocky {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℤ} (hB : B.IsBlocky) :
    ∃ (S : Finset m) (T : Finset n) (b : ℤ),
      (b = 0 ∨ b = 1) ∧ B.IsConstRect S T b ∧
      (Fintype.card m * Fintype.card n : ℝ) / 9 ≤ (S.card * T.card : ℝ) := by
  obtain ⟨S, T, hrect, hcard⟩ := exists_majority_isConstRect_of_isBlocky hB
  refine ⟨S, T, _, ?_, hrect, hcard⟩
  split_ifs <;> simp

/-- **Nonempty majority constant-rectangle bound for blocky matrices**: on nonempty finite index
sets `m, n`, every blocky matrix `A : Matrix m n ℤ` contains a nonempty `b`-rectangle `S × T`
(`b = 1` when `|m| * |n| < 2 * #ones(A)` and `b = 0` otherwise) of density
`(|S| * |T|) / (|m| * |n|) ≥ 1 / 9`. -/
theorem exists_majority_isConstRect_nonempty_of_isBlocky {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {A : Matrix m n ℤ} (hA : A.IsBlocky) :
    ∃ (S : Finset m) (T : Finset n),
      S.Nonempty ∧ T.Nonempty ∧
      A.IsConstRect S T
        (if Fintype.card m * Fintype.card n <
            2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card
          then 1 else 0) ∧
      (1 / 9 : ℝ) ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by
  obtain ⟨S, T, hrect, hcard⟩ := exists_majority_isConstRect_of_isBlocky hA
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hmn_pos : (0 : ℝ) < Fintype.card m * Fintype.card n := mul_pos hm_pos hn_pos
  have hdiv : (1 / 9 : ℝ) ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by
    rw [le_div_iff₀ hmn_pos]
    linarith
  have hST_pos : 0 < (S.card * T.card : ℝ) := by linarith
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hs0 : S.card = 0 := by omega
    simp [hs0] at hST_pos)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have ht0 : T.card = 0 := by omega
    simp [ht0] at hST_pos)
  exact ⟨S, T, hS_ne, hT_ne, hrect, hdiv⟩

/-- **Unconditional near-contractive base case of the monochromatic-rectangle theorem**: every
`{0, 1}`-valued matrix `A : Matrix m n ℤ` on nonempty finite index sets `m, n` with
`(A.map Int.cast).gammaTwoNorm < 2 / Real.sqrt 3` contains a monochromatic rectangle `S × T`
of density `(|S| * |T|) / (|m| * |n|) ≥ 1 / 9` that is a `1`-rectangle if `2 * #ones > |m| * |n|`
and a `0`-rectangle otherwise. -/
theorem exists_majority_isConstRect_of_gammaTwoNorm_lt_two_div_sqrt_three
    {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {A : Matrix m n ℤ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm < 2 / Real.sqrt 3) :
    ∃ (S : Finset m) (T : Finset n),
      S.Nonempty ∧ T.Nonempty ∧
      A.IsConstRect S T
        (if Fintype.card m * Fintype.card n <
            2 * (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 = 1).card
          then 1 else 0) ∧
      (1 / 9 : ℝ) ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) :=
  exists_majority_isConstRect_nonempty_of_isBlocky
    (isBlocky_int_of_gammaTwoNorm_lt_two_div_sqrt_three h01 hγ)

end BlockyRectangles

/-! ### 4. Block Complexity to Constant-Value Rectangles (`[HHH23, Lemma 3.5]`) -/

section BlockComplexityBound

/-- Simultaneous constant-rectangle lemma: any `r` blocky matrices `B 0, ..., B (r - 1)` on finite
`m × n` admit a common rectangle `S × T` with `|S| * |T| ≥ |m| * |n| / 9 ^ r` that is constant on
every `B k`. -/
theorem exists_isConstRect_of_forall_isBlocky :
    ∀ (r : ℕ) {m n : Type*} [Fintype m] [Fintype n] (B : Fin r → Matrix m n ℤ),
      (∀ k, (B k).IsBlocky) →
      ∃ (S : Finset m) (T : Finset n),
        (∀ k, ∃ c : ℤ, (B k).IsConstRect S T c) ∧
        (Fintype.card m * Fintype.card n : ℝ) / (9 : ℝ) ^ r ≤ (S.card * T.card : ℝ)
  | 0, m, n, _, _, _, _ =>
    ⟨Finset.univ, Finset.univ, fun k ↦ k.elim0, by simp⟩
  | r + 1, m, n, _, _, B, hB => by
    obtain ⟨S₀, T₀, b₀, _, hB0, hcard0⟩ := exists_isConstRect_of_isBlocky (hB 0)
    let f : S₀ ↪ m := ⟨Subtype.val, Subtype.val_injective⟩
    let g : T₀ ↪ n := ⟨Subtype.val, Subtype.val_injective⟩
    let B' : Fin r → Matrix S₀ T₀ ℤ := fun k ↦ (B k.succ).submatrix f g
    have hB' : ∀ k, (B' k).IsBlocky := fun k ↦ (hB k.succ).submatrix f g
    obtain ⟨S₁, T₁, hconst, hcard1⟩ := exists_isConstRect_of_forall_isBlocky r B' hB'
    let S : Finset m := S₁.map f
    let T : Finset n := T₁.map g
    have hS_sub : S ⊆ S₀ := by
      intro i hi
      obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
      exact i'.2
    have hT_sub : T ⊆ T₀ := by
      intro j hj
      obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
      exact j'.2
    refine ⟨S, T, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact ⟨b₀, hB0.mono hS_sub hT_sub⟩
      · intro k'
        obtain ⟨c, hc⟩ := hconst k'
        exact ⟨c, hc.submatrix_map f g⟩
    · have hS_card : S.card = S₁.card := Finset.card_map f
      have hT_card : T.card = T₁.card := Finset.card_map g
      have hS₀_card : Fintype.card S₀ = S₀.card := Fintype.card_coe S₀
      have hT₀_card : Fintype.card T₀ = T₀.card := Fintype.card_coe T₀
      rw [hS₀_card, hT₀_card] at hcard1
      rw [hS_card, hT_card]
      calc (Fintype.card m * Fintype.card n : ℝ) / (9 : ℝ) ^ (r + 1)
          = ((Fintype.card m * Fintype.card n : ℝ) / 9) / (9 : ℝ) ^ r := by
            rw [pow_succ', div_div]
        _ ≤ (S₀.card * T₀.card : ℝ) / (9 : ℝ) ^ r :=
            div_le_div_of_nonneg_right hcard0 (by positivity)
        _ ≤ (S₁.card * T₁.card : ℝ) := hcard1

/-- **Hambardzumyan–Hatami–Hatami Lemma 3.5**: every finite integer matrix `A : Matrix m n ℤ`
with `A.blockComplexity ≤ L` contains a constant-value rectangle `S × T` satisfying
`(Fintype.card m * Fintype.card n : ℝ) / 9 ^ L ≤ S.card * T.card`. -/
theorem exists_isConstRect_of_blockComplexity_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) {L : ℕ} (hL : A.blockComplexity ≤ L) :
    ∃ (S : Finset m) (T : Finset n),
      (∃ b : ℤ, A.IsConstRect S T b) ∧
      (Fintype.card m * Fintype.card n : ℝ) / (9 : ℝ) ^ L ≤ (S.card * T.card : ℝ) := by
  obtain ⟨B, σ, hB, hA_eq⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A
  obtain ⟨S, T, hconst, hcard⟩ :=
    exists_isConstRect_of_forall_isBlocky A.blockComplexity B fun k ↦ (hB k).1
  choose c hc using hconst
  have hA_const : ∃ b : ℤ, A.IsConstRect S T b := by
    rw [hA_eq]
    exact ⟨∑ k : Fin A.blockComplexity, σ k • c k,
      isConstRect_sum_smul Finset.univ σ B c fun k _ ↦ hc k⟩
  have hpow : (9 : ℝ) ^ A.blockComplexity ≤ (9 : ℝ) ^ L :=
    pow_le_pow_right₀ (by norm_num) hL
  have hdiv :
      (Fintype.card m * Fintype.card n : ℝ) / (9 : ℝ) ^ L ≤
        (Fintype.card m * Fintype.card n : ℝ) / (9 : ℝ) ^ A.blockComplexity :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  exact ⟨S, T, hA_const, hdiv.trans hcard⟩

/-- Nonempty-index density form of `Matrix.exists_isConstRect_of_blockComplexity_le`: on nonempty
finite index sets `m, n`, every integer matrix `A : Matrix m n ℤ` with `A.blockComplexity ≤ L`
contains a nonempty constant-value rectangle `S × T` of density
`(|S| * |T|) / (|m| * |n|) ≥ 1 / 9 ^ L`. -/
theorem exists_isConstRect_nonempty_of_blockComplexity_le {m n : Type*}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℤ) {L : ℕ} (hL : A.blockComplexity ≤ L) :
    ∃ (S : Finset m) (T : Finset n),
      S.Nonempty ∧ T.Nonempty ∧ (∃ b : ℤ, A.IsConstRect S T b) ∧
      (1 : ℝ) / (9 : ℝ) ^ L ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by
  obtain ⟨S, T, hconst, hcard⟩ := exists_isConstRect_of_blockComplexity_le A hL
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hmn_pos : (0 : ℝ) < Fintype.card m * Fintype.card n := mul_pos hm_pos hn_pos
  have hdiv :
      (1 : ℝ) / (9 : ℝ) ^ L ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hmn_pos]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ L)).mp hcard
    linarith
  have hpos_ST : 0 < (S.card * T.card : ℝ) := by
    have hpos_c : (0 : ℝ) < (1 : ℝ) / (9 : ℝ) ^ L := by positivity
    exact (div_pos_iff_of_pos_right hmn_pos).mp (hpos_c.trans_le hdiv)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hs0 : S.card = 0 := by omega
    simp [hs0] at hpos_ST)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have ht0 : T.card = 0 := by omega
    simp [ht0] at hpos_ST)
  exact ⟨S, T, hS_ne, hT_ne, hconst, hdiv⟩

/-- **Conditional deduction of dimension-free constant-value rectangles from the Idempotent Schur
Multiplier Conjecture** (`[HHH23, Lemma 3.5]`): assuming
`Matrix.IdempotentSchurMultiplierConjectureAt γ`, there exists `c > 0` depending only on `γ` such
that every `{0, 1}`-valued matrix `A : Matrix m n ℤ` on nonempty finite index sets `m, n` with
`(A.map Int.cast).gammaTwoNorm ≤ γ` contains a nonempty constant-value rectangle `S × T` of density
`(|S| * |T|) / (|m| * |n|) ≥ c`. -/
theorem exists_isConstRect_of_idempotentSchurMultiplierConjectureAt {γ : ℝ}
    (hconj : IdempotentSchurMultiplierConjectureAt γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
      (A : Matrix m n ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ (S : Finset m) (T : Finset n),
        S.Nonempty ∧ T.Nonempty ∧ (∃ b : ℤ, A.IsConstRect S T b) ∧
        c ≤ (S.card * T.card : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by
  obtain ⟨L, hL⟩ := blockComplexity_le_of_idempotentSchurMultiplierConjectureAt hconj
  refine ⟨(1 : ℝ) / (9 : ℝ) ^ L, by positivity,
    fun {m n} _ _ _ _ A h01 hγ ↦ ?_⟩
  classical
  have hnorm : (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ :=
    (schurMultiplierNorm_eq_gammaTwoNorm _).trans_le hγ
  exact exists_isConstRect_nonempty_of_blockComplexity_le A (hL A h01 hnorm)

end BlockComplexityBound

/-! ### 5. Hypothesis-Sharpness Counterexamples -/

section Sharpness

/-- Every `1`-rectangle in the `n × n` identity matrix `1 : Matrix (Fin n) (Fin n) ℤ` has size
`|S| * |T| ≤ 1`. -/
theorem card_mul_le_one_of_isConstRect_one_matrix {n : ℕ}
    {S T : Finset (Fin n)} (h : (1 : Matrix (Fin n) (Fin n) ℤ).IsConstRect S T 1) :
    S.card * T.card ≤ 1 := by
  by_cases hST : S.Nonempty ∧ T.Nonempty
  · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hST
    have hij₀ : i₀ = j₀ := by
      by_contra hne
      have hval := h i₀ hi₀ j₀ hj₀
      rw [one_apply_ne hne] at hval
      norm_num at hval
    have hS_sub : S ⊆ {i₀} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne
      have hval := h i hi j₀ hj₀
      rw [← hij₀, one_apply_ne hne] at hval
      norm_num at hval
    have hT_sub : T ⊆ {j₀} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      have hval := h i₀ hi₀ j hj
      rw [hij₀, one_apply_ne (Ne.symm hne)] at hval
      norm_num at hval
    have hS1 : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans_eq (Finset.card_singleton i₀)
    have hT1 : T.card ≤ 1 := (Finset.card_le_card hT_sub).trans_eq (Finset.card_singleton j₀)
    exact Nat.mul_le_mul hS1 hT1
  · rcases not_and_or.mp hST with hS | hT
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- **Sharpness of the `1`-majority threshold (`2 * #ones > m * n`)**: even among contractive
boolean matrices (`γ₂(A) ≤ 1`), no positive constant `c > 0` can guarantee a `1`-rectangle of
density `(|S| * |T|) / (m * n) ≥ c` without the `1`-majority assumption. -/
theorem not_exists_pos_density_one_rect_of_gammaTwoNorm_le_one :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n →
      ∀ (A : Matrix (Fin n) (Fin n) ℤ),
        (∀ i j, A i j = 0 ∨ A i j = 1) →
        (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ 1 →
        ∃ S T : Finset (Fin n),
          A.IsConstRect S T 1 ∧
          c ≤ (S.card * T.card : ℝ) / (n * n : ℝ) := by
  rintro ⟨c, hc_pos, hall⟩
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / c)
  have hn_pos : 0 < n := by
    have hpos : 0 < (n : ℝ) := (div_pos one_pos hc_pos).trans hn_gt
    exact Nat.cast_pos.mp hpos
  let A : Matrix (Fin n) (Fin n) ℤ := 1
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := isBlocky_one.zero_or_one
  have hmap : A.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [A, Matrix.one_apply, hij]
  have hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ 1 := by
    rw [hmap, ← schurMultiplierNorm_eq_gammaTwoNorm]
    exact schurMultiplierNorm_of_isBlocky_le_one isBlocky_one
  obtain ⟨S, T, hrect, hdens⟩ := hall n hn_pos A h01 hγ
  have hle1 : (S.card * T.card : ℝ) ≤ 1 := by
    exact_mod_cast card_mul_le_one_of_isConstRect_one_matrix hrect
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnn_ge : (n : ℝ) ≤ n * n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    nlinarith
  have hdiv_le : (S.card * T.card : ℝ) / (n * n : ℝ) ≤ 1 / (n : ℝ) := by
    calc (S.card * T.card : ℝ) / (n * n : ℝ)
        ≤ 1 / (n * n : ℝ) := div_le_div_of_nonneg_right hle1 (by positivity)
      _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hnr_pos hnn_ge
  have hc_le : c ≤ 1 / (n : ℝ) := hdens.trans hdiv_le
  have hmul1 : c * (n : ℝ) ≤ 1 := (le_div_iff₀ hnr_pos).mp hc_le
  have hmul2 : 1 < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hn_gt
  linarith

/-- The `n × 2 ^ n` boolean evaluation matrix `(i, f) ↦ if f i then 1 else 0`. -/
def boolEvalMatrix (n : ℕ) : Matrix (Fin n) (Fin n → Bool) ℤ :=
  Matrix.of fun i f ↦ if f i then 1 else 0

/-- Entrywise evaluation of `Matrix.boolEvalMatrix`. -/
@[simp, grind =] theorem boolEvalMatrix_apply (n : ℕ) (i : Fin n) (f : Fin n → Bool) :
    boolEvalMatrix n i f = if f i then 1 else 0 :=
  rfl

/-- Every entry of `Matrix.boolEvalMatrix n` equals `0` or `1`. -/
theorem boolEvalMatrix_zero_or_one (n : ℕ) (i : Fin n) (f : Fin n → Bool) :
    boolEvalMatrix n i f = 0 ∨ boolEvalMatrix n i f = 1 := by
  cases f i <;> simp

private lemma nat_le_two_pow_pred : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := nat_le_two_pow_pred (k + 1) (by omega)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc k + 2 = (k + 1) + 1 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hpos
      _ = 2 ^ (k + 1) := by ring

private lemma card_le_two_pow_sub_of_isConstRect_boolEvalMatrix {n : ℕ}
    {S : Finset (Fin n)} {T : Finset (Fin n → Bool)} {b : ℤ}
    (hS : S.Nonempty) (hrect : (boolEvalMatrix n).IsConstRect S T b) :
    T.card ≤ 2 ^ (n - S.card) := by
  by_cases hT : T.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    obtain ⟨f₀, hf₀⟩ := hT
    have hb_eq : b = if f₀ i₀ then 1 else 0 := (hrect i₀ hi₀ f₀ hf₀).symm
    have hval : ∀ f ∈ T, ∀ i ∈ S, f i = f₀ i₀ := by
      intro f hf i hi
      have heq := (hrect i hi f hf).trans hb_eq
      simp only [boolEvalMatrix_apply] at heq
      cases hfi : f i <;> cases hf0 : f₀ i₀ <;> simp [hfi, hf0] at heq <;> rfl
    let φ : (Fin n → Bool) → ({i : Fin n // i ∉ S} → Bool) := fun f j ↦ f j.1
    have hinj : Set.InjOn φ (T : Set (Fin n → Bool)) := by
      intro f₁ hf₁ f₂ hf₂ hφ
      funext i
      by_cases hi : i ∈ S
      · rw [hval f₁ hf₁ i hi, hval f₂ hf₂ i hi]
      · exact congrFun hφ ⟨i, hi⟩
    have hcard_img : T.card = (T.image φ).card := (Finset.card_image_of_injOn hinj).symm
    have hcard_compl : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
      let e : {i : Fin n // i ∉ S} ≃ {i : Fin n // i ∈ Finset.univ \ S} :=
        Equiv.subtypeEquivRight fun i ↦ by simp
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
    calc T.card
        = (T.image φ).card := hcard_img
      _ ≤ Fintype.card ({i : Fin n // i ∉ S} → Bool) := Finset.card_le_univ _
      _ = 2 ^ Fintype.card {i : Fin n // i ∉ S} := by simp
      _ = 2 ^ (n - S.card) := by rw [hcard_compl]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

/-- For `1 ≤ n`, every constant-value rectangle `S × T` in `Matrix.boolEvalMatrix n` satisfies
`S.card * T.card ≤ 2 ^ (n - 1)`. -/
theorem card_mul_le_of_isConstRect_boolEvalMatrix {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n)} {T : Finset (Fin n → Bool)} {b : ℤ}
    (hconst : (boolEvalMatrix n).IsConstRect S T b) :
    S.card * T.card ≤ 2 ^ (n - 1) := by
  by_cases hS : S.Nonempty
  · have hT_le := card_le_two_pow_sub_of_isConstRect_boolEvalMatrix hS hconst
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hS_le_n : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hS_pow : S.card ≤ 2 ^ (S.card - 1) := nat_le_two_pow_pred S.card hS_pos
    calc S.card * T.card
        ≤ 2 ^ (S.card - 1) * 2 ^ (n - S.card) := Nat.mul_le_mul hS_pow hT_le
      _ = 2 ^ ((S.card - 1) + (n - S.card)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (n - 1) := by congr 1; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- **Sharpness of the `γ₂` norm bound for constant-value rectangles**: without a uniform upper
bound on `γ₂(A)`, no positive constant `c > 0` can guarantee a constant-value rectangle of density
`(|S| * |T|) / (m * n) ≥ c` across all nonempty finite boolean matrices. -/
theorem not_exists_pos_density_isConstRect_unbounded :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (A : Matrix (Fin m) (Fin n) ℤ),
        (∀ i j, A i j = 0 ∨ A i j = 1) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
          (∃ b : ℤ, A.IsConstRect S T b) ∧
          c ≤ (S.card * T.card : ℝ) / (m * n : ℝ) := by
  rintro ⟨c, hc_pos, hall⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / (2 * c))
  let m : ℕ := max 1 k
  have hm_pos : 0 < m := by omega
  have hm_ge1 : 1 ≤ m := le_max_left 1 k
  let n : ℕ := 2 ^ m
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by positivity)
  let e : Fin n ≃ (Fin m → Bool) :=
    (finCongr (by simp [n] : n = Fintype.card (Fin m → Bool))).trans
      (Fintype.equivFin (Fin m → Bool)).symm
  let A : Matrix (Fin m) (Fin n) ℤ := (boolEvalMatrix m).submatrix id e
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ boolEvalMatrix_zero_or_one m i (e j)
  obtain ⟨S, T, ⟨b, hrect⟩, hdens⟩ := hall m n hm_pos hn_pos A h01
  have hrect_eval : (boolEvalMatrix m).IsConstRect S (T.map e.toEmbedding) b := by
    simpa using hrect.submatrix_map (Equiv.refl (Fin m)).toEmbedding e.toEmbedding
  have hmul_le : S.card * (T.map e.toEmbedding).card ≤ 2 ^ (m - 1) :=
    card_mul_le_of_isConstRect_boolEvalMatrix hm_ge1 hrect_eval
  rw [Finset.card_map] at hmul_le
  have h2m : 2 * 2 ^ (m - 1) = n := by
    dsimp only [n]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
  have hmn_pos : (0 : ℝ) < m * n := by positivity
  have h2ST : 2 * (S.card * T.card : ℝ) ≤ n := by
    have : 2 * (S.card * T.card) ≤ n := by omega
    exact_mod_cast this
  have hdens_le : (S.card * T.card : ℝ) / (m * n : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hmn_pos (by positivity)]
    have hmr_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hc_le : c ≤ 1 / (2 * (m : ℝ)) := hdens.trans hdens_le
  have hmr_gt : 1 / (2 * c) < (m : ℝ) := by
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast le_max_right 1 k
    exact hk_gt.trans_le hkm
  have h1 : c * (2 * (m : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hc_le
  have h2 : 1 < (m : ℝ) * (2 * c) := (div_lt_iff₀ (by positivity)).mp hmr_gt
  linarith

/-- For `1 ≤ n`, `Matrix.boolEvalMatrix n` contains exactly `n * 2 ^ (n - 1)` entries equal to `1`.
-/
theorem card_ones_boolEvalMatrix {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ boolEvalMatrix n p.1 p.2 = 1).card =
      n * 2 ^ (n - 1) := by
  have hrow (i : Fin n) :
      (Finset.univ.filter fun f : Fin n → Bool ↦ f i = true).card = 2 ^ (n - 1) := by
    set T_true : Finset (Fin n → Bool) := Finset.univ.filter fun f ↦ f i = true
    set T_false : Finset (Fin n → Bool) := Finset.univ.filter fun f ↦ f i = false
    have hpart : T_true.card + T_false.card = 2 ^ n := by
      have hunion : T_true ∪ T_false = Finset.univ := by
        ext f
        simp only [T_true, T_false, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases f i <;> simp
      have hdisj : Disjoint T_true T_false :=
        Finset.disjoint_left.mpr fun f h1 h2 ↦ by
          have ht := (Finset.mem_filter.mp h1).2
          have hf := (Finset.mem_filter.mp h2).2
          rw [ht] at hf
          exact Bool.noConfusion hf
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at hc
      simpa using hc.symm
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f ↦ Function.update f i (!f i)
        invFun := fun f ↦ Function.update f i (!f i)
        left_inv := fun f ↦ by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun f ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    have hmap : T_true.map flip.toEmbedding = T_false := by
      ext f
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, T_true, T_false, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, hg, rfl⟩
        simp [flip, hg]
      · intro hf
        refine ⟨flip f, ?_, flip.apply_symm_apply f⟩
        simp [flip, hf]
    have heq_card : T_true.card = T_false.card := by
      rw [← hmap, Finset.card_map]
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ']
    omega
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp [hrow]

/-- Division-free `ℕ` bound valid for all thresholds `t : ℕ`: every blocky submatrix
`B ≤ boolEvalMatrix n` (`B i f = 1 → boolEvalMatrix n i f = 1`) satisfies
`#ones(B) * 2 ^ t ≤ t * 2 ^ (n + t) + n * 2 ^ n`. -/
theorem card_ones_mul_two_pow_le_of_isBlocky_le_boolEvalMatrix {n : ℕ} (t : ℕ)
    {B : Matrix (Fin n) (Fin n → Bool) ℤ} (hB : B.IsBlocky)
    (hle : ∀ i f, B i f = 1 → boolEvalMatrix n i f = 1) :
    (Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1).card * 2 ^ t ≤
      t * 2 ^ (n + t) + n * 2 ^ n := by
  classical
  obtain ⟨r, R_set, C_set, hR, hC, hB_eq⟩ :=
    (isBlocky_iff_exists_disjoint_rectangles (by decide : (1 : ℤ) ≠ 0) B).mp hB
  have hbiUnion :
      (Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1) =
        Finset.univ.biUnion fun a : Fin r ↦ R_set a ×ˢ C_set a := by
    ext ⟨i, f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, hB_eq i f]
    split_ifs with hex <;> simp [hex]
  have hRC_disj :
      Pairwise fun a b : Fin r ↦ Disjoint (R_set a ×ˢ C_set a) (R_set b ×ˢ C_set b) := by
    intro a b hab
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp (hR hab) (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have hcard_eq :
      (Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1).card =
        ∑ a : Fin r, (R_set a).card * (C_set a).card := by
    rw [hbiUnion, Finset.card_biUnion fun a _ b _ hab ↦ hRC_disj hab]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.card_product (R_set a) (C_set a)
  have hR_sum : ∑ a : Fin r, (R_set a).card ≤ n := by
    rw [← Finset.card_biUnion fun a _ b _ hab ↦ hR hab]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hC_sum : ∑ a : Fin r, (C_set a).card ≤ 2 ^ n := by
    rw [← Finset.card_biUnion fun a _ b _ hab ↦ hC hab]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have hterm (a : Fin r) :
      (R_set a).card * (C_set a).card * 2 ^ t ≤
        t * (C_set a).card * 2 ^ t + (R_set a).card * 2 ^ n := by
    by_cases ht_le : (R_set a).card ≤ t
    · have h1 : (R_set a).card * (C_set a).card * 2 ^ t ≤ t * (C_set a).card * 2 ^ t :=
        Nat.mul_le_mul_right (2 ^ t) (Nat.mul_le_mul_right _ ht_le)
      exact h1.trans (Nat.le_add_right _ _)
    · push Not at ht_le
      have hRa_ne : (R_set a).Nonempty := Finset.card_pos.mp (by omega)
      have hRa_le_n : (R_set a).card ≤ n :=
        (Finset.card_le_univ (R_set a)).trans_eq (Fintype.card_fin n)
      have hrect : (boolEvalMatrix n).IsConstRect (R_set a) (C_set a) 1 := by
        intro i hi f hf
        have hex : ∃ b, i ∈ R_set b ∧ f ∈ C_set b := ⟨a, hi, hf⟩
        exact hle i f (by rw [hB_eq i f]; simp [hex])
      have hCa_le : (C_set a).card ≤ 2 ^ (n - (R_set a).card) :=
        card_le_two_pow_sub_of_isConstRect_boolEvalMatrix hRa_ne hrect
      have hCa_mul : (C_set a).card * 2 ^ t ≤ 2 ^ n := by
        calc (C_set a).card * 2 ^ t
            ≤ 2 ^ (n - (R_set a).card) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hCa_le
          _ = 2 ^ (n - (R_set a).card + t) := (Nat.pow_add 2 _ t).symm
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (R_set a).card * (C_set a).card * 2 ^ t ≤ (R_set a).card * 2 ^ n := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hCa_mul
      exact h2.trans (Nat.le_add_left _ _)
  rw [hcard_eq, Finset.sum_mul]
  calc ∑ a : Fin r, (R_set a).card * (C_set a).card * 2 ^ t
      ≤ ∑ a : Fin r, (t * (C_set a).card * 2 ^ t + (R_set a).card * 2 ^ n) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = t * (∑ a : Fin r, (C_set a).card) * 2 ^ t + (∑ a : Fin r, (R_set a).card) * 2 ^ n := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ t * 2 ^ n * 2 ^ t + n * 2 ^ n :=
        Nat.add_le_add
          (Nat.mul_le_mul_right (2 ^ t) (Nat.mul_le_mul_left t hC_sum))
          (Nat.mul_le_mul_right (2 ^ n) hR_sum)
    _ = t * 2 ^ (n + t) + n * 2 ^ n := by
        rw [Nat.mul_assoc, ← Nat.pow_add]

/-- Every blocky submatrix `B ≤ boolEvalMatrix n` (`B i f = 1 → boolEvalMatrix n i f = 1`) has at
most `t * 2 ^ n + n * 2 ^ (n - t)` entries equal to `1` for every threshold `t ≤ n`. -/
theorem card_ones_le_of_isBlocky_le_boolEvalMatrix {n : ℕ} (t : ℕ) (ht : t ≤ n)
    {B : Matrix (Fin n) (Fin n → Bool) ℤ} (hB : B.IsBlocky)
    (hle : ∀ i f, B i f = 1 → boolEvalMatrix n i f = 1) :
    (Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1).card ≤
      t * 2 ^ n + n * 2 ^ (n - t) := by
  have hmul := card_ones_mul_two_pow_le_of_isBlocky_le_boolEvalMatrix t hB hle
  have hrhs : (t * 2 ^ n + n * 2 ^ (n - t)) * 2 ^ t = t * 2 ^ (n + t) + n * 2 ^ n := by
    rw [Nat.add_mul, Nat.mul_assoc t, ← Nat.pow_add, Nat.mul_assoc n, ← Nat.pow_add,
      Nat.sub_add_cancel ht]
  rw [← hrhs] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (by positivity))

/-- Unconditional real-valued form of `Matrix.card_ones_le_of_isBlocky_le_boolEvalMatrix` valid for
every threshold `t : ℕ` (avoiding truncated `ℕ` subtraction when `n < t`): every blocky submatrix
`B ≤ boolEvalMatrix n` has at most `t * 2 ^ n + n * 2 ^ ((n : ℤ) - (t : ℤ))` entries equal to
`1`. -/
theorem card_ones_le_of_isBlocky_le_boolEvalMatrix_real {n : ℕ} (t : ℕ)
    {B : Matrix (Fin n) (Fin n → Bool) ℤ} (hB : B.IsBlocky)
    (hle : ∀ i f, B i f = 1 → boolEvalMatrix n i f = 1) :
    ((Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1).card : ℝ) ≤
      (t : ℝ) * (2 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (t : ℤ)) := by
  have hmul :
      ((Finset.univ.filter fun p : Fin n × (Fin n → Bool) ↦ B p.1 p.2 = 1).card : ℝ) *
          (2 : ℝ) ^ t ≤
        (t : ℝ) * (2 : ℝ) ^ (n + t) + (n : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast card_ones_mul_two_pow_le_of_isBlocky_le_boolEvalMatrix t hB hle
  have hzpow : (2 : ℝ) ^ ((n : ℤ) - (t : ℤ)) * (2 : ℝ) ^ t = (2 : ℝ) ^ n := by
    rw [← zpow_natCast (2 : ℝ) t, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel,
      zpow_natCast]
  have hrhs :
      ((t : ℝ) * (2 : ℝ) ^ n + (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (t : ℤ))) * (2 : ℝ) ^ t =
        (t : ℝ) * (2 : ℝ) ^ (n + t) + (n : ℝ) * (2 : ℝ) ^ n := by
    rw [add_mul, mul_assoc (t : ℝ), ← pow_add, mul_assoc (n : ℝ), hzpow]
  rw [← hrhs] at hmul
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Sharpness of the `γ₂` norm bound for blocky `1`-entry retention**: without a uniform upper
bound on `γ₂(A)`, no positive constant `c > 0` can guarantee a blocky submatrix `B ≤ A` retaining
at least `c * F` of the `1`-entries of an arbitrary finite boolean matrix `A`. -/
theorem not_exists_pos_fraction_isBlocky_le_ones_unbounded :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      ∃ B : Matrix (Fin m) (Fin n) ℤ,
        B.IsBlocky ∧
        (∀ i j, B i j = 1 → A i j = 1) ∧
        c * ((Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card : ℝ) ≤
          ((Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).card : ℝ) := by
  rintro ⟨c, hc_pos, hall⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (4 / c)
  let t : ℕ := max 2 k
  have ht_ge2 : 2 ≤ t := le_max_left 2 k
  let m : ℕ := t * t
  have hm_ge1 : 1 ≤ m := by dsimp [m]; nlinarith
  have ht_le_m : t ≤ m := by dsimp [m]; nlinarith
  let n : ℕ := 2 ^ m
  let e : Fin n ≃ (Fin m → Bool) :=
    (finCongr (by simp [n] : n = Fintype.card (Fin m → Bool))).trans
      (Fintype.equivFin (Fin m → Bool)).symm
  let A : Matrix (Fin m) (Fin n) ℤ := (boolEvalMatrix m).submatrix id e
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ boolEvalMatrix_zero_or_one m i (e j)
  obtain ⟨B, hB, hle, hfrac⟩ := hall m n A h01
  let B' : Matrix (Fin m) (Fin m → Bool) ℤ := B.submatrix id e.symm
  have hB' : B'.IsBlocky := hB.submatrix id e.symm
  have hle' : ∀ i f, B' i f = 1 → boolEvalMatrix m i f = 1 := by
    intro i f h1
    have := hle i (e.symm f) h1
    simpa [A] using this
  have hB'_bound := card_ones_le_of_isBlocky_le_boolEvalMatrix t ht_le_m hB' hle'
  let prodEquiv : Fin m × Fin n ≃ Fin m × (Fin m → Bool) := Equiv.prodCongr (Equiv.refl _) e
  have hA_card :
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card = m * 2 ^ (m - 1) := by
    have hmap :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).map prodEquiv.toEmbedding =
          Finset.univ.filter fun q : Fin m × (Fin m → Bool) ↦ boolEvalMatrix m q.1 q.2 = 1 := by
      ext ⟨i, f⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i', j'⟩, hj', heq⟩
        cases heq
        simpa [A, prodEquiv] using hj'
      · intro hf
        refine ⟨⟨i, e.symm f⟩, ?_, by simp [prodEquiv]⟩
        simpa [A] using hf
    rw [← Finset.card_map prodEquiv.toEmbedding, hmap, card_ones_boolEvalMatrix hm_ge1]
  have hB_card :
      (Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).card =
        (Finset.univ.filter fun q : Fin m × (Fin m → Bool) ↦ B' q.1 q.2 = 1).card := by
    have hmap :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).map prodEquiv.toEmbedding =
          Finset.univ.filter fun q : Fin m × (Fin m → Bool) ↦ B' q.1 q.2 = 1 := by
      ext ⟨i, f⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i', j'⟩, hj', heq⟩
        cases heq
        simpa [B', prodEquiv] using hj'
      · intro hf
        refine ⟨⟨i, e.symm f⟩, ?_, by simp [prodEquiv]⟩
        simpa [B'] using hf
    rw [← Finset.card_map prodEquiv.toEmbedding, hmap]
  rw [hA_card, hB_card] at hfrac
  have ht_pow : t ≤ 2 ^ (t - 1) := nat_le_two_pow_pred t (by omega)
  have hm_term : m * 2 ^ (m - t) ≤ t * 2 ^ m := by
    have h1 : m * 2 ^ (m - t) = t * (t * 2 ^ (m - t)) := by dsimp [m]; ring
    have h2 : t * 2 ^ (m - t) ≤ 2 ^ (t - 1) * 2 ^ (m - t) := Nat.mul_le_mul_right _ ht_pow
    have h3 : 2 ^ (t - 1) * 2 ^ (m - t) = 2 ^ (m - 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have h4 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    calc m * 2 ^ (m - t)
        = t * (t * 2 ^ (m - t)) := h1
      _ ≤ t * (2 ^ (t - 1) * 2 ^ (m - t)) := Nat.mul_le_mul_left t h2
      _ = t * 2 ^ (m - 1) := by rw [h3]
      _ ≤ t * 2 ^ m := Nat.mul_le_mul_left t h4
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
  have hB'_le_4t :
      (Finset.univ.filter fun q : Fin m × (Fin m → Bool) ↦ B' q.1 q.2 = 1).card ≤
        4 * t * 2 ^ (m - 1) := by
    calc (Finset.univ.filter fun q : Fin m × (Fin m → Bool) ↦ B' q.1 q.2 = 1).card
        ≤ t * 2 ^ m + m * 2 ^ (m - t) := hB'_bound
      _ ≤ t * 2 ^ m + t * 2 ^ m := Nat.add_le_add_left hm_term _
      _ = 2 * t * (2 * 2 ^ (m - 1)) := by rw [← h2m_split]; ring
      _ = 4 * t * 2 ^ (m - 1) := by ring
  have hfrac_r : c * ((m * 2 ^ (m - 1) : ℕ) : ℝ) ≤ ((4 * t * 2 ^ (m - 1) : ℕ) : ℝ) :=
    hfrac.trans (by exact_mod_cast hB'_le_4t)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hcm_le : c * (m : ℝ) ≤ 4 * (t : ℝ) := by
    push_cast at hfrac_r
    nlinarith
  have htr_pos : (0 : ℝ) < t := by positivity
  have hct_le : c * (t : ℝ) ≤ 4 := by
    have hm_eq : (m : ℝ) = (t : ℝ) * (t : ℝ) := by simp [m]
    rw [hm_eq] at hcm_le
    nlinarith
  have htr_gt : 4 / c < (t : ℝ) := by
    have hkt : (k : ℝ) ≤ t := by exact_mod_cast le_max_right 2 k
    exact hk_gt.trans_le hkt
  have hct_gt : 4 < (t : ℝ) * c := (div_lt_iff₀ hc_pos).mp htr_gt
  linarith

end Sharpness

end Matrix
