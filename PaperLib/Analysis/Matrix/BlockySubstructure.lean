module

public import PaperLib.Analysis.Matrix.MonochromaticRectangle

/-!
# Canonical Hypotheses and Benchmarks for Monochromatic Rectangles and Blocky Substructure

This leaf module states as `Prop` predicates the two 2025 preprint structure results for finite
boolean matrices of bounded factorization ($\gamma_2$ / Schur multiplier) norm:

1. **Balla–Hambardzumyan–Tomon monochromatic rectangle hypothesis**
   (`Matrix.BallaHambardzumyanTomonMonochromaticRectHypothesis`, Balla–Hambardzumyan–Tomon,
   *Factorization norms and an inverse theorem for MaxCut*, unrefereed `arXiv:2506.23989` preprint,
   2025, Theorem 1): there exists
   an absolute constant `C > 0` such that every nonempty finite `{0, 1}` matrix `A` with
   `γ₂(A) ≤ γ` contains a monochromatic rectangle `S × T` of density at least `2 ^ (-C * γ ^ 3)`
   realizing the global majority color of `A` (`1` if `2 * #ones > m * n`, and `0` otherwise).
2. **Goh–Hatami blocky substructure hypothesis** (`Matrix.GohHatamiBlockySubstructureHypothesis`,
   Goh–Hatami, *Block substructure in boolean matrices of bounded factorization norm*,
   unrefereed `arXiv:2507.00872` preprint, 2025, Theorem 1.4): there exists an absolute constant
   `C > 0` such that every finite `{0, 1}` matrix `A` with `F` entries equal to `1` and
   `γ₂(A) ≤ γ` admits a blocky matrix `B` supported inside `A` (`B i j = 1 → A i j = 1`) retaining
   at least `F / 2 ^ (2 ^ (C * γ))` entries equal to `1`.

Alongside conditional transport theorems to arbitrary finite index types `X, Y` and `[RCLike 𝕜]`
Schur multiplier norms proved strictly under standard Lean axioms, this module proves unconditional
theorems establishing real-to-`RCLike` monotonicity of `γ₂` on integer matrices, boundary tightness
of the `1 / 4` majority density on the balanced two-block matrix `I₂ ⊗ J_m`, and exact evaluations
on Livshits's non-contractive `2 × 2` corner matrix `C₀`.

The open quantitative Idempotent Schur Multiplier Conjecture remains strictly the predicate
`Matrix.IdempotentSchurMultiplierConjecture` in
`PaperLib.Analysis.Matrix.IdempotentSchurMultiplier`.

## Main declarations

- **Preprint hypothesis predicates**:
  - `Matrix.BallaHambardzumyanTomonMonochromaticRectHypothesis`
  - `Matrix.ballaHambardzumyanTomonMonochromaticRectHypothesis_def`
  - `Matrix.GohHatamiBlockySubstructureHypothesis`
  - `Matrix.gohHatamiBlockySubstructureHypothesis_def`
- **Conditional transport corollaries**:
  - `Matrix.exists_majority_isConstRect_of_gammaTwoNorm_le_mul`
  - `Matrix.exists_majority_isConstRect_of_gammaTwoNorm_le`
  - `Matrix.exists_isConstRect_of_gammaTwoNorm_le`
  - `Matrix.exists_majority_isConstRect_of_schurMultiplierNorm_le`
  - `Matrix.exists_isBlocky_le_ones_of_gammaTwoNorm_le`
  - `Matrix.exists_isBlocky_le_ones_of_schurMultiplierNorm_le`
- **Unconditional benchmarks and monotonicity**:
  - `Matrix.gammaTwoNorm_map_intCast_real_le`
  - `Matrix.twoBlockDiagMatrix`, `Matrix.twoBlockDiagMatrix_apply`
  - `Matrix.isBlocky_twoBlockDiagMatrix`, `Matrix.gammaTwoNorm_twoBlockDiagMatrix`
  - `Matrix.card_ones_twoBlockDiagMatrix`, `Matrix.isConstRect_twoBlockDiagMatrix_lower`
  - `Matrix.card_mul_le_of_isConstRect_twoBlockDiagMatrix`
  - `Matrix.card_mul_le_two_of_isConstRect_livshitsCornerMatrix`
  - `Matrix.isConstRect_zero_livshitsCornerMatrix_iff`
  - `Matrix.card_ones_le_two_of_isBlocky_le_livshitsCornerMatrix`
  - `Matrix.livshitsCorner_benchmark`
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

universe u v

/-! ### 1. Scalar Monotonicity and Benchmark Evaluations -/

section UnconditionalBenchmarks

/-- For any finite integer matrix `A : Matrix X Y ℤ` and any `[RCLike 𝕜]` (`ℝ` or `ℂ`), the real
`γ₂` factorization norm of `A` is bounded above by its `𝕜`-valued `γ₂` factorization norm. -/
theorem gammaTwoNorm_map_intCast_real_le {𝕜 : Type*} [RCLike 𝕜]
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (A : Matrix X Y ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ (A.map (Int.cast : ℤ → 𝕜)).gammaTwoNorm := by
  obtain ⟨t, u, v, hinner, hu, hv⟩ :=
    exists_gammaTwo_inner_factorization_one (A.map (Int.cast : ℤ → 𝕜))
  let _ : InnerProductSpace ℝ (EuclideanSpace 𝕜 (Fin t)) :=
    InnerProductSpace.rclikeToReal 𝕜 _
  have hinner_real : ∀ x y, (A.map (Int.cast : ℤ → ℝ)) x y = @inner ℝ _ _ (u x) (v y) := by
    intro x y
    have hre : RCLike.re ((A.map (Int.cast : ℤ → 𝕜)) x y) = RCLike.re ⟪u x, v y⟫_𝕜 :=
      congrArg RCLike.re (hinner x y)
    have hcast : RCLike.re ((A.map (Int.cast : ℤ → 𝕜)) x y) = (A x y : ℝ) := by simp
    rw [Matrix.map_apply, ← hcast, hre]
    rfl
  have hle := gammaTwoNorm_le_of_inner_eq (𝕜 := ℝ) zero_le_one
    (gammaTwoNorm_nonneg (A.map (Int.cast : ℤ → 𝕜))) hinner_real hu hv
  rwa [one_mul] at hle

/-- The `(2 * m) × (2 * m)` balanced two-block diagonal matrix `I₂ ⊗ J_m`, equal to `1` on
`{0, ..., m - 1}² ⊔ {m, ..., 2 * m - 1}²` and `0` elsewhere. -/
def twoBlockDiagMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  Matrix.of fun i j ↦ if (i.1 < m ↔ j.1 < m) then 1 else 0

/-- Entrywise evaluation of `Matrix.twoBlockDiagMatrix`. -/
@[simp, grind =] theorem twoBlockDiagMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    twoBlockDiagMatrix m i j = if (i.1 < m ↔ j.1 < m) then 1 else 0 :=
  rfl

/-- For every `m : ℕ`, `Matrix.twoBlockDiagMatrix m` is blocky. -/
theorem isBlocky_twoBlockDiagMatrix (m : ℕ) : (twoBlockDiagMatrix m).IsBlocky := by
  refine IsBlocky.of_eq_zero_or_one ?_ ?_
  · intro i j
    by_cases h : (i.1 < m ↔ j.1 < m) <;> simp [h]
  · intro i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁
    simp only [twoBlockDiagMatrix_apply, ite_eq_left_iff] at h₁₁ h₁₂ h₂₁ ⊢
    have hi₁ : i₁.1 < m ↔ j₁.1 < m := by
      by_contra hne
      exact absurd (h₁₁ hne) (by decide)
    have hj₂ : i₁.1 < m ↔ j₂.1 < m := by
      by_contra hne
      exact absurd (h₁₂ hne) (by decide)
    have hi₂ : i₂.1 < m ↔ j₁.1 < m := by
      by_contra hne
      exact absurd (h₂₁ hne) (by decide)
    intro hne
    exact (hne (hi₂.trans (hi₁.symm.trans hj₂))).elim

private lemma card_twoBlockLower (m : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m).card = m := by
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m
  let eL : Fin m ↪ Fin (2 * m) := ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ by
    ext; exact Fin.mk.inj h⟩
  have hmap : Finset.univ.map eL = L := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, L, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.1, hi⟩, by ext; rfl⟩⟩
  change L.card = m
  rw [← hmap, Finset.card_map, Finset.card_fin]

private lemma card_twoBlockUpper (m : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m).card = m := by
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m
  have hunion : L ∪ U = Finset.univ := by
    ext i
    simp [L, U]
    omega
  have hdisj : Disjoint L U :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_twoBlockLower m] at hc
  change U.card = m
  omega

/-- The balanced two-block matrix `Matrix.twoBlockDiagMatrix m` has `2 * m ^ 2` entries equal to
`1`, lying directly on the majority boundary `2 * F = (2 * m) * (2 * m)`. -/
theorem card_ones_twoBlockDiagMatrix (m : ℕ) :
    (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦
      twoBlockDiagMatrix m p.1 p.2 = 1).card = 2 * m ^ 2 := by
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m
  have hdisj_prod : Disjoint (L ×ˢ L) (U ×ˢ U) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
  have hsupp :
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦
        twoBlockDiagMatrix m p.1 p.2 = 1) = (L ×ˢ L) ∪ (U ×ˢ U) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoBlockDiagMatrix_apply,
      Finset.mem_union, Finset.mem_product, L, U]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj]
  rw [hsupp, Finset.card_union_of_disjoint hdisj_prod, Finset.card_product, Finset.card_product]
  dsimp only [L, U]
  rw [card_twoBlockLower m, card_twoBlockUpper m]
  ring

/-- **Boundary tightness of the `1 / 4` majority density**: every `1`-rectangle `S × T` in
`Matrix.twoBlockDiagMatrix m` satisfies `S.card * T.card ≤ m ^ 2 = (2 * m) ^ 2 / 4`, showing that
the strict bound `|S| * |T| > |X| * |Y| / 4` in `Matrix.exists_majority_isConstRect_of_isBlocky`
cannot hold without strict `1`-majority `2 * F > |X| * |Y|`. -/
theorem card_mul_le_of_isConstRect_twoBlockDiagMatrix (m : ℕ)
    {S T : Finset (Fin (2 * m))} (hrect : (twoBlockDiagMatrix m).IsConstRect S T 1) :
    S.card * T.card ≤ m ^ 2 := by
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m
  by_cases hST : S.Nonempty ∧ T.Nonempty
  · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hST
    have h00 : (i₀.1 < m ↔ j₀.1 < m) := by
      have hv := hrect i₀ hi₀ j₀ hj₀
      simp only [twoBlockDiagMatrix_apply] at hv
      by_contra hne
      simp [hne] at hv
    by_cases hi₀_lt : i₀.1 < m
    · have hj₀_lt : j₀.1 < m := h00.mp hi₀_lt
      have hS_sub : S ⊆ L := by
        intro i hi
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := hrect i hi j₀ hj₀
        simp only [twoBlockDiagMatrix_apply, hj₀_lt, iff_true] at hv
        by_contra hni
        simp [hni] at hv
      have hT_sub : T ⊆ L := by
        intro j hj
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := hrect i₀ hi₀ j hj
        simp only [twoBlockDiagMatrix_apply, hi₀_lt, true_iff] at hv
        by_contra hnj
        simp [hnj] at hv
      calc S.card * T.card
          ≤ L.card * L.card := Nat.mul_le_mul (Finset.card_le_card hS_sub)
              (Finset.card_le_card hT_sub)
        _ = m ^ 2 := by dsimp only [L]; rw [card_twoBlockLower m]; ring
    · have hj₀_nlt : ¬ j₀.1 < m := fun hj ↦ hi₀_lt (h00.mpr hj)
      have hS_sub : S ⊆ U := by
        intro i hi
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := hrect i hi j₀ hj₀
        simp only [twoBlockDiagMatrix_apply, hj₀_nlt, iff_false] at hv
        intro hi_lt
        simp [hi_lt] at hv
      have hT_sub : T ⊆ U := by
        intro j hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := hrect i₀ hi₀ j hj
        simp only [twoBlockDiagMatrix_apply, hi₀_lt, false_iff] at hv
        intro hj_lt
        simp [hj_lt] at hv
      calc S.card * T.card
          ≤ U.card * U.card := Nat.mul_le_mul (Finset.card_le_card hS_sub)
              (Finset.card_le_card hT_sub)
        _ = m ^ 2 := by dsimp only [U]; rw [card_twoBlockUpper m]; ring
  · rcases not_and_or.mp hST with hS | hT
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- For `1 ≤ m`, the balanced two-block matrix `Matrix.twoBlockDiagMatrix m` has `γ₂`
factorization norm equal to `1` over any `[RCLike 𝕜]`. -/
theorem gammaTwoNorm_twoBlockDiagMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 1 ≤ m) :
    ((twoBlockDiagMatrix m).map (Int.cast : ℤ → 𝕜)).gammaTwoNorm = 1 := by
  rw [← schurMultiplierNorm_eq_gammaTwoNorm]
  refine schurMultiplierNorm_of_isBlocky_eq_one
    ((isBlocky_twoBlockDiagMatrix m).map Int.cast Int.cast_zero Int.cast_one) ?_
  intro hzero
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hval := congrFun (congrFun hzero i₀) i₀
  have hi₀ : i₀.1 < m := by dsimp [i₀]; omega
  simp [twoBlockDiagMatrix_apply, hi₀] at hval

/-- Attainment of the `m ^ 2 = (2 * m) ^ 2 / 4` `1`-rectangle bound on the upper-left `m × m`
block `{0, ..., m - 1} × {0, ..., m - 1}` of `Matrix.twoBlockDiagMatrix m`. -/
theorem isConstRect_twoBlockDiagMatrix_lower (m : ℕ) :
    let L : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m
    (twoBlockDiagMatrix m).IsConstRect L L 1 ∧ L.card * L.card = m ^ 2 := by
  dsimp only
  refine ⟨?_, by rw [card_twoBlockLower m]; ring⟩
  intro i hi j hj
  have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
  have hj_lt : j.1 < m := (Finset.mem_filter.mp hj).2
  simp [twoBlockDiagMatrix_apply, hi_lt, hj_lt]

/-- Maximality of `1`-rectangles in `livshitsCornerMatrix ℤ`: every `1`-rectangle `S × T` has size
`S.card * T.card ≤ 2`. -/
theorem card_mul_le_two_of_isConstRect_livshitsCornerMatrix {S T : Finset (Fin 2)}
    (hrect : (livshitsCornerMatrix ℤ).IsConstRect S T 1) :
    S.card * T.card ≤ 2 := by
  have hS : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
  have hT : T.card ≤ 2 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 2)
  by_cases hfull : S.card = 2 ∧ T.card = 2
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hfull.1])
    have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simp [hfull.2])
    have h01 := hrect 0 (by simp [hSuniv]) 1 (by simp [hTuniv])
    simp [livshitsCornerMatrix_apply] at h01
  · rcases not_and_or.mp hfull with hS1 | hT1
    · have hS1' : S.card ≤ 1 := by omega
      exact (Nat.mul_le_mul hS1' hT).trans (by norm_num)
    · have hT1' : T.card ≤ 1 := by omega
      exact (Nat.mul_le_mul hS hT1').trans (by norm_num)

/-- Uniqueness of the nonempty `0`-rectangle in `livshitsCornerMatrix ℤ`: a pair of subsets
`S, T ⊆ Fin 2` forms a nonempty `0`-rectangle in `livshitsCornerMatrix ℤ` if and only if
`S = {0}` and `T = {1}`. -/
theorem isConstRect_zero_livshitsCornerMatrix_iff (S T : Finset (Fin 2)) :
    (S.Nonempty ∧ T.Nonempty ∧ (livshitsCornerMatrix ℤ).IsConstRect S T 0) ↔
      (S = {0} ∧ T = {1}) := by
  constructor
  · rintro ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, hrect⟩
    have h0 : i₀ = 0 ∧ j₀ = 1 := by
      have hv := hrect i₀ hi₀ j₀ hj₀
      simpa [livshitsCornerMatrix_apply] using hv
    have hS_sub : S ⊆ {0} := by
      intro i hi
      have hv := hrect i hi j₀ hj₀
      have hi0 : i = 0 ∧ j₀ = 1 := by simpa [livshitsCornerMatrix_apply] using hv
      exact Finset.mem_singleton.mpr hi0.1
    have hT_sub : T ⊆ {1} := by
      intro j hj
      have hv := hrect i₀ hi₀ j hj
      have hj1 : i₀ = 0 ∧ j = 1 := by simpa [livshitsCornerMatrix_apply] using hv
      exact Finset.mem_singleton.mpr hj1.2
    refine ⟨Finset.Subset.antisymm hS_sub ?_, Finset.Subset.antisymm hT_sub ?_⟩
    · exact Finset.singleton_subset_iff.mpr (h0.1 ▸ hi₀)
    · exact Finset.singleton_subset_iff.mpr (h0.2 ▸ hj₀)
  · rintro ⟨rfl, rfl⟩
    refine ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 1, ?_⟩
    intro i hi j hj
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
    rfl

/-- Maximality of blocky `1`-entry retention in `livshitsCornerMatrix ℤ`: every blocky matrix
`B : Matrix (Fin 2) (Fin 2) ℤ` supported inside `livshitsCornerMatrix ℤ` has at most `2` entries
equal to `1`. -/
theorem card_ones_le_two_of_isBlocky_le_livshitsCornerMatrix
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.IsBlocky)
    (hle : ∀ i j, B i j = 1 → livshitsCornerMatrix ℤ i j = 1) :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ B p.1 p.2 = 1).card ≤ 2 := by
  set UB : Finset (Fin 2 × Fin 2) := Finset.univ.filter fun p ↦ B p.1 p.2 = 1
  set UA : Finset (Fin 2 × Fin 2) :=
    Finset.univ.filter fun p ↦ livshitsCornerMatrix ℤ p.1 p.2 = 1
  have hsub : UB ⊆ UA := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, hle p.1 p.2 (Finset.mem_filter.mp hp).2⟩
  have hUA_card : UA.card = 3 := by decide
  have hUB_le : UB.card ≤ 3 := (Finset.card_le_card hsub).trans_eq hUA_card
  by_contra hgt
  have hUB_eq : UB = UA := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem (p : Fin 2 × Fin 2) (hp : livshitsCornerMatrix ℤ p.1 p.2 = 1) : B p.1 p.2 = 1 := by
    have hpA : p ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    rw [← hUB_eq] at hpA
    exact (Finset.mem_filter.mp hpA).2
  have h10 : B 1 0 = 1 := hmem (1, 0) rfl
  have h11 : B 1 1 = 1 := hmem (1, 1) rfl
  have h00 : B 0 0 = 1 := hmem (0, 0) rfl
  have h01 : B 0 1 = 1 := hB.corner h10 h11 h00
  have hA01 : livshitsCornerMatrix ℤ 0 1 = 1 := hle 0 1 h01
  exact absurd hA01 (by decide)

/-- **Non-contractive `2 × 2` Livshits corner benchmark**: `livshitsCornerMatrix ℤ` is
`{0, 1}`-valued and non-blocky with `(livshitsCornerMatrix ℤ).blockComplexity = 2`,
`γ₂(livshitsCornerMatrix ℝ) = 2 / √3 ∈ (1, 2]`, `F = 3` ones (`2 * F = 6 > 4`), maximal
`1`-rectangles `{1} × {0, 1}` and `{0, 1} × {0}` achieving exact density `1 / 2` (`|S| * |T| ≤ 2`),
unique nonempty `0`-rectangle `{0} × {1}` of density `1 / 4`, and maximal blocky submatrices
retaining `2` of its `3` ones. -/
theorem livshitsCorner_benchmark :
    let A : Matrix (Fin 2) (Fin 2) ℤ := livshitsCornerMatrix ℤ
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    ¬ A.IsBlocky ∧
    A.blockComplexity = 2 ∧
    (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm = 2 / Real.sqrt 3 ∧
    (1 < (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ∧
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ 2) ∧
    (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ A p.1 p.2 = 1).card = 3 ∧
    (A.IsConstRect {1} {0, 1} 1 ∧
      (({1} : Finset (Fin 2)).card * ({0, 1} : Finset (Fin 2)).card : ℝ) / (2 * 2 : ℝ) = 1 / 2 ∧
      A.IsConstRect {0, 1} {0} 1 ∧
      (({0, 1} : Finset (Fin 2)).card * ({0} : Finset (Fin 2)).card : ℝ) / (2 * 2 : ℝ) = 1 / 2 ∧
      ∀ S T : Finset (Fin 2), A.IsConstRect S T 1 → S.card * T.card ≤ 2) ∧
    ((∀ S T : Finset (Fin 2),
        (S.Nonempty ∧ T.Nonempty ∧ A.IsConstRect S T 0) ↔ (S = {0} ∧ T = {1})) ∧
      (({0} : Finset (Fin 2)).card * ({1} : Finset (Fin 2)).card : ℝ) / (2 * 2 : ℝ) = 1 / 4) ∧
    ((∃ B : Matrix (Fin 2) (Fin 2) ℤ,
        B.IsBlocky ∧
        (∀ i j, B i j = 1 → A i j = 1) ∧
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ B p.1 p.2 = 1).card = 2) ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
        B.IsBlocky → (∀ i j, B i j = 1 → A i j = 1) →
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ B p.1 p.2 = 1).card ≤ 2) := by
  dsimp only
  have hγ_eq :
      ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).gammaTwoNorm = 2 / Real.sqrt 3 := by
    rw [livshitsCornerMatrix_map (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one,
      ← schurMultiplierNorm_eq_gammaTwoNorm, livshitsCornerMatrix_def]
    exact schurMultiplierNorm_livshitsCorner ℝ
  refine ⟨?_, ?_, blockComplexity_livshitsCornerMatrix_int, hγ_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro hB
    have hc := hB.corner (i₁ := 1) (i₂ := 0) (j₁ := 0) (j₂ := 1) rfl rfl rfl
    exact absurd hc (by decide)
  · rw [hγ_eq]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_gt1 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hsqrt_pos]
      linarith
    · rw [div_le_iff₀ hsqrt_pos]
      linarith
  · decide
  · refine ⟨?_, by norm_num, ?_, by norm_num,
      fun _ _ h ↦ card_mul_le_two_of_isConstRect_livshitsCornerMatrix h⟩
    · intro i hi j hj
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i hi j hj
      fin_cases i <;> fin_cases j <;> simp_all
  · exact ⟨isConstRect_zero_livshitsCornerMatrix_iff, by norm_num⟩
  · refine ⟨?_, fun _ hB hle ↦ card_ones_le_two_of_isBlocky_le_livshitsCornerMatrix hB hle⟩
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    refine ⟨B, ?_, ?_, by decide⟩
    · refine IsBlocky.of_eq_zero_or_one (fun i _ ↦ by by_cases hi : i = 1 <;> simp [B, hi]) ?_
      intro i₁ i₂ j₁ j₂ h₁₁ _ h₂₁
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [B]
    · intro i j h1
      fin_cases i <;> fin_cases j <;> simp_all [B]

end UnconditionalBenchmarks

/-! ### 2. Preprint Hypothesis Predicates (Balla–Hambardzumyan–Tomon 2025; Goh–Hatami 2025) -/

section Hypotheses

/-- **Balla–Hambardzumyan–Tomon monochromatic rectangle hypothesis**
(Balla–Hambardzumyan–Tomon, *Factorization norms and an inverse theorem for MaxCut*,
unrefereed `arXiv:2506.23989` preprint, 2025, Theorem 1):
there exists an absolute constant `C > 0` such that for every `m, n ≥ 1`, every `{0, 1}`-valued
matrix `A : Matrix (Fin m) (Fin n) ℤ`, and every `γ : ℝ` with `(A.map Int.cast).gammaTwoNorm ≤ γ`,
there exist subsets `S ⊆ Fin m` and `T ⊆ Fin n` of density
`(|S| * |T|) / (m * n) ≥ 2 ^ (-C * γ ^ 3)` forming a `1`-rectangle if `2 * #ones(A) > m * n` and a
`0`-rectangle otherwise.
-/
def BallaHambardzumyanTomonMonochromaticRectHypothesis : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
        A.IsConstRect S T
          (if m * n < 2 * (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card
            then 1 else 0) ∧
        (2 : ℝ) ^ (-C * γ ^ 3) ≤ (S.card * T.card : ℝ) / (m * n : ℝ)

/-- Definitional characterization of `Matrix.BallaHambardzumyanTomonMonochromaticRectHypothesis`. -/
@[simp] theorem ballaHambardzumyanTomonMonochromaticRectHypothesis_iff :
    BallaHambardzumyanTomonMonochromaticRectHypothesis ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → 0 < n →
        ∀ (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
          (∀ i j, A i j = 0 ∨ A i j = 1) →
          (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
          ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
            A.IsConstRect S T
              (if m * n < 2 * (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card
                then 1 else 0) ∧
            (2 : ℝ) ^ (-C * γ ^ 3) ≤ (S.card * T.card : ℝ) / (m * n : ℝ) :=
  Iff.rfl

/-- Definitional alias for `Matrix.ballaHambardzumyanTomonMonochromaticRectHypothesis_iff`. -/
theorem ballaHambardzumyanTomonMonochromaticRectHypothesis_def :
    BallaHambardzumyanTomonMonochromaticRectHypothesis ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → 0 < n →
        ∀ (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
          (∀ i j, A i j = 0 ∨ A i j = 1) →
          (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
          ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
            A.IsConstRect S T
              (if m * n < 2 * (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card
                then 1 else 0) ∧
            (2 : ℝ) ^ (-C * γ ^ 3) ≤ (S.card * T.card : ℝ) / (m * n : ℝ) :=
  Iff.rfl

/-- **Goh–Hatami blocky substructure hypothesis**
(Goh–Hatami, *Block substructure in boolean matrices of bounded factorization norm*,
unrefereed `arXiv:2507.00872` preprint, 2025, Theorem 1.4):
there exists an absolute constant `C > 0` such that for all `m, n : ℕ`, every `{0, 1}`-valued
matrix `A : Matrix (Fin m) (Fin n) ℤ` containing `F` entries equal to `1`, and every `γ : ℝ` with
`(A.map Int.cast).gammaTwoNorm ≤ γ`, there exists a blocky matrix `B : Matrix (Fin m) (Fin n) ℤ`
with `B i j = 1 → A i j = 1` for all `i, j` and `#ones(B) ≥ F / 2 ^ (2 ^ (C * γ))`.
-/
def GohHatamiBlockySubstructureHypothesis : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
    ∃ B : Matrix (Fin m) (Fin n) ℤ,
      B.IsBlocky ∧
      (∀ i j, B i j = 1 → A i j = 1) ∧
      ((Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card : ℝ) /
        (2 : ℝ) ^ ((2 : ℝ) ^ (C * γ)) ≤
        ((Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).card : ℝ)

/-- Definitional characterization of `Matrix.GohHatamiBlockySubstructureHypothesis`. -/
@[simp] theorem gohHatamiBlockySubstructureHypothesis_iff :
    GohHatamiBlockySubstructureHypothesis ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
        (∀ i j, A i j = 0 ∨ A i j = 1) →
        (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
        ∃ B : Matrix (Fin m) (Fin n) ℤ,
          B.IsBlocky ∧
          (∀ i j, B i j = 1 → A i j = 1) ∧
          ((Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card : ℝ) /
            (2 : ℝ) ^ ((2 : ℝ) ^ (C * γ)) ≤
            ((Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).card : ℝ) :=
  Iff.rfl

/-- Definitional alias for `Matrix.gohHatamiBlockySubstructureHypothesis_iff`. -/
theorem gohHatamiBlockySubstructureHypothesis_def :
    GohHatamiBlockySubstructureHypothesis ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (γ : ℝ),
        (∀ i j, A i j = 0 ∨ A i j = 1) →
        (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
        ∃ B : Matrix (Fin m) (Fin n) ℤ,
          B.IsBlocky ∧
          (∀ i j, B i j = 1 → A i j = 1) ∧
          ((Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card : ℝ) /
            (2 : ℝ) ^ ((2 : ℝ) ^ (C * γ)) ≤
            ((Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1).card : ℝ) :=
  Iff.rfl

end Hypotheses

/-! ### 3. Ergonomic Corollaries over Arbitrary Finite Index Sets and `[RCLike 𝕜]` -/

section Corollaries

/-- **Division-free Balla–Hambardzumyan–Tomon theorem over arbitrary finite index types**:
there exists an absolute constant `C > 0` such that for all finite types `X, Y`, every `{0, 1}`
matrix `A : Matrix X Y ℤ`, and every `γ : ℝ` with `(A.map Int.cast).gammaTwoNorm ≤ γ`, there exist
`S : Finset X` and `T : Finset Y` forming a majority-value constant rectangle in `A` with
`2 ^ (-C * γ ^ 3) * (|X| * |Y|) ≤ |S| * |T|`. -/
theorem exists_majority_isConstRect_of_gammaTwoNorm_le_mul
    (hBHT : BallaHambardzumyanTomonMonochromaticRectHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ (S : Finset X) (T : Finset Y),
        A.IsConstRect S T
          (if Fintype.card X * Fintype.card Y <
              2 * (Finset.univ.filter fun p : X × Y ↦ A p.1 p.2 = 1).card
            then 1 else 0) ∧
        (2 : ℝ) ^ (-C * γ ^ 3) * (Fintype.card X * Fintype.card Y : ℝ) ≤
          (S.card * T.card : ℝ) := by
  obtain ⟨C, hC_pos, hbht⟩ := hBHT
  refine ⟨C, hC_pos, fun {X Y} _ _ A γ h01 hγ ↦ ?_⟩
  let m : ℕ := Fintype.card X
  let n : ℕ := Fintype.card Y
  by_cases hmn0 : m = 0 ∨ n = 0
  · refine ⟨∅, ∅, isConstRect_empty_left A ∅ _, ?_⟩
    rcases hmn0 with hm0 | hn0
    · have hc : Fintype.card X = 0 := hm0
      simp [hc]
    · have hc : Fintype.card Y = 0 := hn0
      simp [hc]
  · push Not at hmn0
    obtain ⟨hm_ne, hn_ne⟩ := hmn0
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
    let e₁ : X ≃ Fin m := Fintype.equivFin X
    let e₂ : Y ≃ Fin n := Fintype.equivFin Y
    let A' : Matrix (Fin m) (Fin n) ℤ := A.submatrix e₁.symm e₂.symm
    have h01' : ∀ i j, A' i j = 0 ∨ A' i j = 1 := fun i j ↦ h01 (e₁.symm i) (e₂.symm j)
    have hmap' : A'.map (Int.cast : ℤ → ℝ) =
        (A.map (Int.cast : ℤ → ℝ)).submatrix e₁.symm e₂.symm := by
      ext i j; rfl
    have hγ' : (A'.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ := by
      rw [hmap']
      exact (gammaTwoNorm_submatrix_le _ _ _).trans hγ
    obtain ⟨S', T', hrect', hdens'⟩ := hbht m n hm_pos hn_pos A' γ h01' hγ'
    let ep : Fin m × Fin n ≃ X × Y := Equiv.prodCongr e₁.symm e₂.symm
    have hones_eq :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A' p.1 p.2 = 1).card =
          (Finset.univ.filter fun q : X × Y ↦ A q.1 q.2 = 1).card := by
      have hmap_set :
          (Finset.univ.filter fun p : Fin m × Fin n ↦ A' p.1 p.2 = 1).map ep.toEmbedding =
            Finset.univ.filter fun q : X × Y ↦ A q.1 q.2 = 1 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨i, j⟩, hij, heq⟩
          cases heq
          simpa [A', ep] using hij
        · intro hxy
          refine ⟨⟨e₁ x, e₂ y⟩, ?_, by simp [ep]⟩
          simpa [A'] using hxy
      rw [← Finset.card_map ep.toEmbedding, hmap_set]
    rw [hones_eq] at hrect'
    let S : Finset X := S'.map e₁.symm.toEmbedding
    let T : Finset Y := T'.map e₂.symm.toEmbedding
    have hrect : A.IsConstRect S T
        (if Fintype.card X * Fintype.card Y <
            2 * (Finset.univ.filter fun q : X × Y ↦ A q.1 q.2 = 1).card
          then 1 else 0) :=
      hrect'.submatrix_map e₁.symm.toEmbedding e₂.symm.toEmbedding
    have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
    have hmul :
        (2 : ℝ) ^ (-C * γ ^ 3) * (Fintype.card X * Fintype.card Y : ℝ) ≤
          (S.card * T.card : ℝ) := by
      have h1 := (le_div_iff₀ hmn_pos).mp hdens'
      simpa [S, T, m, n] using h1
    exact ⟨S, T, hrect, hmul⟩

/-- **Balla–Hambardzumyan–Tomon theorem over arbitrary nonempty finite index types**:
there exists an absolute constant `C > 0` such that for all nonempty finite types `X, Y`, every
`{0, 1}` matrix `A : Matrix X Y ℤ`, and every `γ : ℝ` with `(A.map Int.cast).gammaTwoNorm ≤ γ`,
there exist nonempty `S : Finset X` and `T : Finset Y` of density
`(|S| * |T|) / (|X| * |Y|) ≥ 2 ^ (-C * γ ^ 3)` forming a `1`-rectangle when
`2 * #ones(A) > |X| * |Y|` and a `0`-rectangle otherwise. -/
theorem exists_majority_isConstRect_of_gammaTwoNorm_le
    (hBHT : BallaHambardzumyanTomonMonochromaticRectHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ (S : Finset X) (T : Finset Y),
        S.Nonempty ∧ T.Nonempty ∧
        A.IsConstRect S T
          (if Fintype.card X * Fintype.card Y <
              2 * (Finset.univ.filter fun p : X × Y ↦ A p.1 p.2 = 1).card
            then 1 else 0) ∧
        (2 : ℝ) ^ (-C * γ ^ 3) ≤
          (S.card * T.card : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) := by
  obtain ⟨C, hC_pos, hmul_thm⟩ :=
    exists_majority_isConstRect_of_gammaTwoNorm_le_mul.{u, v} hBHT
  refine ⟨C, hC_pos, fun {X Y} _ _ _ _ A γ h01 hγ ↦ ?_⟩
  obtain ⟨S, T, hrect, hmul⟩ := hmul_thm A γ h01 hγ
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hXY_pos : (0 : ℝ) < Fintype.card X * Fintype.card Y := mul_pos hX_pos hY_pos
  have hdiv :
      (2 : ℝ) ^ (-C * γ ^ 3) ≤
        (S.card * T.card : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) :=
    (le_div_iff₀ hXY_pos).mpr hmul
  have hST_pos : 0 < (S.card * T.card : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-C * γ ^ 3) := Real.rpow_pos_of_pos two_pos _
    exact (mul_pos hpow_pos hXY_pos).trans_le hmul
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hs0 : S.card = 0 := by omega
    simp [hs0] at hST_pos)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have ht0 : T.card = 0 := by omega
    simp [ht0] at hST_pos)
  exact ⟨S, T, hS_ne, hT_ne, hrect, hdiv⟩

/-- **Constant-value rectangle corollary of Balla–Hambardzumyan–Tomon**: every `{0, 1}` matrix
`A : Matrix X Y ℤ` on nonempty finite index types `X, Y` with `(A.map Int.cast).gammaTwoNorm ≤ γ`
contains a nonempty constant-value rectangle `S × T` of density at least `2 ^ (-C * γ ^ 3)`. -/
theorem exists_isConstRect_of_gammaTwoNorm_le
    (hBHT : BallaHambardzumyanTomonMonochromaticRectHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ (S : Finset X) (T : Finset Y),
        S.Nonempty ∧ T.Nonempty ∧ (∃ b : ℤ, A.IsConstRect S T b) ∧
        (2 : ℝ) ^ (-C * γ ^ 3) ≤
          (S.card * T.card : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) := by
  obtain ⟨C, hC_pos, hthm⟩ := exists_majority_isConstRect_of_gammaTwoNorm_le.{u, v} hBHT
  refine ⟨C, hC_pos, fun {X Y} _ _ _ _ A γ h01 hγ ↦ ?_⟩
  obtain ⟨S, T, hS, hT, hrect, hdiv⟩ := hthm A γ h01 hγ
  exact ⟨S, T, hS, hT, ⟨_, hrect⟩, hdiv⟩

/-- **Balla–Hambardzumyan–Tomon theorem in terms of the `[RCLike 𝕜]` Schur multiplier norm**:
there exists an absolute constant `C > 0` such that for any `[RCLike 𝕜]`, any nonempty finite
types `X, Y`, and any `{0, 1}` matrix `A : Matrix X Y ℤ` with
`(A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ γ`, `A` contains a nonempty majority-value
constant rectangle of density at least `2 ^ (-C * γ ^ 3)`. -/
theorem exists_majority_isConstRect_of_schurMultiplierNorm_le
    (hBHT : BallaHambardzumyanTomonMonochromaticRectHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type u} {Y : Type v}
      [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y]
      (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ γ →
      ∃ (S : Finset X) (T : Finset Y),
        S.Nonempty ∧ T.Nonempty ∧
        A.IsConstRect S T
          (if Fintype.card X * Fintype.card Y <
              2 * (Finset.univ.filter fun p : X × Y ↦ A p.1 p.2 = 1).card
            then 1 else 0) ∧
        (2 : ℝ) ^ (-C * γ ^ 3) ≤
          (S.card * T.card : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) := by
  obtain ⟨C, hC_pos, hthm⟩ := exists_majority_isConstRect_of_gammaTwoNorm_le.{u, v} hBHT
  refine ⟨C, hC_pos, fun {𝕜} _ {X Y} _ _ _ _ _ A γ h01 hnorm ↦ ?_⟩
  have hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ :=
    (gammaTwoNorm_map_intCast_real_le (𝕜 := 𝕜) A).trans
      ((schurMultiplierNorm_eq_gammaTwoNorm _).symm.trans_le hnorm)
  exact hthm A γ h01 hγ

/-- **Goh–Hatami blocky substructure theorem over arbitrary finite index types**:
there exists an absolute constant `C > 0` such that for all finite types `X, Y`, every `{0, 1}`
matrix `A : Matrix X Y ℤ` containing `F` entries equal to `1`, and every `γ : ℝ` with
`(A.map Int.cast).gammaTwoNorm ≤ γ`, there exists a blocky matrix `B : Matrix X Y ℤ` satisfying
`B x y = 1 → A x y = 1` (and `0 ≤ B x y ≤ A x y`) for all `x, y` and
`#ones(B) ≥ F / 2 ^ (2 ^ (C * γ))`. -/
theorem exists_isBlocky_le_ones_of_gammaTwoNorm_le
    (hGH : GohHatamiBlockySubstructureHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ →
      ∃ B : Matrix X Y ℤ,
        B.IsBlocky ∧
        (∀ x y, B x y = 1 → A x y = 1) ∧
        (∀ x y, 0 ≤ B x y ∧ B x y ≤ A x y) ∧
        ((Finset.univ.filter fun p : X × Y ↦ A p.1 p.2 = 1).card : ℝ) /
          (2 : ℝ) ^ ((2 : ℝ) ^ (C * γ)) ≤
          ((Finset.univ.filter fun p : X × Y ↦ B p.1 p.2 = 1).card : ℝ) := by
  obtain ⟨C, hC_pos, hgh⟩ := hGH
  refine ⟨C, hC_pos, fun {X Y} _ _ A γ h01 hγ ↦ ?_⟩
  let m : ℕ := Fintype.card X
  let n : ℕ := Fintype.card Y
  let e₁ : X ≃ Fin m := Fintype.equivFin X
  let e₂ : Y ≃ Fin n := Fintype.equivFin Y
  let A' : Matrix (Fin m) (Fin n) ℤ := A.submatrix e₁.symm e₂.symm
  have h01' : ∀ i j, A' i j = 0 ∨ A' i j = 1 := fun i j ↦ h01 (e₁.symm i) (e₂.symm j)
  have hmap' : A'.map (Int.cast : ℤ → ℝ) =
      (A.map (Int.cast : ℤ → ℝ)).submatrix e₁.symm e₂.symm := by
    ext i j; rfl
  have hγ' : (A'.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ := by
    rw [hmap']
    exact (gammaTwoNorm_submatrix_le _ _ _).trans hγ
  obtain ⟨B', hB', hle', hones'⟩ := hgh m n A' γ h01' hγ'
  let B : Matrix X Y ℤ := B'.submatrix e₁ e₂
  have hB : B.IsBlocky := hB'.submatrix e₁ e₂
  have hle : ∀ x y, B x y = 1 → A x y = 1 := by
    intro x y hb1
    have ha' := hle' (e₁ x) (e₂ y) hb1
    simpa [A'] using ha'
  have h0le : ∀ x y, 0 ≤ B x y ∧ B x y ≤ A x y := by
    intro x y
    rcases hB.zero_or_one x y with hb0 | hb1
    · rcases h01 x y with ha0 | ha1 <;> omega
    · have ha1 := hle x y hb1
      omega
  let ep : Fin m × Fin n ≃ X × Y := Equiv.prodCongr e₁.symm e₂.symm
  have hA_ones :
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A' p.1 p.2 = 1).card =
        (Finset.univ.filter fun q : X × Y ↦ A q.1 q.2 = 1).card := by
    have hmap_set :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A' p.1 p.2 = 1).map ep.toEmbedding =
          Finset.univ.filter fun q : X × Y ↦ A q.1 q.2 = 1 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i, j⟩, hij, heq⟩
        cases heq
        simpa [A', ep] using hij
      · intro hxy
        refine ⟨⟨e₁ x, e₂ y⟩, ?_, by simp [ep]⟩
        simpa [A'] using hxy
    rw [← Finset.card_map ep.toEmbedding, hmap_set]
  have hB_ones :
      (Finset.univ.filter fun p : Fin m × Fin n ↦ B' p.1 p.2 = 1).card =
        (Finset.univ.filter fun q : X × Y ↦ B q.1 q.2 = 1).card := by
    have hmap_set :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ B' p.1 p.2 = 1).map ep.toEmbedding =
          Finset.univ.filter fun q : X × Y ↦ B q.1 q.2 = 1 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i, j⟩, hij, heq⟩
        cases heq
        simpa [B, ep] using hij
      · intro hxy
        refine ⟨⟨e₁ x, e₂ y⟩, ?_, by simp [ep]⟩
        simpa [B] using hxy
    rw [← Finset.card_map ep.toEmbedding, hmap_set]
  rw [hA_ones, hB_ones] at hones'
  exact ⟨B, hB, hle, h0le, hones'⟩

/-- **Goh–Hatami blocky substructure theorem in terms of the `[RCLike 𝕜]` Schur multiplier norm**:
there exists an absolute constant `C > 0` such that for any `[RCLike 𝕜]`, any finite types `X, Y`,
and any `{0, 1}` matrix `A : Matrix X Y ℤ` containing `F` entries equal to `1` with
`(A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ γ`, there exists a blocky matrix `B` supported
inside `A` retaining at least `F / 2 ^ (2 ^ (C * γ))` entries equal to `1`. -/
theorem exists_isBlocky_le_ones_of_schurMultiplierNorm_le
    (hGH : GohHatamiBlockySubstructureHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type u} {Y : Type v}
      [Fintype X] [Fintype Y] [DecidableEq Y]
      (A : Matrix X Y ℤ) (γ : ℝ),
      (∀ x y, A x y = 0 ∨ A x y = 1) →
      (A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ γ →
      ∃ B : Matrix X Y ℤ,
        B.IsBlocky ∧
        (∀ x y, B x y = 1 → A x y = 1) ∧
        (∀ x y, 0 ≤ B x y ∧ B x y ≤ A x y) ∧
        ((Finset.univ.filter fun p : X × Y ↦ A p.1 p.2 = 1).card : ℝ) /
          (2 : ℝ) ^ ((2 : ℝ) ^ (C * γ)) ≤
          ((Finset.univ.filter fun p : X × Y ↦ B p.1 p.2 = 1).card : ℝ) := by
  obtain ⟨C, hC_pos, hthm⟩ := exists_isBlocky_le_ones_of_gammaTwoNorm_le.{u, v} hGH
  refine ⟨C, hC_pos, fun {𝕜} _ {X Y} _ _ _ A γ h01 hnorm ↦ ?_⟩
  have hγ : (A.map (Int.cast : ℤ → ℝ)).gammaTwoNorm ≤ γ :=
    (gammaTwoNorm_map_intCast_real_le (𝕜 := 𝕜) A).trans
      ((schurMultiplierNorm_eq_gammaTwoNorm _).symm.trans_le hnorm)
  exact hthm A γ h01 hγ

end Corollaries

end Matrix
