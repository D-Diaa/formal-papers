module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import PaperLib.MeasureTheory.Constructions.ClopenSplitting
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Homeomorphic Radon–Nikodym Domination on Cantor Space

Building on `PaperLib.MeasureTheory.Constructions.ClopenSplitting`, this module proves the
Oxtoby–Ulam / Akin–Glasner–Weiss / Nishiura theorem on binary Cantor space `ℕ → Bool`: given any
atomless finite Borel measure $\nu$ and any atomless finite Borel measure $\mu$ that assigns
strictly positive mass to all nonempty open sets (`μ.IsOpenPosMeasure`), there exists a
self-homeomorphism $h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$
such that $\nu$ is bounded by a constant multiple of the pushforward $h_* \mu$, and hence
$\nu \ll h_* \mu$ with a globally bounded Borel Radon–Nikodym density taking values in $[0, c]$:

- Back-and-forth clopen partition refinement constructing
  $h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$ with quantitative
  constant $2 c_0$ (`MeasureTheory.exists_homeomorph_le_two_mul_smul_map`), general finite-measure
  domination (`MeasureTheory.exists_homeomorph_rnDeriv_le_const`), and probability-measure bound
  $2$ (`MeasureTheory.exists_homeomorph_rnDeriv_le_two`).
- Everywhere-bounded $[0, c]$-valued Borel Radon–Nikodym density representation
  $\nu = (h_* \mu).\mathrm{withDensity}(f)$ with real set-integral identity and almost-everywhere
  agreement with `Measure.rnDeriv` (`MeasureTheory.exists_homeomorph_bounded_borel_density`).

## Main declarations

- `MeasureTheory.exists_homeomorph_le_two_mul_smul_map`,
  `MeasureTheory.exists_homeomorph_rnDeriv_le_const`,
  `MeasureTheory.exists_homeomorph_rnDeriv_le_two`: quantitative, finite-measure, and
  probability-measure homeomorphic Radon–Nikodym domination theorems on `ℕ → Bool`.
- `MeasureTheory.exists_homeomorph_bounded_borel_density`: everywhere-bounded $[0, c]$-valued Borel
  Radon–Nikodym density under homeomorphic pushforward.
-/

@[expose] public section

open Filter Function PiNat Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section HomeomorphicDomination

private lemma forth_cell_split
    {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    {A B B₀ B₁ : Set (ℕ → Bool)} (hA : IsClopen A) (hAn : A.Nonempty)
    (hB₁ : IsClopen B₁) (hdisjB : Disjoint B₀ B₁) (hunionB : B₀ ∪ B₁ = B)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hle : ν.real B ≤ c₁ * μ.real A) :
    ∃ A₀ A₁ : Set (ℕ → Bool),
      IsClopen A₀ ∧ IsClopen A₁ ∧ A₀.Nonempty ∧ A₁.Nonempty ∧
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = A ∧
      ν.real B₀ ≤ c₂ * μ.real A₀ ∧ ν.real B₁ ≤ c₂ * μ.real A₁ := by
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  have hμA_pos : 0 < μ.real A :=
    ENNReal.toReal_pos (hA.2.measure_pos μ hAn).ne' (measure_ne_top μ A)
  have hν_add : ν.real B = ν.real B₀ + ν.real B₁ := by
    rw [← hunionB, measureReal_union hdisjB hB₁.2.measurableSet]
  let η : ℝ := (c₂ - c₁) * μ.real A / (3 * c₂)
  have hη_pos : 0 < η := div_pos (mul_pos (sub_pos.mpr hc₁₂) hμA_pos) (by positivity)
  let q : ℝ := (ν.real B₀ / c₂ + η) / μ.real A
  have hq0 : 0 ≤ q :=
    div_nonneg (add_nonneg (div_nonneg measureReal_nonneg hc₂.le) hη_pos.le) hμA_pos.le
  have hsum_bound : ν.real B₀ / c₂ + ν.real B₁ / c₂ + 3 * η ≤ μ.real A := by
    have h1 : ν.real B₀ / c₂ + ν.real B₁ / c₂ = ν.real B / c₂ := by rw [hν_add, add_div]
    have h2 : ν.real B / c₂ ≤ c₁ * μ.real A / c₂ := div_le_div_of_nonneg_right hle hc₂.le
    have h3 : 3 * η = (c₂ - c₁) * μ.real A / c₂ := by dsimp only [η]; field_simp [hc₂.ne']
    rw [h1, h3]
    calc
      ν.real B / c₂ + (c₂ - c₁) * μ.real A / c₂ ≤
          c₁ * μ.real A / c₂ + (c₂ - c₁) * μ.real A / c₂ := by linarith
      _ = μ.real A := by field_simp [hc₂.ne']; ring
  have hq1 : q < 1 := by
    rw [div_lt_one hμA_pos]
    have h_extra : 0 < ν.real B₁ / c₂ + 2 * η :=
      add_pos_of_nonneg_of_pos (div_nonneg measureReal_nonneg hc₂.le) (by positivity)
    linarith
  obtain ⟨A₀, A₁, hA₀, hA₁, hA₀n, hA₁n, hdisjA, hunionA, hleA₀, hleA₁⟩ :=
    exists_disjoint_clopen_union_measure_le μ hA hAn hq0 hq1 (half_pos hη_pos)
  have hμ_add : μ.real A = μ.real A₀ + μ.real A₁ := by
    rw [← hunionA, measureReal_union hdisjA hA₁.2.measurableSet]
  have hqμ : q * μ.real A = ν.real B₀ / c₂ + η := div_mul_cancel₀ _ hμA_pos.ne'
  have h1qμ : (1 - q) * μ.real A = μ.real A - ν.real B₀ / c₂ - η := by
    rw [sub_mul, one_mul, hqμ]; ring
  have h2η : 0 < η / 2 := half_pos hη_pos
  have hA₀_lo : ν.real B₀ / c₂ ≤ μ.real A₀ := by
    have h_up1 : μ.real A₁ ≤ μ.real A - ν.real B₀ / c₂ - η + η / 2 := by
      calc
        μ.real A₁ ≤ (1 - q) * μ.real A + η / 2 := hleA₁
        _ = μ.real A - ν.real B₀ / c₂ - η + η / 2 := by rw [h1qμ]
    linarith
  have hA₁_lo : ν.real B₁ / c₂ ≤ μ.real A₁ := by
    have h_up0 : μ.real A₀ ≤ ν.real B₀ / c₂ + η + η / 2 := by
      calc
        μ.real A₀ ≤ q * μ.real A + η / 2 := hleA₀
        _ = ν.real B₀ / c₂ + η + η / 2 := by rw [hqμ]
    linarith
  exact ⟨A₀, A₁, hA₀, hA₁, hA₀n, hA₁n, hdisjA, hunionA,
    by linarith [(div_le_iff₀ hc₂).mp hA₀_lo],
    by linarith [(div_le_iff₀ hc₂).mp hA₁_lo]⟩

private lemma back_cell_split
    {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    {A A₀ A₁ B : Set (ℕ → Bool)} (hA₀ : IsClopen A₀) (hA₁ : IsClopen A₁)
    (hA₀n : A₀.Nonempty) (hA₁n : A₁.Nonempty)
    (hdisjA : Disjoint A₀ A₁) (hunionA : A₀ ∪ A₁ = A)
    (hB : IsClopen B) (hBn : B.Nonempty)
    {c₁ c₂ : ℝ} (hc₁₂ : c₁ < c₂) (hle : ν.real B ≤ c₁ * μ.real A) :
    ∃ B₀ B₁ : Set (ℕ → Bool),
      IsClopen B₀ ∧ IsClopen B₁ ∧ B₀.Nonempty ∧ B₁.Nonempty ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = B ∧
      ν.real B₀ ≤ c₂ * μ.real A₀ ∧ ν.real B₁ ≤ c₂ * μ.real A₁ := by
  have hμA₀_pos : 0 < μ.real A₀ :=
    ENNReal.toReal_pos (hA₀.2.measure_pos μ hA₀n).ne' (measure_ne_top μ A₀)
  have hμA₁_pos : 0 < μ.real A₁ :=
    ENNReal.toReal_pos (hA₁.2.measure_pos μ hA₁n).ne' (measure_ne_top μ A₁)
  have hμ_add : μ.real A = μ.real A₀ + μ.real A₁ := by
    rw [← hunionA, measureReal_union hdisjA hA₁.2.measurableSet]
  have hμA_pos : 0 < μ.real A := by linarith
  let q : ℝ := μ.real A₀ / μ.real A
  have hq0 : 0 ≤ q := div_nonneg hμA₀_pos.le hμA_pos.le
  have hq1 : q < 1 := (div_lt_one hμA_pos).mpr (by linarith)
  let ε : ℝ := (c₂ - c₁) * min (μ.real A₀) (μ.real A₁)
  obtain ⟨B₀, B₁, hB₀, hB₁, hB₀n, hB₁n, hdisjB, hunionB, hleB₀, hleB₁⟩ :=
    exists_disjoint_clopen_union_measure_le ν hB hBn hq0 hq1
      (mul_pos (sub_pos.mpr hc₁₂) (lt_min hμA₀_pos hμA₁_pos))
  have hqν : q * ν.real B ≤ c₁ * μ.real A₀ := by
    calc
      q * ν.real B ≤ q * (c₁ * μ.real A) := mul_le_mul_of_nonneg_left hle hq0
      _ = c₁ * (μ.real A₀ / μ.real A * μ.real A) := by dsimp only [q]; ring
      _ = c₁ * μ.real A₀ := by rw [div_mul_cancel₀ _ hμA_pos.ne']
  have h1qν : (1 - q) * ν.real B ≤ c₁ * μ.real A₁ := by
    have h1q : 1 - q = μ.real A₁ / μ.real A := by dsimp only [q]; field_simp [hμA_pos.ne']; linarith
    rw [h1q]
    calc
      μ.real A₁ / μ.real A * ν.real B ≤ μ.real A₁ / μ.real A * (c₁ * μ.real A) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hμA₁_pos.le hμA_pos.le)
      _ = c₁ * (μ.real A₁ / μ.real A * μ.real A) := by ring
      _ = c₁ * μ.real A₁ := by rw [div_mul_cancel₀ _ hμA_pos.ne']
  have hε₀ : ε ≤ (c₂ - c₁) * μ.real A₀ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_pos.mpr hc₁₂).le
  have hε₁ : ε ≤ (c₂ - c₁) * μ.real A₁ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_pos.mpr hc₁₂).le
  exact ⟨B₀, B₁, hB₀, hB₁, hB₀n, hB₁n, hdisjB, hunionB, by linarith, by linarith⟩

private structure ClopenPairCell where
  setA : Set (ℕ → Bool)
  setB : Set (ℕ → Bool)
  clopenA : IsClopen setA
  clopenB : IsClopen setB
  nonemptyA : setA.Nonempty
  nonemptyB : setB.Nonempty

private def coordHalf (E : Set (ℕ → Bool)) (n : ℕ) (b : Bool) : Set (ℕ → Bool) :=
  E ∩ {z : ℕ → Bool | z n = b}

private lemma isClopen_coordHalf {E : Set (ℕ → Bool)} (hE : IsClopen E) (n : ℕ) (b : Bool) :
    IsClopen (coordHalf E n b) :=
  hE.inter ((isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply n))

private lemma disjoint_coordHalf (E : Set (ℕ → Bool)) (n : ℕ) :
    Disjoint (coordHalf E n false) (coordHalf E n true) :=
  disjoint_left.mpr fun _ hx0 hx1 ↦ Bool.false_ne_true (hx0.2.symm.trans hx1.2)

private lemma union_coordHalf (E : Set (ℕ → Bool)) (n : ℕ) :
    coordHalf E n false ∪ coordHalf E n true = E := by
  ext z; simp only [coordHalf, mem_union, mem_inter_iff, mem_ofPred_eq]; cases z n <;> simp

private lemma coord_const_of_one_half_empty {E : Set (ℕ → Bool)} {n : ℕ} {b : Bool}
    (hempty : ¬ (coordHalf E n b).Nonempty) :
    ∀ x ∈ E, ∀ y ∈ E, x n = y n := by
  rw [not_nonempty_iff_eq_empty] at hempty
  intro x hx y hy
  have hxn : x n ≠ b := fun h ↦ by
    have hm : x ∈ coordHalf E n b := ⟨hx, h⟩; rw [hempty] at hm; exact hm
  have hyn : y n ≠ b := fun h ↦ by
    have hm : y ∈ coordHalf E n b := ⟨hy, h⟩; rw [hempty] at hm; exact hm
  cases b <;> cases h1 : x n <;> cases h2 : y n <;> simp_all

private noncomputable def forthRefineCell
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    (n : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (P : ClopenPairCell) (hle : ν.real P.setB ≤ c₁ * μ.real P.setA) :
    List ClopenPairCell := by
  classical
  let B₀ := coordHalf P.setB n false
  let B₁ := coordHalf P.setB n true
  exact
    if h : B₀.Nonempty ∧ B₁.Nonempty then
      let hs := forth_cell_split P.clopenA P.nonemptyA (isClopen_coordHalf P.clopenB n true)
        (disjoint_coordHalf P.setB n) (union_coordHalf P.setB n) hc₁ hc₁₂ hle
      let hspec := hs.choose_spec.choose_spec
      [⟨hs.choose, B₀, hspec.1, isClopen_coordHalf P.clopenB n false, hspec.2.2.1, h.1⟩,
       ⟨hs.choose_spec.choose, B₁, hspec.2.1, isClopen_coordHalf P.clopenB n true,
        hspec.2.2.2.1, h.2⟩]
    else [P]

private lemma forthRefineCell_spec
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    (n : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (P : ClopenPairCell) (hle : ν.real P.setB ≤ c₁ * μ.real P.setA) :
    let L := forthRefineCell μ ν n hc₁ hc₁₂ P hle
    (⋃ Q ∈ L, Q.setA) = P.setA ∧ (⋃ Q ∈ L, Q.setB) = P.setB ∧
    L.Pairwise (fun Q₁ Q₂ ↦ Disjoint Q₁.setA Q₂.setA ∧ Disjoint Q₁.setB Q₂.setB) ∧
    (∀ Q ∈ L, ν.real Q.setB ≤ c₂ * μ.real Q.setA) ∧
    (∀ Q ∈ L, ∀ x ∈ Q.setB, ∀ y ∈ Q.setB, x n = y n) := by
  classical
  dsimp only [forthRefineCell]
  split_ifs with h
  · let hs := forth_cell_split P.clopenA P.nonemptyA (isClopen_coordHalf P.clopenB n true)
      (disjoint_coordHalf P.setB n) (union_coordHalf P.setB n) hc₁ hc₁₂ hle
    let hspec := hs.choose_spec.choose_spec
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left]
      exact hspec.2.2.2.2.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left]
      exact union_coordHalf P.setB n
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨hspec.2.2.2.2.1, disjoint_coordHalf P.setB n⟩
    · intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · exact hspec.2.2.2.2.2.2.1
      · exact hspec.2.2.2.2.2.2.2
    · intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl <;> intro x hx y hy <;> exact hx.2.trans hy.2.symm
  · refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · rintro Q hQ; rw [List.mem_singleton.mp hQ]
      exact hle.trans (mul_le_mul_of_nonneg_right hc₁₂.le measureReal_nonneg)
    · rintro Q hQ; rw [List.mem_singleton.mp hQ]
      rcases not_and_or.mp h with h0 | h1
      · exact coord_const_of_one_half_empty h0
      · exact coord_const_of_one_half_empty h1

private noncomputable def backRefineCell
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    (n : ℕ) {c₁ c₂ : ℝ} (hc₁₂ : c₁ < c₂)
    (P : ClopenPairCell) (hle : ν.real P.setB ≤ c₁ * μ.real P.setA) :
    List ClopenPairCell := by
  classical
  let A₀ := coordHalf P.setA n false
  let A₁ := coordHalf P.setA n true
  exact
    if h : A₀.Nonempty ∧ A₁.Nonempty then
      let hs := back_cell_split
        (isClopen_coordHalf P.clopenA n false) (isClopen_coordHalf P.clopenA n true)
        h.1 h.2 (disjoint_coordHalf P.setA n) (union_coordHalf P.setA n)
        P.clopenB P.nonemptyB hc₁₂ hle
      let hspec := hs.choose_spec.choose_spec
      [⟨A₀, hs.choose, isClopen_coordHalf P.clopenA n false, hspec.1, h.1, hspec.2.2.1⟩,
       ⟨A₁, hs.choose_spec.choose, isClopen_coordHalf P.clopenA n true, hspec.2.1,
        h.2, hspec.2.2.2.1⟩]
    else [P]

private lemma backRefineCell_spec
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    (n : ℕ) {c₁ c₂ : ℝ} (hc₁₂ : c₁ < c₂)
    (P : ClopenPairCell) (hle : ν.real P.setB ≤ c₁ * μ.real P.setA) :
    let L := backRefineCell μ ν n hc₁₂ P hle
    (⋃ Q ∈ L, Q.setA) = P.setA ∧ (⋃ Q ∈ L, Q.setB) = P.setB ∧
    L.Pairwise (fun Q₁ Q₂ ↦ Disjoint Q₁.setA Q₂.setA ∧ Disjoint Q₁.setB Q₂.setB) ∧
    (∀ Q ∈ L, ν.real Q.setB ≤ c₂ * μ.real Q.setA) ∧
    (∀ Q ∈ L, ∀ x ∈ Q.setA, ∀ y ∈ Q.setA, x n = y n) := by
  classical
  dsimp only [backRefineCell]
  split_ifs with h
  · let hs := back_cell_split
      (isClopen_coordHalf P.clopenA n false) (isClopen_coordHalf P.clopenA n true)
      h.1 h.2 (disjoint_coordHalf P.setA n) (union_coordHalf P.setA n)
      P.clopenB P.nonemptyB hc₁₂ hle
    let hspec := hs.choose_spec.choose_spec
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left]
      exact union_coordHalf P.setA n
    · simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left]
      exact hspec.2.2.2.2.2.1
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨disjoint_coordHalf P.setA n, hspec.2.2.2.2.1⟩
    · intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · exact hspec.2.2.2.2.2.2.1
      · exact hspec.2.2.2.2.2.2.2
    · intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl <;> intro x hx y hy <;> exact hx.2.trans hy.2.symm
  · refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · rintro Q hQ; rw [List.mem_singleton.mp hQ]
      exact hle.trans (mul_le_mul_of_nonneg_right hc₁₂.le measureReal_nonneg)
    · rintro Q hQ; rw [List.mem_singleton.mp hQ]
      rcases not_and_or.mp h with h0 | h1
      · exact coord_const_of_one_half_empty h0
      · exact coord_const_of_one_half_empty h1

private structure StagePartition (μ ν : Measure (ℕ → Bool)) (n : ℕ) (γ : ℝ) where
  cells : List ClopenPairCell
  unionA : (⋃ P ∈ cells, P.setA) = univ
  unionB : (⋃ P ∈ cells, P.setB) = univ
  pairwiseDisj : cells.Pairwise fun P₁ P₂ ↦ Disjoint P₁.setA P₂.setA ∧ Disjoint P₁.setB P₂.setB
  bound : ∀ P ∈ cells, ν.real P.setB ≤ γ * μ.real P.setA
  constA : ∀ P ∈ cells, ∀ k < n, ∀ x ∈ P.setA, ∀ y ∈ P.setA, x k = y k
  constB : ∀ P ∈ cells, ∀ k < n, ∀ x ∈ P.setB, ∀ y ∈ P.setB, x k = y k

private def bindCells {α : Type*} (L : List α) (f : ∀ a ∈ L, List ClopenPairCell) :
    List ClopenPairCell :=
  L.attach.flatMap fun x ↦ f x.1 x.2

private lemma mem_bindCells_iff {α : Type*} {L : List α} {f : ∀ a ∈ L, List ClopenPairCell}
    {Q : ClopenPairCell} :
    Q ∈ bindCells L f ↔ ∃ (a : α) (ha : a ∈ L), Q ∈ f a ha := by
  simp only [bindCells, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]

private lemma pairwise_attach_of_pairwise {α : Type*} {L : List α}
    {S : {x // x ∈ L} → {x // x ∈ L} → Prop}
    (hL : L.Pairwise fun a₁ a₂ ↦ ∀ (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L), S ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩) :
    L.attach.Pairwise S := by
  have hmap : L.attach.map Subtype.val = L := List.attach_map_subtype_val L
  have h1 : (L.attach.map Subtype.val).Pairwise
      (fun a₁ a₂ ↦ ∀ (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L), S ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩) :=
    hmap.symm ▸ hL
  exact (List.pairwise_map.mp h1).imp fun {x y} h ↦ h x.2 y.2

private lemma pairwise_bindCells {α : Type*} {L : List α}
    {R : ClopenPairCell → ClopenPairCell → Prop} {f : ∀ a ∈ L, List ClopenPairCell}
    (hL : L.Pairwise fun a₁ a₂ ↦ ∀ (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L),
      ∀ Q₁ ∈ f a₁ ha₁, ∀ Q₂ ∈ f a₂ ha₂, R Q₁ Q₂)
    (hf : ∀ (a : α) (ha : a ∈ L), (f a ha).Pairwise R) :
    (bindCells L f).Pairwise R :=
  List.pairwise_flatMap.mpr ⟨fun x _ ↦ hf x.1 x.2, pairwise_attach_of_pairwise hL⟩

private lemma biUnion_bindCells {L : List ClopenPairCell} {f : ∀ P ∈ L, List ClopenPairCell}
    {proj : ClopenPairCell → Set (ℕ → Bool)}
    (hcov : ∀ (P : ClopenPairCell) (hP : P ∈ L), (⋃ Q ∈ f P hP, proj Q) = proj P) :
    (⋃ Q ∈ bindCells L f, proj Q) = ⋃ P ∈ L, proj P := by
  ext x
  simp only [mem_iUnion, mem_bindCells_iff]
  refine ⟨fun ⟨Q, ⟨P, hP, hQ⟩, hxQ⟩ ↦ ⟨P, hP, hcov P hP ▸ mem_iUnion₂.mpr ⟨Q, hQ, hxQ⟩⟩,
    fun ⟨P, hP, hxP⟩ ↦ ?_⟩
  rw [← hcov P hP] at hxP
  rcases mem_iUnion₂.mp hxP with ⟨Q, hQ, hxQ⟩
  exact ⟨Q, ⟨P, hP, hQ⟩, hxQ⟩

private lemma subset_of_biUnion_eq {L : List ClopenPairCell}
    {proj : ClopenPairCell → Set (ℕ → Bool)} {T : Set (ℕ → Bool)}
    (heq : (⋃ Q ∈ L, proj Q) = T) {Q : ClopenPairCell} (hQ : Q ∈ L) :
    proj Q ⊆ T := by
  intro x hx
  rw [← heq]
  exact mem_iUnion₂.mpr ⟨Q, hQ, hx⟩

private noncomputable def nextStagePartition
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    (m : ℕ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂)
    (S : StagePartition μ ν m γ₁) : StagePartition μ ν (m + 1) γ₂ := by
  classical
  let γm : ℝ := (γ₁ + γ₂) / 2
  have hγ₁m : γ₁ < γm := by dsimp only [γm]; linarith
  have hγm₂ : γm < γ₂ := by dsimp only [γm]; linarith
  let L₁ : List ClopenPairCell :=
    bindCells S.cells fun P hP ↦ forthRefineCell μ ν m hγ₁ hγ₁m P (S.bound P hP)
  have hL₁_sub : ∀ (P : ClopenPairCell) (hP : P ∈ S.cells),
      ∀ Q ∈ forthRefineCell μ ν m hγ₁ hγ₁m P (S.bound P hP),
        Q.setA ⊆ P.setA ∧ Q.setB ⊆ P.setB := fun P hP Q hQ ↦ by
    have hs := forthRefineCell_spec μ ν m hγ₁ hγ₁m P (S.bound P hP)
    exact ⟨subset_of_biUnion_eq hs.1 hQ, subset_of_biUnion_eq hs.2.1 hQ⟩
  have hL₁_disj : L₁.Pairwise fun Q₁ Q₂ ↦ Disjoint Q₁.setA Q₂.setA ∧ Disjoint Q₁.setB Q₂.setB :=
    pairwise_bindCells
      (S.pairwiseDisj.imp fun {P₁ P₂} hd hP₁ hP₂ Q₁ hQ₁ Q₂ hQ₂ ↦
        ⟨hd.1.mono (hL₁_sub P₁ hP₁ Q₁ hQ₁).1 (hL₁_sub P₂ hP₂ Q₂ hQ₂).1,
         hd.2.mono (hL₁_sub P₁ hP₁ Q₁ hQ₁).2 (hL₁_sub P₂ hP₂ Q₂ hQ₂).2⟩)
      (fun P hP ↦ (forthRefineCell_spec μ ν m hγ₁ hγ₁m P (S.bound P hP)).2.2.1)
  have hL₁_bound : ∀ Q ∈ L₁, ν.real Q.setB ≤ γm * μ.real Q.setA := fun Q hQ ↦ by
    rcases mem_bindCells_iff.mp hQ with ⟨P, hP, hQP⟩
    exact (forthRefineCell_spec μ ν m hγ₁ hγ₁m P (S.bound P hP)).2.2.2.1 Q hQP
  let L₂ : List ClopenPairCell :=
    bindCells L₁ fun Q hQ ↦ backRefineCell μ ν m hγm₂ Q (hL₁_bound Q hQ)
  have hL₂_sub : ∀ (Q : ClopenPairCell) (hQ : Q ∈ L₁),
      ∀ R ∈ backRefineCell μ ν m hγm₂ Q (hL₁_bound Q hQ),
        R.setA ⊆ Q.setA ∧ R.setB ⊆ Q.setB := fun Q hQ R hR ↦ by
    have hs := backRefineCell_spec μ ν m hγm₂ Q (hL₁_bound Q hQ)
    exact ⟨subset_of_biUnion_eq hs.1 hR, subset_of_biUnion_eq hs.2.1 hR⟩
  refine
    { cells := L₂
      unionA := by
        rw [biUnion_bindCells (fun Q hQ ↦ (backRefineCell_spec μ ν m hγm₂ Q (hL₁_bound Q hQ)).1),
          biUnion_bindCells
            (fun P hP ↦ (forthRefineCell_spec μ ν m hγ₁ hγ₁m P (S.bound P hP)).1), S.unionA]
      unionB := by
        rw [biUnion_bindCells
            (fun Q hQ ↦ (backRefineCell_spec μ ν m hγm₂ Q (hL₁_bound Q hQ)).2.1),
          biUnion_bindCells
            (fun P hP ↦ (forthRefineCell_spec μ ν m hγ₁ hγ₁m P (S.bound P hP)).2.1), S.unionB]
      pairwiseDisj :=
        pairwise_bindCells
          (hL₁_disj.imp fun {Q₁ Q₂} hd hQ₁ hQ₂ R₁ hR₁ R₂ hR₂ ↦
            ⟨hd.1.mono (hL₂_sub Q₁ hQ₁ R₁ hR₁).1 (hL₂_sub Q₂ hQ₂ R₂ hR₂).1,
             hd.2.mono (hL₂_sub Q₁ hQ₁ R₁ hR₁).2 (hL₂_sub Q₂ hQ₂ R₂ hR₂).2⟩)
          (fun Q hQ ↦ (backRefineCell_spec μ ν m hγm₂ Q (hL₁_bound Q hQ)).2.2.1)
      bound := fun R hR ↦ by
        rcases mem_bindCells_iff.mp hR with ⟨Q, hQ, hRQ⟩
        exact (backRefineCell_spec μ ν m hγm₂ Q (hL₁_bound Q hQ)).2.2.2.1 R hRQ
      constA := fun R hR k hk x hx y hy ↦ by
        rcases mem_bindCells_iff.mp hR with ⟨Q, hQ, hRQ⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rcases mem_bindCells_iff.mp hQ with ⟨P, hP, hQP⟩
          exact S.constA P hP k hlt x ((hL₁_sub P hP Q hQP).1 ((hL₂_sub Q hQ R hRQ).1 hx))
            y ((hL₁_sub P hP Q hQP).1 ((hL₂_sub Q hQ R hRQ).1 hy))
        · exact (backRefineCell_spec μ ν k hγm₂ Q (hL₁_bound Q hQ)).2.2.2.2 R hRQ x hx y hy
      constB := fun R hR k hk x hx y hy ↦ by
        rcases mem_bindCells_iff.mp hR with ⟨Q, hQ, hRQ⟩
        rcases mem_bindCells_iff.mp hQ with ⟨P, hP, hQP⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact S.constB P hP k hlt x ((hL₁_sub P hP Q hQP).2 ((hL₂_sub Q hQ R hRQ).2 hx))
            y ((hL₁_sub P hP Q hQP).2 ((hL₂_sub Q hQ R hRQ).2 hy))
        · exact (forthRefineCell_spec μ ν k hγ₁ hγ₁m P (S.bound P hP)).2.2.2.2
            Q hQP x ((hL₂_sub Q hQ R hRQ).2 hx) y ((hL₂_sub Q hQ R hRQ).2 hy) }

private lemma nextStagePartition_refines
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    (n : ℕ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂)
    (S : StagePartition μ ν n γ₁)
    {R : ClopenPairCell} (hR : R ∈ (nextStagePartition μ ν n hγ₁ hγ₁₂ S).cells) :
    ∃ P ∈ S.cells, R.setA ⊆ P.setA ∧ R.setB ⊆ P.setB := by
  dsimp only [nextStagePartition] at hR
  rcases mem_bindCells_iff.mp hR with ⟨Q, hQ, hRQ⟩
  rcases mem_bindCells_iff.mp hQ with ⟨P, hP, hQP⟩
  have hs1 := forthRefineCell_spec μ ν n hγ₁ (by linarith : γ₁ < (γ₁ + γ₂) / 2) P (S.bound P hP)
  have hs2 := backRefineCell_spec μ ν n (by linarith : (γ₁ + γ₂) / 2 < γ₂) Q (hs1.2.2.2.1 Q hQP)
  exact ⟨P, hP, (subset_of_biUnion_eq hs2.1 hRQ).trans (subset_of_biUnion_eq hs1.1 hQP),
    (subset_of_biUnion_eq hs2.2.1 hRQ).trans (subset_of_biUnion_eq hs1.2.1 hQP)⟩

private lemma stage_gamma_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    0 < (2 - (2⁻¹ : ℝ) ^ n) * c₀ := by
  have hpow : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_pos (by linarith) hc₀

private lemma stage_gamma_lt_succ {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    (2 - (2⁻¹ : ℝ) ^ n) * c₀ < (2 - (2⁻¹ : ℝ) ^ (n + 1)) * c₀ :=
  mul_lt_mul_of_pos_right (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]) hc₀

private lemma stage_gamma_le_two {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    (2 - (2⁻¹ : ℝ) ^ n) * c₀ ≤ 2 * c₀ :=
  mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]) hc₀.le

private noncomputable def stageSeq
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    {c₀ : ℝ} (hc₀ : 0 < c₀) (huniv : ν.real univ ≤ c₀ * μ.real univ) :
    ∀ n : ℕ, StagePartition μ ν n ((2 - (2⁻¹ : ℝ) ^ n) * c₀)
  | 0 =>
    { cells := [⟨univ, univ, isClopen_univ, isClopen_univ, univ_nonempty, univ_nonempty⟩]
      unionA := by simp
      unionB := by simp
      pairwiseDisj := by simp
      bound := fun P hP ↦ by
        rw [List.mem_singleton.mp hP]
        dsimp only
        linarith
      constA := fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)
      constB := fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _) }
  | n + 1 =>
    nextStagePartition μ ν n (stage_gamma_pos hc₀ n) (stage_gamma_lt_succ hc₀ n)
      (stageSeq μ ν hc₀ huniv n)

private lemma exists_unique_mem_cells {L : List ClopenPairCell}
    {proj : ClopenPairCell → Set (ℕ → Bool)} (hunion : (⋃ P ∈ L, proj P) = univ)
    (hdisj : L.Pairwise fun P₁ P₂ ↦ Disjoint (proj P₁) (proj P₂)) (x : ℕ → Bool) :
    ∃ P ∈ L, x ∈ proj P ∧ ∀ Q ∈ L, x ∈ proj Q → Q = P := by
  have : Std.Symm (fun P₁ P₂ ↦ Disjoint (proj P₁) (proj P₂)) := ⟨fun _ _ h ↦ h.symm⟩
  rcases mem_iUnion₂.mp (hunion.symm ▸ mem_univ x) with ⟨P, hP, hxP⟩
  refine ⟨P, hP, hxP, fun Q hQ hxQ ↦ ?_⟩
  by_contra hne
  exact disjoint_left.mp (hdisj.forall hQ hP hne) hxQ hxP

private lemma exists_unique_mem_cells_A
    {μ ν : Measure (ℕ → Bool)} {n : ℕ} {γ : ℝ} (S : StagePartition μ ν n γ) (x : ℕ → Bool) :
    ∃ P ∈ S.cells, x ∈ P.setA ∧ ∀ Q ∈ S.cells, x ∈ Q.setA → Q = P :=
  exists_unique_mem_cells S.unionA (S.pairwiseDisj.imp fun h ↦ h.1) x

private lemma exists_unique_mem_cells_B
    {μ ν : Measure (ℕ → Bool)} {n : ℕ} {γ : ℝ} (S : StagePartition μ ν n γ) (y : ℕ → Bool) :
    ∃ P ∈ S.cells, y ∈ P.setB ∧ ∀ Q ∈ S.cells, y ∈ Q.setB → Q = P :=
  exists_unique_mem_cells S.unionB (S.pairwiseDisj.imp fun h ↦ h.2) y

/-- **Quantitative Homeomorphic Domination on Cantor Space**: let $\mu, \nu$ be atomless finite
Borel measures on `ℕ → Bool` with `μ.IsOpenPosMeasure`. For every $c_0 > 0$ such that
$\nu(\mathrm{univ}) \le c_0 \cdot \mu(\mathrm{univ})$, there exists a self-homeomorphism
$h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$ such that
$\nu \le (2 c_0) \cdot (h_* \mu)$, $\nu \ll h_* \mu$, and
$\frac{\mathrm{d}\nu}{\mathrm{d}(h_* \mu)} \le 2 c_0$ $(h_* \mu)$-almost everywhere. -/
theorem exists_homeomorph_le_two_mul_smul_map
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure]
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (huniv : ν univ ≤ c₀ • μ univ) :
    ∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool),
      ν ≤ (2 * c₀) • (μ.map h) ∧
      ν ≪ μ.map h ∧
      ν.rnDeriv (μ.map h) ≤ᵐ[μ.map h] fun _ ↦ ((2 * c₀ : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hc₀_real : (0 : ℝ) < (c₀ : ℝ) := NNReal.coe_pos.mpr hc₀
  have huniv_real : ν.real univ ≤ (c₀ : ℝ) * μ.real univ := by
    have htop : (c₀ • μ univ) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ univ)
    simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono htop huniv
  let S := stageSeq μ ν hc₀_real huniv_real
  let cellA (n : ℕ) (x : ℕ → Bool) := (exists_unique_mem_cells_A (S n) x).choose
  have hcellA_mem (n : ℕ) (x : ℕ → Bool) : cellA n x ∈ (S n).cells :=
    (exists_unique_mem_cells_A (S n) x).choose_spec.1
  have hcellA_in (n : ℕ) (x : ℕ → Bool) : x ∈ (cellA n x).setA :=
    (exists_unique_mem_cells_A (S n) x).choose_spec.2.1
  have hcellA_uniq (n : ℕ) (x : ℕ → Bool) {Q : ClopenPairCell}
      (hQ : Q ∈ (S n).cells) (hxQ : x ∈ Q.setA) : Q = cellA n x :=
    (exists_unique_mem_cells_A (S n) x).choose_spec.2.2 Q hQ hxQ
  have hcellA_step (n : ℕ) (x : ℕ → Bool) :
      (cellA (n + 1) x).setA ⊆ (cellA n x).setA ∧ (cellA (n + 1) x).setB ⊆ (cellA n x).setB := by
    obtain ⟨P, hP, hsubA, hsubB⟩ := nextStagePartition_refines μ ν n
      (stage_gamma_pos hc₀_real n) (stage_gamma_lt_succ hc₀_real n) (S n) (hcellA_mem (n + 1) x)
    rw [← hcellA_uniq n x hP (hsubA (hcellA_in (n + 1) x))]
    exact ⟨hsubA, hsubB⟩
  have hInterB_ne (x : ℕ → Bool) : (⋂ n, (cellA n x).setB).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (cellA n x).setB) (fun n ↦ (hcellA_step n x).2) (fun n ↦ (cellA n x).nonemptyB)
      (isCompact_univ.of_isClosed_subset (cellA 0 x).clopenB.1 (subset_univ _))
      (fun n ↦ (cellA n x).clopenB.1)
  let toF (x : ℕ → Bool) : ℕ → Bool := (hInterB_ne x).choose
  have htoF_mem (x : ℕ → Bool) (n : ℕ) : toF x ∈ (cellA n x).setB :=
    mem_iInter.mp (hInterB_ne x).choose_spec n
  let cellB (n : ℕ) (y : ℕ → Bool) := (exists_unique_mem_cells_B (S n) y).choose
  have hcellB_mem (n : ℕ) (y : ℕ → Bool) : cellB n y ∈ (S n).cells :=
    (exists_unique_mem_cells_B (S n) y).choose_spec.1
  have hcellB_in (n : ℕ) (y : ℕ → Bool) : y ∈ (cellB n y).setB :=
    (exists_unique_mem_cells_B (S n) y).choose_spec.2.1
  have hcellB_uniq (n : ℕ) (y : ℕ → Bool) {Q : ClopenPairCell}
      (hQ : Q ∈ (S n).cells) (hyQ : y ∈ Q.setB) : Q = cellB n y :=
    (exists_unique_mem_cells_B (S n) y).choose_spec.2.2 Q hQ hyQ
  have hcellB_step (n : ℕ) (y : ℕ → Bool) :
      (cellB (n + 1) y).setA ⊆ (cellB n y).setA ∧ (cellB (n + 1) y).setB ⊆ (cellB n y).setB := by
    obtain ⟨P, hP, hsubA, hsubB⟩ := nextStagePartition_refines μ ν n
      (stage_gamma_pos hc₀_real n) (stage_gamma_lt_succ hc₀_real n) (S n) (hcellB_mem (n + 1) y)
    rw [← hcellB_uniq n y hP (hsubB (hcellB_in (n + 1) y))]
    exact ⟨hsubA, hsubB⟩
  have hInterA_ne (y : ℕ → Bool) : (⋂ n, (cellB n y).setA).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (cellB n y).setA) (fun n ↦ (hcellB_step n y).1) (fun n ↦ (cellB n y).nonemptyA)
      (isCompact_univ.of_isClosed_subset (cellB 0 y).clopenA.1 (subset_univ _))
      (fun n ↦ (cellB n y).clopenA.1)
  let invF (y : ℕ → Bool) : ℕ → Bool := (hInterA_ne y).choose
  have hinvF_mem (y : ℕ → Bool) (n : ℕ) : invF y ∈ (cellB n y).setA :=
    mem_iInter.mp (hInterA_ne y).choose_spec n
  let h : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ funext fun k ↦ by
        have hceq :=
          (hcellB_uniq (k + 1) (toF x) (hcellA_mem (k + 1) x) (htoF_mem x (k + 1))).symm
        exact (S (k + 1)).constA (cellA (k + 1) x) (hcellA_mem (k + 1) x) k (Nat.lt_succ_self k)
          (invF (toF x)) (hceq ▸ hinvF_mem (toF x) (k + 1)) x (hcellA_in (k + 1) x)
      right_inv := fun y ↦ funext fun k ↦ by
        have hceq :=
          (hcellA_uniq (k + 1) (invF y) (hcellB_mem (k + 1) y) (hinvF_mem y (k + 1))).symm
        exact (S (k + 1)).constB (cellB (k + 1) y) (hcellB_mem (k + 1) y) k (Nat.lt_succ_self k)
          (toF (invF y)) (hceq ▸ htoF_mem (invF y) (k + 1)) y (hcellB_in (k + 1) y)
      continuous_toFun := continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ by
        refine ContinuousAt.congr (f := fun _ ↦ toF x k) continuousAt_const ?_
        filter_upwards [(cellA (k + 1) x).clopenA.2.mem_nhds (hcellA_in (k + 1) x)] with z hz
        have hzeq := (hcellA_uniq (k + 1) z (hcellA_mem (k + 1) x) hz).symm
        exact (S (k + 1)).constB (cellA (k + 1) x) (hcellA_mem (k + 1) x) k (Nat.lt_succ_self k)
          (toF x) (htoF_mem x (k + 1)) (toF z) (hzeq ▸ htoF_mem z (k + 1))
      continuous_invFun := continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun y ↦ by
        refine ContinuousAt.congr (f := fun _ ↦ invF y k) continuousAt_const ?_
        filter_upwards [(cellB (k + 1) y).clopenB.2.mem_nhds (hcellB_in (k + 1) y)] with z hz
        have hzeq := (hcellB_uniq (k + 1) z (hcellB_mem (k + 1) y) hz).symm
        exact (S (k + 1)).constA (cellB (k + 1) y) (hcellB_mem (k + 1) y) k (Nat.lt_succ_self k)
          (invF y) (hinvF_mem y (k + 1)) (invF z) (hzeq ▸ hinvF_mem z (k + 1)) }
  have hpre_cell : ∀ (n : ℕ) (P : ClopenPairCell), P ∈ (S n).cells →
      h ⁻¹' P.setB = P.setA := fun n P hP ↦ by
    ext x; simp only [mem_preimage]
    refine ⟨fun hxB ↦ ?_, fun hxA ↦ (hcellA_uniq n x hP hxA).symm ▸ htoF_mem x n⟩
    have hP_eq : P = cellA n x :=
      (hcellB_uniq n (h x) hP hxB).trans (hcellB_uniq n (h x) (hcellA_mem n x) (htoF_mem x n)).symm
    exact hP_eq.symm ▸ hcellA_in n x
  have : IsFiniteMeasure (μ.map h) := Measure.isFiniteMeasure_map μ h
  have hcyl_le : ∀ w : List Bool,
      ν (wordCylinder w) ≤ ((2 * c₀ : ℝ≥0) • (μ.map h)) (wordCylinder w) := fun w ↦ by
    let n := w.length
    let T : Finset ClopenPairCell :=
      (S n).cells.toFinset.filter fun P ↦ P.setB ⊆ wordCylinder w
    have hT_mem : ∀ P ∈ T, P ∈ (S n).cells := fun P hP ↦
      List.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    have hcyl_eq : wordCylinder w = ⋃ P ∈ T, P.setB := by
      refine Subset.antisymm (fun y hyw ↦ ?_)
        (iUnion₂_subset fun P hP ↦ (Finset.mem_filter.mp hP).2)
      let P := cellB n y
      have hP_sub : P.setB ⊆ wordCylinder w := fun z hzP ↦
        mem_wordCylinder_iff.mpr fun k hk ↦
          ((S n).constB P (hcellB_mem n y) k hk z hzP y (hcellB_in n y)).trans
            (mem_wordCylinder_iff.mp hyw k hk)
      exact mem_iUnion₂.mpr
        ⟨P, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcellB_mem n y), hP_sub⟩, hcellB_in n y⟩
    have hT_disjB : Set.Pairwise (T : Set ClopenPairCell)
        fun P₁ P₂ ↦ Disjoint P₁.setB P₂.setB := by
      have : Std.Symm (fun P₁ P₂ : ClopenPairCell ↦ Disjoint P₁.setB P₂.setB) :=
        ⟨fun _ _ hd ↦ hd.symm⟩
      exact fun P₁ hP₁ P₂ hP₂ hne ↦
        ((S n).pairwiseDisj.imp fun hd ↦ hd.2).forall (hT_mem P₁ hP₁) (hT_mem P₂ hP₂) hne
    rw [hcyl_eq, measure_biUnion_finset hT_disjB (fun P _ ↦ P.clopenB.2.measurableSet), smul_apply,
      measure_biUnion_finset hT_disjB (fun P _ ↦ P.clopenB.2.measurableSet),
      ENNReal.smul_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hP_cells := hT_mem P hP
    have h2 : ν.real P.setB ≤ (2 * (c₀ : ℝ)) * μ.real P.setA :=
      ((S n).bound P hP_cells).trans
        (mul_le_mul_of_nonneg_right (stage_gamma_le_two hc₀_real n) measureReal_nonneg)
    rw [Measure.map_apply h.continuous.measurable P.clopenB.2.measurableSet, hpre_cell n P hP_cells]
    have h1 := ENNReal.ofReal_le_ofReal h2
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν _), ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.coe_two, ← ENNReal.coe_mul] at h1
  have hle_meas : ν ≤ (2 * c₀ : ℝ≥0) • (μ.map h) := measure_le_of_wordCylinder_le hcyl_le
  obtain ⟨hac, hrn⟩ := rnDeriv_le_const_of_le_smul hle_meas
  exact ⟨h, hle_meas, hac, hrn⟩

/-- **Homeomorphic Radon–Nikodym Domination for General Finite Measures**: for any atomless finite
Borel measures $\mu, \nu$ on `ℕ → Bool` with `μ.IsOpenPosMeasure`, there exist a positive constant
$c > 0$ and a self-homeomorphism $h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t
(\mathbb{N} \to \mathrm{Bool})$ such that $\nu \le c \cdot (h_* \mu)$, $\nu \ll h_* \mu$, and
$\frac{\mathrm{d}\nu}{\mathrm{d}(h_* \mu)} \le c$ $(h_* \mu)$-almost everywhere. -/
theorem exists_homeomorph_rnDeriv_le_const
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure] :
    ∃ (c : ℝ≥0) (h : (ℕ → Bool) ≃ₜ (ℕ → Bool)),
      0 < c ∧
      ν ≤ c • (μ.map h) ∧
      ν ≪ μ.map h ∧
      ν.rnDeriv (μ.map h) ≤ᵐ[μ.map h] fun _ ↦ (c : ℝ≥0∞) := by
  have hμ_rpos : 0 < (μ univ).toNNReal :=
    ENNReal.toNNReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top μ univ)
  let c₀ : ℝ≥0 := max 1 ((ν univ).toNNReal / (μ univ).toNNReal)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have huniv : ν univ ≤ c₀ • μ univ := by
    have h1 : (ν univ).toNNReal ≤ c₀ * (μ univ).toNNReal :=
      (div_le_iff₀ hμ_rpos).mp (le_max_right _ _)
    rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_toNNReal (measure_ne_top ν univ),
      ← ENNReal.coe_toNNReal (measure_ne_top μ univ), ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr h1
  obtain ⟨h, hle, hac, hrn⟩ := exists_homeomorph_le_two_mul_smul_map μ ν hc₀_pos huniv
  exact ⟨2 * c₀, h, mul_pos zero_lt_two hc₀_pos, hle, hac, hrn⟩

/-- **Homeomorphic Radon–Nikodym Domination for Probability Measures**: for any atomless Borel
probability measures $\mu, \nu$ on `ℕ → Bool` with `μ.IsOpenPosMeasure`, there exists a
self-homeomorphism $h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$
such that $\nu \le (2 : \mathbb{R}_{\ge 0}) \cdot (h_* \mu)$, $\nu \ll h_* \mu$, and
$\frac{\mathrm{d}\nu}{\mathrm{d}(h_* \mu)} \le 2$ $(h_* \mu)$-almost everywhere. -/
theorem exists_homeomorph_rnDeriv_le_two
    (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure] :
    ∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool),
      ν ≤ (2 : ℝ≥0) • (μ.map h) ∧
      ν ≪ μ.map h ∧
      ν.rnDeriv (μ.map h) ≤ᵐ[μ.map h] fun _ ↦ (2 : ℝ≥0∞) := by
  obtain ⟨h, hle, hac, hrn⟩ :=
    exists_homeomorph_le_two_mul_smul_map μ ν zero_lt_one (by simp : ν univ ≤ (1 : ℝ≥0) • μ univ)
  rw [mul_one] at hle hrn
  exact ⟨h, hle, hac, by simpa using hrn⟩

/-- **Everywhere-Bounded Borel Radon–Nikodym Density under Homeomorphic Pushforward**: for any
atomless finite Borel measures $\mu, \nu$ on `ℕ → Bool` with `μ.IsOpenPosMeasure`, there exist a
positive real constant $c > 0$, a self-homeomorphism
$h : (\mathbb{N} \to \mathrm{Bool}) \simeq_t (\mathbb{N} \to \mathrm{Bool})$, and a Borel measurable
density $f : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ such that $\nu \ll h_* \mu$,
$0 \le f(x) \le c$ for every $x$, $\nu = (h_* \mu).\mathrm{withDensity}(x \mapsto
\mathrm{ofReal}(f(x)))$, $\nu(E).\mathrm{toReal} = \int_E f\,\mathrm{d}(h_* \mu)$ for every
measurable set $E$, and $f$ agrees $(h_* \mu)$-almost everywhere with the real-valued
Radon–Nikodym derivative of $\nu$ with respect to $h_* \mu$. -/
theorem exists_homeomorph_bounded_borel_density
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] [μ.IsOpenPosMeasure] :
    ∃ (c : ℝ) (h : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (f : (ℕ → Bool) → ℝ),
      0 < c ∧
      Measurable f ∧
      ν ≪ μ.map h ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ c) ∧
      ν = (μ.map h).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      (∀ E : Set (ℕ → Bool), MeasurableSet E → (ν E).toReal = ∫ x in E, f x ∂(μ.map h)) ∧
      (f =ᵐ[μ.map h] fun x ↦ (ν.rnDeriv (μ.map h) x).toReal) := by
  obtain ⟨c₀, h, hc₀_pos, _, hac, hrn⟩ := exists_homeomorph_rnDeriv_le_const μ ν
  have : IsFiniteMeasure (μ.map h) := Measure.isFiniteMeasure_map μ h
  let c : ℝ := (c₀ : ℝ)
  have hc_pos : 0 < c := NNReal.coe_pos.mpr hc₀_pos
  let f : (ℕ → Bool) → ℝ := fun x ↦ min (ν.rnDeriv (μ.map h) x).toReal c
  have hf_meas : Measurable f :=
    (ν.measurable_rnDeriv (μ.map h)).ennreal_toReal.min measurable_const
  have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ c := fun x ↦
    ⟨le_min ENNReal.toReal_nonneg hc_pos.le, min_le_right _ _⟩
  have hf_ae_real : f =ᵐ[μ.map h] fun x ↦ (ν.rnDeriv (μ.map h) x).toReal := by
    filter_upwards [hrn] with x hx
    exact min_eq_left (by simpa [c] using ENNReal.toReal_mono ENNReal.coe_ne_top hx)
  have hf_ae_enn : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ.map h] ν.rnDeriv (μ.map h) := by
    filter_upwards [hrn, hf_ae_real] with x hx hfx
    rw [hfx, ENNReal.ofReal_toReal (lt_of_le_of_lt hx ENNReal.coe_lt_top).ne]
  have hwith : ν = (μ.map h).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [withDensity_congr_ae hf_ae_enn, Measure.withDensity_rnDeriv_eq _ _ hac]
  refine ⟨c, h, f, hc_pos, hf_meas, hac, hf_bounds, hwith, fun E hE ↦ ?_, hf_ae_real⟩
  rw [setIntegral_congr_ae hE (hf_ae_real.mono fun _ hx _ ↦ hx),
    Measure.setIntegral_toReal_rnDeriv hac E, Measure.real]

end HomeomorphicDomination

end MeasureTheory
