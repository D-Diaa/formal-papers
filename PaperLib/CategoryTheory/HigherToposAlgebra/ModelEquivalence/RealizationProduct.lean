module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationTopology
public import TauCeti.Topology.Category.TopCat.MappingSpace

/-!
# Geometric Realization Preserves Products with Finite Simplicial Sets

This module proves that the canonical comparison morphism
`SSet.toTopProdComparison K F : |K ⊗ F| ⟶ |K| ⊗ |F|` in `TopCat.{u}` is an isomorphism for every
finite simplicial set `K` and every simplicial set `F` (`SSet.isIso_toTopProdComparison_of_finite`,
yielding `SSet.toTopProdIsoOfFinite`).

The proof first treats `K = Δ[p]`, `F = Δ[q]` via the comonotone coupling of barycentric
distributions on `Fin (p + 1) × Fin (q + 1)` together with
`SSet.prodStdSimplex.toTopObjMk_eq_of_map_eq` and compactness of `|Δ[p] ⊗ Δ[q]|`. Since `|K|` is
compact Hausdorff hence locally compact, `tensorLeft |K|` preserves all colimits in `TopCat.{u}`
(`TopCat.closed`), so `|K ⊗ -| ⟶ |K| ⊗ |-|` extends from representables `Δ[q]` to all `F`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Convexity
  Simplicial Topology

namespace SSet

/-- The canonical comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` in `TopCat`. -/
noncomputable def toTopProdComparison (X Y : SSet.{u}) : |X ⊗ Y| ⟶ |X| ⊗ |Y| :=
  CartesianMonoidalCategory.lift (toTop.map (fst X Y)) (toTop.map (snd X Y))

@[simp]
lemma toTopProdComparison_fst (X Y : SSet.{u}) :
    toTopProdComparison X Y ≫ fst |X| |Y| = toTop.map (fst X Y) :=
  CartesianMonoidalCategory.lift_fst _ _

@[simp]
lemma toTopProdComparison_snd (X Y : SSet.{u}) :
    toTopProdComparison X Y ≫ snd |X| |Y| = toTop.map (snd X Y) :=
  CartesianMonoidalCategory.lift_snd _ _

lemma toTopProdComparison_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    toTop.map (f ⊗ₘ g) ≫ toTopProdComparison X' Y' =
      toTopProdComparison X Y ≫ (toTop.map f ⊗ₘ toTop.map g) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [toTopProdComparison, ← Functor.map_comp]

/-- Cumulative distribution function `S_k = ∑_{a < k} s_a` for `s ∈ Δᵖ`. -/
private noncomputable def cdfWeight {p : ℕ} (s : StdSimplex ℝ (Fin (p + 1))) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (p + 1) ↦ a.1 < k), s.weights a

private lemma cdfWeight_zero {p : ℕ} (s : StdSimplex ℝ (Fin (p + 1))) : cdfWeight s 0 = 0 := by
  simp [cdfWeight]

private lemma cdfWeight_last {p : ℕ} (s : StdSimplex ℝ (Fin (p + 1))) :
    cdfWeight s (p + 1) = 1 := by
  have h : Finset.univ.filter (fun a : Fin (p + 1) ↦ a.1 < p + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ ↦ a.isLt
  rw [cdfWeight, h, s.total_of_fintype]

private lemma cdfWeight_succ {p : ℕ} (s : StdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) :
    cdfWeight s (i.1 + 1) = cdfWeight s i.1 + s.weights i := by
  classical
  have hfilt : Finset.univ.filter (fun a : Fin (p + 1) ↦ a.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun a : Fin (p + 1) ↦ a.1 < i.1)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cdfWeight, hfilt, Finset.sum_insert (by simp), add_comm, cdfWeight]

private lemma cdfWeight_mono {p : ℕ} (s : StdSimplex ℝ (Fin (p + 1))) :
    Monotone (cdfWeight s) := fun m n hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega) (fun a _ _ ↦ s.weights_nonneg a)

/-- Comonotone coupling weight on `Fin (p + 1) × Fin (q + 1)` with marginals `s` and `t`. -/
private noncomputable def comonotoneWeight {p q : ℕ} (s : StdSimplex ℝ (Fin (p + 1)))
    (t : StdSimplex ℝ (Fin (q + 1))) (ij : Fin (p + 1) × Fin (q + 1)) : ℝ :=
  min (cdfWeight s (ij.1.1 + 1)) (cdfWeight t (ij.2.1 + 1)) -
    min (cdfWeight s ij.1.1) (cdfWeight t (ij.2.1 + 1)) -
    min (cdfWeight s (ij.1.1 + 1)) (cdfWeight t ij.2.1) +
    min (cdfWeight s ij.1.1) (cdfWeight t ij.2.1)

private lemma rect_min_eq_max_zero {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    min b d - min a d - min b c + min a c = max 0 (min b d - max a c) := by
  rcases le_total b d with hbd | hdb <;> rcases le_total a c with hac | hca
  · rw [min_eq_left hbd, max_eq_right hac, min_eq_left (hab.trans hbd)]
    rcases le_total b c with hbc | hcb
    · rw [min_eq_left hbc, min_eq_left hac, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hcb, min_eq_left hac, max_eq_right (by linarith)]; ring
  · rw [min_eq_left hbd, max_eq_left hca, min_eq_left (hab.trans hbd),
      min_eq_right (hca.trans hab), min_eq_right hca, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right hdb, max_eq_right hac, min_eq_left (hac.trans hcd),
      min_eq_right (hcd.trans hdb), min_eq_left hac, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right hdb, max_eq_left hca, min_eq_right (hcd.trans hdb)]
    rcases le_total a d with had | hda
    · rw [min_eq_left had, min_eq_right hca, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hda, min_eq_right hca, max_eq_left (by linarith)]; ring

private lemma comonotoneWeight_eq_max {p q : ℕ} (s : StdSimplex ℝ (Fin (p + 1)))
    (t : StdSimplex ℝ (Fin (q + 1))) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    comonotoneWeight s t (i, j) =
      max 0 (min (cdfWeight s (i.1 + 1)) (cdfWeight t (j.1 + 1)) -
        max (cdfWeight s i.1) (cdfWeight t j.1)) :=
  rect_min_eq_max_zero (cdfWeight_mono s (Nat.le_succ _)) (cdfWeight_mono t (Nat.le_succ _))

private lemma comonotoneWeight_nonneg {p q : ℕ} (s : StdSimplex ℝ (Fin (p + 1)))
    (t : StdSimplex ℝ (Fin (q + 1))) (ij : Fin (p + 1) × Fin (q + 1)) :
    0 ≤ comonotoneWeight s t ij := by
  rw [comonotoneWeight_eq_max]
  exact le_max_left _ _

private lemma sum_comonotoneWeight_snd {p q : ℕ} (s : StdSimplex ℝ (Fin (p + 1)))
    (t : StdSimplex ℝ (Fin (q + 1))) (i : Fin (p + 1)) :
    ∑ j : Fin (q + 1), comonotoneWeight s t (i, j) = s.weights i := by
  have htel : ∀ k : ℕ, k ≤ q + 1 →
      ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ j.1 < k), comonotoneWeight s t (i, j) =
        min (cdfWeight s (i.1 + 1)) (cdfWeight t k) - min (cdfWeight s i.1) (cdfWeight t k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 (m : ℕ) : 0 ≤ cdfWeight s m := by
        rw [← cdfWeight_zero s]; exact cdfWeight_mono s (Nat.zero_le m)
      simp [cdfWeight_zero, min_eq_right (h0 _)]
    | succ k ih =>
      intro hk
      let j₀ : Fin (q + 1) := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun j : Fin (q + 1) ↦ j.1 < k + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin (q + 1) ↦ j.1 < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [j₀]), ih (Nat.le_of_succ_le hk)]
      unfold comonotoneWeight
      dsimp [j₀]
      ring
  have hall : Finset.univ.filter (fun j : Fin (q + 1) ↦ j.1 < q + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.isLt
  rw [← hall, htel (q + 1) le_rfl, cdfWeight_last,
    min_eq_left (by rw [← cdfWeight_last s]; exact cdfWeight_mono s (Nat.succ_le_of_lt i.isLt)),
    min_eq_left (by rw [← cdfWeight_last s]; exact cdfWeight_mono s i.isLt.le),
    cdfWeight_succ, add_sub_cancel_left]

private lemma sum_comonotoneWeight_fst {p q : ℕ} (s : StdSimplex ℝ (Fin (p + 1)))
    (t : StdSimplex ℝ (Fin (q + 1))) (j : Fin (q + 1)) :
    ∑ i : Fin (p + 1), comonotoneWeight s t (i, j) = t.weights j := by
  have htel : ∀ k : ℕ, k ≤ p + 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i.1 < k), comonotoneWeight s t (i, j) =
        min (cdfWeight s k) (cdfWeight t (j.1 + 1)) - min (cdfWeight s k) (cdfWeight t j.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 (m : ℕ) : 0 ≤ cdfWeight t m := by
        rw [← cdfWeight_zero t]; exact cdfWeight_mono t (Nat.zero_le m)
      simp [cdfWeight_zero, min_eq_left (h0 _)]
    | succ k ih =>
      intro hk
      let i₀ : Fin (p + 1) := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin (p + 1) ↦ i.1 < k + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin (p + 1) ↦ i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [i₀]), ih (Nat.le_of_succ_le hk)]
      unfold comonotoneWeight
      dsimp [i₀]
      ring
  have hall : Finset.univ.filter (fun i : Fin (p + 1) ↦ i.1 < p + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  rw [← hall, htel (p + 1) le_rfl, cdfWeight_last,
    min_eq_right (by rw [← cdfWeight_last t]; exact cdfWeight_mono t (Nat.succ_le_of_lt j.isLt)),
    min_eq_right (by rw [← cdfWeight_last t]; exact cdfWeight_mono t j.isLt.le),
    cdfWeight_succ, add_sub_cancel_left]

private lemma mapDomain_eq_zero_of_notMem_range {α β : Type*} {f : α → β}
    (v : α →₀ ℝ) {b : β} (hb : b ∉ Set.range f) :
    Finsupp.mapDomain f v b = 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  dsimp only
  rw [Finsupp.single_apply]
  exact ite_eq_right_iff.2 fun h ↦ absurd ⟨a, h⟩ hb

private lemma mapDomain_fst_apply {α β : Type*} [Finite α] [Fintype β]
    (v : (α × β) →₀ ℝ) (i : α) :
    Finsupp.mapDomain Prod.fst v i = ∑ j : β, v (i, j) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.single_apply]
  rw [Fintype.sum_prod_type]
  trans ∑ a : α, if a = i then ∑ j : β, v (a, j) else 0
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · simp

private lemma mapDomain_snd_apply {α β : Type*} [Fintype α] [Finite β]
    (v : (α × β) →₀ ℝ) (j : β) :
    Finsupp.mapDomain Prod.snd v j = ∑ i : α, v (i, j) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.single_apply]
  rw [Fintype.sum_prod_type_right]
  trans ∑ b : β, if b = j then ∑ i : α, v (i, b) else 0
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  · simp

/-- Any probability distribution on `Fin (p + 1) × Fin (q + 1)` supported on a chain with marginals
`s` and `t` equals the comonotone coupling. -/
private lemma chain_distribution_eq_comonotone {p q n : ℕ}
    (x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    let μ := StdSimplex.map (prodStdSimplex.objEquiv x) w
    let s := StdSimplex.map (Prod.fst ∘ prodStdSimplex.objEquiv x) w
    let t := StdSimplex.map (Prod.snd ∘ prodStdSimplex.objEquiv x) w
    ∀ ij : Fin (p + 1) × Fin (q + 1), μ.weights ij = comonotoneWeight s t ij := by
  classical
  intro μ s t
  let f := prodStdSimplex.objEquiv x
  have hμ_supp : ∀ ij, μ.weights ij ≠ 0 → ij ∈ Set.range f := by
    intro ij hij
    by_contra hnot
    exact hij (by
      rw [StdSimplex.weights_map]
      exact mapDomain_eq_zero_of_notMem_range w.weights hnot)
  have hrect (a : ℕ) (b : ℕ) :
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1.1 < a ∧ ij.2.1 < b),
        μ.weights ij = min (cdfWeight s a) (cdfWeight t b) := by
    have hs_eq : cdfWeight s a =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1.1 < a),
          μ.weights ij := by
      unfold cdfWeight
      have hsm : s = StdSimplex.map Prod.fst μ := by
        dsimp [s, μ]; rw [StdSimplex.map_map]; rfl
      rw [hsm]
      simp_rw [StdSimplex.weights_map, mapDomain_fst_apply]
      rw [← Finset.sum_product']
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ⟨i, j⟩
      simp
    have ht_eq : cdfWeight t b =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.2.1 < b),
          μ.weights ij := by
      unfold cdfWeight
      have htm : t = StdSimplex.map Prod.snd μ := by
        dsimp [t, μ]; rw [StdSimplex.map_map]; rfl
      rw [htm]
      simp_rw [StdSimplex.weights_map, mapDomain_snd_apply]
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun r ↦ (r.2, r.1))
        (fun ⟨j, i⟩ h ↦ by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact h.1)
        (fun ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h ↦ by cases h; rfl)
        (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa using h, rfl⟩)
        (fun _ _ ↦ rfl)
    have htrich : (∀ ij, μ.weights ij ≠ 0 → ij.1.1 < a → ij.2.1 < b) ∨
        (∀ ij, μ.weights ij ≠ 0 → ij.2.1 < b → ij.1.1 < a) := by
      by_contra h
      push Not at h
      obtain ⟨⟨ij₁, hμ₁, ha₁, hb₁⟩, ⟨ij₂, hμ₂, hb₂, ha₂⟩⟩ := h
      obtain ⟨k₁, hk₁⟩ := hμ_supp ij₁ hμ₁
      obtain ⟨k₂, hk₂⟩ := hμ_supp ij₂ hμ₂
      rcases le_total k₁ k₂ with hle | hle
      · have hmon := f.monotone hle
        rw [hk₁, hk₂] at hmon
        have : ij₁.2.1 ≤ ij₂.2.1 := hmon.2
        omega
      · have hmon := f.monotone hle
        rw [hk₁, hk₂] at hmon
        have : ij₂.1.1 ≤ ij₁.1.1 := hmon.1
        omega
    have hle_s : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < a ∧ ij.2.1 < b), μ.weights ij ≤ cdfWeight s a := by
      rw [hs_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.1)
        (fun ij _ _ ↦ μ.weights_nonneg ij)
    have hle_t : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < a ∧ ij.2.1 < b), μ.weights ij ≤ cdfWeight t b := by
      rw [ht_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.2)
        (fun ij _ _ ↦ μ.weights_nonneg ij)
    rcases htrich with hleft | hright
    · have heq : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
          ij.1.1 < a ∧ ij.2.1 < b), μ.weights ij = cdfWeight s a := by
        rw [hs_eq]
        refine Finset.sum_subset (fun ij hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.1) ?_
        intro ij hij hnot
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hij).2, hleft ij hne (Finset.mem_filter.1 hij).2⟩)
      rw [heq, min_eq_left (heq ▸ hle_t)]
    · have heq : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
          ij.1.1 < a ∧ ij.2.1 < b), μ.weights ij = cdfWeight t b := by
        rw [ht_eq]
        refine Finset.sum_subset (fun ij hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.2) ?_
        intro ij hij hnot
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hright ij hne (Finset.mem_filter.1 hij).2, (Finset.mem_filter.1 hij).2⟩)
      rw [heq, min_eq_right (heq ▸ hle_s)]
  intro ⟨i, j⟩
  unfold comonotoneWeight
  rw [← hrect (i.1 + 1) (j.1 + 1), ← hrect i.1 (j.1 + 1), ← hrect (i.1 + 1) j.1, ← hrect i.1 j.1]
  have h1 : Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < i.1 + 1 ∧ ij.2.1 < j.1 + 1) =
      Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < i.1 ∧ ij.2.1 < j.1 + 1) ∪
      Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 = i.1 ∧ ij.2.1 < j.1 + 1) := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h2 : Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < i.1 + 1 ∧ ij.2.1 < j.1) =
      Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 < i.1 ∧ ij.2.1 < j.1) ∪
      Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 = i.1 ∧ ij.2.1 < j.1) := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h3 : Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 = i.1 ∧ ij.2.1 < j.1 + 1) =
      insert (i, j) (Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ij.1.1 = i.1 ∧ ij.2.1 < j.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  rw [h1, Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ by omega),
    h2, Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ by omega),
    h3, Finset.sum_insert (by simp)]
  ring

/-- The comparison map `|Δ[p] ⊗ Δ[q]| ⟶ |Δ[p]| ⊗ |Δ[q]|` is an isomorphism in `TopCat`. -/
theorem isIso_toTopProdComparison_stdSimplex (p q : ℕ) :
    IsIso (toTopProdComparison (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) := by
  classical
  have : SSet.Finite (Δ[p] ⊗ Δ[q] : SSet.{u}) := by
    refine finite_of_hasDimensionLT _ (p + q + 1) fun d _ ↦ ?_
    have : Finite (Fin (d + 1) →o Fin (p + 1) × Fin (q + 1)) :=
      Finite.of_injective (fun f : Fin (d + 1) →o Fin (p + 1) × Fin (q + 1) ↦ (f : _ → _))
        DFunLike.coe_injective
    have : Finite ((Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋d⦌) :=
      Finite.of_equiv (Fin (d + 1) →o Fin (p + 1) × Fin (q + 1)) prodStdSimplex.objEquiv.symm
    exact Subtype.finite
  have : CompactSpace |(Δ[p] ⊗ Δ[q] : SSet.{u})| := compactSpace_toTop_obj_of_finite _
  have hbij : Function.Bijective (toTopProdComparison (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) := by
    constructor
    · intro a b hab
      obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk_eq a
      obtain ⟨n', x', w', rfl⟩ := exists_toTopObjMk_eq b
      have hfst : ⦋p⦌.toTopHomeo (toTop.map (fst Δ[p] Δ[q]) (toTopObjMk x w)) =
          ⦋p⦌.toTopHomeo (toTop.map (fst Δ[p] Δ[q]) (toTopObjMk x' w')) := by
        have h1 := toTopProdComparison_fst (Δ[p] : SSet.{u}) Δ[q]
        have heq := congrArg (fst |(Δ[p] : SSet.{u})| |(Δ[q] : SSet.{u})|) hab
        have h1a := ConcreteCategory.congr_hom h1 (toTopObjMk x w)
        have h1b := ConcreteCategory.congr_hom h1 (toTopObjMk x' w')
        exact congrArg ⦋p⦌.toTopHomeo (h1a.symm.trans (heq.trans h1b))
      have hsnd : ⦋q⦌.toTopHomeo (toTop.map (snd Δ[p] Δ[q]) (toTopObjMk x w)) =
          ⦋q⦌.toTopHomeo (toTop.map (snd Δ[p] Δ[q]) (toTopObjMk x' w')) := by
        have h2 := toTopProdComparison_snd (Δ[p] : SSet.{u}) Δ[q]
        have heq := congrArg (snd |(Δ[p] : SSet.{u})| |(Δ[q] : SSet.{u})|) hab
        have h2a := ConcreteCategory.congr_hom h2 (toTopObjMk x w)
        have h2b := ConcreteCategory.congr_hom h2 (toTopObjMk x' w')
        exact congrArg ⦋q⦌.toTopHomeo (h2a.symm.trans (heq.trans h2b))
      have hs : StdSimplex.map (Prod.fst ∘ prodStdSimplex.objEquiv x) w =
          StdSimplex.map (Prod.fst ∘ prodStdSimplex.objEquiv x') w' := by
        rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
          toTopHomeo_toTopObjMk_stdSimplex] at hfst
        exact hfst
      have ht : StdSimplex.map (Prod.snd ∘ prodStdSimplex.objEquiv x) w =
          StdSimplex.map (Prod.snd ∘ prodStdSimplex.objEquiv x') w' := by
        rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
          toTopHomeo_toTopObjMk_stdSimplex] at hsnd
        exact hsnd
      apply prodStdSimplex.toTopObjMk_eq_of_map_eq
      apply StdSimplex.ext
      ext ij
      rw [chain_distribution_eq_comonotone x w ij, chain_distribution_eq_comonotone x' w' ij,
        hs, ht]
    · rintro ⟨u, v⟩
      let s := ⦋p⦌.toTopHomeo u
      let t := ⦋q⦌.toTopHomeo v
      let supp : Finset (Fin (p + 1) × Fin (q + 1)) :=
        Finset.univ.filter fun ij ↦ comonotoneWeight s t ij ≠ 0
      have hsupp_ne : supp.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsum : ∑ i : Fin (p + 1), ∑ j : Fin (q + 1), comonotoneWeight s t (i, j) = 1 := by
          simp_rw [sum_comonotoneWeight_snd]
          exact s.total_of_fintype
        have hzero : ∑ i : Fin (p + 1), ∑ j : Fin (q + 1), comonotoneWeight s t (i, j) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_contra hne
          have hmem : (i, j) ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
          rw [h] at hmem
          exact Finset.notMem_empty _ hmem
        linarith
      have hchain : ∀ a ∈ supp, ∀ b ∈ supp, a ≤ b ∨ b ≤ a := by
        intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂
        have hpos₁ : 0 < comonotoneWeight s t (i₁, j₁) :=
          (comonotoneWeight_nonneg s t _).lt_of_ne' (Finset.mem_filter.1 h₁).2
        have hpos₂ : 0 < comonotoneWeight s t (i₂, j₂) :=
          (comonotoneWeight_nonneg s t _).lt_of_ne' (Finset.mem_filter.1 h₂).2
        rw [comonotoneWeight_eq_max, lt_max_iff] at hpos₁ hpos₂
        have h₁' := hpos₁.resolve_left (lt_irrefl _)
        have h₂' := hpos₂.resolve_left (lt_irrefl _)
        rw [sub_pos, max_lt_iff, lt_min_iff, lt_min_iff] at h₁' h₂'
        by_contra hnot
        push Not at hnot
        rcases lt_or_ge i₁ i₂ with hi | hi
        · have hj : j₂ < j₁ := by
            by_contra hle; exact hnot.1 ⟨hi.le, le_of_not_gt hle⟩
          have hsle : cdfWeight s (i₁.1 + 1) ≤ cdfWeight s i₂.1 :=
            cdfWeight_mono s (Nat.succ_le_of_lt hi)
          have htle : cdfWeight t (j₂.1 + 1) ≤ cdfWeight t j₁.1 :=
            cdfWeight_mono t (Nat.succ_le_of_lt hj)
          linarith [h₁'.2.1, h₂'.1.2]
        · have hj : j₁ < j₂ := by
            by_contra hle; exact hnot.2 ⟨hi, le_of_not_gt hle⟩
          have hsle : cdfWeight s (i₂.1 + 1) ≤ cdfWeight s i₁.1 :=
            cdfWeight_mono s (Nat.succ_le_of_lt (hi.lt_of_ne fun heq ↦
              hnot.1 ⟨heq.symm.le, hj.le⟩))
          have htle : cdfWeight t (j₁.1 + 1) ≤ cdfWeight t j₂.1 :=
            cdfWeight_mono t (Nat.succ_le_of_lt hj)
          linarith [h₂'.2.1, h₁'.1.2]
      let suppLex : Finset (Lex (Fin (p + 1) × Fin (q + 1))) := supp.image toLex
      have hcard_pos : 0 < suppLex.card := Finset.card_pos.2 (hsupp_ne.image toLex)
      let r := suppLex.card - 1
      have hr : suppLex.card = r + 1 := (Nat.sub_add_cancel hcard_pos).symm
      let emb : Fin (r + 1) ↪o Lex (Fin (p + 1) × Fin (q + 1)) :=
        (Fin.castOrderIso hr.symm).toOrderEmbedding.trans (suppLex.orderEmbOfFin rfl)
      have hemb_mem (k : Fin (r + 1)) : ofLex (emb k) ∈ supp := by
        have hm : emb k ∈ suppLex := Finset.orderEmbOfFin_mem suppLex rfl _
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hm
        simpa [← hae] using ha
      have hemb_mono : Monotone (fun k ↦ ofLex (emb k)) := by
        intro k₁ k₂ hk
        have hlex : emb k₁ ≤ emb k₂ := emb.monotone hk
        rcases hchain _ (hemb_mem k₁) _ (hemb_mem k₂) with hle | hle
        · exact hle
        · have hlex' : emb k₂ ≤ emb k₁ := Prod.Lex.toLex_mono hle
          exact le_of_eq (congrArg ofLex (le_antisymm hlex hlex'))
      let x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌ :=
        prodStdSimplex.objEquiv.symm ⟨fun k ↦ ofLex (emb k), hemb_mono⟩
      let w : StdSimplex ℝ (Fin (r + 1)) :=
        { weights := Finsupp.equivFunOnFinite.symm fun k ↦ comonotoneWeight s t (ofLex (emb k))
          nonneg k := comonotoneWeight_nonneg s t _
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
            have hsum_emb : ∑ k : Fin (r + 1), comonotoneWeight s t (ofLex (emb k)) =
                ∑ a ∈ supp, comonotoneWeight s t a := by
              refine Finset.sum_nbij (fun k ↦ ofLex (emb k)) (fun k _ ↦ hemb_mem k)
                (fun k₁ _ k₂ _ h ↦ emb.injective (ofLex.injective h)) (fun a ha ↦ ?_)
                (fun _ _ ↦ rfl)
              have hmem : toLex a ∈ suppLex := Finset.mem_image_of_mem toLex ha
              have hrange : Set.range (suppLex.orderEmbOfFin rfl) = (suppLex : Set _) :=
                Finset.range_orderEmbOfFin suppLex rfl
              obtain ⟨k, hk⟩ := hrange.symm.subset hmem
              exact ⟨(Fin.castOrderIso hr.symm).symm k, Finset.mem_univ _, by
                simp [emb, hk]⟩
            rw [hsum_emb]
            have hsum_all : ∑ a ∈ supp, comonotoneWeight s t a =
                ∑ a : Fin (p + 1) × Fin (q + 1), comonotoneWeight s t a := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot ↦ ?_
              by_contra hne
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
            rw [hsum_all, Fintype.sum_prod_type]
            simp_rw [sum_comonotoneWeight_snd]
            exact s.total_of_fintype }
      have hmap_w : StdSimplex.map (prodStdSimplex.objEquiv x) w =
          ⟨Finsupp.equivFunOnFinite.symm (comonotoneWeight s t),
            comonotoneWeight_nonneg s t, by
              rw [Finsupp.sum_fintype _ _ (by simp)]
              simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_prod_type]
              simp_rw [sum_comonotoneWeight_snd]
              exact s.total_of_fintype⟩ := by
        apply StdSimplex.ext
        ext a
        rw [StdSimplex.weights_map, Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases ha : a ∈ supp
        · have hmem : toLex a ∈ suppLex := Finset.mem_image_of_mem toLex ha
          have hrange : Set.range (suppLex.orderEmbOfFin rfl) = (suppLex : Set _) :=
            Finset.range_orderEmbOfFin suppLex rfl
          obtain ⟨k₀, hk₀⟩ := hrange.symm.subset hmem
          let k : Fin (r + 1) := (Fin.castOrderIso hr.symm).symm k₀
          have hk : prodStdSimplex.objEquiv x k = a := by simp [x, emb, k, hk₀]
          have hinj : Function.Injective (prodStdSimplex.objEquiv x) := fun a₁ a₂ h ↦
            emb.injective (ofLex.injective (by simpa [x] using h))
          rw [← hk]
          have hmd : Finsupp.mapDomain (prodStdSimplex.objEquiv x) w.weights
              (prodStdSimplex.objEquiv x k) = w.weights k := by
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk
              rw [Finsupp.single_apply]
              exact ite_eq_right_iff.2 fun h ↦ absurd (hinj h) hbk
            · intro hk'; exact absurd (Finset.mem_univ k) hk'
          rw [hmd]
          change comonotoneWeight s t (ofLex (emb k)) =
            comonotoneWeight s t (prodStdSimplex.objEquiv x k)
          simp [x]
        · have hzero : comonotoneWeight s t a = 0 := by
            by_contra hne; exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          rw [hzero]
          refine mapDomain_eq_zero_of_notMem_range w.weights ?_
          rintro ⟨k, hk⟩
          have hka : ofLex (emb k) = a := by simpa [x] using hk
          exact ha (hka ▸ hemb_mem k)
      refine ⟨toTopObjMk x w, ?_⟩
      apply Prod.ext
      · apply ⦋p⦌.toTopHomeo.injective
        change ⦋p⦌.toTopHomeo ((toTopProdComparison Δ[p] Δ[q] ≫ fst _ _) (toTopObjMk x w)) = s
        rw [toTopProdComparison_fst, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex]
        have hcomp : StdSimplex.map (stdSimplex.objEquiv ((fst Δ[p] Δ[q]).app _ x)) w =
            StdSimplex.map Prod.fst (StdSimplex.map (prodStdSimplex.objEquiv x) w) := by
          rw [StdSimplex.map_map]; rfl
        rw [hcomp, hmap_w]
        apply StdSimplex.ext
        ext i
        rw [StdSimplex.weights_map, mapDomain_fst_apply]
        exact sum_comonotoneWeight_snd s t i
      · apply ⦋q⦌.toTopHomeo.injective
        change ⦋q⦌.toTopHomeo ((toTopProdComparison Δ[p] Δ[q] ≫ snd _ _) (toTopObjMk x w)) = t
        rw [toTopProdComparison_snd, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex]
        have hcomp : StdSimplex.map (stdSimplex.objEquiv ((snd Δ[p] Δ[q]).app _ x)) w =
            StdSimplex.map Prod.snd (StdSimplex.map (prodStdSimplex.objEquiv x) w) := by
          rw [StdSimplex.map_map]; rfl
        rw [hcomp, hmap_w]
        apply StdSimplex.ext
        ext j
        rw [StdSimplex.weights_map, mapDomain_snd_apply]
        exact sum_comonotoneWeight_fst s t j
  let PTop : TopCat.{u} := toTop.obj (Δ[p] : SSet.{u}) ⊗ toTop.obj (Δ[q] : SSet.{u})
  have : T2Space PTop :=
    inferInstanceAs (T2Space (↑(toTop.obj (Δ[p] : SSet.{u})) × ↑(toTop.obj (Δ[q] : SSet.{u}))))
  let e : |(Δ[p] ⊗ Δ[q] : SSet.{u})| ≃ₜ PTop :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (toTopProdComparison (Δ[p] : SSet.{u}) Δ[q]).hom.continuous
  have heq : (TopCat.isoOfHomeo e).hom = toTopProdComparison (Δ[p] : SSet.{u}) Δ[q] := rfl
  rw [← heq]
  exact (TopCat.isoOfHomeo e).isIso_hom

/-- A natural transformation between colimit-preserving functors `SSet.{u} ⥤ TopCat.{u}` that is
an isomorphism on all standard simplices `Δ[n]` is an isomorphism on every simplicial set. -/
private lemma isIso_app_of_preservesColimits_of_stdSimplex
    {L₁ L₂ : SSet.{u} ⥤ TopCat.{u}} [PreservesColimits L₁] [PreservesColimits L₂]
    (α : L₁ ⟶ L₂) (hα : ∀ n : ℕ, IsIso (α.app Δ[n])) (F : SSet.{u}) :
    IsIso (α.app F) := by
  have : PreservesColimitsOfSize.{0, u} L₁ := preservesColimitsOfSize_shrink L₁
  have : PreservesColimitsOfSize.{0, u} L₂ := preservesColimitsOfSize_shrink L₂
  let cF : Cocone (CostructuredArrow.proj uliftYoneda.{u} F ⋙ uliftYoneda.{u}) :=
    { pt := F, ι := { app := fun X ↦ X.hom } }
  have hcF : IsColimit cF := denseAtUliftYoneda F
  have hc₁ : IsColimit (L₁.mapCocone cF) := isColimitOfPreserves L₁ hcF
  have hc₂ : IsColimit (L₂.mapCocone cF) := isColimitOfPreserves L₂ hcF
  have hα_obj : ∀ Δ : SimplexCategory, IsIso (α.app (uliftYoneda.{u}.obj Δ)) := fun Δ ↦ by
    cases Δ with | mk n => exact hα n
  let eD : ((CostructuredArrow.proj uliftYoneda.{u} F ⋙ uliftYoneda.{u}) ⋙ L₁) ≅
      ((CostructuredArrow.proj uliftYoneda.{u} F ⋙ uliftYoneda.{u}) ⋙ L₂) :=
    NatIso.ofComponents (fun j ↦ @asIso _ _ _ _ (α.app (uliftYoneda.{u}.obj j.left))
      (hα_obj j.left))
      (fun f ↦ α.naturality _)
  let iso : L₁.obj F ≅ L₂.obj F := IsColimit.coconePointsIsoOfNatIso hc₁ hc₂ eD
  have heq : iso.hom = α.app F := hc₁.hom_ext fun j ↦ by
    change (L₁.mapCocone cF).ι.app j ≫ iso.hom = (L₁.mapCocone cF).ι.app j ≫ α.app F
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact (α.naturality j.hom).symm
  rw [← heq]
  exact iso.isIso_hom

/-- For every `p : ℕ` and every `F : SSet.{u}`, `|Δ[p] ⊗ F| ⟶ |Δ[p]| ⊗ |F|` is an isomorphism. -/
theorem isIso_toTopProdComparison_stdSimplex_left (p : ℕ) (F : SSet.{u}) :
    IsIso (toTopProdComparison (Δ[p] : SSet.{u}) F) := by
  have : CompactSpace |(Δ[p] : SSet.{u})| := compactSpace_toTop_obj_of_finite Δ[p]
  have : LocallyCompactSpace |(Δ[p] : SSet.{u})| := inferInstance
  let α : (tensorLeft (Δ[p] : SSet.{u}) ⋙ toTop) ⟶ (toTop ⋙ tensorLeft |(Δ[p] : SSet.{u})|) :=
    { app := fun X ↦ toTopProdComparison Δ[p] X
      naturality := fun X Y f ↦ by
        dsimp
        simpa using toTopProdComparison_naturality (𝟙 (Δ[p] : SSet.{u})) f }
  exact isIso_app_of_preservesColimits_of_stdSimplex α
    (fun q ↦ isIso_toTopProdComparison_stdSimplex p q) F

/-- For every finite simplicial set `K` and every `F : SSet.{u}`, `|K ⊗ F| ⟶ |K| ⊗ |F|` is an
isomorphism in `TopCat`. -/
theorem isIso_toTopProdComparison_of_finite (K : SSet.{u}) [K.Finite] (F : SSet.{u}) :
    IsIso (toTopProdComparison K F) := by
  have : CompactSpace |K| := compactSpace_toTop_obj_of_finite K
  have : LocallyCompactSpace |K| := inferInstance
  let α : (tensorLeft K ⋙ toTop) ⟶ (toTop ⋙ tensorLeft |K|) :=
    { app := fun X ↦ toTopProdComparison K X
      naturality := fun X Y f ↦ by
        dsimp
        simpa using toTopProdComparison_naturality (𝟙 K) f }
  refine isIso_app_of_preservesColimits_of_stdSimplex α (fun q ↦ ?_) F
  have hcomm : toTop.map (β_ K (Δ[q] : SSet.{u})).hom ≫ toTopProdComparison Δ[q] K =
      toTopProdComparison K Δ[q] ≫ (β_ |K| |(Δ[q] : SSet.{u})|).hom := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [toTopProdComparison, ← Functor.map_comp]
  have : IsIso (toTopProdComparison (Δ[q] : SSet.{u}) K) :=
    isIso_toTopProdComparison_stdSimplex_left q K
  have hcomp : IsIso (toTopProdComparison K (Δ[q] : SSet.{u}) ≫ (β_ |K| |Δ[q]|).hom) := by
    rw [← hcomm]
    infer_instance
  exact IsIso.of_isIso_comp_right (toTopProdComparison K (Δ[q] : SSet.{u}))
    (β_ |K| |(Δ[q] : SSet.{u})|).hom

/-- The natural isomorphism `|K ⊗ F| ≅ |K| ⊗ |F|` in `TopCat` for any finite `K : SSet.{u}`. -/
noncomputable def toTopProdIsoOfFinite (K : SSet.{u}) [K.Finite] (F : SSet.{u}) :
    |K ⊗ F| ≅ |K| ⊗ |F| :=
  @asIso _ _ _ _ (toTopProdComparison K F) (isIso_toTopProdComparison_of_finite K F)

end SSet
