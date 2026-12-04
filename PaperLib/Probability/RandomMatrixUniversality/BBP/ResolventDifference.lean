module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceResolvent

/-!
# Multi-Index Resolvent Subset Differences and Derivative Bounds

Under standard Lean axioms, deterministic multi-index resolvent difference calculus on `Finset
(Fin p)`:

* **Discrete subset mixed difference** `subsetAltDiff f A S = ∑ B ⊆ A, (-1)^|B| * f (S ∪ B)`:
  satisfies exact Möbius reconstruction `∑ A ⊆ L, subsetAltDiff f A (L \ A) = f ∅`, the exact
  multi-index discrete Leibniz rule `subsetAltDiff (u * v) A S = ∑ B ⊆ A, Δ_B u(S) Δ_{A\B} v(S∪B)`,
  and the exact reciprocal recursion `subsetAltDiff (u⁻¹) A S`.
* **Multi-index resolvent derivative bounds**: on any event where `c₁ ≤ ‖G^{(T)}_{kk}‖` and
  `‖G^{(T)}_{ab}‖ ≤ Φ₀ ≤ 1` (`a ≠ b`) for all `T ⊆ A ∪ S`, strong induction on `|A|` proves
  `‖subsetAltDiff (G^{(·)}_{ab}) A S‖ ≤ (4 * max 1 c₁⁻¹) ^ (2 * |A|²) * Φ₀ ^ (|A| + 1)` and
  `‖subsetAltDiff ((G^{(·)}_{aa})⁻¹) A S‖ ≤`
  `(4 * max 1 c₁⁻¹) ^ (2 * |A|² + 2 * |A| + 1) * Φ₀ ^ (|A| + 1)`.

## Main declarations

* `Matrix.subsetAltDiff`, `Matrix.subsetAltDiff_def`, `Matrix.subsetAltDiff_empty`,
  `Matrix.subsetAltDiff_insert_outer`, `Matrix.subsetAltDiff_insert_inner`,
  `Matrix.subsetAltDiff_const`, `Matrix.subsetAltDiff_mul`, `Matrix.subsetAltDiff_inv`,
  `Matrix.sum_subsetAltDiff_sdiff_eq`, `Matrix.norm_subsetAltDiff_le_sum`.
* `Matrix.norm_subsetAltDiff_linearizedResolvent_le`,
  `Matrix.norm_subsetAltDiff_inv_linearizedResolvent_le`.
-/

public section
noncomputable section

open Complex Matrix
open scoped BigOperators ComplexConjugate

namespace Matrix

section SubsetAltDiff

variable {α : Type*} [DecidableEq α]

/-- Discrete mixed difference of a set-indexed complex function `f : Finset α → ℂ` over the
subset `A` based at `S`: `Δ_A f(S) = ∑ B ⊆ A, (-1)^|B| * f (S ∪ B)`. -/
def subsetAltDiff (f : Finset α → ℂ) (A S : Finset α) : ℂ :=
  ∑ B ∈ A.powerset, (-1 : ℂ) ^ B.card * f (S ∪ B)

/-- Definitional expansion of `Matrix.subsetAltDiff`. -/
theorem subsetAltDiff_def (f : Finset α → ℂ) (A S : Finset α) :
    subsetAltDiff f A S = ∑ B ∈ A.powerset, (-1 : ℂ) ^ B.card * f (S ∪ B) := (rfl)

/-- Base case: `Δ_∅ f(S) = f(S)`. -/
theorem subsetAltDiff_empty (f : Finset α → ℂ) (S : Finset α) :
    subsetAltDiff f ∅ S = f S := by
  simp [subsetAltDiff_def]

/-- Single-element insertion recursion (outer form): for `j ∉ A`,
`Δ_{insert j A} f(S) = Δ_A f(S) - Δ_A f(insert j S)`. -/
theorem subsetAltDiff_insert_outer (f : Finset α → ℂ) {j : α} {A : Finset α} (hj : j ∉ A)
    (S : Finset α) :
    subsetAltDiff f (insert j A) S = subsetAltDiff f A S - subsetAltDiff f A (insert j S) := by
  rw [subsetAltDiff_def, Finset.powerset_insert]
  have hdisj : Disjoint A.powerset (A.powerset.image (insert j)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB2
    exact hj (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self j C))
  rw [Finset.sum_union hdisj, subsetAltDiff_def, subsetAltDiff_def, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_image (fun C₁ h₁ C₂ h₂ hEq ↦ by
    have hj1 : j ∉ C₁ := fun h ↦ hj (Finset.mem_powerset.mp h₁ h)
    have hj2 : j ∉ C₂ := fun h ↦ hj (Finset.mem_powerset.mp h₂ h)
    simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using
      congrArg (fun T ↦ Finset.erase T j) hEq), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hjC : j ∉ C := fun h ↦ hj (Finset.mem_powerset.mp hC h)
  rw [Finset.card_insert_of_notMem hjC, pow_succ, Finset.union_insert, Finset.insert_union]
  ring

/-- Single-element insertion recursion (inner form): for `j ∉ A`,
`Δ_{insert j A} f(S) = Δ_A (fun T ↦ f T - f (insert j T)) S`. -/
theorem subsetAltDiff_insert_inner (f : Finset α → ℂ) {j : α} {A : Finset α} (hj : j ∉ A)
    (S : Finset α) :
    subsetAltDiff f (insert j A) S =
      subsetAltDiff (fun T ↦ f T - f (insert j T)) A S := by
  rw [subsetAltDiff_insert_outer f hj S, subsetAltDiff_def, subsetAltDiff_def, subsetAltDiff_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.insert_union]; ring

/-- `Δ_A` annihilates constants whenever `A` is nonempty. -/
theorem subsetAltDiff_const (c : ℂ) {A : Finset α} (hA : A.Nonempty) (S : Finset α) :
    subsetAltDiff (fun _ ↦ c) A S = 0 := by
  obtain ⟨j, hj⟩ := hA
  have h1 : A = insert j (A.erase j) := (Finset.insert_erase hj).symm
  rw [h1, subsetAltDiff_insert_outer _ (Finset.notMem_erase j A)]
  simp [subsetAltDiff_def]

/-- Exact multi-index discrete Leibniz rule:
`Δ_A (u * v)(S) = ∑ B ⊆ A, Δ_B u(S) * Δ_{A \ B} v(S ∪ B)`. -/
theorem subsetAltDiff_mul (u v : Finset α → ℂ) (A S : Finset α) :
    subsetAltDiff (fun T ↦ u T * v T) A S =
      ∑ B ∈ A.powerset, subsetAltDiff u B S * subsetAltDiff v (A \ B) (S ∪ B) := by
  induction A using Finset.induction generalizing u v S with
  | empty => simp [subsetAltDiff_def]
  | @insert j A hj ih =>
    have hstep (T : Finset α) :
        u T * v T - u (insert j T) * v (insert j T) =
          (u T - u (insert j T)) * v (insert j T) + u T * (v T - v (insert j T)) := by ring
    rw [subsetAltDiff_insert_inner _ hj S]
    have hsplit : subsetAltDiff (fun T ↦ u T * v T - u (insert j T) * v (insert j T)) A S =
        subsetAltDiff (fun T ↦ (u T - u (insert j T)) * v (insert j T)) A S +
        subsetAltDiff (fun T ↦ u T * (v T - v (insert j T))) A S := by
      simp only [subsetAltDiff_def, hstep, mul_add, Finset.sum_add_distrib]
    rw [hsplit, ih _ _ S, ih _ _ S, Finset.powerset_insert]
    have hdisj : Disjoint A.powerset (A.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]; intro B hB1 hB2
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB2
      exact hj (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self j C))
    rw [Finset.sum_union hdisj, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hjB : j ∉ B := fun h ↦ hj (Finset.mem_powerset.mp hB h)
      have hsdiff : insert j A \ B = insert j (A \ B) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxA, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxA, hxB⟩
        · rintro (rfl | ⟨hxA, hxB⟩)
          · exact ⟨Or.inl rfl, hjB⟩
          · exact ⟨Or.inr hxA, hxB⟩
      have hjAB : j ∉ A \ B := fun h ↦ hj (Finset.mem_sdiff.mp h).1
      rw [hsdiff, subsetAltDiff_insert_inner v hjAB (S ∪ B)]
    · rw [Finset.sum_image (fun C₁ h₁ C₂ h₂ hEq ↦ by
        have hj1 : j ∉ C₁ := fun h ↦ hj (Finset.mem_powerset.mp h₁ h)
        have hj2 : j ∉ C₂ := fun h ↦ hj (Finset.mem_powerset.mp h₂ h)
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using
          congrArg (fun T ↦ Finset.erase T j) hEq)]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hjB : j ∉ B := fun h ↦ hj (Finset.mem_powerset.mp hB h)
      have hsdiff : insert j A \ insert j B = A \ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨rfl | hxA, hne, hxB⟩
          · exact (hne rfl).elim
          · exact ⟨hxA, hxB⟩
        · rintro ⟨hxA, hxB⟩
          exact ⟨Or.inr hxA, fun h ↦ hj (h ▸ hxA), hxB⟩
      rw [hsdiff, ← subsetAltDiff_insert_inner u hjB S]
      congr 1
      simp only [subsetAltDiff_def, Finset.union_insert, Finset.insert_union]

/-- Exact reciprocal recursion for `subsetAltDiff`: if `A` is nonempty and `u (S ∪ B) ≠ 0` for all
`B ⊆ A`, then
`Δ_A (u⁻¹)(S) = -(u S)⁻¹ * ∑ B ∈ A.powerset.erase ∅, Δ_B u(S) * Δ_{A \ B} (u⁻¹)(S ∪ B)`. -/
theorem subsetAltDiff_inv (u : Finset α → ℂ) {A : Finset α} (hA : A.Nonempty) (S : Finset α)
    (hu : ∀ B ⊆ A, u (S ∪ B) ≠ 0) :
    subsetAltDiff (fun T ↦ (u T)⁻¹) A S =
      -(u S)⁻¹ * ∑ B ∈ A.powerset.erase ∅,
        subsetAltDiff u B S * subsetAltDiff (fun T ↦ (u T)⁻¹) (A \ B) (S ∪ B) := by
  have h1 : subsetAltDiff (fun T ↦ u T * (u T)⁻¹) A S = 0 := by
    have heq : subsetAltDiff (fun T ↦ u T * (u T)⁻¹) A S = subsetAltDiff (fun _ ↦ 1) A S := by
      simp only [subsetAltDiff_def]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [mul_inv_cancel₀ (hu B (Finset.mem_powerset.mp hB))]
    rw [heq, subsetAltDiff_const 1 hA S]
  rw [subsetAltDiff_mul] at h1
  have hmem0 : (∅ : Finset α) ∈ A.powerset := Finset.mem_powerset.mpr (Finset.empty_subset A)
  rw [← Finset.add_sum_erase _ _ hmem0, subsetAltDiff_empty, Finset.sdiff_empty,
    Finset.union_empty] at h1
  have huS : u S ≠ 0 := by simpa using hu ∅ (Finset.empty_subset A)
  have hsolve : u S * subsetAltDiff (fun T ↦ (u T)⁻¹) A S =
      -∑ B ∈ A.powerset.erase ∅,
        subsetAltDiff u B S * subsetAltDiff (fun T ↦ (u T)⁻¹) (A \ B) (S ∪ B) :=
    eq_neg_of_add_eq_zero_left h1
  calc subsetAltDiff (fun T ↦ (u T)⁻¹) A S
      = (u S)⁻¹ * (u S * subsetAltDiff (fun T ↦ (u T)⁻¹) A S) := by
        rw [← mul_assoc, inv_mul_cancel₀ huS, one_mul]
    _ = -(u S)⁻¹ * ∑ B ∈ A.powerset.erase ∅,
          subsetAltDiff u B S * subsetAltDiff (fun T ↦ (u T)⁻¹) (A \ B) (S ∪ B) := by
        rw [hsolve]; ring

/-- Exact Möbius reconstruction on `L.powerset`: `∑ A ⊆ L, Δ_A f(L \ A) = f ∅`. -/
theorem sum_subsetAltDiff_sdiff_eq (f : Finset α → ℂ) (L : Finset α) :
    ∑ A ∈ L.powerset, subsetAltDiff f A (L \ A) = f ∅ := by
  have h1 : ∑ A ∈ L.powerset, subsetAltDiff f A (L \ A) =
      ∑ C ∈ L.powerset, (∑ D ∈ C.powerset, (-1 : ℂ) ^ D.card) * f C := by
    simp only [subsetAltDiff_def]
    calc ∑ A ∈ L.powerset, ∑ B ∈ A.powerset, (-1 : ℂ) ^ B.card * f ((L \ A) ∪ B)
        = ∑ A ∈ L.powerset, ∑ C ∈ L.powerset,
            if L \ A ⊆ C then (-1 : ℂ) ^ (C \ (L \ A)).card * f C else 0 := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hAL : A ⊆ L := Finset.mem_powerset.mp hA
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun B _ ↦ (L \ A) ∪ B)
            (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.union_subset Finset.sdiff_subset ((Finset.mem_powerset.mp hB).trans hAL)),
              Finset.subset_union_left⟩)
            (fun B₁ h₁ B₂ h₂ hEq ↦ ?_)
            (fun C hC ↦ ?_)
            (fun B hB ↦ ?_)
          · have hd1 : Disjoint (L \ A) B₁ :=
              disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp h₁)
            have hd2 : Disjoint (L \ A) B₂ :=
              disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp h₂)
            have h1' : ((L \ A) ∪ B₁) \ (L \ A) = B₁ := Finset.union_sdiff_cancel_left hd1
            have h2' : ((L \ A) ∪ B₂) \ (L \ A) = B₂ := Finset.union_sdiff_cancel_left hd2
            rw [← h1', ← h2', hEq]
          · obtain ⟨hCL, hsub⟩ := Finset.mem_filter.mp hC
            refine ⟨C \ (L \ A), Finset.mem_powerset.mpr fun x hx ↦ ?_,
              Finset.union_sdiff_of_subset hsub⟩
            obtain ⟨hxC, hxnot⟩ := Finset.mem_sdiff.mp hx
            have hxL : x ∈ L := Finset.mem_powerset.mp hCL hxC
            by_contra hxA; exact hxnot (Finset.mem_sdiff.mpr ⟨hxL, hxA⟩)
          · have hd : Disjoint (L \ A) B :=
              disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp hB)
            rw [Finset.union_sdiff_cancel_left hd]
      _ = ∑ C ∈ L.powerset, ∑ A ∈ L.powerset,
            if L \ A ⊆ C then (-1 : ℂ) ^ (C \ (L \ A)).card * f C else 0 := Finset.sum_comm
      _ = ∑ C ∈ L.powerset, (∑ D ∈ C.powerset, (-1 : ℂ) ^ D.card) * f C := by
          refine Finset.sum_congr rfl fun C hC ↦ ?_
          have hCL : C ⊆ L := Finset.mem_powerset.mp hC
          rw [← Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_bij (fun A _ ↦ C \ (L \ A))
            (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
            (fun A₁ h₁ A₂ h₂ hEq ↦ ?_)
            (fun D hD ↦ ?_)
            (fun _ _ ↦ rfl)
          · obtain ⟨hA1, hsub1⟩ := Finset.mem_filter.mp h₁
            obtain ⟨hA2, hsub2⟩ := Finset.mem_filter.mp h₂
            have heq1 : C \ (L \ A₁) = C ∩ A₁ := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · rintro ⟨hxC, hx⟩
                refine ⟨hxC, ?_⟩
                by_contra h; exact hx ⟨hCL hxC, h⟩
              · rintro ⟨hxC, hxA⟩; exact ⟨hxC, fun h ↦ h.2 hxA⟩
            have heq2 : C \ (L \ A₂) = C ∩ A₂ := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · rintro ⟨hxC, hx⟩
                refine ⟨hxC, ?_⟩
                by_contra h; exact hx ⟨hCL hxC, h⟩
              · rintro ⟨hxC, hxA⟩; exact ⟨hxC, fun h ↦ h.2 hxA⟩
            rw [heq1, heq2] at hEq
            ext x
            constructor
            · intro hxA1
              have hxL : x ∈ L := Finset.mem_powerset.mp hA1 hxA1
              by_cases hxC : x ∈ C
              · exact (Finset.mem_inter.mp (hEq ▸ Finset.mem_inter.mpr ⟨hxC, hxA1⟩)).2
              · by_contra hxA2; exact hxC (hsub2 (Finset.mem_sdiff.mpr ⟨hxL, hxA2⟩))
            · intro hxA2
              have hxL : x ∈ L := Finset.mem_powerset.mp hA2 hxA2
              by_cases hxC : x ∈ C
              · exact (Finset.mem_inter.mp (hEq.symm ▸ Finset.mem_inter.mpr ⟨hxC, hxA2⟩)).2
              · by_contra hxA1; exact hxC (hsub1 (Finset.mem_sdiff.mpr ⟨hxL, hxA1⟩))
          · have hDC : D ⊆ C := Finset.mem_powerset.mp hD
            refine ⟨(L \ C) ∪ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.union_subset Finset.sdiff_subset (hDC.trans hCL)), ?_⟩, ?_⟩
            · intro x hx
              obtain ⟨hxL, hxnot⟩ := Finset.mem_sdiff.mp hx
              by_contra hxC; exact hxnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxL, hxC⟩))
            · ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
              constructor
              · rintro ⟨hxC, hx⟩
                by_contra hxD
                exact hx ⟨hCL hxC, fun h ↦ h.2 hxC, hxD⟩
              · intro hxD
                exact ⟨hDC hxD, fun h ↦ h.2.2 hxD⟩
  rw [h1]
  have hcoeff (C : Finset α) :
      (∑ D ∈ C.powerset, (-1 : ℂ) ^ D.card) = if C = ∅ then 1 else 0 := by
    by_cases hC : C = ∅
    · subst hC; simp
    · simp only [hC, ↓reduceIte]
      simpa [subsetAltDiff_def] using
        subsetAltDiff_const (1 : ℂ) (Finset.nonempty_iff_ne_empty.mpr hC) ∅
  simp_rw [hcoeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro C _ hC; simp [hC]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset L)) h

/-- Triangle inequality for `subsetAltDiff`. -/
theorem norm_subsetAltDiff_le_sum (f : Finset α → ℂ) (A S : Finset α) :
    ‖subsetAltDiff f A S‖ ≤ ∑ B ∈ A.powerset, ‖f (S ∪ B)‖ := by
  rw [subsetAltDiff_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ ↦ ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end SubsetAltDiff

/-! ### Deterministic multi-index resolvent derivative bounds -/

section ResolventSubsetDiff

private lemma norm_subsetAltDiff_resolvent_induction {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) {c₁ Φ₀ : ℝ} (hc₁ : 0 < c₁) (hΦ₀_nn : 0 ≤ Φ₀) (hΦ₀_le : Φ₀ ≤ 1) :
    ∀ d : ℕ, ∀ A S : Finset (Fin p), A.card = d → Disjoint A S →
      (∀ T ⊆ A ∪ S, ∀ k ∉ T, c₁ ≤ ‖linearizedResolvent (zeroRows X T) w (Sum.inl k) (Sum.inl k)‖) →
      (∀ T ⊆ A ∪ S, ∀ a b : Fin p, a ≠ b → a ∉ T → b ∉ T →
        ‖linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀) →
      (∀ a b : Fin p, a ∉ A ∪ S → b ∉ A ∪ S → (a ≠ b ∨ A.Nonempty) →
        ‖subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)) A S‖ ≤
          (4 * max 1 c₁⁻¹) ^ (2 * d ^ 2) * Φ₀ ^ (d + 1)) ∧
      (∀ a : Fin p, a ∉ A ∪ S →
        ‖subsetAltDiff
          (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹) A S‖ ≤
          (4 * max 1 c₁⁻¹) ^ (2 * d ^ 2 + 2 * d + 1) * (if A = ∅ then 1 else Φ₀ ^ (d + 1))) := by
  set R : ℝ := 4 * max 1 c₁⁻¹
  have hL_ge1 : (1 : ℝ) ≤ max 1 c₁⁻¹ := le_max_left _ _
  have hc₁_le : c₁⁻¹ ≤ max 1 c₁⁻¹ := le_max_right _ _
  have hR_ge4 : (4 : ℝ) ≤ R := by dsimp only [R]; linarith
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith
  have hc₁_le_R : c₁⁻¹ ≤ R := by dsimp only [R]; linarith
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A S hcard hdisj hdiag hoff
    have hstep1 : ∀ a b : Fin p, a ∉ A ∪ S → b ∉ A ∪ S → (a ≠ b ∨ A.Nonempty) →
        ‖subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)) A S‖ ≤
          R ^ (2 * d ^ 2) * Φ₀ ^ (d + 1) := by
      intro a b ha hb hcond
      rcases d with _ | d'
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp hcard
        subst hA0
        rcases hcond with hab | hne
        · rw [subsetAltDiff_empty]; simp only [zero_pow two_ne_zero, mul_zero, pow_zero, one_mul,
            zero_add, pow_one]
          exact hoff S (by simp) a b hab (by simpa using ha) (by simpa using hb)
        · exact absurd hne (by simp)
      · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j, hjA⟩ := hAne
        set A' := A.erase j
        have hjA' : j ∉ A' := Finset.notMem_erase j A
        have hA_eq : A = insert j A' := (Finset.insert_erase hjA).symm
        have hA'_card : A'.card = d' := by
          dsimp only [A']; rw [Finset.card_erase_of_mem hjA, hcard]; omega
        have haj : a ≠ j := fun h ↦ ha (Finset.mem_union_left S (h ▸ hjA))
        have hjb : j ≠ b := fun h ↦ hb (Finset.mem_union_left S (h ▸ hjA))
        have hstep_eq :
            subsetAltDiff
              (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)) A S =
              subsetAltDiff (fun T ↦
                linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl j) *
                (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl b) *
                (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹)) A' S := by
          rw [hA_eq, subsetAltDiff_insert_inner _ hjA' S]
          simp only [subsetAltDiff_def]
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          congr 1
          have hzr : zeroRows (zeroRows X (S ∪ B)) {j} = zeroRows X (insert j (S ∪ B)) := by
            rw [zeroRows_zeroRows]; congr 1; ext x; simp [Finset.mem_union]
          have hsub := linearizedResolvent_sub_zeroRows_single (X := zeroRows X (S ∪ B)) hw j
            (a := Sum.inl a) (b := Sum.inl b) (fun h ↦ hjb.symm (Sum.inl.inj h))
          rw [hzr] at hsub
          rw [hsub]; ring
        rw [hstep_eq, subsetAltDiff_mul]
        have hmul2 (B₁ : Finset (Fin p)) :
            subsetAltDiff (fun T ↦
              linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl b) *
              (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹) (A' \ B₁) (S ∪ B₁) =
            ∑ B₂ ∈ (A' \ B₁).powerset,
              subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl b))
                B₂ (S ∪ B₁) *
              subsetAltDiff
                (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹)
                ((A' \ B₁) \ B₂) (S ∪ B₁ ∪ B₂) := subsetAltDiff_mul _ _ _ _
        simp_rw [hmul2, Finset.mul_sum]
        have hterm (B₁ : Finset (Fin p)) (hB₁ : B₁ ∈ A'.powerset)
            (B₂ : Finset (Fin p)) (hB₂ : B₂ ∈ (A' \ B₁).powerset) :
            ‖subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl j))
                B₁ S *
              (subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl b))
                B₂ (S ∪ B₁) *
              subsetAltDiff
                (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹)
                ((A' \ B₁) \ B₂) (S ∪ B₁ ∪ B₂))‖ ≤
            R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2) := by
          set B₃ := (A' \ B₁) \ B₂
          have hB₁sub : B₁ ⊆ A' := Finset.mem_powerset.mp hB₁
          have hB₂sub : B₂ ⊆ A' \ B₁ := Finset.mem_powerset.mp hB₂
          have hB₁_lt : B₁.card < d' + 1 := by
            have := Finset.card_le_card hB₁sub; omega
          have hB₂_lt : B₂.card < d' + 1 := by
            have := Finset.card_le_card (hB₂sub.trans Finset.sdiff_subset); omega
          have hB₃_lt : B₃.card < d' + 1 := by
            have hsub : B₃ ⊆ A' := Finset.sdiff_subset.trans Finset.sdiff_subset
            have := Finset.card_le_card hsub; omega
          have hsum_cards : B₁.card + B₂.card + B₃.card = d' := by
            have h1 : (A' \ B₁).card + B₁.card = A'.card :=
              Finset.card_sdiff_add_card_eq_card hB₁sub
            have h2 : B₃.card + B₂.card = (A' \ B₁).card :=
              Finset.card_sdiff_add_card_eq_card hB₂sub
            omega
          have hA'sub : A' ⊆ A := Finset.erase_subset j A
          have hsub1 : B₁ ∪ S ⊆ A ∪ S := Finset.union_subset_union_left (hB₁sub.trans hA'sub)
          have hsub2 : B₂ ∪ (S ∪ B₁) ⊆ A ∪ S := by
            intro x hx; simp only [Finset.mem_union] at hx ⊢
            rcases hx with hx2 | hxS | hx1
            · exact Or.inl (hA'sub (Finset.mem_sdiff.mp (hB₂sub hx2)).1)
            · exact Or.inr hxS
            · exact Or.inl (hA'sub (hB₁sub hx1))
          have hsub3 : B₃ ∪ (S ∪ B₁ ∪ B₂) ⊆ A ∪ S := by
            intro x hx; simp only [Finset.mem_union] at hx ⊢
            rcases hx with hx3 | ((hxS | hx1) | hx2)
            · exact Or.inl (hA'sub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx3).1).1)
            · exact Or.inr hxS
            · exact Or.inl (hA'sub (hB₁sub hx1))
            · exact Or.inl (hA'sub (Finset.mem_sdiff.mp (hB₂sub hx2)).1)
          have hj_not_AS : j ∉ A' ∪ S := by
            rw [Finset.mem_union]; rintro (h | h)
            · exact hjA' h
            · exact Finset.disjoint_left.mp hdisj hjA h
          have hj_not1 : j ∉ B₁ ∪ S := fun h ↦ hj_not_AS (Finset.union_subset_union_left hB₁sub h)
          have hj_not2 : j ∉ B₂ ∪ (S ∪ B₁) := fun h ↦ hj_not_AS (by
            simp only [Finset.mem_union] at h ⊢
            rcases h with h2 | hS | h1
            · exact Or.inl (Finset.mem_sdiff.mp (hB₂sub h2)).1
            · exact Or.inr hS
            · exact Or.inl (hB₁sub h1))
          have hj_not3 : j ∉ B₃ ∪ (S ∪ B₁ ∪ B₂) := fun h ↦ hj_not_AS (by
            simp only [Finset.mem_union] at h ⊢
            rcases h with h3 | ((hS | h1) | h2)
            · exact Or.inl (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h3).1).1
            · exact Or.inr hS
            · exact Or.inl (hB₁sub h1)
            · exact Or.inl (Finset.mem_sdiff.mp (hB₂sub h2)).1)
          have hd1 : Disjoint B₁ S := hdisj.mono_left (hB₁sub.trans hA'sub)
          have hd2 : Disjoint B₂ (S ∪ B₁) := Finset.disjoint_union_right.mpr
            ⟨hdisj.mono_left ((hB₂sub.trans Finset.sdiff_subset).trans hA'sub),
             disjoint_sdiff_self_left.mono_left hB₂sub⟩
          have hd3 : Disjoint B₃ (S ∪ B₁ ∪ B₂) := Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_union_right.mpr
              ⟨hdisj.mono_left ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hA'sub),
               disjoint_sdiff_self_left.mono_left Finset.sdiff_subset⟩,
             disjoint_sdiff_self_left⟩
          have hf1 := (ih B₁.card hB₁_lt B₁ S rfl hd1
            (fun T hT ↦ hdiag T (hT.trans hsub1)) (fun T hT ↦ hoff T (hT.trans hsub1))).1
            a j (fun h ↦ ha (hsub1 h)) hj_not1 (Or.inl haj)
          have hf2 := (ih B₂.card hB₂_lt B₂ (S ∪ B₁) rfl hd2
            (fun T hT ↦ hdiag T (hT.trans hsub2)) (fun T hT ↦ hoff T (hT.trans hsub2))).1
            j b hj_not2 (fun h ↦ hb (hsub2 h)) (Or.inl hjb)
          have hf3 := (ih B₃.card hB₃_lt B₃ (S ∪ B₁ ∪ B₂) rfl hd3
            (fun T hT ↦ hdiag T (hT.trans hsub3)) (fun T hT ↦ hoff T (hT.trans hsub3))).2
            j hj_not3
          have hf3' : ‖subsetAltDiff
              (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹)
              B₃ (S ∪ B₁ ∪ B₂)‖ ≤ R ^ (2 * B₃.card ^ 2 + 2 * B₃.card + 1) * Φ₀ ^ B₃.card := by
            refine hf3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            split_ifs with hB3
            · rw [hB3, Finset.card_empty, pow_zero]
            · exact pow_le_pow_of_le_one hΦ₀_nn hΦ₀_le (by omega)
          rw [norm_mul, norm_mul]
          have hprod_le :
              (R ^ (2 * B₁.card ^ 2) * Φ₀ ^ (B₁.card + 1)) *
                ((R ^ (2 * B₂.card ^ 2) * Φ₀ ^ (B₂.card + 1)) *
                  (R ^ (2 * B₃.card ^ 2 + 2 * B₃.card + 1) * Φ₀ ^ B₃.card)) ≤
              R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2) := by
            have hΦ_eq : Φ₀ ^ (B₁.card + 1) * (Φ₀ ^ (B₂.card + 1) * Φ₀ ^ B₃.card) =
                Φ₀ ^ (d' + 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hR_exp : 2 * B₁.card ^ 2 + 2 * B₂.card ^ 2 + (2 * B₃.card ^ 2 + 2 * B₃.card + 1) ≤
                2 * d' ^ 2 + 2 * d' + 1 := by
              nlinarith
            calc (R ^ (2 * B₁.card ^ 2) * Φ₀ ^ (B₁.card + 1)) *
                    ((R ^ (2 * B₂.card ^ 2) * Φ₀ ^ (B₂.card + 1)) *
                      (R ^ (2 * B₃.card ^ 2 + 2 * B₃.card + 1) * Φ₀ ^ B₃.card))
                = R ^ (2 * B₁.card ^ 2 + 2 * B₂.card ^ 2 + (2 * B₃.card ^ 2 + 2 * B₃.card + 1)) *
                    (Φ₀ ^ (B₁.card + 1) * (Φ₀ ^ (B₂.card + 1) * Φ₀ ^ B₃.card)) := by
                  rw [pow_add, pow_add]; ring
              _ = R ^ (2 * B₁.card ^ 2 + 2 * B₂.card ^ 2 + (2 * B₃.card ^ 2 + 2 * B₃.card + 1)) *
                    Φ₀ ^ (d' + 2) := by rw [hΦ_eq]
              _ ≤ R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR_ge1 hR_exp) (pow_nonneg hΦ₀_nn _)
          exact (mul_le_mul hf1 (mul_le_mul hf2 hf3' (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)).trans hprod_le
        have hsum_le :
            ‖∑ B₁ ∈ A'.powerset, ∑ B₂ ∈ (A' \ B₁).powerset,
              subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl j))
                B₁ S *
              (subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl b))
                B₂ (S ∪ B₁) *
              subsetAltDiff
                (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl j) (Sum.inl j))⁻¹)
                ((A' \ B₁) \ B₂) (S ∪ B₁ ∪ B₂))‖ ≤
            (4 : ℝ) ^ d' * (R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2)) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ B₁ ∈ A'.powerset, ‖∑ B₂ ∈ (A' \ B₁).powerset, _‖
              ≤ ∑ B₁ ∈ A'.powerset, ∑ B₂ ∈ (A' \ B₁).powerset,
                  (R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2)) :=
                Finset.sum_le_sum fun B₁ hB₁ ↦ (norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun B₂ hB₂ ↦ hterm B₁ hB₁ B₂ hB₂)
            _ ≤ ∑ B₁ ∈ A'.powerset,
                  (2 : ℝ) ^ d' * (R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2)) := by
                refine Finset.sum_le_sum fun B₁ _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
                have hcle : (A' \ B₁).card ≤ d' :=
                  (Finset.card_le_card Finset.sdiff_subset).trans_eq hA'_card
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Nat.pow_le_pow_right (by omega) hcle) (by positivity)
            _ = (4 : ℝ) ^ d' * (R ^ (2 * d' ^ 2 + 2 * d' + 1) * Φ₀ ^ (d' + 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, hA'_card]
                push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
        refine hsum_le.trans ?_
        have h4R : (4 : ℝ) ^ d' * R ^ (2 * d' ^ 2 + 2 * d' + 1) ≤ R ^ (2 * (d' + 1) ^ 2) := by
          calc (4 : ℝ) ^ d' * R ^ (2 * d' ^ 2 + 2 * d' + 1)
              ≤ R ^ d' * R ^ (2 * d' ^ 2 + 2 * d' + 1) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by norm_num) hR_ge4 d') (by positivity)
            _ = R ^ (d' + (2 * d' ^ 2 + 2 * d' + 1)) := (pow_add R _ _).symm
            _ ≤ R ^ (2 * (d' + 1) ^ 2) :=
                pow_le_pow_right₀ hR_ge1 (by nlinarith)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4R (pow_nonneg hΦ₀_nn _)
    refine ⟨hstep1, fun a ha ↦ ?_⟩
    rcases d with _ | d'
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp hcard
      subst hA0
      simp only [subsetAltDiff_empty, zero_pow two_ne_zero, mul_zero, add_zero, zero_add, pow_one,
        ↓reduceIte, mul_one, norm_inv]
      have hge := hdiag S (by simp) a (by simpa using ha)
      exact (inv_anti₀ hc₁ hge).trans hc₁_le_R
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAne_ne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
      simp only [hAne_ne, ↓reduceIte]
      have hu_ne (B : Finset (Fin p)) (hBA : B ⊆ A) :
          linearizedResolvent (zeroRows X (S ∪ B)) w (Sum.inl a) (Sum.inl a) ≠ 0 := by
        have hsub : S ∪ B ⊆ A ∪ S := by
          intro x hx; rw [Finset.mem_union] at hx ⊢
          rcases hx with hxS | hxB
          · exact Or.inr hxS
          · exact Or.inl (hBA hxB)
        have hge := hdiag (S ∪ B) hsub a (fun h ↦ ha (hsub h))
        exact norm_pos_iff.mp (hc₁.trans_le hge)
      rw [subsetAltDiff_inv (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))
        hAne S hu_ne, norm_mul, norm_neg, norm_inv]
      have hinvS : ‖linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl a)‖⁻¹ ≤ R :=
        (inv_anti₀ hc₁ (hdiag S Finset.subset_union_right a
          (fun h ↦ ha (Finset.mem_union_right A h)))).trans hc₁_le_R
      have hterm (B : Finset (Fin p)) (hB : B ∈ A.powerset.erase ∅) :
          ‖subsetAltDiff
              (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a)) B S *
            subsetAltDiff
              (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹)
              (A \ B) (S ∪ B)‖ ≤
          R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2) := by
        have hBne : B ≠ ∅ := (Finset.mem_erase.mp hB).1
        have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBne)
        have hB_le : B.card ≤ d' + 1 := (Finset.card_le_card hBA).trans_eq hcard
        have hAB_card : (A \ B).card + B.card = d' + 1 := by
          rw [Finset.card_sdiff_add_card_eq_card hBA, hcard]
        have hAB_lt : (A \ B).card < d' + 1 := by omega
        have hsub1 : B ∪ S ⊆ A ∪ S := Finset.union_subset_union_left hBA
        have hsub2 : (A \ B) ∪ (S ∪ B) ⊆ A ∪ S := by
          intro x hx; simp only [Finset.mem_union] at hx ⊢
          rcases hx with hx1 | hxS | hxB
          · exact Or.inl (Finset.mem_sdiff.mp hx1).1
          · exact Or.inr hxS
          · exact Or.inl (hBA hxB)
        have hB_bound :
            ‖subsetAltDiff
              (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a)) B S‖ ≤
              R ^ (2 * B.card ^ 2) * Φ₀ ^ (B.card + 1) := by
          by_cases hBeq : B.card = d' + 1
          · have hBA_eq : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
            subst hBA_eq; rw [hcard]
            exact hstep1 a a ha ha (Or.inr hAne)
          · exact (ih B.card (by omega) B S rfl (hdisj.mono_left hBA)
              (fun T hT ↦ hdiag T (hT.trans hsub1)) (fun T hT ↦ hoff T (hT.trans hsub1))).1
              a a (fun h ↦ ha (hsub1 h)) (fun h ↦ ha (hsub1 h))
              (Or.inr (Finset.nonempty_iff_ne_empty.mpr hBne))
        have hAB_disj : Disjoint (A \ B) (S ∪ B) := Finset.disjoint_union_right.mpr
          ⟨hdisj.mono_left Finset.sdiff_subset, disjoint_sdiff_self_left⟩
        have hAB_bound := (ih (A \ B).card hAB_lt (A \ B) (S ∪ B) rfl hAB_disj
          (fun T hT ↦ hdiag T (hT.trans hsub2)) (fun T hT ↦ hoff T (hT.trans hsub2))).2
          a (fun h ↦ ha (hsub2 h))
        have hAB_bound' :
            ‖subsetAltDiff
              (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹)
              (A \ B) (S ∪ B)‖ ≤
              R ^ (2 * (A \ B).card ^ 2 + 2 * (A \ B).card + 1) * Φ₀ ^ (A \ B).card := by
          refine hAB_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          split_ifs with hAB0
          · rw [hAB0, Finset.card_empty, pow_zero]
          · exact pow_le_pow_of_le_one hΦ₀_nn hΦ₀_le (by omega)
        rw [norm_mul]
        have hR_exp : 2 * B.card ^ 2 + (2 * (A \ B).card ^ 2 + 2 * (A \ B).card + 1) ≤
            2 * (d' + 1) ^ 2 + d' + 1 := by
          by_cases h0 : (A \ B).card = 0
          · have hBe : B.card = d' + 1 := by omega
            rw [h0, hBe]; nlinarith
          · have h1 : 1 ≤ (A \ B).card := Nat.one_le_iff_ne_zero.mpr h0
            have hprod : d' ≤ (A \ B).card * B.card := by
              have hnn : 0 ≤ ((A \ B).card - 1 : ℤ) * ((B.card - 1 : ℤ)) :=
                mul_nonneg (by omega) (by omega)
              zify [h1, hBpos] at hnn ⊢; nlinarith
            have hsq :
                B.card ^ 2 + (A \ B).card ^ 2 + 2 * ((A \ B).card * B.card) = (d' + 1) ^ 2 := by
              nlinarith
            nlinarith
        have hΦ_eq : Φ₀ ^ (B.card + 1) * Φ₀ ^ (A \ B).card = Φ₀ ^ (d' + 2) := by
          rw [← pow_add]; congr 1; omega
        calc ‖subsetAltDiff
                (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a)) B S‖ *
              ‖subsetAltDiff
                (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹)
                (A \ B) (S ∪ B)‖
            ≤ (R ^ (2 * B.card ^ 2) * Φ₀ ^ (B.card + 1)) *
                (R ^ (2 * (A \ B).card ^ 2 + 2 * (A \ B).card + 1) * Φ₀ ^ (A \ B).card) :=
              mul_le_mul hB_bound hAB_bound' (norm_nonneg _) (by positivity)
          _ = R ^ (2 * B.card ^ 2 + (2 * (A \ B).card ^ 2 + 2 * (A \ B).card + 1)) *
                Φ₀ ^ (d' + 2) := by
              rw [pow_add, ← hΦ_eq]; ring
          _ ≤ R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR_ge1 hR_exp) (pow_nonneg hΦ₀_nn _)
      have hsum_le :
          ‖∑ B ∈ A.powerset.erase ∅,
            subsetAltDiff
              (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a)) B S *
            subsetAltDiff
              (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹)
              (A \ B) (S ∪ B)‖ ≤
          (2 : ℝ) ^ (d' + 1) * (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2)) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ B ∈ A.powerset.erase ∅, ‖_‖
            ≤ ∑ _B ∈ A.powerset.erase ∅,
                (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2)) :=
              Finset.sum_le_sum fun B hB ↦ hterm B hB
          _ = ((A.powerset.erase ∅).card : ℝ) *
                (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (d' + 1) * (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2)) := by
              have hcle : (A.powerset.erase ∅).card ≤ 2 ^ (d' + 1) := by
                calc (A.powerset.erase ∅).card
                    ≤ A.powerset.card := Finset.card_le_card (Finset.erase_subset _ _)
                  _ = 2 ^ (d' + 1) := by rw [Finset.card_powerset, hcard]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) (by positivity)
      calc ‖linearizedResolvent (zeroRows X S) w (Sum.inl a) (Sum.inl a)‖⁻¹ *
              ‖∑ B ∈ A.powerset.erase ∅, _‖
          ≤ R * ((2 : ℝ) ^ (d' + 1) * (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2))) :=
            mul_le_mul hinvS hsum_le (norm_nonneg _) (by positivity)
        _ ≤ R * (R ^ (d' + 1) * (R ^ (2 * (d' + 1) ^ 2 + d' + 1) * Φ₀ ^ (d' + 2))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)) (by positivity)
        _ = R ^ (1 + (d' + 1) + (2 * (d' + 1) ^ 2 + d' + 1)) * Φ₀ ^ (d' + 2) := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = R ^ (2 * (d' + 1) ^ 2 + 2 * (d' + 1) + 1) * Φ₀ ^ (d' + 2) := by
            congr 2; ring

/-- Deterministic multi-index resolvent derivative bound for `G^{(·)}_{ab}` (`a ≠ b` or `A ≠ ∅`):
`‖Δ_A (G^{(·)}_{ab})(S)‖ ≤ (4 * max 1 c₁⁻¹) ^ (2 * |A|²) * Φ₀ ^ (|A| + 1)`. -/
theorem norm_subsetAltDiff_linearizedResolvent_le {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) {c₁ Φ₀ : ℝ} (hc₁ : 0 < c₁) (hΦ₀_nn : 0 ≤ Φ₀) (hΦ₀_le : Φ₀ ≤ 1)
    {A S : Finset (Fin p)} (hdisj : Disjoint A S)
    (hdiag : ∀ T ⊆ A ∪ S, ∀ k ∉ T,
      c₁ ≤ ‖linearizedResolvent (zeroRows X T) w (Sum.inl k) (Sum.inl k)‖)
    (hoff : ∀ T ⊆ A ∪ S, ∀ a b : Fin p, a ≠ b → a ∉ T → b ∉ T →
      ‖linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀)
    {a b : Fin p} (ha : a ∉ A ∪ S) (hb : b ∉ A ∪ S) (hcond : a ≠ b ∨ A.Nonempty) :
    ‖subsetAltDiff (fun T ↦ linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)) A S‖ ≤
      (4 * max 1 c₁⁻¹) ^ (2 * A.card ^ 2) * Φ₀ ^ (A.card + 1) :=
  (norm_subsetAltDiff_resolvent_induction X hw hc₁ hΦ₀_nn hΦ₀_le A.card A S rfl hdisj hdiag
    hoff).1 a b ha hb hcond

/-- Deterministic multi-index derivative bound for `(G^{(·)}_{aa})⁻¹` (`A` nonempty):
`‖Δ_A ((G^{(·)}_{aa})⁻¹)(S)‖ ≤ (4 * max 1 c₁⁻¹) ^ (2 * |A|² + 2 * |A| + 1) * Φ₀ ^ (|A| + 1)`. -/
theorem norm_subsetAltDiff_inv_linearizedResolvent_le {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) {c₁ Φ₀ : ℝ} (hc₁ : 0 < c₁) (hΦ₀_nn : 0 ≤ Φ₀) (hΦ₀_le : Φ₀ ≤ 1)
    {A S : Finset (Fin p)} (hA : A.Nonempty) (hdisj : Disjoint A S)
    (hdiag : ∀ T ⊆ A ∪ S, ∀ k ∉ T,
      c₁ ≤ ‖linearizedResolvent (zeroRows X T) w (Sum.inl k) (Sum.inl k)‖)
    (hoff : ∀ T ⊆ A ∪ S, ∀ a b : Fin p, a ≠ b → a ∉ T → b ∉ T →
      ‖linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl b)‖ ≤ Φ₀)
    {a : Fin p} (ha : a ∉ A ∪ S) :
    ‖subsetAltDiff (fun T ↦ (linearizedResolvent (zeroRows X T) w (Sum.inl a) (Sum.inl a))⁻¹) A S‖ ≤
      (4 * max 1 c₁⁻¹) ^ (2 * A.card ^ 2 + 2 * A.card + 1) * Φ₀ ^ (A.card + 1) := by
  have h := (norm_subsetAltDiff_resolvent_induction X hw hc₁ hΦ₀_nn hΦ₀_le A.card A S rfl hdisj
    hdiag hoff).2 a ha
  rwa [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hA)] at h

end ResolventSubsetDiff

end Matrix
