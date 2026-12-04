module

public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim

/-!
# Weighted Wang--Wu Dimension Exponents

Weighted Wang--Wu rectangle-to-rectangle dimension exponent `MeasureTheory.weightedWangWuDim`
and its breakpoint candidate `MeasureTheory.weightedWangWuCandidate` for arbitrary positive
coordinate Hausdorff dimensions $\delta : \mathrm{Fin}\,d \to \mathbb{R}$, together with the
piecewise-linear formula, global breakpoint minimization, equality criterion, and reduction to the
unweighted Wang--Wu exponent when $\delta \equiv 1$.

## Main declarations

- `MeasureTheory.weightedWangWuCandidate`, `MeasureTheory.weightedWangWuCandidate_def`,
  `MeasureTheory.weightedWangWuCandidate_zero_dim`,
  `MeasureTheory.weightedWangWuCandidate_eq_partition_sum`,
  `MeasureTheory.weightedWangWuCandidate_one_eq`,
  `MeasureTheory.weightedWangWuCandidate_eq_sum_min_max`
- `MeasureTheory.weightedWangWuDim`, `MeasureTheory.weightedWangWuDim_def`,
  `MeasureTheory.weightedWangWuDim_zero_dim`,
  `MeasureTheory.weightedWangWuDim_one_eq_wangWuDim`,
  `MeasureTheory.weightedWangWuDim_le_candidate_apply`,
  `MeasureTheory.weightedWangWuDim_le_candidate_add_apply`,
  `MeasureTheory.weightedWangWuDim_pos_and_le_sum`,
  `MeasureTheory.weightedWangWuDim_le_candidate`,
  `MeasureTheory.weightedWangWuDim_eq_sum_iff`
-/

public section

namespace MeasureTheory

section WeightedWangWuDim

/-- Weighted candidate exponent in the $k = 0$ Wang--Wu rectangle-to-rectangle mass transference
principle: for coordinate dimensions `δ : Fin d → ℝ`, side-length exponents `a : Fin d → ℝ`,
shrinking increments `t : Fin d → ℝ`, and scale exponent `A : ℝ`, partitions coordinates into
`K₁ = {j | A ≤ a j}`, `K₂ = {j | a j + t j ≤ A} \ K₁`, and `K₃ = Finset.univ \ (K₁ ∪ K₂)`. -/
noncomputable def weightedWangWuCandidate {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter fun j ↦ A ≤ a j, δ j) +
    (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
      (Finset.univ.filter fun j ↦ A ≤ a j), δ j) +
    ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
        ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j))), a j * δ j) -
      (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
        (Finset.univ.filter fun j ↦ A ≤ a j), t j * δ j)) / A

/-- Definitional unfolding of `MeasureTheory.weightedWangWuCandidate`. -/
theorem weightedWangWuCandidate_def {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ) :
    weightedWangWuCandidate δ a t A =
      (∑ j ∈ Finset.univ.filter fun j ↦ A ≤ a j, δ j) +
        (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j), δ j) +
        ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
            ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
              (Finset.univ.filter fun j ↦ A ≤ a j))), a j * δ j) -
          (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
            (Finset.univ.filter fun j ↦ A ≤ a j), t j * δ j)) / A := by
  rw [weightedWangWuCandidate]

@[simp, grind =]
theorem weightedWangWuCandidate_zero_dim (δ a t : Fin 0 → ℝ) (A : ℝ) :
    weightedWangWuCandidate δ a t A = 0 := by
  simp [weightedWangWuCandidate_def]

/-- Partition-sum form of `weightedWangWuCandidate` with explicit coordinate sets
`K₁`, `K₂`, `K₃`. -/
theorem weightedWangWuCandidate_eq_partition_sum {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ)
    {K₁ K₂ K₃ : Finset (Fin d)}
    (hK₁ : K₁ = Finset.univ.filter fun j ↦ A ≤ a j)
    (hK₂ : K₂ = (Finset.univ.filter fun j ↦ a j + t j ≤ A) \ K₁)
    (hK₃ : K₃ = Finset.univ \ (K₁ ∪ K₂)) :
    weightedWangWuCandidate δ a t A =
      (∑ j ∈ K₁, δ j) + (∑ j ∈ K₂, δ j) +
        ((∑ j ∈ K₃, a j * δ j) - (∑ j ∈ K₂, t j * δ j)) / A := by
  subst hK₁; subst hK₂; subst hK₃; rw [weightedWangWuCandidate_def]

/-- When all coordinate dimensions equal `1`, `weightedWangWuCandidate` agrees with
`wangWuCandidate`. -/
theorem weightedWangWuCandidate_one_eq {d : ℕ} (a t : Fin d → ℝ) (A : ℝ) :
    weightedWangWuCandidate (fun _ ↦ 1) a t A = wangWuCandidate a t A := by
  simp [weightedWangWuCandidate_def, wangWuCandidate_def]

/-- Exact piecewise-linear formula for `weightedWangWuCandidate`: for `0 < A` and `0 ≤ t j`,
each coordinate contributes `δ j * min 1 (max (a j / A) (1 - t j / A))`. -/
theorem weightedWangWuCandidate_eq_sum_min_max {d : ℕ} (δ : Fin d → ℝ) {a t : Fin d → ℝ}
    {A : ℝ} (hA : 0 < A) (ht : ∀ j, 0 ≤ t j) :
    weightedWangWuCandidate δ a t A =
      ∑ j : Fin d, δ j * min 1 (max (a j / A) (1 - t j / A)) := by
  rw [weightedWangWuCandidate_def]
  set K₁ := Finset.univ.filter fun j ↦ A ≤ a j
  set K₂ := (Finset.univ.filter fun j ↦ a j + t j ≤ A) \ K₁
  set K₃ := Finset.univ \ (K₁ ∪ K₂)
  have ht1 : ∀ j ∈ K₁, δ j * min 1 (max (a j / A) (1 - t j / A)) = δ j := fun j hj ↦ by
    rw [min_eq_left (((one_le_div hA).mpr (Finset.mem_filter.mp hj).2).trans (le_max_left _ _)),
      mul_one]
  have ht2 : ∀ j ∈ K₂, δ j * min 1 (max (a j / A) (1 - t j / A)) = δ j - t j * δ j / A :=
    fun j hj ↦ by
      have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA]; exact h),
        min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA.le))]
      ring
  have ht3 : ∀ j ∈ K₃, δ j * min 1 (max (a j / A) (1 - t j / A)) = a j * δ j / A :=
    fun j hj ↦ by
      have hnot := (Finset.mem_sdiff.mp hj).2
      have h1 : ¬ A ≤ a j := fun h ↦
        hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      have h2 : ¬ a j + t j ≤ A := fun h ↦ hnot (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩,
          fun h' ↦ h1 (Finset.mem_filter.mp h').2⟩))
      rw [max_eq_left (by
          rw [sub_le_iff_le_add, ← add_div, one_le_div hA]; exact (not_le.mp h2).le),
        min_eq_right ((div_lt_one hA).mpr (not_le.mp h1)).le]
      ring
  rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (K₁ ∪ K₂)),
    Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union Finset.disjoint_sdiff,
    Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_congr rfl ht3]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- The **weighted Wang--Wu rectangle-to-rectangle dimension exponent** `weightedWangWuDim δ a t`:
`0` when `d = 0`, and otherwise the minimum of `weightedWangWuCandidate δ a t A` over all
breakpoint scales `A ∈ {a i | i} ∪ {a i + t i | i}`. -/
noncomputable def weightedWangWuDim {d : ℕ} (δ a t : Fin d → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
      (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
      (weightedWangWuCandidate δ a t)

/-- Definitional unfolding of `MeasureTheory.weightedWangWuDim`. -/
theorem weightedWangWuDim_def {d : ℕ} (δ a t : Fin d → ℝ) :
    weightedWangWuDim δ a t =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
          (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
          (weightedWangWuCandidate δ a t) := by
  rw [weightedWangWuDim]

@[simp, grind =]
theorem weightedWangWuDim_zero_dim (δ a t : Fin 0 → ℝ) :
    weightedWangWuDim δ a t = 0 := by
  simp [weightedWangWuDim_def]

/-- When all coordinate dimensions equal `1`, `weightedWangWuDim` agrees with `wangWuDim`. -/
theorem weightedWangWuDim_one_eq_wangWuDim {d : ℕ} (a t : Fin d → ℝ) :
    weightedWangWuDim (fun _ ↦ 1) a t = wangWuDim a t := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [weightedWangWuDim_def, wangWuDim_def, hd, ↓reduceDIte]
    refine Finset.inf'_congr _ rfl fun A _ ↦ weightedWangWuCandidate_one_eq a t A

/-- For `1 ≤ d`, `weightedWangWuDim δ a t` is bounded above by
`weightedWangWuCandidate δ a t (a i)` for every `i`. -/
theorem weightedWangWuDim_le_candidate_apply {d : ℕ} (δ a t : Fin d → ℝ) (i : Fin d) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [weightedWangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))

/-- For `1 ≤ d`, `weightedWangWuDim δ a t` is bounded above by
`weightedWangWuCandidate δ a t (a i + t i)`. -/
theorem weightedWangWuDim_le_candidate_add_apply {d : ℕ} (δ a t : Fin d → ℝ) (i : Fin d) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i + t i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [weightedWangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun j ↦ a j + t j) (Finset.mem_univ i)))

/-- Basic bounds on `weightedWangWuDim`: for `1 ≤ d`, `0 < δ j`, `0 < a j`, and `0 ≤ t j`,
`0 < weightedWangWuDim δ a t ∧ weightedWangWuDim δ a t ≤ ∑ j, δ j`. -/
theorem weightedWangWuDim_pos_and_le_sum {d : ℕ} (hd : 1 ≤ d) {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    0 < weightedWangWuDim δ a t ∧ weightedWangWuDim δ a t ≤ ∑ j : Fin d, δ j := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨?_, ?_⟩
  · simp only [weightedWangWuDim_def, hd0, ↓reduceDIte, Finset.lt_inf'_iff]; intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
      · exact ha j
      · linarith [ha j, ht j]
    rw [weightedWangWuCandidate_eq_sum_min_max δ hA_pos ht]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hδ j) (lt_min one_pos
      ((div_pos (ha j) hA_pos).trans_le (le_max_left _ _)))) Finset.univ_nonempty
  · obtain ⟨i₀⟩ := ‹Nonempty (Fin d)›
    refine (weightedWangWuDim_le_candidate_apply δ a t i₀).trans ?_
    rw [weightedWangWuCandidate_eq_sum_min_max δ (ha i₀) ht]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hδ j).le (min_le_left _ _)

/-- Global breakpoint minimization: for `0 ≤ δ j`, `0 < a j`, `0 ≤ t j`, and every `A > 0`,
`weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t A`. -/
theorem weightedWangWuDim_le_candidate {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) {A : ℝ} (hA : 0 < A) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t A := by
  by_cases hd : d = 0; · subst hd; simp
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let B : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)
  have hB_ne : B.Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a)
  have hB_pos : ∀ x ∈ B, 0 < x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    · exact ha j
    · linarith [ha j, ht j]
  rw [show weightedWangWuDim δ a t = B.inf' hB_ne (weightedWangWuCandidate δ a t) by
    simp only [weightedWangWuDim_def, hd, ↓reduceDIte]; rfl]
  let g : ℝ → ℝ := fun u ↦ ∑ j : Fin d, δ j * min 1 (max (a j * u) (1 - t j * u))
  have hg_eq : ∀ x > 0, weightedWangWuCandidate δ a t x = g x⁻¹ := fun x hx ↦ by
    rw [weightedWangWuCandidate_eq_sum_min_max δ hx ht]; simp only [g, div_eq_mul_inv]
  let U : Finset ℝ := B.image Inv.inv
  have hU_pos : ∀ u ∈ U, 0 < u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact inv_pos.mpr (hB_pos x hx)
  suffices hgoal : ∃ x ∈ B, g x⁻¹ ≤ g A⁻¹ by
    obtain ⟨x, hxB, hle⟩ := hgoal
    exact (Finset.inf'_le _ hxB).trans
      ((hg_eq x (hB_pos x hxB)).trans_le (hle.trans_eq (hg_eq A hA).symm))
  by_cases hmem : A⁻¹ ∈ U
  · rcases Finset.mem_image.mp hmem with ⟨x, hxB, hx_eq⟩; exact ⟨x, hxB, by rw [hx_eq]⟩
  set u₀ : ℝ := A⁻¹; have hu₀_pos : 0 < u₀ := inv_pos.mpr hA
  let U_lo := U.filter (· < u₀); let U_hi := U.filter (u₀ < ·)
  by_cases hhi_ne : U_hi.Nonempty
  · let β := U_hi.min' hhi_ne
    have hβU : β ∈ U := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).1
    have hβ_gt : u₀ < β := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).2
    by_cases hlo_ne : U_lo.Nonempty
    · let α := U_lo.max' hlo_ne
      have hαU : α ∈ U := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).1
      have hα_lt : α < u₀ := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).2
      have hα_pos : 0 < α := hU_pos α hαU
      have hsign : ∀ c ∈ B,
          (∀ u ∈ Set.Icc α β, c * u ≤ 1) ∨ (∀ u ∈ Set.Icc α β, 1 ≤ c * u) := fun c hc ↦ by
        have hcU : c⁻¹ ∈ U := Finset.mem_image_of_mem _ hc
        rcases lt_or_gt_of_ne (show c⁻¹ ≠ u₀ from fun h ↦ hmem (h ▸ hcU)) with hlt | hgt
        · right; intro u hu
          have hle := Finset.le_max' U_lo _ (Finset.mem_filter.mpr ⟨hcU, hlt⟩)
          exact (inv_le_iff_one_le_mul₀' (hB_pos c hc)).mp (hle.trans hu.1)
        · left; intro u hu
          have hle := Finset.min'_le U_hi _ (Finset.mem_filter.mpr ⟨hcU, hgt⟩)
          simpa [mul_inv_cancel₀ (hB_pos c hc).ne'] using
            mul_le_mul_of_nonneg_left (hu.2.trans hle) (hB_pos c hc).le
      have haff : ∀ j : Fin d, ∃ m c : ℝ, ∀ u ∈ Set.Icc α β,
          δ j * min 1 (max (a j * u) (1 - t j * u)) = m * u + c := fun j ↦ by
        have hjB : a j ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hjtB : a j + t j ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases hsign _ hjB with ha_le | ha_ge
        · rcases hsign _ hjtB with hat_le | hat_ge
          · exact ⟨-(δ j * t j), δ j, fun u hu ↦ by
              rw [max_eq_right (by linarith [hat_le u hu]),
                min_eq_right (by nlinarith [ht j, hα_pos, hu.1])]; ring⟩
          · exact ⟨δ j * a j, 0, fun u hu ↦ by
              rw [max_eq_left (by linarith [hat_ge u hu]), min_eq_right (ha_le u hu), add_zero]
              ring⟩
        · exact ⟨0, δ j, fun u hu ↦ by
            rw [min_eq_left ((ha_ge u hu).trans (le_max_left _ _))]; ring⟩
      choose m c hmc using haff
      have hg_aff : ∀ u ∈ Set.Icc α β, g u = (∑ j, m j) * u + ∑ j, c j := fun u hu ↦ by
        simp only [g, hmc _ u hu, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmin_end : min (g α) (g β) ≤ g u₀ := by
        rw [hg_aff α ⟨le_rfl, (hα_lt.trans hβ_gt).le⟩,
          hg_aff β ⟨(hα_lt.trans hβ_gt).le, le_rfl⟩, hg_aff u₀ ⟨hα_lt.le, hβ_gt.le⟩]
        rcases le_total (∑ j, m j) 0 with _ | _ <;>
          [exact (min_le_right _ _).trans (by nlinarith);
           exact (min_le_left _ _).trans (by nlinarith)]
      rcases min_cases (g α) (g β) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
        [rcases Finset.mem_image.mp hαU with ⟨x, hxB, hx_eq⟩;
         rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩] <;>
        exact ⟨x, hxB, by rw [hx_eq, ← hmin]; exact hmin_end⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hlo_ne
      have h_le_all : ∀ x ∈ B, β ≤ x⁻¹ := fun x hx ↦ by
        by_contra h; push Not at h
        rcases eq_or_ne x⁻¹ u₀ with heq | hne
        · exact hmem (heq ▸ Finset.mem_image_of_mem _ hx)
        · exact Finset.notMem_empty x⁻¹ (hlo_ne ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ hx, lt_of_le_of_ne (not_lt.mp fun hgt ↦
              h.not_ge (Finset.min'_le U_hi _ (Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ hx, hgt⟩))) hne⟩)
      have hg_small : ∀ u : ℝ, 0 < u → u ≤ β →
          g u = (∑ j, δ j) - (∑ j, δ j * t j) * u := fun u hu hle ↦ by
        have hterm : ∀ j, δ j * min 1 (max (a j * u) (1 - t j * u)) =
            δ j - (δ j * t j) * u := fun j ↦ by
          have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
          have hmul := mul_le_mul_of_nonneg_left (hle.trans (h_le_all _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
            hat_pos.le
          rw [mul_inv_cancel₀ hat_pos.ne'] at hmul
          rw [max_eq_right (by linarith), min_eq_right (by nlinarith [ht j, hu])]; ring
        simp only [g, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩
      refine ⟨x, hxB, ?_⟩
      rw [hx_eq, hg_small β (hU_pos β hβU) le_rfl, hg_small u₀ hu₀_pos hβ_gt.le]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hδ j) (ht j)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hhi_ne
    have h_le_u₀ : ∀ x ∈ B, x⁻¹ ≤ u₀ := fun x hx ↦ by
      by_contra h; push Not at h
      exact Finset.notMem_empty x⁻¹
        (hhi_ne ▸ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, h⟩)
    obtain ⟨j₀⟩ := ‹Nonempty (Fin d)›
    refine ⟨a j₀,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)), ?_⟩
    have hga : g (a j₀)⁻¹ ≤ ∑ j, δ j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hδ j) (min_le_left _ _)
    have hgu₀ : g u₀ = ∑ j, δ j := by
      have hterm : ∀ j, δ j * min 1 (max (a j * u₀) (1 - t j * u₀)) = δ j := fun j ↦ by
        have hjB : a j ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [min_eq_left
          (((inv_le_iff_one_le_mul₀' (ha j)).mp (h_le_u₀ _ hjB)).trans (le_max_left _ _)),
          mul_one]
      simp [g, hterm]
    linarith

/-- Equality `weightedWangWuDim δ a t = ∑ j, δ j` holds (for `0 < δ j`, `0 < a j`, and
`0 ≤ t j`) if and only if `t j = 0` for every coordinate `j`. -/
theorem weightedWangWuDim_eq_sum_iff {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    weightedWangWuDim δ a t = ∑ j : Fin d, δ j ↔ ∀ j, t j = 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  refine ⟨fun heq i ↦ ?_, fun ht0 ↦ le_antisymm
    (weightedWangWuDim_pos_and_le_sum (Nat.one_le_iff_ne_zero.mpr hd) hδ ha ht).2 ?_⟩
  · have hAi : 0 < a i + t i := by linarith [ha i, ht i]
    have hle : ∑ j : Fin d, δ j ≤ weightedWangWuCandidate δ a t (a i + t i) :=
      heq ▸ weightedWangWuDim_le_candidate_add_apply δ a t i
    rw [weightedWangWuCandidate_eq_sum_min_max δ hAi ht] at hle
    by_contra hti
    have hti_pos : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm hti)
    have hlt : δ i * min 1 (max (a i / (a i + t i)) (1 - t i / (a i + t i))) < δ i :=
      mul_lt_of_lt_one_right (hδ i) <|
        (min_le_right _ _).trans_lt (max_lt ((div_lt_one hAi).mpr (by linarith))
          (by linarith [div_pos hti_pos hAi]))
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_right (hδ j).le
      (min_le_left 1 (max (a j / (a i + t i)) (1 - t j / (a i + t i)))))
      ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  · simp only [weightedWangWuDim_def, hd, ↓reduceDIte, Finset.le_inf'_iff]; intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
      · exact ha j
      · linarith [ha j, ht j]
    rw [weightedWangWuCandidate_eq_sum_min_max δ hA_pos ht]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ht0 j, zero_div, sub_zero, min_eq_left (le_max_right _ _), mul_one]

end WeightedWangWuDim

end MeasureTheory
