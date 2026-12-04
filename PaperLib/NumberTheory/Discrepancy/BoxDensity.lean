module

public import PaperLib.NumberTheory.Discrepancy.Generalized

/-!
# Dense Box-Limit Theorems and Generalized Discrepancy Witnesses

Unanchored-box count error bounds derived from `linfExtremeDiscrepancy_le_two_pow_mul_star`,
general affine-rescaled and unscaled dense box-limit theorems recovering a closed box
as the $\varepsilon$-neighborhood limit superior of low-discrepancy configurations, and concrete
positive and sharpness witnesses (`Halton` boxes on $[1, 3]^2$ and overlapping boxes $[0, 1]^2$,
$[0, 2]^2$ for the region-union discrepancy inequality).

## Main declarations

* `NumberTheory.Discrepancy.abs_div_pointCount_axisBox_sub_volume_le`:
  unanchored-box counting error bound in $[0, 1)^d$ from
  `linfExtremeDiscrepancy_le_two_pow_mul_star`.
* `NumberTheory.Discrepancy.inter_limsup_closedBox_eq`,
  `NumberTheory.Discrepancy.inter_limsup_closedBox_eq_of_tendsto_genStarDiscrepancy`,
  `NumberTheory.Discrepancy.inter_limsup_closedBox_eq_of_tendsto_shift`:
  dense box-limit theorems recovering `closedBox a b` from vanishing discrepancy.
* `NumberTheory.Discrepancy.exists_genStarDiscrepancy_haltonBox_one_three_le`,
  `NumberTheory.Discrepancy.tendsto_genStarDiscrepancy_haltonBox_one_three_zero`,
  `NumberTheory.Discrepancy.inter_limsup_haltonBox_one_three_eq`:
  positive $2$-dimensional Halton-box witnesses on $[1, 3]^2$.
* `NumberTheory.Discrepancy.exists_not_genStarDiscrepancy_union_of_overlap`:
  sharpness witness on overlapping boxes $[0, 1]^2$ and $[0, 2]^2$ showing the null-intersection
  assumption `volume (Ω₁ ∩ Ω₂) = 0` cannot be dropped from `genStarDiscrepancy_union_le` or
  `genStarDiscrepancy_union_lt`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Unanchored Box Error and Dense Box-Limit Theorems -/

/-- Unanchored-box frequency error bound on $[0, 1)^d$ derived from
`linfExtremeDiscrepancy_le_two_pow_mul_star`. -/
theorem abs_div_pointCount_axisBox_sub_volume_le {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (hN : 0 < N) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) :
    |(pointCount P (axisBox x y) : ℝ) / (N : ℝ) - volume.real (axisBox x y)| ≤
      (2 : ℝ) ^ d * (linfStarDiscrepancy P / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show (pointCount P (axisBox x y) : ℝ) / (N : ℝ) - volume.real (axisBox x y) =
      localDiscrepancy P (axisBox x y) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx hy hxy).trans
      (linfExtremeDiscrepancy_le_two_pow_mul_star P)) hNpos.le

private lemma card_filter_congr_decidable {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card :=
  Subsingleton.elim d₁ d₂ ▸ rfl

private lemma abs_div_card_filter_axisBox_sub_volume_le {d : ℕ} {a b l u : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (hl : ∀ i, a i ≤ l i) (hlu : ∀ i, l i ≤ u i) (hu : ∀ i, u i ≤ b i)
    {A : Finset (Fin d → ℝ)} (hAne : A.Nonempty) :
    |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox l u)
          (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
        volume.real (axisBox l u) / volume.real (closedBox a b)| ≤
      (2 : ℝ) ^ d * genStarDiscrepancy (A.image (boxUnscale a b)) (closedBox 0 1) := by
  classical
  let P : Fin A.card → Fin d → ℝ := fun k ↦ boxUnscale a b (A.equivFin.symm k).1
  have hN : 0 < A.card := hAne.card_pos
  have hinj := boxUnscale_injective hab
  have himg_card : (A.image (boxUnscale a b)).card = A.card := Finset.card_image_of_injective A hinj
  have hstar_le : linfStarDiscrepancy P / (A.card : ℝ) ≤
      genStarDiscrepancy (A.image (boxUnscale a b)) (closedBox 0 1) := by
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hN
    rw [linfStarDiscrepancy_def, div_le_iff₀ hApos]
    refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; refine (div_le_iff₀ hApos).mp ?_
    have hcnt : pointCount P (axisBox 0 t) =
        ((A.image (boxUnscale a b)).filter (· ∈ axisBox 0 t)).card := by
      rw [pointCount_eq_card_filter]
      refine Finset.card_bij (fun k _ ↦ P k)
        (fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨_, (A.equivFin.symm k).2, rfl⟩, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h ↦ A.equivFin.symm.injective (Subtype.ext (hinj h)))
        (fun z hz ↦ by
          rw [Finset.mem_filter, Finset.mem_image] at hz; obtain ⟨⟨y, hy, rfl⟩, hzt⟩ := hz
          exact ⟨A.equivFin ⟨y, hy⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P] using hzt⟩, by simp [P]⟩)
    have hvol : volume.real (axisBox 0 t) =
        volume.real (closedBox (0 : Fin d → ℝ) 1 ∩ axisBox 0 t) /
          volume.real (closedBox (0 : Fin d → ℝ) 1) := by
      have hsub : axisBox 0 t ⊆ closedBox (0 : Fin d → ℝ) 1 := fun z hz ↦
        mem_closedBox.mpr fun i ↦
          ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.le.trans (ht.2 i)⟩
      have h1 : volume.real (closedBox (0 : Fin d → ℝ) 1) = 1 := by
        rw [volume_real_closedBox (a := (0 : Fin d → ℝ)) (b := 1) (fun _ ↦ zero_le_one)]; simp
      rw [Set.inter_eq_right.mpr hsub, h1, div_one]
    rw [show |localDiscrepancy P (axisBox 0 t)| / (A.card : ℝ) =
        |(((A.image (boxUnscale a b)).filter (· ∈ axisBox 0 t)).card : ℝ) /
            ((A.image (boxUnscale a b)).card : ℝ) -
          volume.real (closedBox 0 1 ∩ axisBox 0 t) / volume.real (closedBox 0 1)| by
        rw [localDiscrepancy_def, hcnt, himg_card, ← hvol,
          show (((A.image (boxUnscale a b)).filter (· ∈ axisBox 0 t)).card : ℝ) -
            (A.card : ℝ) * volume.real (axisBox 0 t) =
            (A.card : ℝ) * ((((A.image (boxUnscale a b)).filter (· ∈ axisBox 0 t)).card : ℝ) /
              (A.card : ℝ) - volume.real (axisBox 0 t)) by
            field_simp [hApos.ne'], abs_mul, abs_of_pos hApos, mul_div_cancel_left₀ _ hApos.ne']]
    exact abs_div_card_sub_volume_le_genStarDiscrepancy _ _ fun i ↦ ht.1 i
  let l' := boxUnscale a b l; let u' := boxUnscale a b u
  have hl'_mem : l' ∈ Set.Icc (0 : Fin d → ℝ) 1 := (closedBox_zero_one_eq_Icc d) ▸
    (boxUnscale_mem_closedBox_iff hab).mpr (mem_closedBox.mpr fun i ↦ ⟨hl i, (hlu i).trans (hu i)⟩)
  have hu'_mem : u' ∈ Set.Icc (0 : Fin d → ℝ) 1 := (closedBox_zero_one_eq_Icc d) ▸
    (boxUnscale_mem_closedBox_iff hab).mpr (mem_closedBox.mpr fun i ↦ ⟨(hl i).trans (hlu i), hu i⟩)
  have hlu' : ∀ i, l' i ≤ u' i := fun i ↦ by
    dsimp only [l', u']; rw [boxUnscale_apply, boxUnscale_apply]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hlu i) (a i)) (sub_pos.mpr (hab i)).le
  have hmem_iff (x : Fin d → ℝ) : x ∈ axisBox l u ↔ boxUnscale a b x ∈ axisBox l' u' := by
    simp only [mem_axisBox, Set.mem_Ico, l', u', boxUnscale_apply]
    refine forall_congr' fun i ↦ ?_
    have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    rw [div_le_div_iff_of_pos_right hpos, div_lt_div_iff_of_pos_right hpos]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcnt : (@Finset.filter (Fin d → ℝ) (· ∈ axisBox l u)
        (fun _ ↦ Classical.propDecidable _) A).card = pointCount P (axisBox l' u') := by
    rw [pointCount_eq_card_filter]
    refine Finset.card_bij (fun x hx ↦ A.equivFin ⟨x, (Finset.mem_filter.mp hx).1⟩)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [P] using (hmem_iff x).mp (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (A.equivFin.injective h))
      (fun k hk ↦ ⟨(A.equivFin.symm k).1, Finset.mem_filter.mpr
        ⟨(A.equivFin.symm k).2, (hmem_iff _).mpr (Finset.mem_filter.mp hk).2⟩, by simp⟩)
  have hvol_eq : volume.real (axisBox l u) / volume.real (closedBox a b) =
      volume.real (axisBox l' u') := by
    rw [volume_real_axisBox hlu, volume_real_closedBox (fun i ↦ (hab i).le),
      volume_real_axisBox hlu', ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
    dsimp only [l', u']; rw [boxUnscale_apply, boxUnscale_apply]; field_simp [hne]; ring
  rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _), hcnt, hvol_eq]
  exact (abs_div_pointCount_axisBox_sub_volume_le P hN hl'_mem hu'_mem hlu').trans
    (mul_le_mul_of_nonneg_left hstar_le (by positivity))

/-- General affine-rescaled dense box-limit theorem: for arbitrary $a_i < b_i$, if $A_k$ are
nonempty subsets of `closedBox a b` whose unscaled discrepancy in $[0, 1]^d$ tends to $0$, then
the dense limit set equals `closedBox a b`. -/
theorem inter_limsup_closedBox_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {A : ℕ → Finset (Fin d → ℝ)} (hAne : ∀ k, (A k).Nonempty)
    (hAsub : ∀ k, (A k : Set (Fin d → ℝ)) ⊆ closedBox a b)
    (htend : Filter.Tendsto
      (fun k ↦ genStarDiscrepancy ((A k).image (boxUnscale a b)) (closedBox 0 1))
      Filter.atTop (nhds 0)) :
    (⋂ ε > (0 : ℝ), Filter.limsup
      (fun k ↦ {x : Fin d → ℝ | ∃ y ∈ A k, ‖x - y‖ ≤ ε}) Filter.atTop) = closedBox a b := by
  classical
  ext x
  simp only [Set.mem_iInter, Filter.mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [← (isClosed_closedBox a b).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, _, y, hyA, hy_dist⟩ := Filter.frequently_atTop.mp (hx (ε / 2) (half_pos hε)) 0
    exact ⟨y, hAsub k hyA, (dist_eq_norm x y).trans_lt (hy_dist.trans_lt (half_lt_self hε))⟩
  · intro hx ε hε
    let l : Fin d → ℝ := fun i ↦ max (a i) (x i - ε)
    let u : Fin d → ℝ := fun i ↦ min (b i) (x i + ε)
    have hcl := mem_closedBox.mp hx
    have hlu_lt : ∀ i, l i < u i := fun i ↦ by
      refine max_lt (lt_min (hab i) ?_) (lt_min ?_ ?_) <;> linarith [(hcl i).1, (hcl i).2]
    let v : ℝ := volume.real (axisBox l u) / volume.real (closedBox a b)
    have hv_pos : 0 < v := by
      refine div_pos ?_ ?_
      · rw [volume_real_axisBox (fun i ↦ (hlu_lt i).le)]
        exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hlu_lt i)
      · rw [volume_real_closedBox (fun i ↦ (hab i).le)]
        exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
    have hmul_tend : Filter.Tendsto
        (fun k ↦ (2 : ℝ) ^ d *
          genStarDiscrepancy ((A k).image (boxUnscale a b)) (closedBox 0 1))
        Filter.atTop (nhds 0) := by simpa using htend.const_mul ((2 : ℝ) ^ d)
    refine ((hmul_tend.eventually (Iio_mem_nhds hv_pos)).mono fun k hk ↦ ?_).frequently
    have herr := (abs_div_card_filter_axisBox_sub_volume_le hab (fun i ↦ le_max_left _ _)
      (fun i ↦ (hlu_lt i).le) (fun i ↦ min_le_left _ _) (hAne k)).trans_lt hk
    have hpos_frac : 0 < ((@Finset.filter (Fin d → ℝ) (· ∈ axisBox l u)
        (fun _ ↦ Classical.propDecidable _) (A k)).card : ℝ) / ((A k).card : ℝ) := by
      linarith [(abs_lt.mp herr).1]
    have hcard_pos : 0 < (@Finset.filter (Fin d → ℝ) (· ∈ axisBox l u)
        (fun _ ↦ Classical.propDecidable _) (A k)).card := by
      by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0
      rw [h0, Nat.cast_zero, zero_div] at hpos_frac; exact lt_irrefl 0 hpos_frac
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter] at hy
    refine ⟨y, hy.1, (pi_norm_le_iff_of_nonneg hε.le).mpr fun i ↦ ?_⟩
    have hyi := mem_axisBox.mp hy.2 i
    have h1 : x i - ε ≤ y i := (le_max_right (a i) (x i - ε)).trans hyi.1
    have h2 : y i ≤ x i + ε := hyi.2.le.trans (min_le_right (b i) (x i + ε))
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Dense box-limit theorem in terms of `genStarDiscrepancy (A k) (closedBox a b)` when
$0 \le a_i < b_i$ for all $i$. -/
theorem inter_limsup_closedBox_eq_of_tendsto_genStarDiscrepancy {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) {A : ℕ → Finset (Fin d → ℝ)}
    (hAne : ∀ k, (A k).Nonempty) (hAsub : ∀ k, (A k : Set (Fin d → ℝ)) ⊆ closedBox a b)
    (htend : Filter.Tendsto (fun k ↦ genStarDiscrepancy (A k) (closedBox a b))
      Filter.atTop (nhds 0)) :
    (⋂ ε > (0 : ℝ), Filter.limsup
      (fun k ↦ {x : Fin d → ℝ | ∃ y ∈ A k, ‖x - y‖ ≤ ε}) Filter.atTop) = closedBox a b :=
  inter_limsup_closedBox_eq hab hAne hAsub
    (htend.congr fun k ↦ (genStarDiscrepancy_image_boxUnscale_eq ha hab (hAsub k)).symm)

/-- Dense box-limit theorem in terms of shifted discrepancy on `closedBox 0 (b - a)` for
arbitrary $a_i < b_i$. -/
theorem inter_limsup_closedBox_eq_of_tendsto_shift {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {A : ℕ → Finset (Fin d → ℝ)}
    (hAne : ∀ k, (A k).Nonempty) (hAsub : ∀ k, (A k : Set (Fin d → ℝ)) ⊆ closedBox a b)
    (htend : Filter.Tendsto
      (fun k ↦ genStarDiscrepancy ((A k).image fun x ↦ x - a) (closedBox 0 (b - a)))
      Filter.atTop (nhds 0)) :
    (⋂ ε > (0 : ℝ), Filter.limsup
      (fun k ↦ {x : Fin d → ℝ | ∃ y ∈ A k, ‖x - y‖ ≤ ε}) Filter.atTop) = closedBox a b :=
  inter_limsup_closedBox_eq hab hAne hAsub
    (htend.congr fun k ↦ genStarDiscrepancy_image_sub_eq_boxUnscale hab (A k))

/-! ### 2. Positive and Sharpness Witnesses -/

/-- Positive witness: on `[1, 3]^2`, the scaled Halton boxes `haltonBox ![1, 1] ![3, 3] M`
satisfy $D^*(\mathrm{haltonBox}\,[1,1]\,[3,3]\,M, [1, 3]^2) \le C (\log M)^2 / M$ for some $C > 0$
and all $M \ge 2$. -/
theorem exists_genStarDiscrepancy_haltonBox_one_three_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      genStarDiscrepancy (haltonBox ![1, 1] ![3, 3] M) (closedBox ![1, 1] ![3, 3]) ≤
        C * (Real.log (M : ℝ)) ^ 2 / (M : ℝ) :=
  exists_genStarDiscrepancy_haltonBox_le (by omega)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Positive witness: $D^*(\mathrm{haltonBox}\,[1, 1]\,[3, 3]\,M, [1, 3]^2) \to 0$ as
$M \to \infty$. -/
theorem tendsto_genStarDiscrepancy_haltonBox_one_three_zero :
    Filter.Tendsto
      (fun M ↦ genStarDiscrepancy (haltonBox ![1, 1] ![3, 3] M) (closedBox ![1, 1] ![3, 3]))
      Filter.atTop (nhds 0) :=
  tendsto_genStarDiscrepancy_haltonBox_zero (by omega)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Positive dense-limit witness: the $2$-dimensional Halton boxes on $[1, 3]^2$ recover
`closedBox ![1, 1] ![3, 3]` as their dense limit set. -/
theorem inter_limsup_haltonBox_one_three_eq :
    (⋂ ε > (0 : ℝ), Filter.limsup
      (fun k ↦ {x : Fin 2 → ℝ | ∃ y ∈ haltonBox ![1, 1] ![3, 3] (k + 1), ‖x - y‖ ≤ ε})
      Filter.atTop) = closedBox ![1, 1] ![3, 3] := by
  have ha : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hab : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i < (![3, 3] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  refine inter_limsup_closedBox_eq_of_tendsto_genStarDiscrepancy ha hab
    (fun k ↦ Finset.card_pos.mp (by rw [haltonBox_card (by omega) hab]; omega))
    (fun k ↦ haltonBox_subset_closedBox hab (k + 1))
    (tendsto_genStarDiscrepancy_haltonBox_one_three_zero.comp (Filter.tendsto_add_atTop_nat 1))

private noncomputable def gridPt2D (L α : ℝ) (n : ℕ) (p : Fin n × Fin n) : Fin 2 → ℝ :=
  Fin.cases (L * ((p.1.val : ℝ) + α) / (n : ℝ))
    (fun _ ↦ L * ((p.2.val : ℝ) + α) / (n : ℝ))

@[simp] private lemma gridPt2D_zero (L α : ℝ) (n : ℕ) (p : Fin n × Fin n) :
    gridPt2D L α n p 0 = L * ((p.1.val : ℝ) + α) / (n : ℝ) := rfl

@[simp] private lemma gridPt2D_one (L α : ℝ) (n : ℕ) (p : Fin n × Fin n) :
    gridPt2D L α n p 1 = L * ((p.2.val : ℝ) + α) / (n : ℝ) := rfl

private noncomputable def grid2D (L α : ℝ) (n : ℕ) : Finset (Fin 2 → ℝ) :=
  Finset.univ.image (gridPt2D L α n)

private lemma gridPt2D_inj {L α : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (gridPt2D L α n) := by
  intro p q h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h0 := mul_left_cancel₀ hL.ne' ((div_left_inj₀ hn0).mp (by simpa using congrFun h 0))
  have h1 := mul_left_cancel₀ hL.ne' ((div_left_inj₀ hn0).mp (by simpa using congrFun h 1))
  exact Prod.ext (Fin.ext (by exact_mod_cast (show (p.1.val : ℝ) = q.1.val by linarith)))
    (Fin.ext (by exact_mod_cast (show (p.2.val : ℝ) = q.2.val by linarith)))

private lemma grid2D_card {L α : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    (grid2D L α n).card = n * n := by
  rw [grid2D, Finset.card_image_of_injective _ (gridPt2D_inj hL hn), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

private lemma grid2D_subset_closedBox {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (grid2D L α n : Set (Fin 2 → ℝ)) ⊆ closedBox 0 (fun _ ↦ L) := by
  intro x hx; rw [Finset.mem_coe, grid2D, Finset.mem_image] at hx
  obtain ⟨p, _, rfl⟩ := hx; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine mem_closedBox.mpr fun i ↦ ?_
  fin_cases i
  · have hlt : (p.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.isLt
    simp only [Set.mem_Icc, Pi.zero_apply]
    exact ⟨div_nonneg (mul_nonneg hL.le (add_nonneg (Nat.cast_nonneg _) hα0.le)) hn_pos.le,
      (div_le_iff₀ hn_pos).mpr (by nlinarith)⟩
  · have hlt : (p.2.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
    simp only [Set.mem_Icc, Pi.zero_apply]
    exact ⟨div_nonneg (mul_nonneg hL.le (add_nonneg (Nat.cast_nonneg _) hα0.le)) hn_pos.le,
      (div_le_iff₀ hn_pos).mpr (by nlinarith)⟩

private lemma card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < m).card = m :=
  (Finset.card_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range m)

private lemma abs_card_filter_grid1D_sub_le {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |(((Finset.univ : Finset (Fin n)).filter fun i ↦
        ((i.val : ℝ) + α) / (n : ℝ) < t).card : ℝ) - (n : ℝ) * t| ≤ 1 := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter fun i ↦ ((i.val : ℝ) + α) / (n : ℝ) < t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let m : ℕ := ⌊(n : ℝ) * t⌋₊
  have hm_le_n : m ≤ n := by
    have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n; exact hfl ▸ Nat.floor_mono (by nlinarith)
  have hlo : m ≤ S.card := by
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i.val < m) ⊆ S := by
      intro i hi; rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, (div_lt_iff₀ hn_pos).mpr ?_⟩
      have hi1 : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi.2
      linarith [Nat.floor_le (mul_nonneg hn_pos.le ht0)]
    exact (card_filter_lt_fin hm_le_n) ▸ Finset.card_le_card hsub
  have hhi : S.card ≤ m + 1 := by
    have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ i.val < m + 1 := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      have hlt : (i.val : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith [(div_lt_iff₀ hn_pos).mp hi.2, Nat.lt_floor_add_one ((n : ℝ) * t)]
      exact ⟨Finset.mem_univ _, by exact_mod_cast hlt⟩
    have hcle : (Finset.univ.filter fun i : Fin n ↦ i.val < m + 1).card ≤ m + 1 := by
      simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val)
        (s := Finset.univ.filter fun i : Fin n ↦ i.val < m + 1) (t := Finset.range (m + 1))
        (fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
    exact (Finset.card_le_card hsub).trans hcle
  have hm_lt : (n : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg hn_pos.le ht0)
  have hS_lo : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlo
  have hS_hi : (S.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma volume_real_closedBox_const_inter_div {L : ℝ} (hL : 0 < L) (c : Fin 2 → ℝ)
    (hc : ∀ k, 0 ≤ c k) :
    volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) /
        volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L)) =
      min 1 (c 0 / L) * min 1 (c 1 / L) := by
  have heq : volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) =
      volume.real (axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) := by
    classical
    have hsub : closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c ⊆
        (axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) ∪
          (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) \ axisBox 0 (fun _ ↦ L)) := fun x hx ↦
      if h : x ∈ axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) then Or.inl ⟨h, hx.2⟩ else Or.inr ⟨hx.1, h⟩
    have h1 : volume (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) ≤
        volume (axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [volume_closedBox_sdiff_axisBox_eq_zero, add_zero]))
    have h2 : volume (axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) ≤
        volume (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) :=
      measure_mono (Set.inter_subset_inter_left _ (axisBox_subset_closedBox _ _))
    simp only [measureReal_def, le_antisymm h1 h2]
  have hinter : axisBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c =
      axisBox 0 fun k ↦ min L (c k) := by
    ext x; simp only [Set.mem_inter_iff, mem_axisBox, Set.mem_Ico, Pi.zero_apply]
    exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨(h1 k).1, lt_min (h1 k).2 (h2 k).2⟩,
      fun h ↦ ⟨fun k ↦ ⟨(h k).1, (h k).2.trans_le (min_le_left _ _)⟩,
        fun k ↦ ⟨(h k).1, (h k).2.trans_le (min_le_right _ _)⟩⟩⟩
  rw [heq, hinter, volume_real_axisBox_zero (fun k ↦ le_min hL.le (hc k)),
    volume_real_closedBox (a := (0 : Fin 2 → ℝ)) (fun _ ↦ hL.le), Fin.prod_univ_two,
    Fin.prod_univ_two, Pi.zero_apply, Pi.zero_apply, sub_zero,
    show min L (c 0) * min L (c 1) / (L * L) = (min L (c 0) / L) * (min L (c 1) / L) by ring]
  congr 1 <;> [rcases le_total L (c 0) with h | h; rcases le_total L (c 1) with h | h]
  · rw [min_eq_left h, div_self hL.ne', min_eq_left ((one_le_div hL).mpr h)]
  · rw [min_eq_right h, min_eq_right ((div_le_one hL).mpr h)]
  · rw [min_eq_left h, div_self hL.ne', min_eq_left ((one_le_div hL).mpr h)]
  · rw [min_eq_right h, min_eq_right ((div_le_one hL).mpr h)]

private lemma genStarDiscrepancy_grid2D_le {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    genStarDiscrepancy (grid2D L α n) (closedBox 0 fun _ ↦ L) ≤ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard : (grid2D L α n).card = n * n := grid2D_card hL hn
  rw [genStarDiscrepancy_def]
  refine csSup_le ⟨|((@Finset.filter (Fin 2 → ℝ) (· ∈ axisBox 0 (0 : Fin 2 → ℝ))
      (fun _ ↦ Classical.propDecidable _) (grid2D L α n)).card : ℝ) / ((grid2D L α n).card : ℝ) -
      volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 (0 : Fin 2 → ℝ)) /
        volume.real (closedBox (0 : Fin 2 → ℝ) fun _ ↦ L)|, 0, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  let t : Fin 2 → ℝ := fun k ↦ min 1 (c k / L)
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ le_min zero_le_one (div_nonneg (hc k) hL.le)
  have ht1 : ∀ k, t k ≤ 1 := fun k ↦ min_le_left _ _
  have hvol : volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) ∩ axisBox 0 c) /
      volume.real (closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L)) = t 0 * t 1 :=
    volume_real_closedBox_const_inter_div hL c hc
  let F (k : Fin 2) := (Finset.univ : Finset (Fin n)).filter fun i ↦
    ((i.val : ℝ) + α) / (n : ℝ) < t k
  have hlt_iff (m : Fin n) (k : Fin 2) :
      L * ((m.val : ℝ) + α) / (n : ℝ) < c k ↔ ((m.val : ℝ) + α) / (n : ℝ) < t k := by
    have hm_lt : ((m.val : ℝ) + α) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by
      have hm_le : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
      linarith)
    rw [show L * ((m.val : ℝ) + α) / (n : ℝ) = L * (((m.val : ℝ) + α) / (n : ℝ)) by ring,
      ← lt_div_iff₀' hL]
    rcases le_total 1 (c k / L) with h1 | h1
    · simp only [t, min_eq_left h1]; exact ⟨fun _ ↦ hm_lt, fun _ ↦ hm_lt.trans_le h1⟩
    · simp only [t, min_eq_right h1]
  have hmem (p : Fin n × Fin n) : gridPt2D L α n p ∈ axisBox 0 c ↔ p.1 ∈ F 0 ∧ p.2 ∈ F 1 := by
    have hnn1 : 0 ≤ L * ((p.1.val : ℝ) + α) / (n : ℝ) :=
      div_nonneg (mul_nonneg hL.le (add_nonneg (Nat.cast_nonneg _) hα0.le)) hn_pos.le
    have hnn2 : 0 ≤ L * ((p.2.val : ℝ) + α) / (n : ℝ) :=
      div_nonneg (mul_nonneg hL.le (add_nonneg (Nat.cast_nonneg _) hα0.le)) hn_pos.le
    simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, Fin.forall_fin_two, gridPt2D_zero,
      gridPt2D_one, hnn1, hnn2, true_and, F, Finset.mem_filter, Finset.mem_univ, hlt_iff]
  have hfilt : (@Finset.filter (Fin 2 → ℝ) (· ∈ axisBox 0 c)
        (fun _ ↦ Classical.propDecidable _) (grid2D L α n)).card = (F 0).card * (F 1).card := by
    rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
      grid2D, Finset.filter_image,
      Finset.card_image_of_injOn (fun _ _ _ _ h ↦ gridPt2D_inj hL hn h), ← Finset.card_product]
    exact congrArg Finset.card (by ext ⟨i, j⟩; simp [Finset.mem_filter, Finset.mem_product, hmem])
  rw [hfilt, hcard, hvol, Nat.cast_mul, Nat.cast_mul]
  have hF1_le : ((F 1).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have hnum : |((F 0).card : ℝ) * ((F 1).card : ℝ) - (n : ℝ) * (n : ℝ) * (t 0 * t 1)| ≤
      2 * (n : ℝ) := by
    rw [show ((F 0).card : ℝ) * ((F 1).card : ℝ) - (n : ℝ) * (n : ℝ) * (t 0 * t 1) =
        (((F 0).card : ℝ) - (n : ℝ) * t 0) * ((F 1).card : ℝ) +
          ((n : ℝ) * t 0) * (((F 1).card : ℝ) - (n : ℝ) * t 1) by ring]
    calc |(((F 0).card : ℝ) - (n : ℝ) * t 0) * ((F 1).card : ℝ) +
            ((n : ℝ) * t 0) * (((F 1).card : ℝ) - (n : ℝ) * t 1)|
        ≤ |((F 0).card : ℝ) - (n : ℝ) * t 0| * ((F 1).card : ℝ) +
            ((n : ℝ) * t 0) * |((F 1).card : ℝ) - (n : ℝ) * t 1| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (a := ((F 1).card : ℝ)) (Nat.cast_nonneg _),
            abs_of_nonneg (a := (n : ℝ) * t 0) (mul_nonneg hn_pos.le (ht0 0))]
      _ ≤ 1 * (n : ℝ) + (n : ℝ) * 1 :=
          add_le_add (mul_le_mul (abs_card_filter_grid1D_sub_le hα0 hα1 (ht0 0) (ht1 0) hn)
              hF1_le (Nat.cast_nonneg _) zero_le_one)
            (mul_le_mul (by nlinarith [ht1 0])
              (abs_card_filter_grid1D_sub_le hα0 hα1 (ht0 1) (ht1 1) hn)
              (abs_nonneg _) hn_pos.le)
      _ = 2 * (n : ℝ) := by ring
  rw [show ((F 0).card : ℝ) * ((F 1).card : ℝ) / ((n : ℝ) * (n : ℝ)) - t 0 * t 1 =
      (((F 0).card : ℝ) * ((F 1).card : ℝ) - (n : ℝ) * (n : ℝ) * (t 0 * t 1)) /
        ((n : ℝ) * (n : ℝ)) by field_simp [hn_pos.ne'], abs_div,
    abs_of_pos (mul_pos hn_pos hn_pos)]
  exact (div_le_div_of_nonneg_right hnum (mul_pos hn_pos hn_pos).le).trans_eq
    (by field_simp [hn_pos.ne'])

private lemma closedBox_fin2_zero_const (L : ℝ) :
    closedBox (![0, 0] : Fin 2 → ℝ) ![L, L] = closedBox (0 : Fin 2 → ℝ) (fun _ ↦ L) := by
  ext x; simp only [mem_closedBox, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply]

private lemma sharpness_grids_disjoint (n : ℕ) :
    Disjoint (grid2D 1 (1 / 3) n) (grid2D 2 (2 / 3) (2 * n)) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [grid2D, Finset.mem_image] at hx1 hx2
  obtain ⟨p, _, rfl⟩ := hx1; obtain ⟨q, _, hq⟩ := hx2
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := p.1.isLt; omega)
  have h0 : 1 * ((p.1.val : ℝ) + 1 / 3) / (n : ℝ) =
      2 * ((q.1.val : ℝ) + 2 / 3) / ((2 * n : ℕ) : ℝ) := by
    simpa [gridPt2D_zero] using congrFun hq.symm 0
  have hmul : 3 * (p.1.val : ℝ) + 1 = 3 * (q.1.val : ℝ) + 2 := by
    push_cast at h0; field_simp [hn0] at h0; linarith
  have hnat : 3 * p.1.val + 1 = 3 * q.1.val + 2 := by exact_mod_cast hmul
  omega

private lemma sharpness_grids_union_ge {n : ℕ} (hn : 1 ≤ n) :
    (3 / 20 : ℝ) ≤ genStarDiscrepancy (grid2D 1 (1 / 3) n ∪ grid2D 2 (2 / 3) (2 * n))
      (closedBox ![0, 0] ![1, 1] ∪ closedBox ![0, 0] ![2, 2]) := by
  classical
  let Ω₁ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![1, 1]
  let Ω₂ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![2, 2]
  let S₁ := grid2D 1 (1 / 3) n; let S₂ := grid2D 2 (2 / 3) (2 * n)
  let a : Fin 2 → ℝ := ![1, 1]
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> simp [a]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΩ_sub : Ω₁ ⊆ Ω₂ := fun x hx ↦ by
    simp only [Ω₁, Ω₂, closedBox_fin2_zero_const, mem_closedBox, Set.mem_Icc, Pi.zero_apply] at hx ⊢
    exact fun i ↦ ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
  have hS₁_in : ∀ x ∈ S₁, x ∈ axisBox 0 a := fun x hx ↦ by
    dsimp only [S₁] at hx; rw [grid2D, Finset.mem_image] at hx; obtain ⟨p, _, rfl⟩ := hx
    refine mem_axisBox.mpr fun i ↦ ?_
    fin_cases i
    · have hp : (p.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.isLt
      simp only [Set.mem_Ico, Pi.zero_apply, a]
      exact ⟨div_nonneg (by positivity) hn_pos.le, (div_lt_one hn_pos).mpr (by linarith)⟩
    · have hp : (p.2.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
      simp only [Set.mem_Ico, Pi.zero_apply, a]
      exact ⟨div_nonneg (by positivity) hn_pos.le, (div_lt_one hn_pos).mpr (by linarith)⟩
  have hS₂_cnt : (S₂.filter (· ∈ axisBox 0 a)).card = n * n := by
    dsimp only [S₂]
    rw [grid2D, Finset.filter_image, Finset.card_image_of_injOn
      (fun _ _ _ _ h ↦ gridPt2D_inj zero_lt_two (by omega) h)]
    have hsub : (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        gridPt2D 2 (2 / 3) (2 * n) p ∈ axisBox 0 a) =
        (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < n) ×ˢ
        (Finset.univ.filter fun j : Fin (2 * n) ↦ j.val < n) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, mem_axisBox,
        Fin.forall_fin_two, gridPt2D_zero, gridPt2D_one, Set.mem_Ico, Pi.zero_apply, a,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
      constructor
      · rintro ⟨⟨_, hi2⟩, ⟨_, hj2⟩⟩
        rw [div_lt_one h2n_pos, Nat.cast_mul, Nat.cast_ofNat] at hi2 hj2
        exact ⟨by exact_mod_cast (show (i.val : ℝ) < n by linarith),
          by exact_mod_cast (show (j.val : ℝ) < n by linarith)⟩
      · rintro ⟨hi, hj⟩
        have hi' : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
        have hj' : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
        exact ⟨⟨div_nonneg (by positivity) h2n_pos.le,
            (div_lt_one h2n_pos).mpr (by push_cast; linarith)⟩,
          ⟨div_nonneg (by positivity) h2n_pos.le,
            (div_lt_one h2n_pos).mpr (by push_cast; linarith)⟩⟩
    rw [hsub, Finset.card_product, card_filter_lt_fin (by omega)]
  have hS₁_c := grid2D_card (α := 1 / 3) zero_lt_one hn
  have hS₂_c := grid2D_card (α := 2 / 3) zero_lt_two (by omega : 1 ≤ 2 * n)
  have hfilt : ((S₁ ∪ S₂).filter (· ∈ axisBox 0 a)).card = 2 * (n * n) := by
    have hdf := Disjoint.mono (Finset.filter_subset (· ∈ axisBox 0 a) S₁)
      (Finset.filter_subset (· ∈ axisBox 0 a) S₂) (sharpness_grids_disjoint n)
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdf,
      show S₁.filter (· ∈ axisBox 0 a) = S₁ from Finset.filter_true_of_mem hS₁_in,
      hS₁_c, hS₂_cnt]; ring
  have hvol_inter : volume.real ((Ω₁ ∪ Ω₂) ∩ axisBox 0 a) = 1 := by
    rw [Set.union_eq_right.mpr hΩ_sub]
    have hinter : Ω₂ ∩ axisBox 0 a = axisBox 0 a := Set.inter_eq_right.mpr fun x hx ↦ by
      simp only [Ω₂, closedBox_fin2_zero_const, mem_closedBox, Set.mem_Icc, Pi.zero_apply]
      intro i; have hi := mem_axisBox.mp hx i
      have ha1 : a i = 1 := by fin_cases i <;> rfl
      exact ⟨hi.1, hi.2.le.trans (ha1 ▸ by norm_num)⟩
    rw [hinter, volume_real_axisBox_zero ha0, Fin.prod_univ_two]; norm_num [a]
  have hvol2 : volume.real Ω₂ = 4 := by
    dsimp only [Ω₂]
    rw [closedBox_fin2_zero_const, volume_real_closedBox (fun _ ↦ by norm_num), Fin.prod_univ_two]
    norm_num
  have hbound := abs_div_card_sub_volume_le_genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) ha0
  rw [hfilt, Finset.card_union_of_disjoint (sharpness_grids_disjoint n), hS₁_c, hS₂_c,
    hvol_inter, Set.union_eq_right.mpr hΩ_sub, hvol2] at hbound
  have hratio : ((2 * (n * n) : ℕ) : ℝ) / ((n * n + 2 * n * (2 * n) : ℕ) : ℝ) - 1 / 4 = 3 / 20 := by
    push_cast; field_simp [hn_pos.ne']; ring
  rw [hratio, abs_of_nonneg (by norm_num)] at hbound
  simpa only [Ω₁, Ω₂, S₁, S₂, Set.union_eq_right.mpr hΩ_sub] using hbound

private lemma exists_not_genStarDiscrepancy_union_of_n {n : ℕ} (hn : 27 ≤ n) :
    let Ω₁ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![1, 1]
    let Ω₂ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![2, 2]
    ∃ (S₁ S₂ : Finset (Fin 2 → ℝ)),
      MeasurableSet Ω₁ ∧ MeasurableSet Ω₂ ∧
      Bornology.IsBounded Ω₁ ∧ Bornology.IsBounded Ω₂ ∧
      Ω₁ ⊆ nonnegOrthant 2 ∧ Ω₂ ⊆ nonnegOrthant 2 ∧
      0 < volume Ω₁ ∧ 0 < volume Ω₂ ∧ volume (Ω₁ ∩ Ω₂) = 1 ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      (S₁ : Set (Fin 2 → ℝ)) ⊆ Ω₁ ∧ (S₂ : Set (Fin 2 → ℝ)) ⊆ Ω₂ ∧
      genStarDiscrepancy S₁ Ω₁ < (3 / 20 : ℝ) / 2 ∧
      genStarDiscrepancy S₂ Ω₂ < (3 / 20 : ℝ) / 2 ∧
      |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| < (3 / 20 : ℝ) / 2 ∧
      ¬ genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) < 3 / 20 ∧
      |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| +
        (volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₁ Ω₁ +
        (volume.real Ω₂ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₂ Ω₂ <
          genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) := by
  let Ω₁ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![1, 1]
  let Ω₂ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![2, 2]
  let S₁ := grid2D 1 (1 / 3) n; let S₂ := grid2D 2 (2 / 3) (2 * n)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΩ₁_sub : Ω₁ ⊆ Ω₂ := fun x hx ↦ by
    simp only [Ω₁, Ω₂, closedBox_fin2_zero_const, mem_closedBox, Set.mem_Icc, Pi.zero_apply] at hx ⊢
    exact fun i ↦ ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
  have hvol1 : volume.real Ω₁ = 1 := by
    change volume.real (closedBox (![0, 0] : Fin 2 → ℝ) ![1, 1]) = 1
    rw [closedBox_fin2_zero_const, volume_real_closedBox (fun _ ↦ by norm_num), Fin.prod_univ_two]
    norm_num
  have hvol2 : volume.real Ω₂ = 4 := by
    change volume.real (closedBox (![0, 0] : Fin 2 → ℝ) ![2, 2]) = 4
    rw [closedBox_fin2_zero_const, volume_real_closedBox (fun _ ↦ by norm_num), Fin.prod_univ_two]
    norm_num
  have hS₁_c : S₁.card = n * n := grid2D_card zero_lt_one hn1
  have hS₂_c : S₂.card = 2 * n * (2 * n) := grid2D_card zero_lt_two (by omega : 1 ≤ 2 * n)
  have hSc : (S₁ ∪ S₂).card = n * n + 2 * n * (2 * n) := by
    rw [Finset.card_union_of_disjoint (sharpness_grids_disjoint n), hS₁_c, hS₂_c]
  have hbal_eq : (S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) = 1 / 5 := by
    rw [hS₁_c, hSc]; push_cast; field_simp [hn_pos.ne']; ring
  have hD₁ : genStarDiscrepancy S₁ Ω₁ ≤ 2 / (n : ℝ) := by
    rw [show Ω₁ = closedBox (0 : Fin 2 → ℝ) fun _ ↦ 1 from closedBox_fin2_zero_const 1]
    exact genStarDiscrepancy_grid2D_le zero_lt_one (by norm_num) (by norm_num) hn1
  have hD₂ : genStarDiscrepancy S₂ Ω₂ ≤ 1 / (n : ℝ) := by
    rw [show Ω₂ = closedBox (0 : Fin 2 → ℝ) fun _ ↦ 2 from closedBox_fin2_zero_const 2]
    refine (genStarDiscrepancy_grid2D_le zero_lt_two (by norm_num) (by norm_num)
      (by omega : 1 ≤ 2 * n)).trans_eq ?_
    push_cast; field_simp [hn_pos.ne']
  have hD₁_lt : genStarDiscrepancy S₁ Ω₁ < (3 / 20 : ℝ) / 2 :=
    hD₁.trans_lt ((div_lt_iff₀ hn_pos).mpr (by linarith))
  have hD₂_lt : genStarDiscrepancy S₂ Ω₂ < (3 / 20 : ℝ) / 2 :=
    hD₂.trans_lt ((div_lt_iff₀ hn_pos).mpr (by linarith))
  have hge := sharpness_grids_union_ge hn1
  refine ⟨S₁, S₂, measurableSet_closedBox _ _, measurableSet_closedBox _ _,
    isBounded_closedBox _ _, isBounded_closedBox _ _,
    closedBox_subset_nonnegOrthant (fun i ↦ by fin_cases i <;> norm_num),
    closedBox_subset_nonnegOrthant (fun i ↦ by fin_cases i <;> norm_num),
    volume_closedBox_pos (fun i ↦ by fin_cases i <;> norm_num),
    volume_closedBox_pos (fun i ↦ by fin_cases i <;> norm_num), ?_,
    Finset.card_pos.mp (by rw [hS₁_c]; exact Nat.mul_pos hn1 hn1),
    Finset.card_pos.mp (by rw [hS₂_c]; exact Nat.mul_pos (by omega) (by omega)),
    sharpness_grids_disjoint n,
    (closedBox_fin2_zero_const 1).symm ▸ grid2D_subset_closedBox zero_lt_one
      (by norm_num) (by norm_num) hn1,
    (closedBox_fin2_zero_const 2).symm ▸ grid2D_subset_closedBox zero_lt_two
      (by norm_num) (by norm_num) (by omega : 1 ≤ 2 * n),
    hD₁_lt, hD₂_lt, ?_, by linarith, ?_⟩
  · change volume (Ω₁ ∩ Ω₂) = 1
    rw [Set.inter_eq_left.mpr hΩ₁_sub]
    have htop := volume_closedBox_ne_top (![0, 0] : Fin 2 → ℝ) ![1, 1]
    rw [measureReal_def] at hvol1
    rw [← ENNReal.ofReal_toReal htop, hvol1, ENNReal.ofReal_one]
  · rw [hbal_eq, hvol1, hvol2]; norm_num
  · rw [hbal_eq, hvol1, hvol2]
    have hsum : |(1 / 5 : ℝ) - 1 / (1 + 4)| + 1 / (1 + 4) * genStarDiscrepancy S₁ Ω₁ +
        4 / (1 + 4) * genStarDiscrepancy S₂ Ω₂ < 3 / 20 := by
      have h1 : (1 / 5 : ℝ) * genStarDiscrepancy S₁ Ω₁ ≤ (1 / 5) * (2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hD₁ (by norm_num)
      have h2 : (4 / 5 : ℝ) * genStarDiscrepancy S₂ Ω₂ ≤ (4 / 5) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hD₂ (by norm_num)
      have h3 : (1 / 5 : ℝ) * (2 / (n : ℝ)) + (4 / 5) * (1 / (n : ℝ)) < 3 / 20 := by
        rw [show (1 / 5 : ℝ) * (2 / (n : ℝ)) + (4 / 5) * (1 / (n : ℝ)) = 6 / (5 * (n : ℝ)) by ring,
          div_lt_iff₀ (by positivity)]
        linarith
      norm_num; linarith
    exact hsum.trans_le hge

/-- Sharpness witness for the region-union discrepancy inequalities: omitting the null-intersection
hypothesis `volume (Ω₁ ∩ Ω₂) = 0` causes both `genStarDiscrepancy_union_le` and
`genStarDiscrepancy_union_lt` to fail on `Ω₁ = [0, 1]^2` and `Ω₂ = [0, 2]^2`
(`volume (Ω₁ ∩ Ω₂) = 1 > 0`). -/
theorem exists_not_genStarDiscrepancy_union_of_overlap :
    let Ω₁ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![1, 1]
    let Ω₂ : Set (Fin 2 → ℝ) := closedBox ![0, 0] ![2, 2]
    ∃ (S₁ S₂ : Finset (Fin 2 → ℝ)),
      MeasurableSet Ω₁ ∧ MeasurableSet Ω₂ ∧
      Bornology.IsBounded Ω₁ ∧ Bornology.IsBounded Ω₂ ∧
      Ω₁ ⊆ nonnegOrthant 2 ∧ Ω₂ ⊆ nonnegOrthant 2 ∧
      0 < volume Ω₁ ∧ 0 < volume Ω₂ ∧ volume (Ω₁ ∩ Ω₂) = 1 ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      (S₁ : Set (Fin 2 → ℝ)) ⊆ Ω₁ ∧ (S₂ : Set (Fin 2 → ℝ)) ⊆ Ω₂ ∧
      genStarDiscrepancy S₁ Ω₁ < (3 / 20 : ℝ) / 2 ∧
      genStarDiscrepancy S₂ Ω₂ < (3 / 20 : ℝ) / 2 ∧
      |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| < (3 / 20 : ℝ) / 2 ∧
      ¬ genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) < 3 / 20 ∧
      |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| +
        (volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₁ Ω₁ +
        (volume.real Ω₂ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₂ Ω₂ <
          genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) :=
  exists_not_genStarDiscrepancy_union_of_n (n := 30) (by omega)

end NumberTheory.Discrepancy
