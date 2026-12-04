module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusSmooth

/-!
# Final Grid Straightening for Torus Lifts

This module completes the straightening of a `ℤ²`-equivariant self-homeomorphism `H : ℂ ≃ₜ ℂ`
after periodic bigon reduction:

1. `strip_invariant_of_fix_horiz_lines`: any `ℤ²`-equivariant homeomorphism fixing `ℝ × ℤ`
   pointwise preserves the open horizontal strip `ℝ × (0, 1)`.
2. `exists_z2Equiv_transverse_vert_of_fix_lines`: single-rectangle Carathéodory smoothing of
   `H((0, 1) * I)` fixing `ℝ × ℤ` pointwise and choosing a regular vertical level `x₀ ∈ (0, 1)`.
3. `exists_z2Equiv_strip_of_disjoint_horiz`: vertical shift isotopy placing a curve disjoint from
   `ℝ × (y₀ + ℤ)` inside `ℝ × (-1/2, 1/2)`.
4. `exists_z2Equiv_fix_horiz_lines_of_single_vert`: straightens `H(ℝ)` inside `ℝ × (-1/2, 1/2)`
   with one vertical crossing per period so that `H` fixes `ℝ × ℤ` pointwise.
5. `exists_z2Equiv_fix_grid_of_strip_arc`: straightens `H((0, 1) * I) ⊆ (x₀ - 1, x₀) × (0, 1)`
   fixing `ℝ × ℤ` pointwise so that `H` fixes the entire coordinate grid `(ℝ × ℤ) ∪ (ℤ × ℝ)`.
-/

public section

open scoped unitInterval Topology
open Set Function Metric

namespace LowComplexityTorus

open PaperLib.LowComplexityTorus

/-- Any `ℤ²`-equivariant homeomorphism fixing `ℝ × ℤ` pointwise maps the open horizontal strip
`ℝ × (0, 1)` into itself. -/
theorem strip_invariant_of_fix_horiz_lines {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hfix : ∀ (x : ℝ) (n : ℤ),
      H ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) :
    ∀ z : ℂ, 0 < z.im ∧ z.im < 1 → 0 < (H z).im ∧ (H z).im < 1 := by
  let _ := hH
  let S : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < 1}
  have hS_conn : IsConnected S := by
    let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hφ : Continuous φ :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have himg : φ '' ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = S := by
      ext z
      constructor
      · rintro ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩; simpa [φ, S] using hy
      · intro hz; exact ⟨(z.re, z.im), ⟨trivial, hz⟩, Complex.re_add_im z⟩
    rw [← himg]
    exact (isConnected_univ.prod (isConnected_Ioo zero_lt_one)).image φ hφ.continuousOn
  have hno_int : ∀ z ∈ S, ∀ n : ℤ, (H z).im ≠ (n : ℝ) := by
    intro z hz n hn
    have heq : H z = H (((H z).re : ℂ) + (n : ℂ) * Complex.I) := by
      rw [hfix (H z).re n]
      exact Complex.ext (by simp) (by simp [hn])
    have hzeq := H.injective heq
    have him : z.im = (n : ℝ) := by rw [hzeq]; simp
    have h0 : (0 : ℤ) < n := Int.cast_lt (R := ℝ).mp (by exact_mod_cast (him ▸ hz.1))
    have h1 : n < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast (him ▸ hz.2))
    omega
  let zmid : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I
  have hzmid_S : zmid ∈ S := by
    have him : zmid.im = 1 / 2 := by simp [zmid]
    exact ⟨by rw [him]; norm_num, by rw [him]; norm_num⟩
  let n₀ : ℤ := ⌊(H zmid).im⌋
  have hn₀_lt : (n₀ : ℝ) < (H zmid).im :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hno_int zmid hzmid_S n₀))
  have hn₀_gt : (H zmid).im < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
  let A : Set ℂ := {w : ℂ | (n₀ : ℝ) < w.im ∧ w.im < (n₀ : ℝ) + 1}
  let B : Set ℂ := {w : ℂ | w.im < (n₀ : ℝ) ∨ (n₀ : ℝ) + 1 < w.im}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hB_open : IsOpen B :=
    (isOpen_lt Complex.continuous_im continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hcov : H '' S ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h1 : (H z).im < (n₀ : ℝ)
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : (n₀ : ℝ) + 1 < (H z).im
      · exact Or.inr (Or.inr h2)
      · left
        have hne1 : (H z).im ≠ (n₀ : ℝ) := hno_int z hz n₀
        have hne2 : (H z).im ≠ (n₀ : ℝ) + 1 := by
          simpa [Int.cast_add, Int.cast_one] using hno_int z hz (n₀ + 1)
        exact ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hne1),
          lt_of_le_of_ne (le_of_not_gt h2) hne2⟩
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]
    rintro w ⟨hw1, hw2⟩ (hw3 | hw4) <;> linarith
  have hsubA : H '' S ⊆ A := by
    have hpre := (hS_conn.image H H.continuous.continuousOn).isPreconnected
    exact hpre.subset_left_of_subset_union hA_open hB_open hAB_disj hcov
      ⟨H zmid, ⟨zmid, hzmid_S, rfl⟩, hn₀_lt, hn₀_gt⟩
  have hcl_S : ∀ w ∈ closure S, (n₀ : ℝ) ≤ (H w).im ∧ (H w).im ≤ (n₀ : ℝ) + 1 := by
    intro w hw
    have hHw : H w ∈ closure (H '' S) := mem_closure_image H.continuous.continuousAt hw
    have hsub_cl : H '' S ⊆ {u : ℂ | (n₀ : ℝ) ≤ u.im ∧ u.im ≤ (n₀ : ℝ) + 1} :=
      fun u hu => ⟨(hsubA hu).1.le, (hsubA hu).2.le⟩
    have hcl_set : IsClosed {u : ℂ | (n₀ : ℝ) ≤ u.im ∧ u.im ≤ (n₀ : ℝ) + 1} :=
      (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)
    exact hcl_set.closure_subset_iff.mpr hsub_cl hHw
  have h0_cl : (0 : ℂ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨(δ : ℂ) * Complex.I, ⟨by simp [hδ], by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
    rw [Complex.dist_eq, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hI_cl : Complex.I ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((1 - δ : ℝ) : ℂ) * Complex.I, ⟨by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [min_le_right (ε / 2) (1 / 2)], by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith⟩, ?_⟩
    have hsub : Complex.I - ((1 - δ : ℝ) : ℂ) * Complex.I = (δ : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hH0 : H 0 = 0 := by simpa using hfix 0 0
  have hHI : H Complex.I = Complex.I := by simpa using hfix 0 1
  have h0_bd := hcl_S 0 h0_cl
  have hI_bd := hcl_S Complex.I hI_cl
  rw [hH0, Complex.zero_im] at h0_bd
  rw [hHI, Complex.I_im] at hI_bd
  have hn₀_eq : n₀ = 0 := by
    have hle0 : n₀ ≤ 0 := Int.cast_le (R := ℝ).mp (by simpa using h0_bd.1)
    have hge0 : 0 ≤ n₀ := Int.cast_le (R := ℝ).mp (by push_cast; linarith [hI_bd.2])
    omega
  intro z hz
  have hmem := hsubA ⟨z, hz, rfl⟩
  dsimp only [A] at hmem
  rw [hn₀_eq] at hmem
  simpa using hmem

/-- Single-rectangle Carathéodory smoothing of `H((0, 1) * I)` fixing `ℝ × ℤ` pointwise and
choosing a regular vertical level `x₀ ∈ (0, 1)`. -/
theorem exists_z2Equiv_transverse_vert_of_fix_lines {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hfix : ∀ (x : ℝ) (n : ℤ),
      H ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) :
    ∃ (Ψ : TauCeti.AmbientIsotopy ℂ) (x₀ : ℝ), IsZ2EquivIsotopy Ψ ∧
      (∀ (t : I) (x : ℝ) (n : ℤ),
        Ψ.toContinuousMap (t, (x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        0 < (Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I))).im ∧
        (Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I))).im < 1) ∧
      (0 < x₀ ∧ x₀ < 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ,
        (Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I))).re = x₀ + (k : ℝ) →
          HasLocalStrictCrossing (fun u : ℝ => (Ψ.finalHomeomorph (H ((u : ℂ) * Complex.I))).re)
            s (x₀ + (k : ℝ)) := by
  have hinv := strip_invariant_of_fix_horiz_lines hH hfix
  obtain ⟨α₁₀, α₂₀, hα₁₀_inj, hα₂₀_inj, hα₀_inter, -, hα₀_filled⟩ :=
    exists_rect_vert_boundary (a := -(1 / 4 : ℝ)) (x := 0) (b := 1 / 4) (c := 0) (d := 1)
      (by norm_num) (by norm_num) zero_lt_one
  let p₀ : ℂ := ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  let q₀ : ℂ := ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I
  let α₁ : Path (H p₀) (H q₀) := α₁₀.map H.continuous
  let α₂ : Path (H p₀) (H q₀) := α₂₀.map H.continuous
  have hα₁_r : range α₁ = H '' range α₁₀ := by
    ext z; simp [α₁, Path.map_coe, range_comp]
  have hα₂_r : range α₂ = H '' range α₂₀ := by
    ext z; simp [α₂, Path.map_coe, range_comp]
  have hα₁_inj : Injective α₁ := fun s₁ s₂ h => hα₁₀_inj (H.injective h)
  have hα₂_inj : Injective α₂ := fun s₁ s₂ h => hα₂₀_inj (H.injective h)
  have hinter : range α₁ ∩ range α₂ = {H p₀, H q₀} := by
    rw [hα₁_r, hα₂_r, ← image_inter H.injective, hα₀_inter, image_pair]
  have hdom : TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) =
      H '' rectOpen (-(1 / 4)) (1 / 4) 0 1 := by
    rw [hα₁_r, hα₂_r, ← image_union, ← TauCeti.image_filledHull_homeomorph,
      ← image_sdiff H.injective, hα₀_filled]
  let γ₁₀ : Path p₀ q₀ := segPath p₀ q₀
  let γ₁ : Path (H p₀) (H q₀) := γ₁₀.map H.continuous
  have hpq : p₀ ≠ q₀ := fun h => by
    have := congrArg Complex.im h; simp [p₀, q₀] at this
  have hγ₁_inj : Injective γ₁ := fun s₁ s₂ h => injective_segPath hpq (H.injective h)
  have hγ₁_val : ∀ s : I, γ₁ s = H (((s : ℝ) : ℂ) * Complex.I) := fun s => by
    change H (segPath p₀ q₀ s) = H (((s : ℝ) : ℂ) * Complex.I)
    congr 1; apply Complex.ext
    · rw [segPath_re]; simp [p₀, q₀]
    · rw [segPath_im]; simp [p₀, q₀]
  have hγ₁_cross : γ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨γ₁₀ s, ?_, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hre : (γ₁₀ s).re = 0 := by rw [segPath_re]; simp [p₀, q₀]
    have him : (γ₁₀ s).im = (s : ℝ) := by rw [segPath_im]; simp [p₀, q₀]
    exact ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, by rw [him]; exact hs0,
      by rw [him]; exact hs1⟩
  have htriad₁ : TauCeti.IsThetaTriad α₁ γ₁ α₂ :=
    isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₁_inj hinter hγ₁_cross
  obtain ⟨γ₂, g, htriad₂, hγ₂_cross, hg_diff, hγ₂_eq⟩ :=
    exists_analytic_crosscut hα₁_inj hα₂_inj hinter
  obtain ⟨Φ₀, hΦ₀_fix, hΦ₀_map⟩ :=
    exists_ambientIsotopy_crosscut_replace htriad₁ htriad₂ hγ₁_cross hγ₂_cross
  rw [hdom] at hΦ₀_fix
  have hU_bdd : Bornology.IsBounded (H '' rectOpen (-(1 / 4)) (1 / 4) 0 1) :=
    ((isCompact_rectSet (-(1 / 4)) (1 / 4) 0 1).image H.continuous).isBounded.subset
      (image_mono (rectOpen_subset_rectSet _ _ _ _))
  have hU_disj := disjoint_translates_image_of_z2Equiv hH
    (disjoint_translates_rectOpen (a := -(1 / 4 : ℝ)) (b := 1 / 4) (c := 0) (d := 1)
      (by norm_num) (by norm_num))
  obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ :=
    exists_z2Equiv_ambientIsotopy_of_disjoint_translates hU_bdd hU_disj Φ₀ hΦ₀_fix
  have hU_strip : ∀ w ∈ H '' rectOpen (-(1 / 4)) (1 / 4) 0 1, 0 < w.im ∧ w.im < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hinv z ⟨hz.2.2.1, hz.2.2.2⟩
  have hΨ_fix_lines : ∀ (t : I) (x : ℝ) (n : ℤ),
      Ψ.toContinuousMap (t, (x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := by
    intro t x n
    refine hΨ_out t _ fun m k hmem => ?_
    have hi := hU_strip _ hmem
    have him : ((x : ℂ) + (n : ℂ) * Complex.I - latticeVec m k).im = ((n - k : ℤ) : ℝ) := by
      simp [latticeVec_apply]
    rw [him] at hi
    have h1 : (0 : ℤ) < n - k := Int.cast_lt (R := ℝ).mp (by exact_mod_cast hi.1)
    have h2 : n - k < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast hi.2)
    omega
  have hΨ_arc : ∀ s ∈ Ioo (0 : ℝ) 1,
      Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I)) = g (((2 * s - 1 : ℝ) : ℂ)) := by
    intro s hs
    let sI : I := ⟨s, hs.1.le, hs.2.le⟩
    have hsI_oo : sI ∈ Ioo (0 : I) 1 := ⟨hs.1, hs.2⟩
    have hmem : γ₁ sI ∈ H '' rectOpen (-(1 / 4)) (1 / 4) 0 1 := hdom ▸ hγ₁_cross ⟨sI, hsI_oo, rfl⟩
    have hval := hγ₁_val sI
    change γ₁ sI = H ((s : ℂ) * Complex.I) at hval
    rw [← hval, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      hΨ_U 1 (γ₁ sI) hmem, ← TauCeti.AmbientIsotopy.final_apply,
      ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₀_map sI, hγ₂_eq sI]
  have hΨ_strip : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < (Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I))).im ∧
      (Ψ.finalHomeomorph (H ((s : ℂ) * Complex.I))).im < 1 := by
    intro s hs
    let sI : I := ⟨s, hs.1.le, hs.2.le⟩
    have hsI_oo : sI ∈ Ioo (0 : I) 1 := ⟨hs.1, hs.2⟩
    have hmem2 : γ₂ sI ∈ H '' rectOpen (-(1 / 4)) (1 / 4) 0 1 := hdom ▸ hγ₂_cross ⟨sI, hsI_oo, rfl⟩
    rw [hΨ_arc s hs, ← hγ₂_eq sI]
    exact hU_strip _ hmem2
  let f : ℝ → ℝ := fun u => (g (((2 * u - 1 : ℝ) : ℂ))).re
  have hf_an : AnalyticOnNhd ℝ f (Ioo (0 : ℝ) 1) := analyticOnNhd_re_of_holomorphic hg_diff
  obtain ⟨x₀, hx₀_oo, hx₀_not⟩ :=
    exists_Ioo_notMem_of_countable
      (countable_sub_int_image (countable_criticalValues_of_analytic hf_an))
  refine ⟨Ψ, x₀, hΨ_eq, hΨ_fix_lines, hΨ_strip, hx₀_oo, fun s hs k hsk => ?_⟩
  refine hasLocalStrictCrossing_of_analytic_affine (α := 1) (β := 0) one_ne_zero
    (by simpa using hs) hf_an
    (fun hmem => hx₀_not ⟨x₀ + (k : ℝ), hmem, k, by ring⟩) ?_ hsk
  exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => by
    simp only [one_mul, add_zero, f]
    rw [hΨ_arc u hu]

/-- If `H(ℝ)` is disjoint from `ℝ × (y₀ + ℤ)`, a vertical translation isotopy places `H(ℝ)` inside
the strip `ℝ × (-1/2, 1/2)`. -/
theorem exists_z2Equiv_strip_of_disjoint_horiz {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) {y₀ : ℝ}
    (hdisj : ∀ (t : ℝ) (k : ℤ), (H (t : ℂ)).im ≠ y₀ + (k : ℝ)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
      ∀ t : ℝ, -(1 / 2 : ℝ) < (Φ.finalHomeomorph (H (t : ℂ))).im ∧
        (Φ.finalHomeomorph (H (t : ℂ))).im < (1 / 2 : ℝ) := by
  let _ := hH
  let f : ℝ → ℝ := fun t => (H (t : ℂ)).im
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp (H.continuous.comp Complex.continuous_ofReal)
  let k₀ : ℤ := ⌊f 0 - y₀⌋
  have hk₀_gt : y₀ + (k₀ : ℝ) < f 0 :=
    lt_of_le_of_ne (by linarith [Int.floor_le (f 0 - y₀)]) (Ne.symm (hdisj 0 k₀))
  have hk₀_lt : f 0 < y₀ + (k₀ : ℝ) + 1 := by linarith [Int.lt_floor_add_one (f 0 - y₀)]
  have hband : ∀ t : ℝ, y₀ + (k₀ : ℝ) < f t ∧ f t < y₀ + (k₀ : ℝ) + 1 := by
    intro t
    constructor
    · by_contra hle; push Not at hle
      have hlt : f t < y₀ + (k₀ : ℝ) := lt_of_le_of_ne hle (hdisj t k₀)
      have hmem : y₀ + (k₀ : ℝ) ∈ Icc (f t) (f 0) := ⟨hlt.le, hk₀_gt.le⟩
      rcases le_total t 0 with h1 | h2
      · obtain ⟨u, -, hueq⟩ := intermediate_value_Icc h1 hf_cont.continuousOn hmem
        exact hdisj u k₀ hueq
      · obtain ⟨u, -, hueq⟩ := intermediate_value_Icc' h2 hf_cont.continuousOn hmem
        exact hdisj u k₀ hueq
    · by_contra hge; push Not at hge
      have hgt : y₀ + (k₀ : ℝ) + 1 < f t :=
        lt_of_le_of_ne hge (fun h => hdisj t (k₀ + 1) (by push_cast; linarith))
      have hmem : y₀ + (k₀ : ℝ) + 1 ∈ Icc (f 0) (f t) := ⟨hk₀_lt.le, hgt.le⟩
      rcases le_total 0 t with h1 | h2
      · obtain ⟨u, -, hueq⟩ := intermediate_value_Icc h1 hf_cont.continuousOn hmem
        exact hdisj u (k₀ + 1) (by push_cast; linarith)
      · obtain ⟨u, -, hueq⟩ := intermediate_value_Icc' h2 hf_cont.continuousOn hmem
        exact hdisj u (k₀ + 1) (by push_cast; linarith)
  obtain ⟨Φ, hΦ_eq, hΦ_val⟩ :=
    exists_z2Equiv_shift_isotopy (-((y₀ + (k₀ : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)
  refine ⟨Φ, hΦ_eq, fun t => ?_⟩
  rw [hΦ_val]
  have him : (H (t : ℂ) + -((y₀ + (k₀ : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I).im =
      f t - (y₀ + (k₀ : ℝ) + 1 / 2) := by
    simp [f]; ring
  rw [him]
  exact ⟨by linarith [(hband t).1], by linarith [(hband t).2]⟩

/-- Straighten a `ℤ²`-equivariant lift `H` whose image of `ℝ` lies in `ℝ × (-1/2, 1/2)` and
crosses `(x₀ + ℤ) × ℝ` once per period so that the result fixes `ℝ × ℤ` pointwise. -/
theorem exists_z2Equiv_fix_horiz_lines_of_single_vert {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hstrip : ∀ t : ℝ, -(1 / 2 : ℝ) < (H (t : ℂ)).im ∧ (H (t : ℂ)).im < (1 / 2 : ℝ))
    {x₀ t₀ : ℝ} {k₀ : ℤ} (ht₀_eq : (H (t₀ : ℂ)).re = x₀ + (k₀ : ℝ))
    (ht₀_oo : ∀ t ∈ Ioo t₀ (t₀ + 1),
      x₀ + (k₀ : ℝ) < (H (t : ℂ)).re ∧ (H (t : ℂ)).re < x₀ + (k₀ : ℝ) + 1) :
    ∃ Ψ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Ψ ∧
      ∀ (x : ℝ) (n : ℤ),
        Ψ.finalHomeomorph (H ((x : ℂ) + (n : ℂ) * Complex.I)) =
          (x : ℂ) + (n : ℂ) * Complex.I := by
  let a : ℝ := x₀ + (k₀ : ℝ)
  let y : ℝ := (H (t₀ : ℂ)).im
  have hy_bd : -(1 / 2 : ℝ) < y ∧ y < (1 / 2 : ℝ) := hstrip t₀
  obtain ⟨α₁, α₂, hα₁_inj, hα₂_inj, hinter, -, hdom⟩ :=
    exists_rect_horiz_boundary (a := a) (b := a + 1) (c := -(1 / 2)) (y := y) (d := 1 / 2)
      (by linarith) hy_bd.1 hy_bd.2
  let p : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  let q : ℂ := ((a + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hp_eq : H (t₀ : ℂ) = p := Complex.ext (by simp [p, a, ht₀_eq]) (by simp [p, y])
  have hq_eq : H (((t₀ + 1 : ℝ) : ℂ)) = q := by
    have h1 : (((t₀ + 1 : ℝ) : ℂ)) = (t₀ : ℂ) + latticeVec 1 0 := by simp [latticeVec_apply]
    rw [h1, hH 1 0 (t₀ : ℂ), hp_eq]
    apply Complex.ext <;> simp [p, q, latticeVec_apply]
  let γ₁ : Path p q :=
    { toFun := fun s => H (((t₀ + (s : ℝ) : ℝ) : ℂ))
      continuous_toFun := H.continuous.comp
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_subtype_val))
      source' := by simpa using hp_eq
      target' := by simpa using hq_eq }
  let γ₂ : Path p q := segPath p q
  have hγ₁_inj : Injective γ₁ := fun s₁ s₂ h => by
    have h1 := Complex.ofReal_injective (H.injective h)
    exact Subtype.ext (by linarith)
  have hγ₂_inj : Injective γ₂ := injective_segPath fun h => by
    have := congrArg Complex.re h; simp [p, q] at this
  have hγ₁_cross : γ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hre := ht₀_oo (t₀ + (s : ℝ)) ⟨by linarith, by linarith⟩
    have him := hstrip (t₀ + (s : ℝ))
    exact ⟨hre.1, hre.2, him.1, him.2⟩
  have hγ₂_cross : γ₂ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hre : (γ₂ s).re = a + (s : ℝ) := by rw [segPath_re]; simp [p, q]
    have him : (γ₂ s).im = y := by rw [segPath_im]; simp [p, q]
    exact ⟨by linarith, by linarith, by rw [him]; exact hy_bd.1, by rw [him]; exact hy_bd.2⟩
  obtain ⟨Φ₀, hΦ₀_fix, hΦ₀_map⟩ := exists_ambientIsotopy_crosscut_replace
    (isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₁_inj hinter hγ₁_cross)
    (isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₂_inj hinter hγ₂_cross) hγ₁_cross hγ₂_cross
  rw [hdom] at hΦ₀_fix
  obtain ⟨Ψ₁, hΨ₁_eq, hΨ₁_U, hΨ₁_out⟩ := exists_z2Equiv_ambientIsotopy_of_disjoint_translates
    (isBounded_rectOpen a (a + 1) (-(1 / 2)) (1 / 2))
    (disjoint_translates_rectOpen (by linarith) (by norm_num)) Φ₀ hΦ₀_fix
  have hΨ₁_Icc : ∀ s : I,
      Ψ₁.finalHomeomorph (H (((t₀ + (s : ℝ) : ℝ) : ℂ))) = p + ((s : ℝ) : ℂ) := by
    intro s
    have hγ₂_s : γ₂ s = p + ((s : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [segPath_re]; simp [p, q]
      · rw [segPath_im]; simp [p, q]
    rw [← hγ₂_s]
    change Ψ₁.finalHomeomorph (γ₁ s) = γ₂ s
    by_cases h0 : s = 0
    · subst h0
      rw [γ₁.source, γ₂.source, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply]
      refine hΨ₁_out 1 p fun m n hmem => ?_
      have hre : (p - latticeVec m n).re = a - (m : ℝ) := by simp [p, latticeVec_apply]
      have h1 : a < a - (m : ℝ) := hre ▸ hmem.1
      have h2 : a - (m : ℝ) < a + 1 := hre ▸ hmem.2.1
      have hm1 : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      have hm2 : m < 0 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      omega
    · by_cases h1 : s = 1
      · subst h1
        rw [γ₁.target, γ₂.target, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
        refine hΨ₁_out 1 q fun m n hmem => ?_
        have hre : (q - latticeVec m n).re = a + 1 - (m : ℝ) := by simp [q, latticeVec_apply]
        have h1' : a < a + 1 - (m : ℝ) := hre ▸ hmem.1
        have h2' : a + 1 - (m : ℝ) < a + 1 := hre ▸ hmem.2.1
        have hm1 : (0 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
        have hm2 : m < 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
        omega
      · have hoo : s ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm h0),
           lt_of_le_of_ne (unitInterval.le_one s) h1⟩
        have hmem : γ₁ s ∈ rectOpen a (a + 1) (-(1 / 2)) (1 / 2) := hdom ▸ hγ₁_cross ⟨s, hoo, rfl⟩
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          hΨ₁_U 1 (γ₁ s) hmem, ← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₀_map s]
  obtain ⟨Ψ₂, hΨ₂_eq, hΨ₂_val⟩ := exists_z2Equiv_shift_isotopy ((t₀ : ℂ) - p)
  refine ⟨Ψ₁.trans Ψ₂, isZ2EquivIsotopy_trans hΨ₁_eq hΨ₂_eq, fun x n => ?_⟩
  let m : ℤ := ⌊x - t₀⌋
  let u : ℝ := x - t₀ - (m : ℝ)
  have hu_mem : u ∈ I := ⟨by linarith [Int.floor_le (x - t₀)],
    by linarith [Int.lt_floor_add_one (x - t₀)]⟩
  let s : I := ⟨u, hu_mem⟩
  have harg : (x : ℂ) + (n : ℂ) * Complex.I = (((t₀ + (s : ℝ) : ℝ) : ℂ)) + latticeVec m n := by
    simp only [s, u, latticeVec_apply]
    push_cast; ring
  have hfinal_trans : ∀ w : ℂ, (Ψ₁.trans Ψ₂).finalHomeomorph w =
      Ψ₂.finalHomeomorph (Ψ₁.finalHomeomorph w) := fun w => by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
  rw [hfinal_trans, harg, hH m n, hΨ₁_eq.finalHomeomorph m n, hΨ₁_Icc s, hΨ₂_val]
  simp only [s, u, latticeVec_apply]
  push_cast; ring

/-- Straighten a `ℤ²`-equivariant lift `H` that fixes `ℝ × ℤ` pointwise and maps `(0, 1) * I` into
`(x₀ - 1, x₀) × (0, 1)` (`0 < x₀ < 1`) so that the result fixes both `ℝ × ℤ` and `ℤ × ℝ`. -/
theorem exists_z2Equiv_fix_grid_of_strip_arc {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H)
    (hfix : ∀ (x : ℝ) (n : ℤ),
      H ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I)
    {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    (harc : ∀ s ∈ Ioo (0 : ℝ) 1,
      x₀ - 1 < (H ((s : ℂ) * Complex.I)).re ∧ (H ((s : ℂ) * Complex.I)).re < x₀ ∧
      0 < (H ((s : ℂ) * Complex.I)).im ∧ (H ((s : ℂ) * Complex.I)).im < 1) :
    ∃ Ψ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Ψ ∧
      (∀ (x : ℝ) (n : ℤ),
        Ψ.finalHomeomorph (H ((x : ℂ) + (n : ℂ) * Complex.I)) =
          (x : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ (y : ℝ) (m : ℤ),
        Ψ.finalHomeomorph (H ((m : ℂ) + (y : ℂ) * Complex.I)) =
          (m : ℂ) + (y : ℂ) * Complex.I) := by
  obtain ⟨α₁, α₂, hα₁_inj, hα₂_inj, hinter, -, hdom⟩ :=
    exists_rect_vert_boundary (a := x₀ - 1) (x := 0) (b := x₀) (c := 0) (d := 1)
      (by linarith [hx₀.2]) hx₀.1 zero_lt_one
  let p : ℂ := ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  let q : ℂ := ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I
  have hp0 : p = 0 := by simp [p]
  have hqI : q = Complex.I := by simp [q]
  have hH0 : H 0 = p := by rw [hp0]; simpa using hfix 0 0
  have hHI : H Complex.I = q := by rw [hqI]; simpa using hfix 0 1
  let γ₁ : Path p q :=
    { toFun := fun s => H (((s : ℝ) : ℂ) * Complex.I)
      continuous_toFun := H.continuous.comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      source' := by simpa using hH0
      target' := by simpa using hHI }
  let γ₂ : Path p q := segPath p q
  have hγ₁_inj : Injective γ₁ := fun s₁ s₂ h => by
    have h1 := H.injective h
    have him := congrArg Complex.im h1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    exact Subtype.ext him
  have hγ₂_inj : Injective γ₂ := injective_segPath fun h => by
    have := congrArg Complex.im h; simp [p, q] at this
  have hγ₁_cross : γ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    exact harc (s : ℝ) ⟨hs.1, hs.2⟩
  have hγ₂_cross : γ₂ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hdom]
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hre : (γ₂ s).re = 0 := by rw [segPath_re]; simp [p, q]
    have him : (γ₂ s).im = (s : ℝ) := by rw [segPath_im]; simp [p, q]
    exact ⟨by rw [hre]; linarith [hx₀.2], by rw [hre]; linarith [hx₀.1],
      by rw [him]; exact hs0, by rw [him]; exact hs1⟩
  obtain ⟨Φ₀, hΦ₀_fix, hΦ₀_map⟩ := exists_ambientIsotopy_crosscut_replace
    (isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₁_inj hinter hγ₁_cross)
    (isThetaTriad_of_crosscut hα₁_inj hα₂_inj hγ₂_inj hinter hγ₂_cross) hγ₁_cross hγ₂_cross
  rw [hdom] at hΦ₀_fix
  obtain ⟨Ψ, hΨ_eq, hΨ_U, hΨ_out⟩ := exists_z2Equiv_ambientIsotopy_of_disjoint_translates
    (isBounded_rectOpen (x₀ - 1) x₀ 0 1)
    (disjoint_translates_rectOpen (by linarith) (by norm_num)) Φ₀ hΦ₀_fix
  have hΨ_fix_lines : ∀ (x : ℝ) (n : ℤ),
      Ψ.finalHomeomorph ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := by
    intro x n
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    refine hΨ_out 1 _ fun m k hmem => ?_
    have him : ((x : ℂ) + (n : ℂ) * Complex.I - latticeVec m k).im = ((n - k : ℤ) : ℝ) := by
      simp [latticeVec_apply]
    have h1 : (0 : ℤ) < n - k := Int.cast_lt (R := ℝ).mp (by exact_mod_cast (him ▸ hmem.2.2.1))
    have h2 : n - k < 1 := Int.cast_lt (R := ℝ).mp (by exact_mod_cast (him ▸ hmem.2.2.2))
    omega
  have hΨ_vert_I : ∀ s : I,
      Ψ.finalHomeomorph (H (((s : ℝ) : ℂ) * Complex.I)) = ((s : ℝ) : ℂ) * Complex.I := by
    intro s
    have hγ₂_s : γ₂ s = ((s : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [segPath_re]; simp [p, q]
      · rw [segPath_im]; simp [p, q]
    conv_rhs => rw [← hγ₂_s]
    change Ψ.finalHomeomorph (γ₁ s) = γ₂ s
    by_cases h0 : s = 0
    · subst h0
      rw [γ₁.source, γ₂.source, hp0]
      simpa using hΨ_fix_lines 0 0
    · by_cases h1 : s = 1
      · subst h1
        rw [γ₁.target, γ₂.target, hqI]
        simpa using hΨ_fix_lines 0 1
      · have hoo : s ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm h0),
           lt_of_le_of_ne (unitInterval.le_one s) h1⟩
        have hmem : γ₁ s ∈ rectOpen (x₀ - 1) x₀ 0 1 := hdom ▸ hγ₁_cross ⟨s, hoo, rfl⟩
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          hΨ_U 1 (γ₁ s) hmem, ← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₀_map s]
  refine ⟨Ψ, hΨ_eq, fun x n => by rw [hfix x n, hΨ_fix_lines x n], fun y m => ?_⟩
  let n : ℤ := ⌊y⌋
  let u : ℝ := y - (n : ℝ)
  have hu_mem : u ∈ I := ⟨by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y]⟩
  let s : I := ⟨u, hu_mem⟩
  have harg : (m : ℂ) + (y : ℂ) * Complex.I = (((s : ℝ) : ℂ) * Complex.I) + latticeVec m n := by
    simp only [s, u, latticeVec_apply]
    push_cast; ring
  rw [harg, hH m n, hΨ_eq.finalHomeomorph m n, hΨ_vert_I s]

end LowComplexityTorus

end
