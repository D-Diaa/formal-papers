module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothPotential

/-!
# Fine-Grid Discrete Poisson and Neumann Potentials

Given `CarlesonContour δ u₁ u₂ A₁ A₂` (`0 < δ ≤ 1`), this module builds the fine dyadic grids
`diskGrid k`, `omegaGrid d k`, `vGrid d k` and constructs discrete Poisson/Neumann potentials
`(U_η, F_η)` with `U_η ≈ u₀`, `|d(U_η - u₀)| = O(η²)` near `K_Ω`, and the uniform `δ`-only upper
bound `0 ≤ F_η ≤ potentialBound δ`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace Complex

/-! ### Section 3: Fine-Grid Domains `diskGrid`, `omegaGrid`, `vGrid` -/

/-- Fine dyadic grid of centers inside `ball (0 : ℂ) 1` at level `k`. -/
@[expose] public def diskGrid (k : ℕ) : Finset (ℤ × ℤ) :=
  (gridBox ((2 : ℤ) ^ k + 2)).filter fun p ↦
    (2 * p.1 + 1) ^ 2 + (2 * p.2 + 1) ^ 2 < 4 * (4 : ℤ) ^ k

/-- Fine dyadic grid of `Ω` at level `k ≥ d.cc.M₀`. -/
@[expose] public def omegaGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) (k : ℕ) : Finset (ℤ × ℤ) :=
  gridRefineSet k d.cc.M₀ (gridRefine d.cc.M₀ d.cc.sOmega)

/-- Fine dyadic grid of `V = 𝔻 \ Ω` at level `k ≥ d.cc.M₀`. -/
@[expose] public def vGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) (k : ℕ) : Finset (ℤ × ℤ) :=
  diskGrid k \ omegaGrid d k

public lemma omegaGrid_def {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) (k : ℕ) :
    omegaGrid d k = gridRefineSet k d.cc.M₀ (gridRefine d.cc.M₀ d.cc.sOmega) := rfl

@[simp] public lemma vGrid_sdiff_diskGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) (k : ℕ) :
    vGrid d k \ diskGrid k = ∅ := by simp [vGrid]

private lemma norm_dyadicCenter_lt_one_iff (k : ℕ) (p : ℤ × ℤ) :
    dyadicCenter k p ∈ ball (0 : ℂ) 1 ↔
      (2 * p.1 + 1) ^ 2 + (2 * p.2 + 1) ^ 2 < 4 * (4 : ℤ) ^ k := by
  rw [mem_ball_zero_iff]
  have hpow : (2 : ℝ) ^ k * dyadicSide k = 1 := by
    simp only [dyadicSide_def]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have h4k_pos : (0 : ℝ) < 4 * (4 : ℝ) ^ k := by positivity
  have hsq : ‖dyadicCenter k p‖ ^ 2 * (4 * (4 : ℝ) ^ k) =
      (((2 * p.1 + 1) ^ 2 + (2 * p.2 + 1) ^ 2 : ℤ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [wCenter_def, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hmul : ∀ x : ℝ, (x + 1 / 2) * dyadicSide k * (2 * (2 : ℝ) ^ k) = 2 * x + 1 := fun x ↦ by
      calc (x + 1 / 2) * dyadicSide k * (2 * (2 : ℝ) ^ k)
          = (2 * x + 1) * ((2 : ℝ) ^ k * dyadicSide k) := by ring
        _ = 2 * x + 1 := by rw [hpow, mul_one]
    have h1 := hmul (p.1 : ℝ)
    have h2 := hmul (p.2 : ℝ)
    calc (((p.1 : ℝ) + 1 / 2) * dyadicSide k * (((p.1 : ℝ) + 1 / 2) * dyadicSide k) +
          ((p.2 : ℝ) + 1 / 2) * dyadicSide k * (((p.2 : ℝ) + 1 / 2) * dyadicSide k)) *
          (4 * ((2 : ℝ) ^ k) ^ 2)
        = (((p.1 : ℝ) + 1 / 2) * dyadicSide k * (2 * (2 : ℝ) ^ k)) ^ 2 +
          (((p.2 : ℝ) + 1 / 2) * dyadicSide k * (2 * (2 : ℝ) ^ k)) ^ 2 := by ring
      _ = (2 * (p.1 : ℝ) + 1) ^ 2 + (2 * (p.2 : ℝ) + 1) ^ 2 := by rw [h1, h2]
  constructor
  · intro hlt
    have h1 : ‖dyadicCenter k p‖ ^ 2 < 1 := by nlinarith [norm_nonneg (dyadicCenter k p)]
    have h2 : (((2 * p.1 + 1) ^ 2 + (2 * p.2 + 1) ^ 2 : ℤ) : ℝ) <
        ((4 * (4 : ℤ) ^ k : ℤ) : ℝ) := by
      rw [← hsq]; push_cast; nlinarith [h4k_pos]
    exact_mod_cast h2
  · intro hlt
    have h2 : (((2 * p.1 + 1) ^ 2 + (2 * p.2 + 1) ^ 2 : ℤ) : ℝ) < 4 * (4 : ℝ) ^ k := by
      exact_mod_cast hlt
    have h1 : ‖dyadicCenter k p‖ ^ 2 < 1 := by nlinarith [hsq, h4k_pos]
    nlinarith [norm_nonneg (dyadicCenter k p)]

public lemma mem_diskGrid_iff {k : ℕ} {p : ℤ × ℤ} :
    p ∈ diskGrid k ↔ dyadicCenter k p ∈ ball (0 : ℂ) 1 := by
  rw [norm_dyadicCenter_lt_one_iff]
  constructor
  · intro hp; exact (Finset.mem_filter.mp hp).2
  · intro hp
    refine Finset.mem_filter.mpr ⟨mem_gridBox_iff.mpr ?_, hp⟩
    have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have hcoord : ∀ x : ℤ, (2 * x + 1) ^ 2 < 4 * (4 : ℤ) ^ k → |x| ≤ (2 : ℤ) ^ k + 2 := by
      intro x hx
      rw [h4] at hx
      rw [abs_le]
      constructor <;> nlinarith
    exact max_le (hcoord p.1 (by nlinarith [sq_nonneg (2 * p.2 + 1)]))
      (hcoord p.2 (by nlinarith [sq_nonneg (2 * p.1 + 1)]))

public lemma omegaGrid_subset_diskGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k) :
    omegaGrid d k ⊆ diskGrid k := by
  intro p hp
  rw [mem_diskGrid_iff, mem_ball_zero_iff]
  have hmem : dyadicCenter k p ∈ ⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2 := by
    have h1 : dyadicCenter k p ∈ ⋃ r ∈ omegaGrid d k, dyadicSquare k r :=
      Set.mem_biUnion hp (dyadicCenter_mem_square k p)
    unfold omegaGrid at h1
    rw [biUnion_gridRefineSet_eq hk, biUnion_gridRefine_eq (fun q hq ↦ by
      have := d.cc.hM q (d.cc.hS_Ω_sub hq); omega)] at h1
    exact h1
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hzq⟩
  exact (d.cc.hS_Ω_rad q hq _ hzq).trans_lt d.hr₀_lt

/-- Extending a coarse escape path from `R + 3` out to any larger box radius `R' + 3`. -/
private lemma coarse_escape_extend {s : Finset (ℤ × ℤ)} {R R' : ℤ}
    (hs : ∀ p ∈ s, max |p.1| |p.2| ≤ R) (hRR' : R ≤ R')
    (hesc : ∀ p, p ∉ s → ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun a ↦ a ∉ s) p t) :
    ∀ p, p ∉ s → ∃ t, R' + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun a ↦ a ∉ s) p t := by
  intro p hp
  obtain ⟨t, ht3, hpath⟩ := hesc p hp
  have hout : ∀ x : ℤ × ℤ, R + 3 ≤ max |x.1| |x.2| → x ∉ s := fun x hx hxs ↦ by
    have := hs x hxs; omega
  let N : ℕ := (R' - R).toNat
  have hN : R' ≤ R + (N : ℤ) := by omega
  rcases le_max_iff.mp ht3 with h1 | h2
  · by_cases hpos : 0 ≤ t.1
    · rw [abs_of_nonneg hpos] at h1
      refine ⟨(t.1 + N, t.2), le_max_of_le_left (by
        dsimp only; rw [abs_of_nonneg (by omega)]; omega), hpath.trans ?_⟩
      exact gridPath4_east t.1 t.2 N fun j _ ↦ hout _ (le_max_of_le_left (by
        dsimp only; rw [abs_of_nonneg (by omega)]; omega))
    · rw [abs_of_neg (by omega)] at h1
      refine ⟨(t.1 - N, t.2), le_max_of_le_left (by
        dsimp only; rw [abs_of_neg (by omega)]; omega), hpath.trans ?_⟩
      exact gridPath4_west t.1 t.2 N fun j _ ↦ hout _ (le_max_of_le_left (by
        dsimp only; rw [abs_of_neg (by omega)]; omega))
  · by_cases hpos : 0 ≤ t.2
    · rw [abs_of_nonneg hpos] at h2
      refine ⟨(t.1, t.2 + N), le_max_of_le_right (by
        dsimp only; rw [abs_of_nonneg (by omega)]; omega), hpath.trans ?_⟩
      exact gridPath4_north t.1 t.2 N fun j _ ↦ hout _ (le_max_of_le_right (by
        dsimp only; rw [abs_of_nonneg (by omega)]; omega))
    · rw [abs_of_neg (by omega)] at h2
      refine ⟨(t.1, t.2 - N), le_max_of_le_right (by
        dsimp only; rw [abs_of_neg (by omega)]; omega), hpath.trans ?_⟩
      exact gridPath4_south t.1 t.2 N fun j _ ↦ hout _ (le_max_of_le_right (by
        dsimp only; rw [abs_of_neg (by omega)]; omega))

public theorem vReachBdry_vGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k) :
    VReachBdry (omegaGrid d k) (vGrid d k) := by
  set R' : ℤ := max d.cc.R ((2 : ℤ) ^ d.cc.M₀ + 3)
  have hR'_nn : 0 ≤ R' := d.cc.hR_nonneg.trans (le_max_left _ _)
  have hs_bd : ∀ p ∈ gridRefine d.cc.M₀ d.cc.sOmega, max |p.1| |p.2| ≤ d.cc.R := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
    exact d.cc.hW_R q (d.cc.hS_Ω_sub hq) p hpq
  have hesc_coarse :=
    coarse_escape_extend (R' := R') hs_bd (le_max_left _ _) d.cc.hS_Ω_escape
  obtain ⟨_, _, hesc_fine⟩ := gridRefineSet_escape (k := k) (M := d.cc.M₀) hR'_nn
    (fun p hp ↦ (hs_bd p hp).trans (le_max_left _ _)) hesc_coarse
  set Rf : ℤ := (R' + 1) * (2 : ℤ) ^ (k - d.cc.M₀) - 1
  refine vReachBdry_of_escape (R := Rf) ?_ ?_
  · intro p hp
    have hpbox := mem_gridBox_iff.mp (Finset.mem_filter.mp hp).1
    have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - d.cc.M₀) * (2 : ℤ) ^ d.cc.M₀ := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have h2_ge : (1 : ℤ) ≤ (2 : ℤ) ^ (k - d.cc.M₀) := one_le_pow₀ (by norm_num)
    have hR'_ge : (2 : ℤ) ^ d.cc.M₀ + 3 ≤ R' := le_max_right _ _
    have hprod : (2 : ℤ) ^ k + 2 ≤ Rf := by dsimp [Rf]; nlinarith
    exact hpbox.trans hprod
  · intro p hp
    obtain ⟨t, ht, hpath⟩ := hesc_fine p hp
    exact ⟨t, by omega, hpath⟩

public lemma planarLaplacian_truncLogPotential_eq_zero_of_mem_omegaGrid
    {δ R₁ : ℝ} (hδ0 : 0 < δ) {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hB₁ : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁)) (hR₁ : 1 < R₁)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k)
    {p : ℤ × ℤ} (hp : p ∈ omegaGrid d k) :
    planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p) = 0 := by
  have hmem : dyadicCenter k p ∈ ⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2 := by
    have h1 : dyadicCenter k p ∈ ⋃ r ∈ omegaGrid d k, dyadicSquare k r :=
      Set.mem_biUnion hp (dyadicCenter_mem_square k p)
    unfold omegaGrid at h1
    rw [biUnion_gridRefineSet_eq hk, biUnion_gridRefine_eq (fun q hq ↦ by
      have := d.cc.hM q (d.cc.hS_Ω_sub hq); omega)] at h1
    exact h1
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hzq⟩
  have htouch : ∃ q' ∈ d.cc.sOmega, sqTouch q q' :=
    ⟨q, hq, ⟨dyadicCenter q.1 q.2, dyadicCenter_mem_square q.1 q.2,
      dyadicCenter_mem_square q.1 q.2⟩⟩
  have hB₁_ge := (d.hB₂_touch q (d.cc.hS_Ω_sub hq) htouch _ hzq).2
  have hball : dyadicCenter k p ∈ ball (0 : ℂ) R₁ :=
    ball_subset_ball hR₁.le (mem_diskGrid_iff.mp (omegaGrid_subset_diskGrid d hk hp))
  exact planarLaplacian_truncLogPotential_eq_zero_of_gt hδ0 u₁ A₁ hB₁ hball (by linarith)

/-! ### Section 4: Uniform `δ`-Only Bound on `F_η` and Main Potential Family -/

/-- Explicit `δ`-only upper bound on the discrete Neumann potential `F_η`. -/
@[expose] public def potentialBound (δ : ℝ) : ℝ :=
  2 * (Real.log (4 / δ) + 1) * Real.log (8 / δ) / Real.log 4

public lemma potentialBound_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < potentialBound δ := by
  unfold potentialBound
  have h1 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h2 : 0 < Real.log (8 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

/-- Distance between centers of 4-adjacent level-`k` cells equals `dyadicSide k`. -/
private lemma norm_dyadicCenter_sub_of_adj4 (k : ℕ) {p q : ℤ × ℤ} (hadj : gridAdj4 p q) :
    ‖dyadicCenter k p - dyadicCenter k q‖ = dyadicSide k := by
  have hside := dyadicSide_pos k
  have hsq : ‖dyadicCenter k p - dyadicCenter k q‖ ^ 2 = (dyadicSide k) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, wCenter_def]
    have h1 : ((p.1 : ℝ) + 1 / 2) * dyadicSide k - ((q.1 : ℝ) + 1 / 2) * dyadicSide k =
        ((p.1 - q.1 : ℤ) : ℝ) * dyadicSide k := by push_cast; ring
    have h2 : ((p.2 : ℝ) + 1 / 2) * dyadicSide k - ((q.2 : ℝ) + 1 / 2) * dyadicSide k =
        ((p.2 - q.2 : ℤ) : ℝ) * dyadicSide k := by push_cast; ring
    rw [h1, h2, ← sq, ← sq, mul_pow, mul_pow]
    rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have har : ((p.1 - q.1 : ℤ) : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, show |((p.1 - q.1 : ℤ) : ℝ)| = 1 by exact_mod_cast ha]; norm_num
      have hbr : ((p.2 - q.2 : ℤ) : ℝ) = 0 := by exact_mod_cast (sub_eq_zero.mpr hb)
      rw [har, hbr]; ring
    · have har : ((p.1 - q.1 : ℤ) : ℝ) = 0 := by exact_mod_cast (sub_eq_zero.mpr ha)
      have hbr : ((p.2 - q.2 : ℤ) : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, show |((p.2 - q.2 : ℤ) : ℝ)| = 1 by exact_mod_cast hb]; norm_num
      rw [har, hbr]; ring
  nlinarith [norm_nonneg (dyadicCenter k p - dyadicCenter k q), hside]

/-- Boundary neighbor of `omegaGrid d k` lies in `dyadicDilateQuarter` of a square in `S_Ω`,
hence has `‖B₁‖ ≥ (3 / 4) * δ` and `‖B₂‖ < 2 * contourEps δ`. -/
private lemma adj_omegaGrid_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ + 4 ≤ k)
    {p q : ℤ × ℤ} (hq : q ∈ omegaGrid d k) (hadj : gridAdj4 p q) :
    (3 / 4 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ (dyadicCenter k p)‖ ∧
    ‖blaschkeProduct u₂ A₂.val (dyadicCenter k p)‖ < 2 * contourEps δ := by
  have hkM : d.cc.M₀ ≤ k := by omega
  have hmem : dyadicCenter k q ∈ ⋃ s ∈ d.cc.sOmega, dyadicSquare s.1 s.2 := by
    have h1 : dyadicCenter k q ∈ ⋃ r ∈ omegaGrid d k, dyadicSquare k r :=
      Set.mem_biUnion hq (dyadicCenter_mem_square k q)
    unfold omegaGrid at h1
    rw [biUnion_gridRefineSet_eq hkM, biUnion_gridRefine_eq (fun s hs ↦ by
      have := d.cc.hM s (d.cc.hS_Ω_sub hs); omega)] at h1
    exact h1
  rcases Set.mem_iUnion₂.mp hmem with ⟨s, hsΩ, hqs⟩
  have hsW : s ∈ d.cc.wAll := d.cc.hS_Ω_sub hsΩ
  have hsM : s.1 + 8 ≤ d.cc.M₀ := d.cc.hM s hsW
  have hside_le : dyadicSide k ≤ (1 / 8 : ℝ) * dyadicSide s.1 := by
    have h1 : dyadicSide k ≤ dyadicSide (s.1 + 3) := dyadicSide_anti (by omega)
    rw [dyadicSide_succ, dyadicSide_succ, dyadicSide_succ] at h1; linarith
  have hdist : ‖dyadicCenter k p - dyadicCenter k q‖ = dyadicSide k :=
    norm_dyadicCenter_sub_of_adj4 k hadj
  have hre_le : |(dyadicCenter k p).re - (dyadicCenter k q).re| ≤ dyadicSide k := by
    rw [← Complex.sub_re, ← hdist]; exact Complex.abs_re_le_norm _
  have him_le : |(dyadicCenter k p).im - (dyadicCenter k q).im| ≤ dyadicSide k := by
    rw [← Complex.sub_im, ← hdist]; exact Complex.abs_im_le_norm _
  have hpdil : dyadicCenter k p ∈ dyadicDilateQuarter s.1 s.2 := by
    rcases abs_le.mp hre_le with ⟨hx1, hx2⟩
    rcases abs_le.mp him_le with ⟨hy1, hy2⟩
    have hspos : 0 < dyadicSide s.1 := dyadicSide_pos s.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hqs.1, hside_le, hspos,
        show ((s.2.1 : ℝ) - 1 / 4) * dyadicSide s.1 =
          (s.2.1 : ℝ) * dyadicSide s.1 - (1 / 4) * dyadicSide s.1 by ring]
    · linarith [hqs.2.1, hside_le, hspos,
        show ((s.2.1 : ℝ) + 5 / 4) * dyadicSide s.1 =
          ((s.2.1 : ℝ) + 1) * dyadicSide s.1 + (1 / 4) * dyadicSide s.1 by ring]
    · linarith [hqs.2.2.1, hside_le, hspos,
        show ((s.2.2 : ℝ) - 1 / 4) * dyadicSide s.1 =
          (s.2.2 : ℝ) * dyadicSide s.1 - (1 / 4) * dyadicSide s.1 by ring]
    · linarith [hqs.2.2.2, hside_le, hspos,
        show ((s.2.2 : ℝ) + 5 / 4) * dyadicSide s.1 =
          ((s.2.2 : ℝ) + 1) * dyadicSide s.1 + (1 / 4) * dyadicSide s.1 by ring]
  have htouch : ∃ s' ∈ d.cc.sOmega, sqTouch s s' :=
    ⟨s, hsΩ, ⟨dyadicCenter s.1 s.2, dyadicCenter_mem_square s.1 s.2,
      dyadicCenter_mem_square s.1 s.2⟩⟩
  have hB₁_ge := (d.hB₁_touch_dilate s hsW htouch _ hpdil).2
  have hB₂_lt : ‖blaschkeProduct u₂ A₂.val (dyadicCenter k p)‖ < 2 * contourEps δ := by
    have hA₂' : IsUnitDiscBlaschkeZeros A₂.val :=
      isUnitDiscBlaschkeZeros_iff.mpr fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)
    have hB₂_diff := differentiableOn_blaschkeProduct_ball u₂ hA₂'
    have hB₂_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖blaschkeProduct u₂ A₂.val z‖ ≤ 1 :=
      fun z hz ↦ norm_blaschkeProduct_le_one u₂ hA₂' hz
    have hqb : dyadicCenter k q ∈ ball (0 : ℂ) 1 :=
      isWhitneySub_subset_ball (d.cc.hW s hsW) hqs
    have h1q : 0 < 1 - ‖dyadicCenter k q‖ := sub_pos.mpr (mem_ball_zero_iff.mp hqb)
    have hlow := (isWhitneySub_bounds (d.cc.hW s hsW) hqs).1
    have h2m_ge : (128 : ℝ) ≤ (2 : ℝ) ^ contourSubdiv δ := contourSubdiv_pow_ge hδ0 hδ1
    have hd_half : ‖dyadicCenter k p - dyadicCenter k q‖ ≤ (1 - ‖dyadicCenter k q‖) / 2 := by
      rw [hdist]; nlinarith only [hlow, hside_le, h2m_ge, dyadicSide_pos s.1]
    have hosc := norm_sub_le_of_holo_ball hB₂_diff hB₂_le1 hqb hd_half
    have hosc_lt : (4 / (1 - ‖dyadicCenter k q‖)) * ‖dyadicCenter k p - dyadicCenter k q‖ <
        (1 / 2 : ℝ) * contourEps δ := by
      rw [hdist]
      have hmul_eq : (4 / (1 - ‖dyadicCenter k q‖)) * dyadicSide k =
          (4 * dyadicSide k) / (1 - ‖dyadicCenter k q‖) := by ring
      rw [hmul_eq, div_lt_iff₀ h1q]
      have hpow_gt : 128 < contourEps1 δ * (2 : ℝ) ^ contourSubdiv δ := by
        have := contourSubdiv_pow_gt δ
        rwa [div_lt_iff₀ (contourEps1_pos hδ0), mul_comm] at this
      have heps1_le : contourEps1 δ ≤ contourEps δ := contourEps1_le_eps hδ0 hδ1
      have hlow_eps : 7 * (contourEps δ * (2 : ℝ) ^ contourSubdiv δ) * dyadicSide s.1 ≤
          contourEps δ * (1 - ‖dyadicCenter k q‖) := by
        have := mul_le_mul_of_nonneg_left hlow (contourEps_pos hδ0).le; linarith
      have hpow_eps : 128 < contourEps δ * (2 : ℝ) ^ contourSubdiv δ := by
        nlinarith [hpow_gt, heps1_le, pow_pos (by norm_num : (0 : ℝ) < 2) (contourSubdiv δ)]
      nlinarith only [hside_le, hlow_eps, hpow_eps, dyadicSide_pos s.1]
    have hB₂q := d.hB₂_Ω s hsΩ _ hqs
    have htri : ‖blaschkeProduct u₂ A₂.val (dyadicCenter k p)‖ ≤
        ‖blaschkeProduct u₂ A₂.val (dyadicCenter k q)‖ +
        ‖blaschkeProduct u₂ A₂.val (dyadicCenter k p) -
          blaschkeProduct u₂ A₂.val (dyadicCenter k q)‖ := by
      have := norm_add_le (blaschkeProduct u₂ A₂.val (dyadicCenter k q))
        (blaschkeProduct u₂ A₂.val (dyadicCenter k p) -
          blaschkeProduct u₂ A₂.val (dyadicCenter k q))
      rwa [add_sub_cancel] at this
    linarith
  exact ⟨hB₁_ge, hB₂_lt⟩

/-- Any fine grid point `q ∉ omegaGrid d k` has its center outside `K_Ω`. -/
public lemma dyadicCenter_not_mem_omega_of_not_mem {δ : ℝ} {u₁ u₂ : Circle}
    {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k)
    {q : ℤ × ℤ} (hq : q ∉ omegaGrid d k) :
    dyadicCenter k q ∉ ⋃ s ∈ d.cc.sOmega, dyadicSquare s.1 s.2 := by
  intro hmem
  have h1 : dyadicCenter k q ∈ ⋃ r ∈ omegaGrid d k, dyadicSquare k r := by
    unfold omegaGrid
    rwa [biUnion_gridRefineSet_eq hk, biUnion_gridRefine_eq (fun s hs ↦ by
      have := d.cc.hM s (d.cc.hS_Ω_sub hs); omega)]
  rcases Set.mem_iUnion₂.mp h1 with ⟨r, hr, hqr⟩
  have hne : q ≠ r := fun h ↦ hq (h ▸ hr)
  have hopen := dyadicCenter_mem_openSquare k q
  have hside := dyadicSide_pos k
  rcases hqr with ⟨hx1, hx2, hy1, hy2⟩
  rcases hopen with ⟨ox1, ox2, oy1, oy2⟩
  have hx_eq : q.1 = r.1 := by
    have h1' : (r.1 : ℝ) < (q.1 : ℝ) + 1 := by nlinarith
    have h2' : (q.1 : ℝ) < (r.1 : ℝ) + 1 := by nlinarith
    have h1i : r.1 < q.1 + 1 := by exact_mod_cast h1'
    have h2i : q.1 < r.1 + 1 := by exact_mod_cast h2'
    omega
  have hy_eq : q.2 = r.2 := by
    have h1' : (r.2 : ℝ) < (q.2 : ℝ) + 1 := by nlinarith
    have h2' : (q.2 : ℝ) < (r.2 : ℝ) + 1 := by nlinarith
    have h1i : r.2 < q.2 + 1 := by exact_mod_cast h1'
    have h2i : q.2 < r.2 + 1 := by exact_mod_cast h2'
    omega
  exact hne (Prod.ext hx_eq hy_eq)

/-- Barrier comparison bound `|U p - u₀ (dyadicCenter k p)| ≤ (C₁ + 4 * C₄) * η` on `diskGrid k`. -/
private lemma discrete_U_val_bound {δ R_mid : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ : Circle} {A₁ : Multiset ℂ} (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1)
    {C₁ C₄ : ℝ} (hC₁ : 0 ≤ C₁) (hC₄ : 0 ≤ C₄)
    (hu₀_lip : ∀ z w : ℂ, z ∈ closedBall (0 : ℂ) R_mid → w ∈ closedBall (0 : ℂ) R_mid →
      |truncLogPotential δ u₁ A₁ z - truncLogPotential δ u₁ A₁ w| ≤ C₁ * ‖z - w‖)
    {k : ℕ} (hη_Rmid : dyadicSide k ≤ (R_mid - 1) / 2) (hη_quarter : dyadicSide k ≤ 1 / 4)
    {U : ℤ × ℤ → ℝ} (hU_out : ∀ p ∉ diskGrid k, U p = 0)
    (hU_lap : ∀ p ∈ diskGrid k,
      discLap U p = (dyadicSide k) ^ 2 *
        planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p))
    (hlap_err : ∀ p ∈ diskGrid k,
      |discLap (fun q ↦ truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p -
        (dyadicSide k) ^ 2 * planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p)| ≤
        C₄ * (dyadicSide k) ^ 4) :
    ∀ p ∈ diskGrid k,
      |U p - truncLogPotential δ u₁ A₁ (dyadicCenter k p)| ≤ (C₁ + 4 * C₄) * dyadicSide k := by
  classical
  set u₀ : ℂ → ℝ := truncLogPotential δ u₁ A₁
  set η : ℝ := dyadicSide k
  have hη_pos : 0 < η := dyadicSide_pos k
  let e : ℤ × ℤ → ℝ := fun p ↦ U p - u₀ (dyadicCenter k p)
  have he_bdry : ∀ q ∉ diskGrid k, (∃ p ∈ diskGrid k, gridAdj4 p q) → |e q| ≤ C₁ * η := by
    intro q hq ⟨p, hp, hadj⟩
    have hpn : ‖dyadicCenter k p‖ < 1 := mem_ball_zero_iff.mp (mem_diskGrid_iff.mp hp)
    have hqn_ge : 1 ≤ ‖dyadicCenter k q‖ := by
      have := mt mem_diskGrid_iff.mpr hq; rw [mem_ball_zero_iff] at this; linarith
    have hdist : ‖dyadicCenter k q - dyadicCenter k p‖ = η :=
      norm_dyadicCenter_sub_of_adj4 k (gridAdj4_symm.mp hadj)
    have hqn_lt : ‖dyadicCenter k q‖ < 1 + η := by
      have htri :
          ‖dyadicCenter k q‖ ≤ ‖dyadicCenter k p‖ + ‖dyadicCenter k q - dyadicCenter k p‖ := by
        have := norm_add_le (dyadicCenter k p) (dyadicCenter k q - dyadicCenter k p)
        rwa [add_sub_cancel] at this
      linarith
    have hqn_pos : 0 < ‖dyadicCenter k q‖ := by linarith
    let w : ℂ := ((‖dyadicCenter k q‖⁻¹ : ℝ) : ℂ) * dyadicCenter k q
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hqn_pos.le),
        inv_mul_cancel₀ hqn_pos.ne']
    have hu₀w : u₀ w = 0 := truncLogPotential_eq_zero_of_norm_one hδ0 hδ1 u₁ hA₁ hw_norm
    have hqw : ‖dyadicCenter k q - w‖ ≤ η := by
      have hsub : dyadicCenter k q - w =
          (((‖dyadicCenter k q‖ - 1) / ‖dyadicCenter k q‖ : ℝ) : ℂ) * dyadicCenter k q := by
        dsimp [w]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hqn_pos.ne']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hqn_pos,
        div_mul_cancel₀ _ hqn_pos.ne', abs_of_nonneg (by linarith)]
      linarith
    have hq_mem : dyadicCenter k q ∈ closedBall (0 : ℂ) R_mid :=
      mem_closedBall_zero_iff.mpr (by linarith)
    have hw_mem : w ∈ closedBall (0 : ℂ) R_mid :=
      mem_closedBall_zero_iff.mpr (by rw [hw_norm]; linarith)
    have hlip := hu₀_lip _ w hq_mem hw_mem
    rw [hu₀w, sub_zero] at hlip
    dsimp [e]; rw [hU_out q hq, zero_sub, abs_neg]
    exact hlip.trans (mul_le_mul_of_nonneg_left hqw hC₁)
  let e' : ℤ × ℤ → ℝ := fun q ↦
    if q ∈ diskGrid k ∨ ∃ p ∈ diskGrid k, gridAdj4 p q then e q else 0
  have he'_lap : ∀ p ∈ diskGrid k, |discLap e' p| ≤ C₄ * η ^ 4 := fun p hp ↦ by
    have heq : discLap e' p = discLap e p := by
      rw [discLap_eq, discLap_eq]
      have hnb : ∀ r, gridAdj4 p r → e' r = e r := fun r hr ↦ by
        have hcond : r ∈ diskGrid k ∨ ∃ q ∈ diskGrid k, gridAdj4 q r := Or.inr ⟨p, hp, hr⟩
        simp only [e', hcond, ↓reduceIte]
      have hp' : e' p = e p := by simp [e', hp]
      rw [hp', hnb (p.1 + 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
        hnb (p.1 - 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
        hnb (p.1, p.2 + 1) (Or.inr ⟨rfl, by norm_num⟩),
        hnb (p.1, p.2 - 1) (Or.inr ⟨rfl, by norm_num⟩)]
    rw [heq]
    have hdiff : discLap e p = -(discLap (fun q ↦ u₀ (dyadicCenter k q)) p -
        η ^ 2 * planarLaplacian u₀ (dyadicCenter k p)) := by
      dsimp [e]; rw [discLap_sub, hU_lap p hp]; ring
    rw [hdiff, abs_neg]
    exact hlap_err p hp
  let bar : ℤ × ℤ → ℝ := fun q ↦
    if ‖dyadicCenter k q‖ ≤ 2 then C₁ * η + C₄ * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) else C₁ * η
  have hbar_lap : ∀ p ∈ diskGrid k, discLap bar p = -4 * C₄ * η ^ 4 := fun p hp ↦ by
    have hnorm2 : ∀ r, (r = p ∨ gridAdj4 p r) → ‖dyadicCenter k r‖ ≤ 2 := fun r hr ↦ by
      have hpn : ‖dyadicCenter k p‖ < 1 := mem_ball_zero_iff.mp (mem_diskGrid_iff.mp hp)
      rcases hr with rfl | hadj
      · linarith
      · have hd : ‖dyadicCenter k r - dyadicCenter k p‖ = η :=
          norm_dyadicCenter_sub_of_adj4 k (gridAdj4_symm.mp hadj)
        have htri :
            ‖dyadicCenter k r‖ ≤ ‖dyadicCenter k p‖ + ‖dyadicCenter k r - dyadicCenter k p‖ := by
          have := norm_add_le (dyadicCenter k p) (dyadicCenter k r - dyadicCenter k p)
          rwa [add_sub_cancel] at this
        linarith
    let bar0 : ℤ × ℤ → ℝ := fun q ↦ C₁ * η + C₄ * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2)
    have heq : discLap bar p = discLap bar0 p := by
      rw [discLap_eq, discLap_eq]
      simp only [bar, bar0, hnorm2 p (Or.inl rfl),
        hnorm2 (p.1 + 1, p.2) (Or.inr (Or.inl ⟨by norm_num, rfl⟩)),
        hnorm2 (p.1 - 1, p.2) (Or.inr (Or.inl ⟨by norm_num, rfl⟩)),
        hnorm2 (p.1, p.2 + 1) (Or.inr (Or.inr ⟨rfl, by norm_num⟩)),
        hnorm2 (p.1, p.2 - 1) (Or.inr (Or.inr ⟨rfl, by norm_num⟩)), ↓reduceIte]
    rw [heq]
    have hsplit : bar0 = fun q ↦ (C₁ * η + 4 * C₄ * η ^ 2) +
        (-(C₄ * η ^ 2)) * ‖dyadicCenter k q‖ ^ 2 := by ext q; dsimp [bar0]; ring
    rw [hsplit, discLap_add, discLap_const, discLap_smul, discLap_normSq_dyadicCenter]
    ring
  have hbar_ge : ∀ q, C₁ * η ≤ bar q := fun q ↦ by
    dsimp [bar]; split_ifs with h2
    · have h4 : 0 ≤ 4 - ‖dyadicCenter k q‖ ^ 2 := by nlinarith [norm_nonneg (dyadicCenter k q)]
      have hterm : 0 ≤ C₄ * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) := by positivity
      linarith
    · exact le_rfl
  have hbar_le : ∀ q, bar q ≤ (C₁ + 4 * C₄) * η := fun q ↦ by
    dsimp [bar]; split_ifs
    · have hη1 : η ≤ 1 := by linarith
      have h4 : 4 - ‖dyadicCenter k q‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖dyadicCenter k q‖]
      have h1 : C₄ * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) ≤ C₄ * η ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h2 : C₄ * η ^ 2 * 4 ≤ 4 * C₄ * η := by
        have hsq : η ^ 2 ≤ η := by nlinarith [hη_pos, hη1]
        nlinarith [hC₄, hsq]
      linarith
    · have h4 : 0 ≤ 4 * C₄ * η := by positivity
      linarith
  have hC₄η4 : 0 ≤ C₄ * η ^ 4 := by positivity
  intro p hp
  have hup : e' p ≤ bar p := discLap_le_of_ge (V := diskGrid k)
    (fun q hq ↦ by
      rw [hbar_lap q hq]
      linarith [(abs_le.mp (he'_lap q hq)).1, hC₄η4])
    (fun q hq ↦ by
      dsimp [e']; split_ifs with hcond
      · rcases hcond with h1 | h2
        · exact absurd h1 hq
        · exact ((abs_le.mp (he_bdry q hq h2)).2).trans (hbar_ge q)
      · exact (mul_nonneg hC₁ hη_pos.le).trans (hbar_ge q)) p hp
  have hlo : -e' p ≤ bar p := discLap_le_of_ge (V := diskGrid k) (u := fun x ↦ -e' x)
    (fun q hq ↦ by
      have hneg : discLap (fun x ↦ -e' x) q = -discLap e' q := by
        simpa using discLap_smul (-1) e' q
      rw [hbar_lap q hq, hneg]
      linarith [(abs_le.mp (he'_lap q hq)).2, hC₄η4])
    (fun q hq ↦ by
      dsimp [e']; split_ifs with hcond
      · rcases hcond with h1 | h2
        · exact absurd h1 hq
        · linarith [(abs_le.mp (he_bdry q hq h2)).1, hbar_ge q]
      · rw [neg_zero]; exact (mul_nonneg hC₁ hη_pos.le).trans (hbar_ge q)) p hp
  have hp' : e' p = e p := by simp [e', hp]
  rw [hp'] at hup hlo
  exact abs_le.mpr ⟨by linarith [hbar_le p], by linarith [hbar_le p]⟩

/-- Helper: build `U_η` and establish its `O(η)` value and `O(η²)` interior gradient accuracy. -/
private lemma exists_discrete_U_bounds {δ R₁ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hR₁ : 1 < R₁)
    (hB₁ : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁))
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    ∃ K₁ : ℕ, d.cc.M₀ + 4 ≤ K₁ ∧ ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ k ≥ K₁, ∃ U : ℤ × ℤ → ℝ,
        (∀ p ∉ diskGrid k, U p = 0) ∧
        (∀ p ∈ diskGrid k,
          discLap U p = (dyadicSide k) ^ 2 *
            planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p)) ∧
        (∀ p, U p ≤ 0) ∧
        (∀ p ∈ diskGrid k,
          |U p - truncLogPotential δ u₁ A₁ (dyadicCenter k p)| ≤ C_u * dyadicSide k) ∧
        (∀ p, ‖dyadicCenter k p‖ ≤ (3 + d.r₀) / 4 →
          |discDx (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2 ∧
          |discDy (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2) := by
  set u₀ : ℂ → ℝ := truncLogPotential δ u₁ A₁
  set R_mid : ℝ := (1 + R₁) / 2
  have hR_mid_gt : 1 < R_mid := by dsimp [R_mid]; linarith
  have hR_mid_lt : R_mid < R₁ := by dsimp [R_mid]; linarith
  have hu₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) u₀ (ball (0 : ℂ) R₁) :=
    contDiffOn_truncLogPotential hδ0 u₁ A₁ hB₁
  obtain ⟨ρ₄, hρ₄, C₄, hC₄, hlap_err⟩ := exists_discLap_error_on_compact isOpen_ball
    (isCompact_closedBall (0 : ℂ) 1) (closedBall_subset_ball hR₁) hu₀_sm
  have hfd_cont : ContinuousOn (fderiv ℝ u₀) (closedBall (0 : ℂ) R_mid) :=
    (hu₀_sm.fderiv_of_isOpen isOpen_ball
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).continuousOn.mono
      (closedBall_subset_ball hR_mid_lt)
  obtain ⟨C₁', hC₁'⟩ := (isCompact_closedBall (0 : ℂ) R_mid).exists_bound_of_continuousOn hfd_cont
  let C₁ : ℝ := max 0 C₁'
  have hC₁ : 0 ≤ C₁ := le_max_left _ _
  have hu₀_lip : ∀ z w : ℂ, z ∈ closedBall (0 : ℂ) R_mid → w ∈ closedBall (0 : ℂ) R_mid →
      |u₀ z - u₀ w| ≤ C₁ * ‖z - w‖ := by
    intro z w hz hw
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := C₁)
      (fun x hx ↦ ((hu₀_sm.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball hR_mid_lt hx))))
      (fun x hx ↦ (hC₁' x hx).trans (le_max_right _ _))
      (convex_closedBall (0 : ℂ) R_mid) hw hz
    simpa [Real.norm_eq_abs] using hmvt
  let gap : ℝ := (1 - d.r₀) / 16
  have hgap : 0 < gap := by dsimp [gap]; linarith [d.hr₀_lt]
  let ρ_all : ℝ := min (min ρ₄ ((R_mid - 1) / 2)) (min (1 / 4) (gap / 8))
  have hρ_all : 0 < ρ_all := lt_min (lt_min hρ₄ (by linarith)) (lt_min (by norm_num) (by linarith))
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hρ_all (by norm_num : (2 : ℝ)⁻¹ < 1)
  let K₁ : ℕ := max (d.cc.M₀ + 4) k₀
  let C_e : ℝ := C₁ + 4 * C₄
  have hC_e : 0 ≤ C_e := by dsimp [C_e]; positivity
  let C_u : ℝ := max C_e (30000 * C_e * (2 / gap) + 16000 * C₄ * gap ^ 2)
  refine ⟨K₁, le_max_left _ _, C_u, hC_e.trans (le_max_left _ _), fun k hk ↦ ?_⟩
  set η : ℝ := dyadicSide k
  have hη_pos : 0 < η := dyadicSide_pos k
  have hη_lt : η < ρ_all :=
    (dyadicSide_anti ((le_max_right _ _).trans hk)).trans_lt (by simpa [dyadicSide_def] using hk₀)
  have hη_ρ₄ : η ≤ ρ₄ := (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hη_Rmid : η ≤ (R_mid - 1) / 2 :=
    (hη_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hη_quarter : η ≤ 1 / 4 :=
    (hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hη_gap : η ≤ gap / 8 :=
    (hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  obtain ⟨U, hU_out, hU_lap⟩ := exists_discLap_dirichlet (diskGrid k)
    (fun p ↦ η ^ 2 * planarLaplacian u₀ (dyadicCenter k p)) (fun _ ↦ 0)
  have hU_nonpos : ∀ p, U p ≤ 0 := fun p ↦ by
    by_cases hp : p ∈ diskGrid k
    · exact discLap_le_of_ge (V := diskGrid k) (u := U) (v := fun _ ↦ 0)
        (fun q hq ↦ by
          rw [discLap_const, hU_lap q hq]
          have hqb : dyadicCenter k q ∈ ball (0 : ℂ) R₁ :=
            ball_subset_ball hR₁.le (mem_diskGrid_iff.mp hq)
          exact mul_nonneg (sq_nonneg η)
            (planarLaplacian_truncLogPotential_nonneg hδ0 u₁ A₁ hB₁ hqb))
        (fun q hq ↦ by rw [hU_out q hq]) p hp
    · rw [hU_out p hp]
  have he_abs : ∀ p ∈ diskGrid k, |U p - u₀ (dyadicCenter k p)| ≤ C_e * η :=
    discrete_U_val_bound hδ0 hδ1 hA₁ hC₁ hC₄ hu₀_lip hη_Rmid hη_quarter hU_out hU_lap
      (fun p hp ↦ hlap_err k hη_ρ₄ p (ball_subset_closedBall (mem_diskGrid_iff.mp hp)))
  refine ⟨U, hU_out, hU_lap, hU_nonpos, fun p hp ↦
      (he_abs p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le),
    fun p hp ↦ ?_⟩
  let e : ℤ × ℤ → ℝ := fun q ↦ U q - u₀ (dyadicCenter k q)
  let R_int : ℤ := ⌊gap / η⌋
  have hR_ge2 : 2 ≤ R_int := by
    have : (2 : ℝ) ≤ gap / η := by rw [le_div_iff₀ hη_pos]; linarith
    exact Int.le_floor.mpr this
  have hR_le : (R_int : ℝ) ≤ gap / η := Int.floor_le _
  have hR_ge_half : gap / (2 * η) ≤ (R_int : ℝ) := by
    have hlt := Int.lt_floor_add_one (gap / η)
    have h1 : (8 : ℝ) ≤ gap / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : (gap / η) / 2 ≤ gap / η - 1 := by linarith
    have h3 : (gap / η) / 2 = gap / (2 * η) := by ring
    linarith
  have hbox_sub : ∀ q ∈ discBox p R_int, q ∈ diskGrid k := fun q hq ↦ by
    rw [mem_diskGrid_iff, mem_ball_zero_iff]
    rcases Finset.mem_product.mp hq with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    have hdx : |(dyadicCenter k q).re - (dyadicCenter k p).re| ≤ gap := by
      have : (dyadicCenter k q).re - (dyadicCenter k p).re = ((q.1 - p.1 : ℤ) : ℝ) * η := by
        simp [wCenter_def]; ring
      rw [this, abs_mul, abs_of_pos hη_pos]
      have h1 : |((q.1 - p.1 : ℤ) : ℝ)| ≤ (R_int : ℝ) := by
        exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
      have h2 := mul_le_mul_of_nonneg_right (h1.trans hR_le) hη_pos.le
      rwa [div_mul_cancel₀ _ hη_pos.ne'] at h2
    have hdy : |(dyadicCenter k q).im - (dyadicCenter k p).im| ≤ gap := by
      have : (dyadicCenter k q).im - (dyadicCenter k p).im = ((q.2 - p.2 : ℤ) : ℝ) * η := by
        simp [wCenter_def]; ring
      rw [this, abs_mul, abs_of_pos hη_pos]
      have h1 : |((q.2 - p.2 : ℤ) : ℝ)| ≤ (R_int : ℝ) := by
        exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
      have h2 := mul_le_mul_of_nonneg_right (h1.trans hR_le) hη_pos.le
      rwa [div_mul_cancel₀ _ hη_pos.ne'] at h2
    have hdist : ‖dyadicCenter k q - dyadicCenter k p‖ ≤ 2 * gap := by
      have hsq : ‖dyadicCenter k q - dyadicCenter k p‖ ^ 2 ≤ (2 * gap) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have h1 := abs_le.mp hdx
        have h2 := abs_le.mp hdy
        nlinarith
      nlinarith [norm_nonneg (dyadicCenter k q - dyadicCenter k p), hgap]
    have htri :
        ‖dyadicCenter k q‖ ≤ ‖dyadicCenter k p‖ + ‖dyadicCenter k q - dyadicCenter k p‖ := by
      have := norm_add_le (dyadicCenter k p) (dyadicCenter k q - dyadicCenter k p)
      rwa [add_sub_cancel] at this
    dsimp [gap] at hdist; linarith [d.hr₀_lt]
  have hgrad := abs_discGrad_le_of_discLap_bound hR_ge2 (M := C_e * η) (D := C₄ * η ^ 4)
    (by positivity) (by positivity)
    (fun q hq ↦ he_abs q (hbox_sub q hq))
    (fun q hq ↦ by
      have hqG := hbox_sub q hq
      have hdiff : discLap e q = -(discLap (fun r ↦ u₀ (dyadicCenter k r)) q -
          η ^ 2 * planarLaplacian u₀ (dyadicCenter k q)) := by
        dsimp [e]; rw [discLap_sub, hU_lap q hqG]; ring
      rw [hdiff, abs_neg]
      exact hlap_err k hη_ρ₄ q (ball_subset_closedBall (mem_diskGrid_iff.mp hqG)))
  have hterm1 : 30000 * (C_e * η) / (R_int : ℝ) ≤ 30000 * C_e * (2 / gap) * η ^ 2 := by
    have hR_pos : (0 : ℝ) < (R_int : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R_int)
    rw [div_le_iff₀ hR_pos]
    have h1 : 30000 * C_e * (2 / gap) * η ^ 2 * (gap / (2 * η)) = 30000 * (C_e * η) := by
      field_simp [hgap.ne', hη_pos.ne']
    have h2 : 30000 * C_e * (2 / gap) * η ^ 2 * (gap / (2 * η)) ≤
        30000 * C_e * (2 / gap) * η ^ 2 * (R_int : ℝ) :=
      mul_le_mul_of_nonneg_left hR_ge_half (by positivity)
    linarith
  have hterm2 : 16000 * (C₄ * η ^ 4) * (R_int : ℝ) ^ 2 ≤ 16000 * C₄ * gap ^ 2 * η ^ 2 := by
    have hR_sq : (R_int : ℝ) ^ 2 ≤ (gap / η) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast (by omega : (0 : ℤ) ≤ R_int)) hR_le 2
    have h1 := mul_le_mul_of_nonneg_left hR_sq (show 0 ≤ 16000 * (C₄ * η ^ 4) by positivity)
    have h2 : 16000 * (C₄ * η ^ 4) * (gap / η) ^ 2 = 16000 * C₄ * gap ^ 2 * η ^ 2 := by
      field_simp [hη_pos.ne']
    linarith
  have htot : 30000 * (C_e * η) / (R_int : ℝ) + 16000 * (C₄ * η ^ 4) * (R_int : ℝ) ^ 2 ≤
      C_u * η ^ 2 := by
    have hCu_ge : 30000 * C_e * (2 / gap) + 16000 * C₄ * gap ^ 2 ≤ C_u := le_max_right _ _
    nlinarith [sq_nonneg η]
  exact ⟨hgrad.1.trans htot, hgrad.2.trans htot⟩

/-- Scaling property of `planarLaplacian` for smooth functions on an open set. -/
private lemma planarLaplacian_const_mul (c : ℝ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {z : ℂ} (hz : z ∈ U) :
    planarLaplacian (fun w ↦ c * f w) z = c * planarLaplacian f z := by
  have hdir : ∀ v : ℂ,
      fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ c * f u) w v) z v =
        c * fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v := fun v ↦ by
    have hev : (fun w ↦ fderiv ℝ (fun u ↦ c * f u) w v) =ᶠ[𝓝 z]
        fun w ↦ c * fderiv ℝ f w v := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hdiff : DifferentiableAt ℝ f w :=
        (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw)
      rw [fderiv_const_mul hdiff]
      simp
    rw [hev.fderiv_eq]
    have hfd_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z := by
      have hfd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
        hf.fderiv_of_isOpen hU (by simp)
      exact ((hfd_sm.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)).clm_apply
        (differentiableAt_const v)
    rw [fderiv_const_mul hfd_diff]
    simp
  simp only [planarLaplacian_def]
  rw [hdir 1, hdir Complex.I]; ring

/-- Uniform `δ`-only upper bound `F p ≤ potentialBound δ` via maximum-principle comparison on
`V_int` against the harmonic barrier `M * h₂`. -/
private lemma discrete_F_upper_bound {δ R₁ R_b C₁B C₄B C_u θ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 < R₁)
    (hC₁B : 0 ≤ C₁B) (hC₄B : 0 ≤ C₄B)
    (h1subθ : 1 - θ = Real.log 4 / Real.log (8 / δ)) (h1subθ_pos : 0 < 1 - θ)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hB₁_diff : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁))
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hkM4 : d.cc.M₀ + 4 ≤ k)
    (hη_Rb : dyadicSide k ≤ R_b - 1) (hη_quarter : dyadicSide k ≤ 1 / 4)
    (hη_err : C₁B * dyadicSide k + 4 * C₄B * (dyadicSide k) ^ 2 ≤ (1 - θ) / 2)
    (hη_Cu : C_u * dyadicSide k ≤ 1)
    (hh₂_bdry : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_b →
      |Real.log ‖blaschkeProduct u₂ A₂.val z‖ / Real.log (2 * contourEps δ)| ≤ C₁B * (‖z‖ - 1))
    (hh₂_lap_err : ∀ p ∈ diskGrid k, p ∉ omegaGrid d k →
      |discLap (fun q ↦ Real.log ‖blaschkeProduct u₂ A₂.val (dyadicCenter k q)‖ /
        Real.log (2 * contourEps δ)) p| ≤ C₄B * (dyadicSide k) ^ 4)
    {U F : ℤ × ℤ → ℝ} (hU_out : ∀ p ∉ diskGrid k, U p = 0)
    (hU_lap : ∀ p ∈ diskGrid k,
      discLap U p = (dyadicSide k) ^ 2 *
        planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p))
    (hU_nonpos : ∀ p, U p ≤ 0)
    (hU_err : ∀ p ∈ diskGrid k,
      |U p - truncLogPotential δ u₁ A₁ (dyadicCenter k p)| ≤ C_u * dyadicSide k)
    (hF_out : ∀ p ∉ vGrid d k, F p = 0)
    (hF_lap : ∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p)
    (hF_nn : ∀ p, 0 ≤ F p)
    (hU_lap_nn : ∀ p ∈ diskGrid k, 0 ≤ discLap U p) :
    ∀ p, F p ≤ potentialBound δ := by
  classical
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  set B₂ : ℂ → ℂ := blaschkeProduct u₂ A₂.val
  set ε : ℝ := contourEps δ
  set ε₁ : ℝ := contourEps1 δ
  set η : ℝ := dyadicSide k
  have hη_pos : 0 < η := dyadicSide_pos k
  have hkM : d.cc.M₀ ≤ k := by omega
  have hdisj : Disjoint (omegaGrid d k) (vGrid d k) := Finset.disjoint_sdiff
  have hreach : VReachBdry (omegaGrid d k) (vGrid d k) := vReachBdry_vGrid d hkM
  have h2ε_lt1 : 2 * ε < 1 := by have := contourEps_le hδ1; linarith
  have hlog2ε_neg : Real.log (2 * ε) < 0 :=
    Real.log_neg (by have := contourEps_pos hδ0; positivity) h2ε_lt1
  let h₂ : ℂ → ℝ := fun z ↦ Real.log ‖B₂ z‖ / Real.log (2 * ε)
  have hθ_eq : θ = Real.log (δ / 2) / Real.log (2 * ε) := by
    have h2ε_eq : 2 * ε = δ / 8 := by dsimp [ε, contourEps_def]; ring
    have hlog8 : Real.log (8 / δ) = -Real.log (δ / 8) := by rw [← Real.log_inv, inv_div]
    have hlog2_diff : Real.log (δ / 8) - Real.log (δ / 2) = -Real.log 4 := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
      congr 1; field_simp [hδ0.ne']; ring
    have hne1 : Real.log (δ / 8) ≠ 0 := by rw [← h2ε_eq]; exact hlog2ε_neg.ne
    have h1 : 1 - Real.log (δ / 2) / Real.log (2 * ε) = Real.log 4 / Real.log (8 / δ) := by
      rw [h2ε_eq, hlog8]; field_simp [hne1]; linarith
    linarith
  by_cases hvne : (vGrid d k).Nonempty
  · obtain ⟨pm, hpmV, hpm_max⟩ := (vGrid d k).exists_max_image F hvne
    set M : ℝ := F pm
    have hM_nn : 0 ≤ M := hF_nn pm
    have hF_le_M : ∀ p, F p ≤ M := fun p ↦ by
      by_cases hp : p ∈ vGrid d k
      · exact hpm_max p hp
      · rw [hF_out p hp]; exact hM_nn
    suffices hM_le : M ≤ potentialBound δ from fun p ↦ (hF_le_M p).trans hM_le
    by_cases hM0 : M = 0
    · rw [hM0]; exact (potentialBound_pos hδ0 hδ1).le
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hex_star : ∃ p_star ∈ vGrid d k,
        F p_star = M ∧ discLapNeu (omegaGrid d k) F p_star < 0 := by
      by_contra hno; push Not at hno
      have hstrict : ∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p < 0 → F p < M :=
        fun p hp hlt ↦ lt_of_le_of_ne (hpm_max p hp) (fun heq ↦ (hno p hp heq).not_gt hlt)
      let S_neg : Finset (ℤ × ℤ) := (vGrid d k).filter fun p ↦ discLapNeu (omegaGrid d k) F p < 0
      let M' : ℝ := if hneS : S_neg.Nonempty then (S_neg.image F).max' (hneS.image F) else 0
      have hM'_lt : M' < M := by
        dsimp [M']; split_ifs with hneS
        · obtain ⟨p, hpS, hp_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hneS.image F))
          rw [← hp_eq]
          exact hstrict p (Finset.mem_filter.mp hpS).1 (Finset.mem_filter.mp hpS).2
        · exact hM_pos
      have hM'_nn : 0 ≤ M' := by
        dsimp [M']; split_ifs with hneS
        · obtain ⟨p, hpS⟩ := hneS
          exact (hF_nn p).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem F hpS))
        · exact le_rfl
      have hle_M' := discLapNeu_le_of_support hdisj hreach (M := M')
        (fun q hq ↦ by rw [hF_lap q hq]; linarith [hU_lap_nn q (Finset.mem_sdiff.mp hq).1])
        (fun q _ hqV ↦ by rw [hF_out q hqV]; exact hM'_nn)
        (fun q hq hlt ↦ by
          have hqS : q ∈ S_neg := Finset.mem_filter.mpr ⟨hq, hlt⟩
          have hneS : S_neg.Nonempty := ⟨q, hqS⟩
          simp only [M', hneS, ↓reduceDIte]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem F hqS)) pm hpmV
      linarith
    obtain ⟨p_star, hp_starV, hp_starM, hp_star_neg⟩ := hex_star
    have hp_star_D : p_star ∈ diskGrid k := (Finset.mem_sdiff.mp hp_starV).1
    have hB₁_star : ‖B₁ (dyadicCenter k p_star)‖ ≤ δ / 2 := by
      by_contra hgt; push Not at hgt
      have h0 := planarLaplacian_truncLogPotential_eq_zero_of_gt hδ0 u₁ A₁ hB₁_diff
        (ball_subset_ball hR₁.le (mem_diskGrid_iff.mp hp_star_D)) hgt
      rw [hF_lap p_star hp_starV, hU_lap p_star hp_star_D, h0, mul_zero, neg_zero] at hp_star_neg
      exact lt_irrefl 0 hp_star_neg
    have hB₂_star : δ / 2 ≤ ‖B₂ (dyadicCenter k p_star)‖ := by
      have hc := hcor (dyadicCenter k p_star) (mem_diskGrid_iff.mp hp_star_D)
      linarith
    let V_int : Finset (ℤ × ℤ) := (vGrid d k).filter fun p ↦
      ∀ q ∈ nbrs4 p, q ∉ omegaGrid d k
    have hp_star_int : p_star ∈ V_int := by
      refine Finset.mem_filter.mpr ⟨hp_starV, fun q hq hqΩ ↦ ?_⟩
      have hge := (adj_omegaGrid_bounds hδ0 hδ1 hA₂ d hkM4 hqΩ (mem_nbrs4_iff.mp hq)).1
      linarith
    let W : ℤ × ℤ → ℝ := fun p ↦ F p + U p
    let W' : ℤ × ℤ → ℝ := fun q ↦
      if q ∈ V_int ∨ ∃ p ∈ V_int, gridAdj4 p q then W q else 0
    have hW'_harm : ∀ p ∈ V_int, discLap W' p = 0 := fun p hp ↦ by
      have hpV : p ∈ vGrid d k := (Finset.mem_filter.mp hp).1
      have hnoΩ : ∀ q ∈ nbrs4 p, q ∉ omegaGrid d k := (Finset.mem_filter.mp hp).2
      have hnb : ∀ r, gridAdj4 p r → W' r = W r := fun r hr ↦ by
        have hcond : r ∈ V_int ∨ ∃ q ∈ V_int, gridAdj4 q r := Or.inr ⟨p, hp, hr⟩
        simp only [W', hcond, ↓reduceIte]
      have heq1 : discLap W' p = discLap W p := by
        rw [discLap_eq, discLap_eq]
        have hp' : W' p = W p := by simp [W', hp]
        rw [hp', hnb (p.1 + 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
          hnb (p.1 - 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
          hnb (p.1, p.2 + 1) (Or.inr ⟨rfl, by norm_num⟩),
          hnb (p.1, p.2 - 1) (Or.inr ⟨rfl, by norm_num⟩)]
      rw [heq1]
      have hneu_eq : nbrsNeu (omegaGrid d k) p = nbrs4 p := by
        simp only [nbrsNeu_def]; ext q; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact hnoΩ q
      have hFlap : discLap F p = discLapNeu (omegaGrid d k) F p := by
        simp only [discLap_def, discLapNeu_def]; rw [hneu_eq]
      dsimp [W]; rw [discLap_add, hFlap, hF_lap p hpV]; ring
    let bar₂ : ℤ × ℤ → ℝ := fun q ↦
      if q ∈ V_int ∨ ∃ p ∈ V_int, gridAdj4 p q then
        M * (h₂ (dyadicCenter k q) + C₁B * η + C₄B * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2))
      else 0
    have hbar₂_lap : ∀ p ∈ V_int, discLap bar₂ p ≤ 0 := fun p hp ↦ by
      let g : ℤ × ℤ → ℝ := fun q ↦
        M * (h₂ (dyadicCenter k q) + C₁B * η + C₄B * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2))
      have heq : discLap bar₂ p = discLap g p := by
        rw [discLap_eq, discLap_eq]
        have hnb : ∀ r, gridAdj4 p r → bar₂ r = g r := fun r hr ↦ by
          have hcond : r ∈ V_int ∨ ∃ q ∈ V_int, gridAdj4 q r := Or.inr ⟨p, hp, hr⟩
          simp only [bar₂, g, hcond, ↓reduceIte]
        have hp' : bar₂ p = g p := by simp [bar₂, g, hp]
        rw [hp', hnb (p.1 + 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
          hnb (p.1 - 1, p.2) (Or.inl ⟨by norm_num, rfl⟩),
          hnb (p.1, p.2 + 1) (Or.inr ⟨rfl, by norm_num⟩),
          hnb (p.1, p.2 - 1) (Or.inr ⟨rfl, by norm_num⟩)]
      rw [heq]
      have hsplit : g = fun q ↦ M * h₂ (dyadicCenter k q) +
          ((M * (C₁B * η + 4 * C₄B * η ^ 2)) +
            (-(M * C₄B * η ^ 2)) * ‖dyadicCenter k q‖ ^ 2) := by ext q; dsimp [g]; ring
      rw [hsplit, discLap_add, discLap_smul, discLap_add, discLap_const, discLap_smul,
        discLap_normSq_dyadicCenter]
      have hpV := (Finset.mem_filter.mp hp).1
      have hle := (abs_le.mp
        (hh₂_lap_err p (Finset.mem_sdiff.mp hpV).1 (Finset.mem_sdiff.mp hpV).2)).2
      have hmul := mul_le_mul_of_nonneg_left hle hM_nn
      have hη4 : -(M * C₄B * η ^ 2) * (4 * (dyadicSide k) ^ 2) = -4 * (M * (C₄B * η ^ 4)) := by
        dsimp [η]; ring
      have hnn4 : 0 ≤ M * (C₄B * η ^ 4) := by positivity
      linarith
    have hW'_le_bar₂_bdry : ∀ q ∉ V_int, W' q ≤ bar₂ q := fun q hq ↦ by
      dsimp [W', bar₂]
      split_ifs with hcond
      · rcases hcond with h1 | ⟨p, hp, hadj⟩
        · exact absurd h1 hq
        · have hpV := (Finset.mem_filter.mp hp).1
          have hq_not_Ω : q ∉ omegaGrid d k :=
            (Finset.mem_filter.mp hp).2 q (mem_nbrs4_iff.mpr hadj)
          have hpn : ‖dyadicCenter k p‖ < 1 :=
            mem_ball_zero_iff.mp (mem_diskGrid_iff.mp (Finset.mem_sdiff.mp hpV).1)
          have hdist : ‖dyadicCenter k q - dyadicCenter k p‖ = η :=
            norm_dyadicCenter_sub_of_adj4 k (gridAdj4_symm.mp hadj)
          have hqn_lt : ‖dyadicCenter k q‖ < 1 + η := by
            have htri : ‖dyadicCenter k q‖ ≤ ‖dyadicCenter k p‖ +
                ‖dyadicCenter k q - dyadicCenter k p‖ := by
              have := norm_add_le (dyadicCenter k p) (dyadicCenter k q - dyadicCenter k p)
              rwa [add_sub_cancel] at this
            linarith
          have h4sq : 0 ≤ 4 - ‖dyadicCenter k q‖ ^ 2 := by
            nlinarith [norm_nonneg (dyadicCenter k q)]
          by_cases hqD : q ∈ diskGrid k
          · have hqV : q ∈ vGrid d k := Finset.mem_sdiff.mpr ⟨hqD, hq_not_Ω⟩
            have hexΩ : ∃ r ∈ nbrs4 q, r ∈ omegaGrid d k := by
              by_contra hno; push Not at hno
              exact hq (Finset.mem_filter.mpr ⟨hqV, hno⟩)
            obtain ⟨r, hrn, hrΩ⟩ := hexΩ
            have hB₂q := (adj_omegaGrid_bounds hδ0 hδ1 hA₂ d hkM4 hrΩ (mem_nbrs4_iff.mp hrn)).2
            have hB₂q_pos : 0 < ‖B₂ (dyadicCenter k q)‖ := by
              have hge := d.hB₂_out _ (mem_diskGrid_iff.mp hqD)
                (dyadicCenter_not_mem_omega_of_not_mem d hkM hq_not_Ω)
              have := contourEps1_pos hδ0
              linarith
            have hh₂q_ge1 : 1 ≤ h₂ (dyadicCenter k q) := by
              dsimp [h₂]
              rw [one_le_div_of_neg hlog2ε_neg]
              exact (Real.log_lt_log hB₂q_pos hB₂q).le
            have hWq_le : W q ≤ M := by dsimp [W]; linarith [hF_le_M q, hU_nonpos q]
            have hterm_nn : 0 ≤ C₁B * η + C₄B * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) := by
              positivity
            have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ h₂ (dyadicCenter k q) +
                C₁B * η + C₄B * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) by linarith) hM_nn
            linarith
          · have hq_not_V : q ∉ vGrid d k := fun h ↦ hqD (Finset.mem_sdiff.mp h).1
            have hWq0 : W q = 0 := by dsimp [W]; rw [hF_out q hq_not_V, hU_out q hqD, add_zero]
            have hqn_ge1 : 1 ≤ ‖dyadicCenter k q‖ := by
              have := mt mem_diskGrid_iff.mpr hqD; rw [mem_ball_zero_iff] at this; linarith
            have habs := hh₂_bdry _ hqn_ge1 (by linarith)
            have hlo : -(C₁B * η) ≤ h₂ (dyadicCenter k q) := by
              have h1 := (abs_le.mp habs).1
              have h2 : C₁B * (‖dyadicCenter k q‖ - 1) ≤ C₁B * η :=
                mul_le_mul_of_nonneg_left (by linarith) hC₁B
              linarith
            have h4term : 0 ≤ C₄B * η ^ 2 * (4 - ‖dyadicCenter k q‖ ^ 2) := by positivity
            rw [hWq0]
            exact mul_nonneg hM_nn (by linarith)
      · exact le_rfl
    have hcomp := discLap_le_of_ge (V := V_int) (u := W') (v := bar₂)
      (fun q hq ↦ by rw [hW'_harm q hq]; exact hbar₂_lap q hq)
      hW'_le_bar₂_bdry p_star hp_star_int
    simp only [W', bar₂, hp_star_int, true_or, ↓reduceIte, W, hp_starM] at hcomp
    have hh₂_star : h₂ (dyadicCenter k p_star) ≤ θ := by
      rw [hθ_eq]; dsimp [h₂]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (Real.log_le_log (by positivity) hB₂_star)
        (inv_nonpos.mpr hlog2ε_neg.le)
    have hU_star : -Real.log (4 / δ) - 1 ≤ U p_star := by
      have herr := (abs_le.mp (hU_err p_star hp_star_D)).1
      have hlo := (truncLogPotential_bounds hδ0 hδ1 u₁ hA₁
        (ball_subset_closedBall (mem_diskGrid_iff.mp hp_star_D))).1
      linarith
    have h4le : 4 - ‖dyadicCenter k p_star‖ ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg ‖dyadicCenter k p_star‖]
    have hbar_star : h₂ (dyadicCenter k p_star) + C₁B * η +
        C₄B * η ^ 2 * (4 - ‖dyadicCenter k p_star‖ ^ 2) ≤ θ + (1 - θ) / 2 := by
      have h1 : C₄B * η ^ 2 * (4 - ‖dyadicCenter k p_star‖ ^ 2) ≤ 4 * C₄B * η ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4le (show 0 ≤ C₄B * η ^ 2 by positivity); linarith
      linarith
    have hM_mul : M * ((1 - θ) / 2) ≤ Real.log (4 / δ) + 1 := by
      have h1 : M + U p_star ≤ M * (θ + (1 - θ) / 2) :=
        hcomp.trans (mul_le_mul_of_nonneg_left hbar_star hM_nn)
      linarith
    have hdiv : M ≤ (Real.log (4 / δ) + 1) / ((1 - θ) / 2) :=
      (le_div_iff₀ (by linarith)).mpr hM_mul
    have hpb_eq : (Real.log (4 / δ) + 1) / ((1 - θ) / 2) = potentialBound δ := by
      rw [h1subθ]; unfold potentialBound
      have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h8 : Real.log (8 / δ) ≠ 0 := (Real.log_pos (by rw [one_lt_div hδ0]; linarith)).ne'
      field_simp [h4, h8]
    rwa [hpb_eq] at hdiv
  · rw [Finset.not_nonempty_iff_eq_empty] at hvne
    intro p
    rw [hF_out p (by simp [hvne])]
    exact (potentialBound_pos hδ0 hδ1).le

/-- **Main Discrete Potential Existence Theorem**: produces fine-grid Poisson/Neumann potentials
`(U_η, F_η)` with `U_η ≈ u₀`, `|d(U_η - u₀)| = O(η²)` near `K_Ω`, and the uniform `δ`-only bound
`0 ≤ F_η ≤ potentialBound δ`. -/
public theorem exists_discrete_potential_family {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    ∃ K₀ : ℕ, d.cc.M₀ + 4 ≤ K₀ ∧ ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ k ≥ K₀, ∃ U F : ℤ × ℤ → ℝ,
        (∀ p ∉ diskGrid k, U p = 0) ∧
        (∀ p ∈ diskGrid k,
          discLap U p = (dyadicSide k) ^ 2 *
            planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p)) ∧
        (∀ p, U p ≤ 0) ∧
        (∀ p ∈ diskGrid k,
          |U p - truncLogPotential δ u₁ A₁ (dyadicCenter k p)| ≤ C_u * dyadicSide k) ∧
        (∀ p, ‖dyadicCenter k p‖ ≤ (3 + d.r₀) / 4 →
          |discDx (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2 ∧
          |discDy (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
            C_u * (dyadicSide k) ^ 2) ∧
        (∀ p ∉ vGrid d k, F p = 0) ∧
        (∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p) ∧
        (∀ p, 0 ≤ F p ∧ F p ≤ potentialBound δ) := by
  classical
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  set B₂ : ℂ → ℂ := blaschkeProduct u₂ A₂.val
  set u₀ : ℂ → ℝ := truncLogPotential δ u₁ A₁
  set ε : ℝ := contourEps δ
  set ε₁ : ℝ := contourEps1 δ
  have hε0 : 0 < ε := contourEps_pos hδ0
  have hε₁0 : 0 < ε₁ := contourEps1_pos hδ0
  have hA₂_ms : ∀ a ∈ A₂.val, ‖a‖ < 1 := fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)
  have hA₂' : IsUnitDiscBlaschkeZeros A₂.val := isUnitDiscBlaschkeZeros_iff.mpr hA₂_ms
  obtain ⟨R₁, hR₁, hB₁_diff⟩ := exists_radius_differentiableOn_blaschkeProduct u₁ A₁ hA₁
  obtain ⟨R₂, hR₂, hB₂_diff⟩ := exists_radius_differentiableOn_blaschkeProduct u₂ A₂.val hA₂_ms
  obtain ⟨K₁, hK₁_ge, C_u, hC_u, hU_fam⟩ :=
    exists_discrete_U_bounds hδ0 hδ1 hA₁ hR₁ hB₁_diff d
  have h2ε_lt1 : 2 * ε < 1 := by have := contourEps_le hδ1; linarith
  have hlog2ε_neg : Real.log (2 * ε) < 0 := Real.log_neg (by positivity) h2ε_lt1
  let h₂ : ℂ → ℝ := fun z ↦ Real.log ‖B₂ z‖ / Real.log (2 * ε)
  have hB₂_cont : ContinuousOn B₂ (closedBall (0 : ℂ) ((1 + R₂) / 2)) :=
    hB₂_diff.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hB₂_uc : UniformContinuousOn B₂ (closedBall (0 : ℂ) ((1 + R₂) / 2)) :=
    (isCompact_closedBall (0 : ℂ) ((1 + R₂) / 2)).uniformContinuousOn_of_continuous hB₂_cont
  obtain ⟨σ, hσ_pos, hσ⟩ := Metric.uniformContinuousOn_iff.mp hB₂_uc (1 / 2) (by norm_num)
  let R_b : ℝ := min ((1 + R₂) / 2) (1 + σ / 2)
  have hR_b_gt : 1 < R_b := lt_min (by linarith) (by linarith)
  have hR_b_lt : R_b < R₂ := (min_le_left _ _).trans_lt (by linarith)
  have hB₂_ann : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_b → (1 / 2 : ℝ) ≤ ‖B₂ z‖ := by
    intro z hz1 hzb
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hzw : dist z w < σ := by
      rw [dist_eq_norm]
      have hsub : z - w = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos,
        div_mul_cancel₀ _ hz_pos.ne', abs_of_nonneg (by linarith)]
      have : R_b ≤ 1 + σ / 2 := min_le_right _ _
      linarith
    have hdiff := hσ z (mem_closedBall_zero_iff.mpr (hzb.trans (min_le_left _ _)))
      w (mem_closedBall_zero_iff.mpr (by rw [hw_norm]; linarith)) hzw
    have hw1 : ‖B₂ w‖ = 1 :=
      norm_blaschkeProduct_eq_one u₂ hA₂' (mem_sphere_zero_iff_norm.mpr hw_norm)
    rw [dist_eq_norm] at hdiff
    have htri : ‖B₂ w‖ ≤ ‖B₂ z‖ + ‖B₂ z - B₂ w‖ := by
      have := norm_add_le (B₂ z) (B₂ w - B₂ z)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  let U_B : Set ℂ := {z ∈ ball (0 : ℂ) R₂ | ε₁ / 8 < ‖B₂ z‖}
  have hU_B_open : IsOpen U_B :=
    hB₂_diff.continuousOn.isOpen_inter_preimage isOpen_ball
      (isOpen_lt continuous_const continuous_norm)
  let K_B : Set ℂ := {z ∈ closedBall (0 : ℂ) R_b | ε₁ / 4 ≤ ‖B₂ z‖}
  have hK_B_comp : IsCompact K_B := by
    have hcl : IsClosed {z ∈ closedBall (0 : ℂ) R_b | ε₁ / 4 ≤ ‖B₂ z‖} := by
      have hcont : ContinuousOn (fun z ↦ ‖B₂ z‖) (closedBall (0 : ℂ) R_b) :=
        (hB₂_diff.continuousOn.mono (closedBall_subset_ball hR_b_lt)).norm
      exact hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    exact (isCompact_closedBall (0 : ℂ) R_b).of_isClosed_subset hcl (fun _ h ↦ h.1)
  have hK_B_sub : K_B ⊆ U_B := fun z hz ↦
    ⟨closedBall_subset_ball hR_b_lt hz.1, by linarith [hz.2]⟩
  have hlogB₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ Real.log ‖B₂ w‖) U_B := by
    rw [hU_B_open.contDiffOn_iff]
    intro z hz
    have hne : B₂ z ≠ 0 := by
      intro h0
      have hz2 : ε₁ / 8 < ‖B₂ z‖ := hz.2
      rw [h0, norm_zero] at hz2; linarith
    have hB₂_sm : ContDiffAt ℝ (⊤ : ℕ∞) B₂ z :=
      ((hB₂_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz.1)).restrict_scalars ℝ
    have hnsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ ‖B₂ w‖ ^ 2) z := by
      have heq : (fun w : ℂ ↦ ‖B₂ w‖ ^ 2) = fun w ↦ (B₂ w).re ^ 2 + (B₂ w).im ^ 2 := by
        ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [heq]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z hB₂_sm).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z hB₂_sm).pow 2)
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖B₂ w‖ ^ 2)) z :=
      contDiffAt_const.mul (hnsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [hU_B_open.mem_nhds hz] with w _
    rw [Real.log_pow]; push_cast; ring
  have hh₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₂ U_B := hlogB₂_sm.div_const _
  have hh₂_harm : ∀ z ∈ U_B, planarLaplacian h₂ z = 0 := fun z hz ↦ by
    have hne : B₂ z ≠ 0 := by
      intro h0
      have hz2 : ε₁ / 8 < ‖B₂ z‖ := hz.2
      rw [h0, norm_zero] at hz2; linarith
    have heq : h₂ = fun w ↦ (Real.log (2 * ε))⁻¹ * Real.log ‖B₂ w‖ := by
      ext w; dsimp [h₂]; ring
    rw [heq, planarLaplacian_const_mul _ hU_B_open hlogB₂_sm hz,
      planarLaplacian_log_norm_holo isOpen_ball hB₂_diff hz.1 hne, mul_zero]
  obtain ⟨ρB, hρB, C₄B, hC₄B, hB_lap_err⟩ :=
    exists_discLap_error_on_compact hU_B_open hK_B_comp hK_B_sub hh₂_sm
  have hB_ann_sub : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_b → z ∈ K_B := fun z hz1 hzb ↦ by
    have he1 : ε₁ / 4 ≤ 1 / 2 := by
      have := (contourEps1_le_eps hδ0 hδ1).trans (contourEps_le hδ1); linarith
    exact ⟨mem_closedBall_zero_iff.mpr hzb, he1.trans (hB₂_ann z hz1 hzb)⟩
  have hh₂_fd_cont : ContinuousOn (fderiv ℝ h₂) K_B :=
    (hh₂_sm.fderiv_of_isOpen hU_B_open
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).continuousOn.mono hK_B_sub
  obtain ⟨C₁B', hC₁B'⟩ := hK_B_comp.exists_bound_of_continuousOn hh₂_fd_cont
  let C₁B : ℝ := max 0 C₁B'
  have hC₁B : 0 ≤ C₁B := le_max_left _ _
  have hh₂_bdry : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_b → |h₂ z| ≤ C₁B * (‖z‖ - 1) := by
    intro z hz1 hzb
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hh₂w : h₂ w = 0 := by
      dsimp [h₂]
      rw [norm_blaschkeProduct_eq_one u₂ hA₂' (mem_sphere_zero_iff_norm.mpr hw_norm),
        Real.log_one, zero_div]
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * w
    have hγ_mem : ∀ t ∈ Icc (1 : ℝ) ‖z‖, γ t ∈ K_B := fun t ht ↦ by
      have hnt : ‖γ t‖ = t := by
        dsimp [γ]; rw [norm_mul, Complex.norm_real, hw_norm, mul_one,
          Real.norm_of_nonneg (by linarith [ht.1])]
      exact hB_ann_sub _ (by linarith [ht.1]) (by linarith [ht.2])
    have hγ_d : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
      simpa [γ] using Complex.ofRealCLM.hasDerivAt.mul_const w
    have hcomp_d : ∀ t ∈ Icc (1 : ℝ) ‖z‖,
        HasDerivAt (h₂ ∘ γ) (fderiv ℝ h₂ (γ t) w) t := fun t ht ↦
      (((hh₂_sm.differentiableOn (by simp)).differentiableAt
        (hU_B_open.mem_nhds (hK_B_sub (hγ_mem t ht)))).hasFDerivAt).comp_hasDerivAt t (hγ_d t)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hcomp_d t ht).differentiableAt)
      (fun t ht ↦ by
        rw [(hcomp_d t ht).deriv]
        calc ‖fderiv ℝ h₂ (γ t) w‖
            ≤ ‖fderiv ℝ h₂ (γ t)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₁B * 1 := by
              rw [hw_norm]; exact mul_le_mul_of_nonneg_right
                ((hC₁B' _ (hγ_mem t ht)).trans (le_max_right _ _)) zero_le_one
          _ = C₁B := mul_one _)
      (convex_Icc 1 ‖z‖) ⟨le_rfl, hz1⟩ ⟨hz1, le_rfl⟩
    have h1 : (h₂ ∘ γ) 1 = h₂ w := by simp [γ]
    have h2 : (h₂ ∘ γ) ‖z‖ = h₂ z := by
      dsimp [γ, w]
      have : (‖z‖ : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = z := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one,
          one_mul]
      rw [this]
    rw [h1, h2, hh₂w, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hz1)] at hmvt
    exact hmvt
  set θ : ℝ := Real.log (δ / 2) / Real.log (2 * ε)
  have h1subθ : 1 - θ = Real.log 4 / Real.log (8 / δ) := by
    have h2ε_eq : 2 * ε = δ / 8 := by dsimp [ε, contourEps_def]; ring
    have hlog8 : Real.log (8 / δ) = -Real.log (δ / 8) := by rw [← Real.log_inv, inv_div]
    have hlog2_diff : Real.log (δ / 8) - Real.log (δ / 2) = -Real.log 4 := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
      congr 1; field_simp [hδ0.ne']; ring
    have hne1 : Real.log (δ / 8) ≠ 0 := by rw [← h2ε_eq]; exact hlog2ε_neg.ne
    dsimp [θ]; rw [h2ε_eq, hlog8]
    field_simp [hne1]
    linarith [hlog2_diff]
  have h1subθ_pos : 0 < 1 - θ := by
    rw [h1subθ]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by rw [one_lt_div hδ0]; linarith))
  let ρ_F : ℝ := min (min ρB (min (R_b - 1) (1 / 4)))
    (min ((1 - θ) / (4 * (C₁B + 4 * C₄B + 1))) (1 / (C_u + 1)))
  have hρ_F : 0 < ρ_F := lt_min
    (lt_min hρB (lt_min (by linarith) (by norm_num)))
    (lt_min (div_pos h1subθ_pos (by positivity)) (div_pos one_pos (by positivity)))
  obtain ⟨kF, hkF⟩ := exists_pow_lt_of_lt_one hρ_F (by norm_num : (2 : ℝ)⁻¹ < 1)
  let K₀ : ℕ := max K₁ kF
  refine ⟨K₀, hK₁_ge.trans (le_max_left _ _), C_u, hC_u, fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hkM4 : d.cc.M₀ + 4 ≤ k := hK₁_ge.trans hk1
  have hkM : d.cc.M₀ ≤ k := by omega
  obtain ⟨U, hU_out, hU_lap, hU_nonpos, hU_err, hU_grad⟩ := hU_fam k hk1
  set η : ℝ := dyadicSide k
  have hη_pos : 0 < η := dyadicSide_pos k
  have hη_lt : η < ρ_F :=
    (dyadicSide_anti ((le_max_right _ _).trans hk)).trans_lt (by simpa [dyadicSide_def] using hkF)
  have hη_ρB : η ≤ ρB :=
    (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hη_Rb : η ≤ R_b - 1 :=
    (hη_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hη_quarter : η ≤ 1 / 4 :=
    (hη_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hη_err : C₁B * η + 4 * C₄B * η ^ 2 ≤ (1 - θ) / 2 := by
    have hle : η ≤ (1 - θ) / (4 * (C₁B + 4 * C₄B + 1)) :=
      (hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hη1 : η ≤ 1 := by linarith
    have hmul : η * (4 * (C₁B + 4 * C₄B + 1)) ≤ 1 - θ :=
      (le_div_iff₀ (by positivity : 0 < 4 * (C₁B + 4 * C₄B + 1))).mp hle
    have hsq : η ^ 2 ≤ η := by nlinarith [hη_pos, hη1]
    nlinarith [hη_pos, hC₁B, hC₄B, hsq]
  have hη_Cu : C_u * η ≤ 1 := by
    have hle : η ≤ 1 / (C_u + 1) :=
      (hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have hmul : η * (C_u + 1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < C_u + 1)).mp hle
    nlinarith [hη_pos, hC_u]
  have hdisj : Disjoint (omegaGrid d k) (vGrid d k) := Finset.disjoint_sdiff
  have hreach : VReachBdry (omegaGrid d k) (vGrid d k) := vReachBdry_vGrid d hkM
  obtain ⟨F, ⟨hF_out, hF_lap⟩, _⟩ :=
    exists_unique_discLapNeu hdisj hreach (fun p ↦ -discLap U p)
  have hU_lap_nn : ∀ p ∈ diskGrid k, 0 ≤ discLap U p := fun p hp ↦ by
    rw [hU_lap p hp]
    exact mul_nonneg (sq_nonneg η) (planarLaplacian_truncLogPotential_nonneg hδ0 u₁ A₁ hB₁_diff
      (ball_subset_ball hR₁.le (mem_diskGrid_iff.mp hp)))
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by
    by_cases hp : p ∈ vGrid d k
    · exact discLapNeu_nonneg_of_nonpos hdisj hreach
        (fun q hq ↦ by
          rw [hF_lap q hq]
          linarith [hU_lap_nn q (Finset.mem_sdiff.mp hq).1])
        (fun q _ hqV ↦ by rw [hF_out q hqV]) p hp
    · rw [hF_out p hp]
  have hh₂_lap_err : ∀ p ∈ diskGrid k, p ∉ omegaGrid d k →
      |discLap (fun q ↦ h₂ (dyadicCenter k q)) p| ≤ C₄B * η ^ 4 := fun p hpD hpΩ ↦ by
    have hpb := mem_diskGrid_iff.mp hpD
    have hge := d.hB₂_out _ hpb (dyadicCenter_not_mem_omega_of_not_mem d hkM hpΩ)
    have hpKB : dyadicCenter k p ∈ K_B :=
      ⟨mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hpb).le.trans hR_b_gt.le), by linarith⟩
    have herr := hB_lap_err k hη_ρB p hpKB
    rwa [hh₂_harm _ (hK_B_sub hpKB), mul_zero, sub_zero] at herr
  have hF_ub : ∀ p, F p ≤ potentialBound δ :=
    discrete_F_upper_bound hδ0 hδ1 hR₁ hC₁B hC₄B h1subθ h1subθ_pos hA₁ hA₂ hB₁_diff hcor
      d hkM4 hη_Rb hη_quarter hη_err hη_Cu hh₂_bdry hh₂_lap_err hU_out hU_lap hU_nonpos hU_err
      hF_out hF_lap hF_nn hU_lap_nn
  exact ⟨U, F, hU_out, hU_lap, hU_nonpos, hU_err, hU_grad, hF_out, hF_lap,
    fun p ↦ ⟨hF_nn p, hF_ub p⟩⟩

end Complex
