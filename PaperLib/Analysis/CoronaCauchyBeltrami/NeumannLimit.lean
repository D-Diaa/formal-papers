module

public import PaperLib.Analysis.CoronaCauchyBeltrami.ExteriorDomain
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Morera

/-!
# Continuum Limit of Discrete Harmonic Conjugate and Morera Holomorphicity

Passing to the continuum limit `k → ∞` along a diagonal subsequence of the fine-grid discrete
potential/conjugate family `(U_k, F_k, v_k, c_k)` from `ConjugateCollar`, this module constructs
a holomorphic function `Φ : ℂ → ℂ` on `VOpen d` and component constants `c : Fin d.cc.N → ℝ` with:
- `-Real.log (4 / δ) ≤ (Φ z).re ≤ potentialBound δ` on `VOpen d`,
- `|(Φ z).re - (d.L z).re| ≤ potentialBound δ` and
  `|(Φ z).im - (d.L z).im - c j| ≤ conjCollarBound δ` on every collar square
  `dyadicSquare w.1 w.2` (`w ∈ d.cc.A2 j`),
- `DifferentiableOn ℂ Φ (VOpen d)` via `discrete_rect_sum_bound`, `riemann_sum_grid_approx`, and
  `TauCeti.morera`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real Interval

namespace Complex

open PaperLib.Analysis.CoronaCauchyBeltrami (conjCollarBound exists_discrete_conjugate_family)

private lemma mem_cthickening_of_dist_le_aux {s : Set ℂ} {δ : ℝ} {x y : ℂ}
    (hy : y ∈ s) (hxy : dist x y ≤ δ) : x ∈ Metric.cthickening δ s := by
  rw [Metric.mem_cthickening_iff]
  exact (Metric.infEDist_le_edist_of_mem hy).trans
    (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy)

/-- Standalone Morera holomorphicity lemma: a continuous limit `Φ` on `VOpen d` uniformly
approximated on compact subsets of `VOpen d` by discrete Cauchy–Riemann grid functions
`W_n + i v_n` with `|W_n| ≤ M_W` is holomorphic on `VOpen d`. -/
private lemma morera_of_discrete_approx {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {M_W : ℝ} (hMW_pos : 0 < M_W)
    (k_seq : ℕ → ℕ) (hk_M : ∀ n, d.cc.M₀ ≤ k_seq n)
    (hk_zero : Tendsto (fun n ↦ dyadicSide (k_seq n)) atTop (𝓝 0))
    (W_seq v_seq : ℕ → ℤ × ℤ → ℝ)
    (hW_abs : ∀ n, ∀ p ∈ diskGrid (k_seq n), |W_seq n p| ≤ M_W)
    (hCRx : ∀ n, ∀ x y : ℤ, (x + 1, y) ∈ vGrid d (k_seq n) → (x + 1, y + 1) ∈ vGrid d (k_seq n) →
      v_seq n (x + 1, y) - v_seq n (x, y) = -(W_seq n (x + 1, y + 1) - W_seq n (x + 1, y)))
    (hCRy : ∀ n, ∀ x y : ℤ, (x, y + 1) ∈ vGrid d (k_seq n) → (x + 1, y + 1) ∈ vGrid d (k_seq n) →
      v_seq n (x, y + 1) - v_seq n (x, y) = W_seq n (x + 1, y + 1) - W_seq n (x, y + 1))
    {Φ : ℂ → ℂ} (hΦ_cont : ContinuousOn Φ (VOpen d))
    (hΦ_unif : ∀ {K_c : Set ℂ}, IsCompact K_c → K_c ⊆ VOpen d →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K_c,
        ‖((W_seq n (gridCell (k_seq n) z) : ℂ) + (v_seq n (gridCell (k_seq n) z) : ℂ) * I) -
          Φ z‖ ≤ ε) :
    DifferentiableOn ℂ Φ (VOpen d) := by
  refine TauCeti.morera (isOpen_VOpen d) hΦ_cont fun z w hzw ↦ ?_
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  have hrect_zero : ∀ a₁ a₂ b₁ b₂ : ℝ, a₁ ≤ a₂ → b₁ ≤ b₂ →
      (Icc a₁ a₂ ×ℂ Icc b₁ b₂) ⊆ VOpen d → rectBoundaryInt a₁ a₂ b₁ b₂ Φ = 0 := by
    intro a₁ a₂ b₁ b₂ ha hb hsub
    have hKc : IsCompact (Icc a₁ a₂ ×ℂ Icc b₁ b₂) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨δ_t, hδ_t, hthick⟩ := hKc.exists_cthickening_subset_open (isOpen_VOpen d) hsub
    set ρ := δ_t / 4
    have hρ : 0 < ρ := by positivity
    let K' : Set ℂ := Icc (a₁ - ρ) (a₂ + ρ) ×ℂ Icc (b₁ - ρ) (b₂ + ρ)
    have hK'_comp : IsCompact K' := isCompact_Icc.reProdIm isCompact_Icc
    have hK'_sub : K' ⊆ VOpen d := fun u hu ↦ by
      let u₀ : ℂ := ((max a₁ (min a₂ u.re) : ℝ) : ℂ) + ((max b₁ (min b₂ u.im) : ℝ) : ℂ) * I
      have hu₀ : u₀ ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂ := by
        simp only [u₀, mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        exact ⟨⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩,
          ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩⟩
      have hdist : dist u u₀ ≤ 2 * ρ := by
        rw [dist_eq_norm]
        have h1 := Complex.norm_le_abs_re_add_abs_im (u - u₀)
        rw [Complex.sub_re, Complex.sub_im] at h1
        have hre : |u.re - u₀.re| ≤ ρ := by
          have hu' : u₀.re = max a₁ (min a₂ u.re) := by simp [u₀]
          rw [hu', abs_le]; constructor
          · rcases le_total u.re a₂ with h | h
            · rcases le_total a₁ u.re with h' | h'
              · rw [min_eq_right h, max_eq_right h']; linarith
              · rw [min_eq_right h, max_eq_left h']; linarith [hu.1.1]
            · rw [min_eq_left h, max_eq_right ha]; linarith
          · rcases le_total u.re a₂ with h | h
            · rcases le_total a₁ u.re with h' | h'
              · rw [min_eq_right h, max_eq_right h']; linarith
              · rw [min_eq_right h, max_eq_left h']; linarith
            · rw [min_eq_left h, max_eq_right ha]; linarith [hu.1.2]
        have him : |u.im - u₀.im| ≤ ρ := by
          have hu' : u₀.im = max b₁ (min b₂ u.im) := by simp [u₀]
          rw [hu', abs_le]; constructor
          · rcases le_total u.im b₂ with h | h
            · rcases le_total b₁ u.im with h' | h'
              · rw [min_eq_right h, max_eq_right h']; linarith
              · rw [min_eq_right h, max_eq_left h']; linarith [hu.2.1]
            · rw [min_eq_left h, max_eq_right hb]; linarith
          · rcases le_total u.im b₂ with h | h
            · rcases le_total b₁ u.im with h' | h'
              · rw [min_eq_right h, max_eq_right h']; linarith
              · rw [min_eq_right h, max_eq_left h']; linarith
            · rw [min_eq_left h, max_eq_right hb]; linarith [hu.2.2]
        linarith
      exact hthick (mem_cthickening_of_dist_le_aux hu₀ (hdist.trans (by dsimp [ρ]; linarith)))
    obtain ⟨M_f', hMf'⟩ := hK'_comp.exists_bound_of_continuousOn (hΦ_cont.mono hK'_sub)
    set M_f : ℝ := max 1 M_f'
    have hMf_pos : 0 < M_f := by positivity
    have hMf_bd : ∀ u ∈ K', ‖Φ u‖ ≤ M_f := fun u hu ↦ (hMf' u hu).trans (le_max_right _ _)
    have huc_Φ := hK'_comp.uniformContinuousOn_of_continuous (hΦ_cont.mono hK'_sub)
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    set L_per : ℝ := (a₂ - a₁ + 1) + (b₂ - b₁ + 1)
    have hL_per : 0 < L_per := by linarith
    set δ₀ : ℝ := ε / (4 * L_per)
    have hδ₀ : 0 < δ₀ := by positivity
    obtain ⟨δ_uc, hδ_uc, huc_bd⟩ :=
      Metric.uniformContinuousOn_iff.mp huc_Φ (δ₀ / 2) (by positivity)
    obtain ⟨N_u, hN_u⟩ := hΦ_unif hK'_comp hK'_sub (δ₀ / 2) (by positivity)
    set η_lim : ℝ := min (min (ρ / 4) (min (δ_uc / 2) 1)) (ε / (16 * (M_f + M_W) + 1))
    have hη_lim : 0 < η_lim :=
      lt_min (lt_min (by positivity) (lt_min (by positivity) zero_lt_one)) (by positivity)
    obtain ⟨N_η, hN_η⟩ := eventually_atTop.mp (hk_zero.eventually (gt_mem_nhds hη_lim))
    set n := max N_u N_η
    set k := k_seq n; set η := dyadicSide k
    have hη : 0 < η := dyadicSide_pos k
    have hη_lt : η < η_lim := hN_η n (le_max_right N_u N_η)
    have hη_ρ : η ≤ ρ / 4 := (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hη_uc : 2 * η < δ_uc := by
      have := hη_lt.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hη_1 : η ≤ 1 :=
      (hη_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
    have hη_eps : (8 * M_f + 8 * M_W) * η ≤ ε / 2 := by
      have hle := (hη_lt.trans_le (min_le_right _ _)).le
      have hmul := (le_div_iff₀ (by positivity : 0 < 16 * (M_f + M_W) + 1)).mp hle
      nlinarith [hη, hMf_pos, hMW_pos]
    set i₁ := ⌊a₁ * (2 : ℝ) ^ k⌋; set i₂ := ⌊a₂ * (2 : ℝ) ^ k⌋
    set j₁ := ⌊b₁ * (2 : ℝ) ^ k⌋; set j₂ := ⌊b₂ * (2 : ℝ) ^ k⌋
    have hi : i₁ ≤ i₂ := Int.floor_mono (mul_le_mul_of_nonneg_right ha (by positivity))
    have hj : j₁ ≤ j₂ := Int.floor_mono (mul_le_mul_of_nonneg_right hb (by positivity))
    have h2k_mul : (2 : ℝ) ^ k * η = 1 := two_pow_mul_dyadicSide k
    have hfl_bds : ∀ r : ℝ, (⌊r * (2 : ℝ) ^ k⌋ : ℝ) * η ≤ r ∧
        r - η ≤ (⌊r * (2 : ℝ) ^ k⌋ : ℝ) * η := fun r ↦ by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (r * (2 : ℝ) ^ k)) hη.le
      have h2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (r * (2 : ℝ) ^ k)).le hη.le
      simp only [mul_assoc, h2k_mul, mul_one, add_mul, one_mul] at h1 h2
      exact ⟨h1, by linarith⟩
    have hcell_K' : ∀ x y : ℤ, i₁ ≤ x → x ≤ i₂ + 1 → j₁ ≤ y → y ≤ j₂ + 1 →
        dyadicCenter k (x, y) ∈ K' := fun x y hx1 hx2 hy1 hy2 ↦ by
      have hxr1 : (i₁ : ℝ) * η ≤ (x : ℝ) * η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hx1) hη.le
      have hxr2 : (x : ℝ) * η ≤ ((i₂ + 1 : ℤ) : ℝ) * η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hx2) hη.le
      have hyr1 : (j₁ : ℝ) * η ≤ (y : ℝ) * η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hy1) hη.le
      have hyr2 : (y : ℝ) * η ≤ ((j₂ + 1 : ℤ) : ℝ) * η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hy2) hη.le
      have ha1 := hfl_bds a₁; have ha2 := hfl_bds a₂
      have hb1 := hfl_bds b₁; have hb2 := hfl_bds b₂
      simp only [K', mem_reProdIm, wCenter_def, mem_Icc]
      push_cast at hxr2 hyr2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let Φ_d : ℤ × ℤ → ℂ := fun p ↦ (W_seq n p : ℂ) + (v_seq n p : ℂ) * I
    have hgrid_cell_v : ∀ x y : ℤ, i₁ ≤ x → x ≤ i₂ + 1 → j₁ ≤ y → y ≤ j₂ + 1 →
        (x, y) ∈ vGrid d k := fun x y hx1 hx2 hy1 hy2 ↦
      cell_not_mem_omegaGrid_of_VOpen d (hk_M n) (hK'_sub (hcell_K' x y hx1 hx2 hy1 hy2))
    have hdisc_sum : ‖(∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₁)) -
        (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₂)) +
        I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₂, y)) -
        I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₁, y))‖ ≤ 8 * M_W := by
      refine discrete_rect_sum_bound (W := W_seq n) (v := v_seq n) hi hj
        (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_) ?_
      · rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
        exact hCRx n x y (hgrid_cell_v (x + 1) y (by omega) (by omega) hy1 (by omega))
          (hgrid_cell_v (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega))
      · rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
        exact hCRy n x y (hgrid_cell_v x (y + 1) hx1 (by omega) (by omega) (by omega))
          (hgrid_cell_v (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega))
      · exact ⟨hW_abs n _ (Finset.mem_sdiff.mp (hgrid_cell_v i₁ j₁ le_rfl (by omega)
            le_rfl (by omega))).1,
          hW_abs n _ (Finset.mem_sdiff.mp (hgrid_cell_v i₂ j₁ hi (by omega)
            le_rfl (by omega))).1,
          hW_abs n _ (Finset.mem_sdiff.mp (hgrid_cell_v i₁ j₂ le_rfl (by omega)
            hj (by omega))).1,
          hW_abs n _ (Finset.mem_sdiff.mp (hgrid_cell_v i₂ j₂ hi (by omega)
            hj (by omega))).1⟩
    have happrox_h : ∀ (b_v : ℝ) (jb : ℤ), jb = ⌊b_v * (2 : ℝ) ^ k⌋ →
        b₁ ≤ b_v → b_v ≤ b₂ → j₁ ≤ jb → jb ≤ j₂ →
        ‖(∫ x in a₁..a₂, Φ (x + b_v * I)) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, jb)‖ ≤
          (a₂ - a₁ + η) * δ₀ + 2 * M_f * η := fun b_v jb hjb hb1' hb2' hjb1 hjb2 ↦ by
      have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) + (b_v : ℂ) * I) (Icc (a₁ - ρ) (a₂ + ρ)) K' := by
        intro t ht; simp only [K', mem_reProdIm, mem_Icc]
        have hre : ((t : ℂ) + (b_v : ℂ) * I).re = t := by simp
        have him : ((t : ℂ) + (b_v : ℂ) * I).im = b_v := by simp
        rw [hre, him]; exact ⟨ht, ⟨by linarith, by linarith⟩⟩
      refine riemann_sum_grid_approx (ρ := ρ) ha (by linarith) hMf_pos.le hδ₀.le
        ((hΦ_cont.mono hK'_sub).comp (by fun_prop) hmaps)
        (fun t ht ↦ hMf_bd _ (hmaps ht)) (fun x hx t ht ↦ ?_)
      rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
      have hc_mem : dyadicCenter k (x, jb) ∈ K' := hcell_K' x jb hx1 (by omega) hjb1 (by omega)
      have ht_mem : (t : ℂ) + (b_v : ℂ) * I ∈ K' := by
        have ha1 := hfl_bds a₁; have ha2 := hfl_bds a₂
        have hxr1 : (i₁ : ℝ) * η ≤ (x : ℝ) * η :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr hx1) hη.le
        have hxr2 : ((x + 1 : ℤ) : ℝ) * η ≤ (i₂ : ℝ) * η :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega : x + 1 ≤ i₂)) hη.le
        exact hmaps ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdist_uc : dist ((t : ℂ) + (b_v : ℂ) * I) (dyadicCenter k (x, jb)) < δ_uc := by
        rw [dist_eq_norm]
        have h1 := Complex.norm_le_abs_re_add_abs_im
          (((t : ℂ) + (b_v : ℂ) * I) - dyadicCenter k (x, jb))
        have hre : |t - ((x : ℝ) + 1 / 2) * η| ≤ η / 2 := by
          rw [abs_le]; push_cast at ht; constructor <;> linarith [ht.1, ht.2]
        have hbv := hfl_bds b_v; rw [← hjb] at hbv
        have him : |b_v - ((jb : ℝ) + 1 / 2) * η| ≤ η / 2 := by
          rw [abs_le]; constructor <;> linarith [hbv.1, hbv.2]
        have hre_eq : (((t : ℂ) + (b_v : ℂ) * I) - dyadicCenter k (x, jb)).re =
            t - ((x : ℝ) + 1 / 2) * η := by simp [wCenter_def, η]
        have him_eq : (((t : ℂ) + (b_v : ℂ) * I) - dyadicCenter k (x, jb)).im =
            b_v - ((jb : ℝ) + 1 / 2) * η := by simp [wCenter_def, η]
        rw [hre_eq, him_eq] at h1
        linarith
      have huc1 : ‖Φ ((t : ℂ) + (b_v : ℂ) * I) - Φ (dyadicCenter k (x, jb))‖ ≤ δ₀ / 2 := by
        simpa [dist_eq_norm] using (huc_bd _ ht_mem _ hc_mem hdist_uc).le
      have hunif1 : ‖Φ (dyadicCenter k (x, jb)) - Φ_d (x, jb)‖ ≤ δ₀ / 2 := by
        rw [norm_sub_rev]
        have hgc : gridCell (k_seq n) (dyadicCenter k (x, jb)) = (x, jb) :=
          gridCell_dyadicCenter (k_seq n) (x, jb)
        simpa [Φ_d, hgc] using hN_u n (le_max_left _ _) _ hc_mem
      have htri := norm_add_le (Φ ((t : ℂ) + (b_v : ℂ) * I) - Φ (dyadicCenter k (x, jb)))
        (Φ (dyadicCenter k (x, jb)) - Φ_d (x, jb))
      rw [sub_add_sub_cancel] at htri; linarith
    have happrox_v : ∀ (a_v : ℝ) (ia : ℤ), ia = ⌊a_v * (2 : ℝ) ^ k⌋ →
        a₁ ≤ a_v → a_v ≤ a₂ → i₁ ≤ ia → ia ≤ i₂ →
        ‖(∫ y in b₁..b₂, Φ (a_v + y * I)) - (η : ℂ) * ∑ y ∈ Finset.Ico j₁ j₂, Φ_d (ia, y)‖ ≤
          (b₂ - b₁ + η) * δ₀ + 2 * M_f * η := fun a_v ia hia ha1' ha2' hia1 hia2 ↦ by
      have hmaps : MapsTo (fun t : ℝ ↦ (a_v : ℂ) + (t : ℂ) * I) (Icc (b₁ - ρ) (b₂ + ρ)) K' := by
        intro t ht; simp only [K', mem_reProdIm, mem_Icc]
        have hre : ((a_v : ℂ) + (t : ℂ) * I).re = a_v := by simp
        have him : ((a_v : ℂ) + (t : ℂ) * I).im = t := by simp
        rw [hre, him]; exact ⟨⟨by linarith, by linarith⟩, ht⟩
      refine riemann_sum_grid_approx (ρ := ρ) hb (by linarith) hMf_pos.le hδ₀.le
        ((hΦ_cont.mono hK'_sub).comp (by fun_prop) hmaps)
        (fun t ht ↦ hMf_bd _ (hmaps ht)) (fun y hy t ht ↦ ?_)
      rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
      have hc_mem : dyadicCenter k (ia, y) ∈ K' := hcell_K' ia y hia1 (by omega) hy1 (by omega)
      have ht_mem : (a_v : ℂ) + (t : ℂ) * I ∈ K' := by
        have hb1 := hfl_bds b₁; have hb2 := hfl_bds b₂
        have hyr1 : (j₁ : ℝ) * η ≤ (y : ℝ) * η :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr hy1) hη.le
        have hyr2 : ((y + 1 : ℤ) : ℝ) * η ≤ (j₂ : ℝ) * η :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega : y + 1 ≤ j₂)) hη.le
        exact hmaps ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdist_uc : dist ((a_v : ℂ) + (t : ℂ) * I) (dyadicCenter k (ia, y)) < δ_uc := by
        rw [dist_eq_norm]
        have h1 := Complex.norm_le_abs_re_add_abs_im
          (((a_v : ℂ) + (t : ℂ) * I) - dyadicCenter k (ia, y))
        have hav := hfl_bds a_v; rw [← hia] at hav
        have hre : |a_v - ((ia : ℝ) + 1 / 2) * η| ≤ η / 2 := by
          rw [abs_le]; constructor <;> linarith [hav.1, hav.2]
        have him : |t - ((y : ℝ) + 1 / 2) * η| ≤ η / 2 := by
          rw [abs_le]; push_cast at ht; constructor <;> linarith [ht.1, ht.2]
        have hre_eq : (((a_v : ℂ) + (t : ℂ) * I) - dyadicCenter k (ia, y)).re =
            a_v - ((ia : ℝ) + 1 / 2) * η := by simp [wCenter_def, η]
        have him_eq : (((a_v : ℂ) + (t : ℂ) * I) - dyadicCenter k (ia, y)).im =
            t - ((y : ℝ) + 1 / 2) * η := by simp [wCenter_def, η]
        rw [hre_eq, him_eq] at h1
        linarith
      have huc1 : ‖Φ ((a_v : ℂ) + (t : ℂ) * I) - Φ (dyadicCenter k (ia, y))‖ ≤ δ₀ / 2 := by
        simpa [dist_eq_norm] using (huc_bd _ ht_mem _ hc_mem hdist_uc).le
      have hunif1 : ‖Φ (dyadicCenter k (ia, y)) - Φ_d (ia, y)‖ ≤ δ₀ / 2 := by
        rw [norm_sub_rev]
        have hgc : gridCell (k_seq n) (dyadicCenter k (ia, y)) = (ia, y) :=
          gridCell_dyadicCenter (k_seq n) (ia, y)
        simpa [Φ_d, hgc] using hN_u n (le_max_left _ _) _ hc_mem
      have htri := norm_add_le (Φ ((a_v : ℂ) + (t : ℂ) * I) - Φ (dyadicCenter k (ia, y)))
        (Φ (dyadicCenter k (ia, y)) - Φ_d (ia, y))
      rw [sub_add_sub_cancel] at htri; linarith
    have hE1 := happrox_h b₁ j₁ rfl le_rfl hb le_rfl hj
    have hE2 := happrox_h b₂ j₂ rfl hb le_rfl hj le_rfl
    have hE3 := happrox_v a₂ i₂ rfl ha le_rfl hi le_rfl
    have hE4 := happrox_v a₁ i₁ rfl le_rfl ha le_rfl hi
    set E1 : ℂ := (∫ x in a₁..a₂, Φ (x + b₁ * I)) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₁)
    set E2 : ℂ := (∫ x in a₁..a₂, Φ (x + b₂ * I)) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₂)
    set E3 : ℂ := (∫ y in b₁..b₂, Φ (a₂ + y * I)) - (η : ℂ) * ∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₂, y)
    set E4 : ℂ := (∫ y in b₁..b₂, Φ (a₁ + y * I)) - (η : ℂ) * ∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₁, y)
    set D_sum : ℂ := (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₁)) -
        (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₂)) +
        I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₂, y)) -
        I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₁, y))
    have hrew : rectBoundaryInt a₁ a₂ b₁ b₂ Φ = E1 - E2 + I * E3 - I * E4 + (η : ℂ) * D_sum := by
      simp only [rectBoundaryInt_def]; dsimp [E1, E2, E3, E4, D_sum]; ring
    rw [hrew]
    have hD_bd : ‖(η : ℂ) * D_sum‖ ≤ 8 * M_W * η := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      nlinarith [hdisc_sum, hη]
    have hI3 : ‖I * E3‖ ≤ (b₂ - b₁ + η) * δ₀ + 2 * M_f * η := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hE3
    have hI4 : ‖I * E4‖ ≤ (b₂ - b₁ + η) * δ₀ + 2 * M_f * η := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hE4
    have htot : 2 * L_per * δ₀ = ε / 2 := by dsimp [δ₀]; field_simp [hL_per.ne']; ring
    have hper : 2 * (a₂ - a₁ + η) * δ₀ + 2 * (b₂ - b₁ + η) * δ₀ ≤ 2 * L_per * δ₀ := by
      have h1 : (a₂ - a₁ + η) + (b₂ - b₁ + η) ≤ L_per := by dsimp [L_per]; linarith
      nlinarith [hδ₀]
    have t1 := norm_add_le (E1 - E2 + I * E3 - I * E4) ((η : ℂ) * D_sum)
    have t2 := norm_sub_le (E1 - E2 + I * E3) (I * E4)
    have t3 := norm_add_le (E1 - E2) (I * E3)
    have t4 := norm_sub_le E1 E2
    linarith
  change rectBoundaryInt z.re w.re z.im w.im Φ = 0
  rcases le_total z.re w.re with hre | hre <;> rcases le_total z.im w.im with him | him
  · exact hrect_zero z.re w.re z.im w.im hre him (by
      simpa [Rectangle, uIcc_of_le hre, uIcc_of_le him] using hzw)
  · rw [rectBoundaryInt_swap_im, neg_eq_zero]
    exact hrect_zero z.re w.re w.im z.im hre him (by
      simpa [Rectangle, uIcc_of_le hre, uIcc_of_ge him] using hzw)
  · rw [rectBoundaryInt_swap_re, neg_eq_zero]
    exact hrect_zero w.re z.re z.im w.im hre him (by
      simpa [Rectangle, uIcc_of_ge hre, uIcc_of_le him] using hzw)
  · rw [rectBoundaryInt_swap_re, rectBoundaryInt_swap_im, neg_neg]
    exact hrect_zero w.re z.re w.im z.im hre him (by
      simpa [Rectangle, uIcc_of_ge hre, uIcc_of_ge him] using hzw)

/-- **Main Continuum Holomorphic Collar Potential Theorem**: for any finite Blaschke corona pair
with `CarlesonContour δ u₁ u₂ A₁ A₂`, there exists a holomorphic function `Φ` on `VOpen d` and
component constants `c : Fin d.cc.N → ℝ` with uniform `δ`-only real-part bounds on `VOpen d` and
uniform `δ`-only matching bounds to `d.L + I * c j` on every collar square `w ∈ d.cc.A2 j`. -/
public theorem exists_holomorphic_collar_potential {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    ∃ Φ : ℂ → ℂ, ∃ c : Fin d.cc.N → ℝ,
      DifferentiableOn ℂ Φ (VOpen d) ∧
      (∀ z ∈ VOpen d, -Real.log (4 / δ) ≤ (Φ z).re ∧ (Φ z).re ≤ potentialBound δ) ∧
      (∀ j : Fin d.cc.N, ∀ w ∈ d.cc.A2 j, ∀ z ∈ dyadicSquare w.1 w.2,
        |(Φ z).re - (d.L z).re| ≤ potentialBound δ ∧
        |(Φ z).im - (d.L z).im - c j| ≤ conjCollarBound δ) := by
  classical
  obtain ⟨K₀, hK₀, C_u, hC_u, hfam⟩ := exists_discrete_conjugate_family hδ0 hδ1 hA₁ hA₂ hcor d
  obtain ⟨k_cu, hk_cu⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (by linarith : 0 < C_u + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let K : ℕ := max K₀ k_cu
  have hK_M : d.cc.M₀ ≤ K := by have := le_max_left K₀ k_cu; omega
  have hCu_le : ∀ k ≥ K, C_u * dyadicSide k ≤ 1 := fun k hk ↦ by
    have hlt : dyadicSide k < 1 / (C_u + 1) :=
      (dyadicSide_anti ((le_max_right K₀ k_cu).trans hk)).trans_lt
        (by simpa [dyadicSide_def] using hk_cu)
    have hmul : dyadicSide k * (C_u + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp hlt.le
    nlinarith [dyadicSide_pos k]
  let idx : ℕ → ℕ := fun n ↦ K + n
  have hidx_ge : ∀ n, K₀ ≤ idx n := fun n ↦ (le_max_left K₀ k_cu).trans (Nat.le_add_right K n)
  let U_seq : ℕ → ℤ × ℤ → ℝ := fun n ↦ Classical.choose (hfam (idx n) (hidx_ge n))
  let F_seq : ℕ → ℤ × ℤ → ℝ := fun n ↦
    Classical.choose (Classical.choose_spec (hfam (idx n) (hidx_ge n)))
  let v_raw : ℕ → ℤ × ℤ → ℝ := fun n ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hfam (idx n) (hidx_ge n))))
  let c_raw : ℕ → Fin d.cc.N → ℝ := fun n ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hfam (idx n) (hidx_ge n)))))
  have hspec : ∀ n,
      (∀ p ∉ diskGrid (idx n), U_seq n p = 0) ∧
      (∀ p ∈ diskGrid (idx n),
        discLap (U_seq n) p = (dyadicSide (idx n)) ^ 2 *
          planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter (idx n) p)) ∧
      (∀ p, U_seq n p ≤ 0) ∧
      (∀ p ∈ diskGrid (idx n),
        |U_seq n p - truncLogPotential δ u₁ A₁ (dyadicCenter (idx n) p)| ≤
          C_u * dyadicSide (idx n)) ∧
      (∀ p ∉ vGrid d (idx n), F_seq n p = 0) ∧
      (∀ p ∈ vGrid d (idx n),
        discLapNeu (omegaGrid d (idx n)) (F_seq n) p = -discLap (U_seq n) p) ∧
      (∀ p, 0 ≤ F_seq n p ∧ F_seq n p ≤ potentialBound δ) ∧
      (∀ p ∈ diskGrid (idx n), discDiv (discFluxX (omegaGrid d (idx n)) (U_seq n) (F_seq n))
        (discFluxY (omegaGrid d (idx n)) (U_seq n) (F_seq n)) p = 0) ∧
      v_raw n = discConj (discFluxX (omegaGrid d (idx n)) (U_seq n) (F_seq n))
        (discFluxY (omegaGrid d (idx n)) (U_seq n) (F_seq n)) ∧
      (∀ j : Fin d.cc.N, ∀ w ∈ d.cc.A2 j, ∀ p ∈ gridRefineSquare (idx n) w.1 w.2,
        |v_raw n p - (d.L (dyadicCenter (idx n) p)).im - c_raw n j| ≤ conjCollarBound δ) :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hfam (idx n) (hidx_ge n)))))
  let W_seq : ℕ → ℤ × ℤ → ℝ := fun n p ↦ U_seq n p + F_seq n p
  let v_seq : ℕ → ℤ × ℤ → ℝ := fun n p ↦ v_raw n p - v_raw n (gridCell (idx n) (zRef d))
  let c_seq : ℕ → Fin d.cc.N → ℝ := fun n j ↦
    if (d.cc.A2 j).Nonempty then c_raw n j - v_raw n (gridCell (idx n) (zRef d)) else 0
  let Φ_seq : ℕ → ℂ → ℂ := fun n z ↦
    (W_seq n (gridCell (idx n) z) : ℂ) + (v_seq n (gridCell (idx n) z) : ℂ) * I
  let M_W : ℝ := Real.log (4 / δ) + potentialBound δ + 1
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hPB_pos : 0 < potentialBound δ := potentialBound_pos hδ0 hδ1
  have hMW_pos : 0 < M_W := by positivity
  have hW_bounds : ∀ n, ∀ p ∈ diskGrid (idx n),
      -Real.log (4 / δ) - C_u * dyadicSide (idx n) ≤ W_seq n p ∧
      W_seq n p ≤ potentialBound δ := fun n p hp ↦ by
    have hs := hspec n
    have hU_le0 := hs.2.2.1 p
    have hU_err := hs.2.2.2.1 p hp
    have hF_bd := hs.2.2.2.2.2.2.1 p
    have hu0_ge : -Real.log (4 / δ) ≤ truncLogPotential δ u₁ A₁ (dyadicCenter (idx n) p) := by
      simp only [truncLogPotential_def]
      split_ifs <;> exact logTrunc_ge_neg_log hδ0 _
    dsimp [W_seq]
    exact ⟨by linarith [(abs_le.mp hU_err).1, hF_bd.1, hu0_ge], by linarith [hU_le0, hF_bd.2]⟩
  have hW_abs : ∀ n, ∀ p ∈ diskGrid (idx n), |W_seq n p| ≤ M_W := fun n p hp ↦ by
    have hb := hW_bounds n p hp
    have hcu := hCu_le (idx n) (Nat.le_add_right K n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip_ball : ∀ {z₀ : ℂ} {ρ : ℝ}, 0 < ρ → closedBall z₀ (3 * ρ) ⊆ VOpen d →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z₁ ∈ closedBall z₀ ρ, ∀ z₂ ∈ closedBall z₀ ρ,
        ‖Φ_seq n z₂ - Φ_seq n z₁‖ ≤ (480000 * M_W / ρ) * (‖z₂ - z₁‖ + dyadicSide (idx n)) := by
    intro z₀ ρ hρ hball
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 16 by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N₀, fun n hn z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hη_le : dyadicSide (idx n) ≤ ρ / 16 :=
      ((dyadicSide_anti (hn.trans (Nat.le_add_left n K))).trans_lt
        (by simpa [dyadicSide_def] using hN₀)).le
    have hs := hspec n
    have hloc := local_discrete_lipschitz d (hK_M.trans (Nat.le_add_right K n)) hMW_pos.le
      hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 (hW_abs n) hρ hball hη_le z₁ hz₁ z₂ hz₂
    have hre : (Φ_seq n z₂ - Φ_seq n z₁).re =
        W_seq n (gridCell (idx n) z₂) - W_seq n (gridCell (idx n) z₁) := by
      dsimp [Φ_seq]; simp
    have him : (Φ_seq n z₂ - Φ_seq n z₁).im =
        v_raw n (gridCell (idx n) z₂) - v_raw n (gridCell (idx n) z₁) := by
      dsimp [Φ_seq, v_seq]; simp
    have hvr := hs.2.2.2.2.2.2.2.2.1
    rw [← hvr] at hloc
    have hsum_eq :
        240000 * M_W / ρ * (‖z₂ - z₁‖ + dyadicSide (idx n)) +
          240000 * M_W / ρ * (‖z₂ - z₁‖ + dyadicSide (idx n)) =
        (480000 * M_W / ρ) * (‖z₂ - z₁‖ + dyadicSide (idx n)) := by ring
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by rw [hre, him]; linarith [hloc.1, hloc.2, hsum_eq])
  have hΦ_bdd : ∀ z ∈ VOpen d, ∃ M : ℝ, ∀ n, ‖Φ_seq n z‖ ≤ M := fun z hz ↦ by
    obtain ⟨γ, hγV⟩ := (joinedIn_VOpen_zRef d hz).symm
    have hK_comp : IsCompact (range γ) := isCompact_range γ.continuous
    have hK_sub : range γ ⊆ VOpen d := by rintro _ ⟨t, rfl⟩; exact hγV t
    obtain ⟨δ_t, hδ_t, hthick⟩ := hK_comp.exists_cthickening_subset_open (isOpen_VOpen d) hK_sub
    set ρ : ℝ := δ_t / 4
    have hρ : 0 < ρ := by positivity
    have hball_t : ∀ t : unitInterval, closedBall (γ t) (3 * ρ) ⊆ VOpen d := fun t u hu ↦
      hthick (mem_cthickening_of_dist_le_aux (mem_range_self t)
        ((mem_closedBall.mp hu).trans (by dsimp [ρ]; linarith)))
    have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
    obtain ⟨ε_u, hε_u, hε_step⟩ := Metric.uniformContinuous_iff.mp huc ρ hρ
    obtain ⟨M_n, hM_n⟩ := exists_nat_gt (1 / ε_u)
    set N_s : ℕ := M_n + 1
    have hNs_pos : (0 : ℝ) < (N_s : ℝ) := by positivity
    have hstep_le : 1 / (N_s : ℝ) < ε_u := by
      rw [div_lt_iff₀ hNs_pos]
      have h1 : 1 / ε_u < (N_s : ℝ) := hM_n.trans (by exact_mod_cast Nat.lt_succ_self M_n)
      have := (div_lt_iff₀ hε_u).mp h1; linarith
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 16 by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have htail : ∀ n ≥ N₀, ‖Φ_seq n z - Φ_seq n (zRef d)‖ ≤
        (N_s : ℝ) * ((480000 * M_W / ρ) * (ρ + 1)) := fun n hn ↦ by
      have hη_le : dyadicSide (idx n) ≤ ρ / 16 :=
        ((dyadicSide_anti (hn.trans (Nat.le_add_left n K))).trans_lt
          (by simpa [dyadicSide_def] using hN₀)).le
      have hη1 : dyadicSide (idx n) ≤ 1 := by
        have := dyadicSide_anti (Nat.zero_le (idx n)); simpa [dyadicSide_def] using this
      let pt : ℕ → unitInterval := fun i ↦
        ⟨min ((i : ℝ) / (N_s : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
      have hpt0 : γ (pt 0) = zRef d := by
        have : pt 0 = 0 := Subtype.ext (by simp [pt])
        rw [this, γ.source]
      have hptN : γ (pt N_s) = z := by
        have : pt N_s = 1 := Subtype.ext (by simp [pt])
        rw [this, γ.target]
      have hsum : ∀ m ≤ N_s, ‖Φ_seq n (γ (pt m)) - Φ_seq n (zRef d)‖ ≤
          (m : ℝ) * ((480000 * M_W / ρ) * (ρ + 1)) := by
        intro m hm
        induction m with
        | zero => rw [hpt0, sub_self, norm_zero]; simp
        | succ m ih =>
          have hdist_pt : dist (pt (m + 1)) (pt m) < ε_u := by
            rw [Subtype.dist_eq, Real.dist_eq]
            have h1 : (m : ℝ) / (N_s : ℝ) ≤ 1 :=
              (div_le_one hNs_pos).mpr (by exact_mod_cast (by omega : m ≤ N_s))
            have h2 : ((m + 1 : ℕ) : ℝ) / (N_s : ℝ) ≤ 1 :=
              (div_le_one hNs_pos).mpr (by exact_mod_cast hm)
            dsimp [pt]
            rw [min_eq_left h1, min_eq_left h2]
            have heq : ((m + 1 : ℕ) : ℝ) / (N_s : ℝ) - (m : ℝ) / (N_s : ℝ) = 1 / (N_s : ℝ) := by
              push_cast; ring
            rw [heq, abs_of_pos (by positivity)]; exact hstep_le
          have hγ_step : dist (γ (pt (m + 1))) (γ (pt m)) < ρ := hε_step hdist_pt
          have hs := hspec n
          have hloc := local_discrete_lipschitz d (hK_M.trans (Nat.le_add_right K n)) hMW_pos.le
            hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 (hW_abs n) hρ (hball_t (pt m)) hη_le
            (γ (pt m)) (mem_closedBall_self hρ.le) (γ (pt (m + 1))) (mem_closedBall.mpr hγ_step.le)
          have hvr := hs.2.2.2.2.2.2.2.2.1; rw [← hvr] at hloc
          have hstep_n : ‖Φ_seq n (γ (pt (m + 1))) - Φ_seq n (γ (pt m))‖ ≤
              (480000 * M_W / ρ) * (ρ + 1) := by
            have hre : (Φ_seq n (γ (pt (m + 1))) - Φ_seq n (γ (pt m))).re =
                W_seq n (gridCell (idx n) (γ (pt (m + 1)))) -
                W_seq n (gridCell (idx n) (γ (pt m))) := by dsimp [Φ_seq]; simp
            have him : (Φ_seq n (γ (pt (m + 1))) - Φ_seq n (γ (pt m))).im =
                v_raw n (gridCell (idx n) (γ (pt (m + 1)))) -
                v_raw n (gridCell (idx n) (γ (pt m))) := by dsimp [Φ_seq, v_seq]; simp
            have hsum_eq :
                240000 * M_W / ρ * (‖γ (pt (m + 1)) - γ (pt m)‖ + dyadicSide (idx n)) +
                  240000 * M_W / ρ * (‖γ (pt (m + 1)) - γ (pt m)‖ + dyadicSide (idx n)) =
                (480000 * M_W / ρ) * (‖γ (pt (m + 1)) - γ (pt m)‖ + dyadicSide (idx n)) := by ring
            have h1 : ‖Φ_seq n (γ (pt (m + 1))) - Φ_seq n (γ (pt m))‖ ≤
                (480000 * M_W / ρ) * (‖γ (pt (m + 1)) - γ (pt m)‖ + dyadicSide (idx n)) :=
              (Complex.norm_le_abs_re_add_abs_im _).trans
                (by rw [hre, him]; linarith [hloc.1, hloc.2, hsum_eq])
            have hnorm_le : ‖γ (pt (m + 1)) - γ (pt m)‖ ≤ ρ := by
              rw [← dist_eq_norm]; exact hγ_step.le
            exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          have htri := norm_add_le (Φ_seq n (γ (pt (m + 1))) - Φ_seq n (γ (pt m)))
            (Φ_seq n (γ (pt m)) - Φ_seq n (zRef d))
          rw [sub_add_sub_cancel] at htri
          have ih' := ih (by omega)
          push_cast; linarith
      simpa [hptN] using hsum N_s le_rfl
    have hΦ_ref : ∀ n, ‖Φ_seq n (zRef d)‖ ≤ M_W := fun n ↦ by
      have heq : Φ_seq n (zRef d) = (W_seq n (gridCell (idx n) (zRef d)) : ℂ) := by
        dsimp [Φ_seq, v_seq]; simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hcell : dyadicCenter (idx n) (gridCell (idx n) (zRef d)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have h1 := norm_dyadicCenter_gridCell_sub (idx n) (zRef d)
        have h2 : ‖zRef d‖ = (d.r₀ + 1) / 2 := by
          simp only [zRef_def]
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [d.hr₀_nonneg])]
        have h3 : dyadicSide (idx n) < (1 - d.r₀) / 32 :=
          (dyadicSide_anti (hK_M.trans (Nat.le_add_right K n))).trans_lt d.cc.hM_small
        have := norm_sub_norm_le (dyadicCenter (idx n) (gridCell (idx n) (zRef d))) (zRef d)
        linarith [d.hr₀_lt]
      exact hW_abs n _ (mem_diskGrid_iff.mpr hcell)
    have hN0_pos : 0 < N₀ := by
      by_contra h0; push Not at h0
      have hN0_eq : N₀ = 0 := Nat.eq_zero_of_le_zero h0
      have h2 : (2 : ℝ)⁻¹ ^ 0 = 1 := pow_zero _
      rw [hN0_eq, h2] at hN₀
      have hsub : closedBall (γ 0) (3 * ρ) ⊆ ball (0 : ℂ) 1 :=
        (hball_t 0).trans Set.sdiff_subset
      have hmem : γ 0 + ((3 * ρ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 :=
        hsub (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]))
      have hmem' : γ 0 - ((3 * ρ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 :=
        hsub (mem_closedBall.mpr (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]))
      have htri := norm_sub_le (γ 0 + ((3 * ρ : ℝ) : ℂ)) (γ 0 - ((3 * ρ : ℝ) : ℂ))
      have h6 : ‖(γ 0 + ((3 * ρ : ℝ) : ℂ)) - (γ 0 - ((3 * ρ : ℝ) : ℂ))‖ = 6 * ρ := by
        rw [show (γ 0 + ((3 * ρ : ℝ) : ℂ)) - (γ 0 - ((3 * ρ : ℝ) : ℂ)) = ((6 * ρ : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [mem_ball_zero_iff] at hmem hmem'
      linarith
    let M_fin : ℝ := max (M_W + (N_s : ℝ) * ((480000 * M_W / ρ) * (ρ + 1)))
      ((Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr hN0_pos⟩ (fun m ↦ ‖Φ_seq m z‖))
    refine ⟨M_fin, fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have htri := norm_add_le (Φ_seq n z - Φ_seq n (zRef d)) (Φ_seq n (zRef d))
      rw [sub_add_cancel] at htri
      have hsum_le : ‖Φ_seq n z‖ ≤ M_W + (N_s : ℝ) * ((480000 * M_W / ρ) * (ρ + 1)) := by
        linarith [htail n hn, hΦ_ref n]
      exact hsum_le.trans (le_max_left _ _)
    · push Not at hn
      exact (Finset.le_sup' (fun m ↦ ‖Φ_seq m z‖) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
  have hc_bdd : ∀ j : Fin d.cc.N, ∃ M : ℝ, ∀ n, ‖(c_seq n j : ℂ)‖ ≤ M := fun j ↦ by
    by_cases hne : (d.cc.A2 j).Nonempty
    · have ⟨w, hw⟩ := hne
      set z_j := dyadicCenter w.1 w.2
      have hzj_sq : z_j ∈ dyadicSquare w.1 w.2 := dyadicCenter_mem_square w.1 w.2
      have hzj_V : z_j ∈ VOpen d := dyadicSquare_subset_VOpen_of_A2 d j hw hzj_sq
      obtain ⟨M_z, hMz⟩ := hΦ_bdd z_j hzj_V
      have hw_le : ∀ n, w.1 ≤ idx n := fun n ↦ by
        have hwC := d.cc.hC_sub j (d.cc.hA2_sub j hw)
        rcases Finset.mem_biUnion.mp hwC with ⟨q', hq'W, hwq'⟩
        have hw1 : w.1 = q'.1 + 8 := (mem_subdiv8Square_iff.mp hwq').1
        have := d.cc.hM q' hq'W; have := hK_M; dsimp [idx]; omega
      refine ⟨M_z + ‖d.L z_j‖ + 1 + conjCollarBound δ, fun n ↦ ?_⟩
      have hp_mem : gridCell (idx n) z_j ∈ gridRefineSquare (idx n) w.1 w.2 := by
        rw [mem_gridRefineSquare_iff]
        have hmul : dyadicSide w.1 * (2 : ℝ) ^ (idx n) = (2 : ℝ) ^ (idx n - w.1) := by
          have := dyadicSide_eq_pow_mul (hw_le n)
          have h2 : (2 : ℝ) ^ (idx n) * dyadicSide (idx n) = 1 := two_pow_mul_dyadicSide (idx n)
          calc dyadicSide w.1 * (2 : ℝ) ^ (idx n)
              = ((2 : ℝ) ^ (idx n - w.1) * dyadicSide (idx n)) * (2 : ℝ) ^ (idx n) := by rw [this]
            _ = (2 : ℝ) ^ (idx n - w.1) * ((2 : ℝ) ^ (idx n) * dyadicSide (idx n)) := by ring
            _ = (2 : ℝ) ^ (idx n - w.1) := by rw [h2, mul_one]
        have hre : z_j.re * (2 : ℝ) ^ (idx n) =
            ((w.2.1 : ℝ) + 1 / 2) * (2 : ℝ) ^ (idx n - w.1) := by
          dsimp [z_j, wCenter_def]; rw [mul_assoc, hmul]
        have him : z_j.im * (2 : ℝ) ^ (idx n) =
            ((w.2.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ (idx n - w.1) := by
          dsimp [z_j, wCenter_def]; rw [mul_assoc, hmul]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (idx n - w.1) := by positivity
        dsimp [gridCell_def]
        refine ⟨Int.le_floor.mpr (by rw [hre]; push_cast; nlinarith),
          Int.floor_lt.mpr (by rw [hre]; push_cast; nlinarith),
          Int.le_floor.mpr (by rw [him]; push_cast; nlinarith),
          Int.floor_lt.mpr (by rw [him]; push_cast; nlinarith)⟩
      have hcol := (hspec n).2.2.2.2.2.2.2.2.2 j w hw _ hp_mem
      have hcp_sq : dyadicCenter (idx n) (gridCell (idx n) z_j) ∈ dyadicSquare w.1 w.2 := by
        rw [← biUnion_gridRefineSquare_eq (hw_le n) w.2]
        exact Set.mem_biUnion hp_mem (dyadicCenter_mem_square _ _)
      have hL_osc : ‖d.L (dyadicCenter (idx n) (gridCell (idx n) z_j)) - d.L z_j‖ ≤ 1 / 16 :=
        d.hL_C_osc j w (d.cc.hA2_sub j hw) _ hzj_sq _ hcp_sq
      have hL_bd : |(d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im| ≤ ‖d.L z_j‖ + 1 := by
        calc |(d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im|
            ≤ ‖d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))‖ := Complex.abs_im_le_norm _
          _ ≤ ‖d.L (dyadicCenter (idx n) (gridCell (idx n) z_j)) - d.L z_j‖ + ‖d.L z_j‖ := by
              have := norm_add_le (d.L (dyadicCenter (idx n) (gridCell (idx n) z_j)) - d.L z_j)
                (d.L z_j); rwa [sub_add_cancel] at this
          _ ≤ ‖d.L z_j‖ + 1 := by linarith
      have hv_bd : |v_seq n (gridCell (idx n) z_j)| ≤ M_z := by
        have h1 : (Φ_seq n z_j).im = v_seq n (gridCell (idx n) z_j) := by dsimp [Φ_seq]; simp
        rw [← h1]; exact (Complex.abs_im_le_norm _).trans (hMz n)
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc_eq : c_seq n j = c_raw n j - v_raw n (gridCell (idx n) (zRef d)) := by
        dsimp [c_seq]; simp only [hne, ↓reduceIte]
      rw [hc_eq]
      have hrew : c_raw n j - v_raw n (gridCell (idx n) (zRef d)) =
          v_seq n (gridCell (idx n) z_j) - (d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im -
          (v_raw n (gridCell (idx n) z_j) - (d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im -
            c_raw n j) := by dsimp [v_seq]; ring
      rw [hrew]
      have t1 := abs_sub (v_seq n (gridCell (idx n) z_j) -
        (d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im)
        (v_raw n (gridCell (idx n) z_j) - (d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im -
          c_raw n j)
      have t2 := abs_sub (v_seq n (gridCell (idx n) z_j))
        ((d.L (dyadicCenter (idx n) (gridCell (idx n) z_j))).im)
      linarith
    · refine ⟨0, fun n ↦ ?_⟩; dsimp [c_seq]; simp [hne]
  -- Diagonal extraction on rational points in `VOpen d` and component indices `Fin d.cc.N`.
  let qToC : ℚ × ℚ → ℂ := fun q ↦ ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I
  let QSet := { q : ℚ × ℚ // qToC q ∈ VOpen d }
  let diagF : QSet ⊕ Fin d.cc.N → ℕ → ℂ := fun a n ↦
    match a with
    | Sum.inl q => Φ_seq n (qToC q.1)
    | Sum.inr j => (c_seq n j : ℂ)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_forall_tendsto diagF fun a ↦ by
    cases a with
    | inl q => exact hΦ_bdd (qToC q.1) q.2
    | inr j => exact hc_bdd j
  have hdense_Q : ∀ z ∈ VOpen d, ∀ r > 0, ∃ q : QSet, ‖qToC q.1 - z‖ < r := fun z hz r hr ↦ by
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_VOpen d) z hz
    set ρ := min r ε₀
    have hρ : 0 < ρ := lt_min hr hε₀
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - ρ / 3 < z.re + ρ / 3 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - ρ / 3 < z.im + ρ / 3 by linarith)
    have hdist : ‖qToC (qx, qy) - z‖ < ρ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (qToC (qx, qy) - z)
      have hre : |(qToC (qx, qy) - z).re| < ρ / 3 := by
        have hEq : (qToC (qx, qy) - z).re = (qx : ℝ) - z.re := by simp [qToC]
        rw [hEq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have him : |(qToC (qx, qy) - z).im| < ρ / 3 := by
        have hEq : (qToC (qx, qy) - z).im = (qy : ℝ) - z.im := by simp [qToC]
        rw [hEq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    refine ⟨⟨(qx, qy), hball (mem_ball.mpr ?_)⟩, hdist.trans_le (min_le_left _ _)⟩
    rw [dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
  have hconv_all : ∀ z ∈ VOpen d, ∃ L : ℂ, Tendsto (fun n ↦ Φ_seq (φ n) z) atTop (𝓝 L) := by
    intro z hz
    obtain ⟨ε₀, hε₀, hball0⟩ := Metric.isOpen_iff.mp (isOpen_VOpen d) z hz
    set ρ := ε₀ / 4
    have hρ : 0 < ρ := by positivity
    have hball : closedBall z (3 * ρ) ⊆ VOpen d := fun u hu ↦
      hball0 (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by dsimp [ρ]; linarith)))
    obtain ⟨N₀, hN₀⟩ := hlip_ball hρ hball
    set L_lip := 480000 * M_W / ρ
    have hL_pos : 0 < L_lip := by positivity
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨q, hqz⟩ := hdense_Q z hz (min ρ (ε / (6 * L_lip))) (lt_min hρ (by positivity))
    obtain ⟨Lq, hLq⟩ := hφ_lim (Sum.inl q)
    have hq_cau := Metric.cauchySeq_iff.mp hLq.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hq_cau
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (6 * L_lip) by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨max (max N₀ N₁) N₂, fun m hm n hn ↦ ?_⟩
    have hm0 : N₀ ≤ φ m :=
      ((le_max_left N₀ N₁).trans (le_max_left _ _)).trans (hm.trans (hφ_mono.id_le m))
    have hn0 : N₀ ≤ φ n :=
      ((le_max_left N₀ N₁).trans (le_max_left _ _)).trans (hn.trans (hφ_mono.id_le n))
    have hm1 : N₁ ≤ m := ((le_max_right N₀ N₁).trans (le_max_left _ _)).trans hm
    have hn1 : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_left _ _)).trans hn
    have hηm : dyadicSide (idx (φ m)) < ε / (6 * L_lip) :=
      (dyadicSide_anti (((le_max_right _ _).trans hm).trans ((hφ_mono.id_le m).trans
        (Nat.le_add_left _ K)))).trans_lt (by simpa [dyadicSide_def] using hN₂)
    have hηn : dyadicSide (idx (φ n)) < ε / (6 * L_lip) :=
      (dyadicSide_anti (((le_max_right _ _).trans hn).trans ((hφ_mono.id_le n).trans
        (Nat.le_add_left _ K)))).trans_lt (by simpa [dyadicSide_def] using hN₂)
    have hq_cb : qToC q.1 ∈ closedBall z ρ := by
      rw [mem_closedBall, dist_eq_norm]; exact hqz.le.trans (min_le_left _ _)
    have h1 := hN₀ (φ m) hm0 (qToC q.1) hq_cb z (mem_closedBall_self hρ.le)
    have h2 := hN₀ (φ n) hn0 z (mem_closedBall_self hρ.le) (qToC q.1) hq_cb
    have h3 : ‖Φ_seq (φ m) (qToC q.1) - Φ_seq (φ n) (qToC q.1)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₁ m hm1 n hn1
    have hqz' : ‖z - qToC q.1‖ < ε / (6 * L_lip) := by
      rw [norm_sub_rev]; exact hqz.trans_le (min_le_right _ _)
    have hadd_eq : ε / (6 * L_lip) + ε / (6 * L_lip) = ε / (3 * L_lip) := by
      field_simp [hL_pos.ne']; ring
    have h1' : ‖Φ_seq (φ m) z - Φ_seq (φ m) (qToC q.1)‖ < ε / 3 :=
      h1.trans_lt (by
        have : L_lip * (‖z - qToC q.1‖ + dyadicSide (idx (φ m))) < L_lip * (ε / (3 * L_lip)) :=
          mul_lt_mul_of_pos_left (by linarith) hL_pos
        calc L_lip * (‖z - qToC q.1‖ + dyadicSide (idx (φ m)))
            < L_lip * (ε / (3 * L_lip)) := this
          _ = ε / 3 := by field_simp [hL_pos.ne'])
    have h2' : ‖Φ_seq (φ n) (qToC q.1) - Φ_seq (φ n) z‖ < ε / 3 :=
      h2.trans_lt (by
        have hqz'' : ‖qToC q.1 - z‖ < ε / (6 * L_lip) := hqz.trans_le (min_le_right _ _)
        have : L_lip * (‖qToC q.1 - z‖ + dyadicSide (idx (φ n))) < L_lip * (ε / (3 * L_lip)) :=
          mul_lt_mul_of_pos_left (by linarith) hL_pos
        calc L_lip * (‖qToC q.1 - z‖ + dyadicSide (idx (φ n)))
            < L_lip * (ε / (3 * L_lip)) := this
          _ = ε / 3 := by field_simp [hL_pos.ne'])
    rw [dist_eq_norm]
    have htri1 := norm_add_le (Φ_seq (φ m) z - Φ_seq (φ m) (qToC q.1))
      (Φ_seq (φ m) (qToC q.1) - Φ_seq (φ n) z)
    have htri2 := norm_add_le (Φ_seq (φ m) (qToC q.1) - Φ_seq (φ n) (qToC q.1))
      (Φ_seq (φ n) (qToC q.1) - Φ_seq (φ n) z)
    rw [sub_add_sub_cancel] at htri1 htri2; linarith
  let Φ : ℂ → ℂ := fun z ↦ if h : z ∈ VOpen d then Classical.choose (hconv_all z h) else 0
  let c : Fin d.cc.N → ℝ := fun j ↦ (Classical.choose (hφ_lim (Sum.inr j))).re
  have hΦ_lim : ∀ z ∈ VOpen d, Tendsto (fun n ↦ Φ_seq (φ n) z) atTop (𝓝 (Φ z)) := fun z hz ↦ by
    dsimp [Φ]; simp only [hz, ↓reduceDIte]; exact Classical.choose_spec (hconv_all z hz)
  have hc_lim : ∀ j : Fin d.cc.N, Tendsto (fun n ↦ c_seq (φ n) j) atTop (𝓝 (c j)) := fun j ↦ by
    have h := (Complex.continuous_re.tendsto _).comp (Classical.choose_spec (hφ_lim (Sum.inr j)))
    exact h.congr fun n ↦ by simp [diagF]
  have hη_tendsto : Tendsto (fun n ↦ dyadicSide (idx (φ n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n ↦ idx (φ n)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (hφ_mono.id_le n).trans (Nat.le_add_left _ K)) tendsto_id
    exact (h1.comp h2).congr fun n ↦ by simp [dyadicSide_def]
  have hΦ_lip : ∀ {z₀ : ℂ} {ρ : ℝ}, 0 < ρ → closedBall z₀ (3 * ρ) ⊆ VOpen d →
      ∀ z₁ ∈ closedBall z₀ ρ, ∀ z₂ ∈ closedBall z₀ ρ,
        ‖Φ z₂ - Φ z₁‖ ≤ (480000 * M_W / ρ) * ‖z₂ - z₁‖ := by
    intro z₀ ρ hρ hball z₁ hz₁ z₂ hz₂
    obtain ⟨N₀, hN₀⟩ := hlip_ball hρ hball
    have h1 : Tendsto (fun n ↦ ‖Φ_seq (φ n) z₂ - Φ_seq (φ n) z₁‖) atTop (𝓝 ‖Φ z₂ - Φ z₁‖) :=
      ((hΦ_lim z₂ (hball (closedBall_subset_closedBall (by linarith) hz₂))).sub
        (hΦ_lim z₁ (hball (closedBall_subset_closedBall (by linarith) hz₁)))).norm
    have h2 : Tendsto (fun n ↦ (480000 * M_W / ρ) * (‖z₂ - z₁‖ + dyadicSide (idx (φ n)))) atTop
        (𝓝 ((480000 * M_W / ρ) * ‖z₂ - z₁‖)) := by
      simpa using (tendsto_const_nhds.add hη_tendsto).const_mul (480000 * M_W / ρ)
    exact le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.mpr ⟨N₀, fun m hm ↦
      hN₀ (φ m) (hm.trans (hφ_mono.id_le m)) z₁ hz₁ z₂ hz₂⟩)
  have hΦ_cont : ContinuousOn Φ (VOpen d) := by
    intro z hz
    obtain ⟨ε₀, hε₀, hball0⟩ := Metric.isOpen_iff.mp (isOpen_VOpen d) z hz
    set ρ := ε₀ / 4
    have hρ : 0 < ρ := by positivity
    have hball : closedBall z (3 * ρ) ⊆ VOpen d := fun u hu ↦
      hball0 (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by dsimp [ρ]; linarith)))
    set L_lip := 480000 * M_W / ρ
    have hL_pos : 0 < L_lip := by positivity
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ρ (ε / (2 * L_lip)), lt_min hρ (by positivity), fun u _ hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu_cb : u ∈ closedBall z ρ := by
      rw [mem_closedBall, dist_eq_norm]; exact hu.le.trans (min_le_left _ _)
    have hle := hΦ_lip hρ hball z (mem_closedBall_self hρ.le) u hu_cb
    calc ‖Φ u - Φ z‖ ≤ L_lip * ‖u - z‖ := hle
      _ < L_lip * (ε / (2 * L_lip)) :=
          mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) hL_pos
      _ = ε / 2 := by field_simp [hL_pos.ne']
      _ < ε := by linarith
  have hΦ_unif : ∀ {K_c : Set ℂ}, IsCompact K_c → K_c ⊆ VOpen d →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K_c, ‖Φ_seq (φ n) z - Φ z‖ ≤ ε := by
    intro K_c hKc hKsub ε hε
    obtain ⟨δ_t, hδ_t, hthick⟩ := hKc.exists_cthickening_subset_open (isOpen_VOpen d) hKsub
    set ρ := δ_t / 4
    have hρ : 0 < ρ := by positivity
    have hball_x : ∀ x ∈ K_c, closedBall x (3 * ρ) ⊆ VOpen d := fun x hx u hu ↦
      hthick (mem_cthickening_of_dist_le_aux hx
        ((mem_closedBall.mp hu).trans (by dsimp [ρ]; linarith)))
    set L_lip := 480000 * M_W / ρ
    have hL_pos : 0 < L_lip := by positivity
    set r_cov := min ρ (ε / (6 * L_lip))
    have hr_cov : 0 < r_cov := lt_min hρ (by positivity)
    obtain ⟨S, hSK, hS_cov⟩ := hKc.elim_nhds_subcover (fun x : ℂ ↦ ball x r_cov)
      (fun x _ ↦ ball_mem_nhds x hr_cov)
    obtain ⟨N_η, hN_η⟩ := exists_pow_lt_of_lt_one (show 0 < min (ρ / 16) (ε / (6 * L_lip)) by
      exact lt_min (by positivity) (by positivity)) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hS_conv : ∀ x ∈ S, ∃ Nx : ℕ, ∀ n ≥ Nx, ‖Φ_seq (φ n) x - Φ x‖ ≤ ε / 3 := fun x hx ↦ by
      obtain ⟨Nx, hNx⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp (hΦ_lim x (hKsub (hSK x hx))) (ε / 3) (by positivity))
      exact ⟨Nx, fun n hn ↦ by simpa [dist_eq_norm] using (hNx n hn).le⟩
    let N_fin : ℕ :=
      max N_η (S.sup fun x ↦ if hx : x ∈ S then Classical.choose (hS_conv x hx) else 0)
    refine ⟨N_fin, fun n hn z hz ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hS_cov hz) with ⟨x, hxS, hzx⟩
    have hη_lt : dyadicSide (idx (φ n)) < min (ρ / 16) (ε / (6 * L_lip)) :=
      (dyadicSide_anti (((le_max_left _ _).trans hn).trans ((hφ_mono.id_le n).trans
        (Nat.le_add_left _ K)))).trans_lt (by simpa [dyadicSide_def] using hN_η)
    have hzx_cb : z ∈ closedBall x ρ := by
      rw [mem_closedBall]; exact (mem_ball.mp hzx).le.trans (min_le_left _ _)
    have hs := hspec (φ n)
    have hloc := local_discrete_lipschitz d (hK_M.trans (Nat.le_add_right K (φ n))) hMW_pos.le
      hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 (hW_abs (φ n)) hρ (hball_x x (hSK x hxS))
      (hη_lt.le.trans (min_le_left _ _)) x (mem_closedBall_self hρ.le) z hzx_cb
    have hvr := hs.2.2.2.2.2.2.2.2.1; rw [← hvr] at hloc
    have h1 : ‖Φ_seq (φ n) z - Φ_seq (φ n) x‖ ≤ ε / 3 := by
      have hre : (Φ_seq (φ n) z - Φ_seq (φ n) x).re =
          W_seq (φ n) (gridCell (idx (φ n)) z) - W_seq (φ n) (gridCell (idx (φ n)) x) := by
        dsimp [Φ_seq]; simp
      have him : (Φ_seq (φ n) z - Φ_seq (φ n) x).im =
          v_raw (φ n) (gridCell (idx (φ n)) z) - v_raw (φ n) (gridCell (idx (φ n)) x) := by
        dsimp [Φ_seq, v_seq]; simp
      have hsum_eq :
          240000 * M_W / ρ * (‖z - x‖ + dyadicSide (idx (φ n))) +
            240000 * M_W / ρ * (‖z - x‖ + dyadicSide (idx (φ n))) =
          L_lip * (‖z - x‖ + dyadicSide (idx (φ n))) := by dsimp [L_lip]; ring
      have hbd : ‖Φ_seq (φ n) z - Φ_seq (φ n) x‖ ≤ L_lip * (‖z - x‖ + dyadicSide (idx (φ n))) :=
        (Complex.norm_le_abs_re_add_abs_im _).trans
          (by rw [hre, him]; linarith [hloc.1, hloc.2, hsum_eq])
      have hzx' : ‖z - x‖ < ε / (6 * L_lip) := by
        rw [← dist_eq_norm]; exact (mem_ball.mp hzx).trans_le (min_le_right _ _)
      have hη' : dyadicSide (idx (φ n)) < ε / (6 * L_lip) := hη_lt.trans_le (min_le_right _ _)
      have hadd_eq : ε / (6 * L_lip) + ε / (6 * L_lip) = ε / (3 * L_lip) := by
        field_simp [hL_pos.ne']; ring
      have hmul : L_lip * (‖z - x‖ + dyadicSide (idx (φ n))) ≤ L_lip * (ε / (3 * L_lip)) :=
        mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
      have heq : L_lip * (ε / (3 * L_lip)) = ε / 3 := by field_simp [hL_pos.ne']
      linarith
    have h2 : ‖Φ_seq (φ n) x - Φ x‖ ≤ ε / 3 := by
      have hle : Classical.choose (hS_conv x hxS) ≤ n := by
        have hsup := Finset.le_sup (f := fun y ↦ if hy : y ∈ S then
          Classical.choose (hS_conv y hy) else 0) hxS
        simp only [hxS, ↓reduceDIte] at hsup
        exact hsup.trans ((le_max_right _ _).trans hn)
      exact Classical.choose_spec (hS_conv x hxS) n hle
    have h3 : ‖Φ x - Φ z‖ ≤ ε / 3 := by
      rw [norm_sub_rev]
      have hle := hΦ_lip hρ (hball_x x (hSK x hxS)) x (mem_closedBall_self hρ.le) z hzx_cb
      have hzx' : ‖z - x‖ < ε / (6 * L_lip) := by
        rw [← dist_eq_norm]; exact (mem_ball.mp hzx).trans_le (min_le_right _ _)
      have hmul : L_lip * ‖z - x‖ ≤ L_lip * (ε / (6 * L_lip)) :=
        mul_le_mul_of_nonneg_left hzx'.le hL_pos.le
      have heq : L_lip * (ε / (6 * L_lip)) = ε / 6 := by field_simp [hL_pos.ne']
      linarith
    have htri1 := norm_add_le (Φ_seq (φ n) z - Φ_seq (φ n) x) (Φ_seq (φ n) x - Φ z)
    have htri2 := norm_add_le (Φ_seq (φ n) x - Φ x) (Φ x - Φ z)
    rw [sub_add_sub_cancel] at htri1 htri2; linarith
  -- Verify `DifferentiableOn ℂ Φ (VOpen d)` via extracted `morera_of_discrete_approx`.
  have hΦ_diff : DifferentiableOn ℂ Φ (VOpen d) := by
    refine morera_of_discrete_approx d hMW_pos (fun n ↦ idx (φ n))
      (fun n ↦ hK_M.trans (Nat.le_add_right K (φ n))) hη_tendsto
      (fun n ↦ W_seq (φ n)) (fun n ↦ v_seq (φ n)) (fun n ↦ hW_abs (φ n))
      (fun n x y hv1 hv2 ↦ ?_) (fun n x y hv1 hv2 ↦ ?_) hΦ_cont hΦ_unif
    · have hhs := hspec (φ n)
      have hdx := discConj_dx hhs.2.2.2.2.2.2.2.1 (Finset.mem_sdiff.mp hv1).1
      rw [← hhs.2.2.2.2.2.2.2.2.1] at hdx
      have hJy : discFluxY (omegaGrid d (idx (φ n))) (U_seq (φ n)) (F_seq (φ n)) (x + 1, y) =
          W_seq (φ n) (x + 1, y + 1) - W_seq (φ n) (x + 1, y) := by
        dsimp [discFluxY_def, W_seq]
        simp only [(Finset.mem_sdiff.mp hv1).2, (Finset.mem_sdiff.mp hv2).2, or_self,
          ↓reduceIte]; ring
      dsimp [v_seq]; simp only [add_sub_cancel_right] at hdx; linarith
    · have hhs := hspec (φ n)
      have hdy := discConj_dy (discFluxX (omegaGrid d (idx (φ n))) (U_seq (φ n)) (F_seq (φ n)))
        (discFluxY (omegaGrid d (idx (φ n))) (U_seq (φ n)) (F_seq (φ n))) (x, y + 1)
      rw [← hhs.2.2.2.2.2.2.2.2.1] at hdy
      have hJx : discFluxX (omegaGrid d (idx (φ n))) (U_seq (φ n)) (F_seq (φ n)) (x, y + 1) =
          W_seq (φ n) (x + 1, y + 1) - W_seq (φ n) (x, y + 1) := by
        dsimp [discFluxX_def, W_seq]
        simp only [(Finset.mem_sdiff.mp hv1).2, (Finset.mem_sdiff.mp hv2).2, or_self,
          ↓reduceIte]; ring
      dsimp [v_seq]; simp only [add_sub_cancel_right] at hdy; linarith
  -- Real-part bounds on `VOpen d` and collar matching bounds on `dyadicSquare w.1 w.2`.
  refine ⟨Φ, c, hΦ_diff, ?_, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hre_lim : Tendsto (fun n ↦ W_seq (φ n) (gridCell (idx (φ n)) z)) atTop (𝓝 (Φ z).re) :=
      ((Complex.continuous_re.tendsto _).comp (hΦ_lim z hz)).congr fun n ↦ by simp [Φ_seq]
    obtain ⟨N_d, hN_d⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - ‖z‖) / 2 by linarith)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hev_disk : ∀ᶠ n in atTop, gridCell (idx (φ n)) z ∈ diskGrid (idx (φ n)) := by
      filter_upwards [eventually_ge_atTop N_d] with n hn
      rw [mem_diskGrid_iff, mem_ball_zero_iff]
      have h1 := norm_dyadicCenter_gridCell_sub (idx (φ n)) z
      have h2 : dyadicSide (idx (φ n)) < (1 - ‖z‖) / 2 :=
        (dyadicSide_anti (hn.trans ((hφ_mono.id_le n).trans (Nat.le_add_left _ K)))).trans_lt
          (by simpa [dyadicSide_def] using hN_d)
      have := norm_sub_norm_le (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z)) z
      linarith
    have hlo_lim : Tendsto (fun n ↦ -Real.log (4 / δ) - C_u * dyadicSide (idx (φ n))) atTop
        (𝓝 (-Real.log (4 / δ))) := by
      simpa using tendsto_const_nhds.sub (hη_tendsto.const_mul C_u)
    exact ⟨le_of_tendsto_of_tendsto hlo_lim hre_lim
        (hev_disk.mono fun n hn ↦ (hW_bounds (φ n) _ hn).1),
      le_of_tendsto hre_lim (hev_disk.mono fun n hn ↦ (hW_bounds (φ n) _ hn).2)⟩
  · intro j w hw z hz
    have hw_ne : (d.cc.A2 j).Nonempty := ⟨w, hw⟩
    have hw_le : ∀ n, w.1 ≤ idx (φ n) := fun n ↦ by
      have hwC := d.cc.hC_sub j (d.cc.hA2_sub j hw)
      rcases Finset.mem_biUnion.mp hwC with ⟨q', hq'W, hwq'⟩
      have hw1 : w.1 = q'.1 + 8 := (mem_subdiv8Square_iff.mp hwq').1
      have := d.cc.hM q' hq'W; have := hK_M; dsimp [idx]; omega
    have hstrict_bd : ∀ z' : ℂ,
        (w.2.1 : ℝ) * dyadicSide w.1 < z'.re → z'.re < ((w.2.1 : ℝ) + 1) * dyadicSide w.1 →
        (w.2.2 : ℝ) * dyadicSide w.1 < z'.im → z'.im < ((w.2.2 : ℝ) + 1) * dyadicSide w.1 →
        |(Φ z').re - (d.L z').re| ≤ potentialBound δ ∧
        |(Φ z').im - (d.L z').im - c j| ≤ conjCollarBound δ := fun z' hx1 hx2 hy1 hy2 ↦ by
      have hz'_sq : z' ∈ dyadicSquare w.1 w.2 := ⟨hx1.le, hx2.le, hy1.le, hy2.le⟩
      have hz'_V : z' ∈ VOpen d := dyadicSquare_subset_VOpen_of_A2 d j hw hz'_sq
      have hz'_U : z' ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) :=
        d.cc.hU_sup j (Set.mem_biUnion (d.cc.hA2_sub j hw) hz'_sq)
      have hcell_w : ∀ n, gridCell (idx (φ n)) z' ∈ gridRefineSquare (idx (φ n)) w.1 w.2 :=
        fun n ↦ by
          rw [mem_gridRefineSquare_iff]
          have hmul : dyadicSide w.1 * (2 : ℝ) ^ (idx (φ n)) = (2 : ℝ) ^ (idx (φ n) - w.1) := by
            have h1 := dyadicSide_eq_pow_mul (hw_le n)
            have h2 := two_pow_mul_dyadicSide (idx (φ n))
            calc dyadicSide w.1 * (2 : ℝ) ^ (idx (φ n))
                = ((2 : ℝ) ^ (idx (φ n) - w.1) * dyadicSide (idx (φ n))) *
                    (2 : ℝ) ^ (idx (φ n)) := by rw [h1]
              _ = (2 : ℝ) ^ (idx (φ n) - w.1) *
                    ((2 : ℝ) ^ (idx (φ n)) * dyadicSide (idx (φ n))) := by ring
              _ = (2 : ℝ) ^ (idx (φ n) - w.1) := by rw [h2, mul_one]
          have h2p : (0 : ℝ) < (2 : ℝ) ^ (idx (φ n)) := by positivity
          dsimp [gridCell_def]
          refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_,
            Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
          · have := mul_le_mul_of_nonneg_right hx1.le h2p.le
            rw [mul_assoc, hmul] at this; exact_mod_cast this
          · have := mul_lt_mul_of_pos_right hx2 h2p
            rw [mul_assoc, hmul] at this; exact_mod_cast this
          · have := mul_le_mul_of_nonneg_right hy1.le h2p.le
            rw [mul_assoc, hmul] at this; exact_mod_cast this
          · have := mul_lt_mul_of_pos_right hy2 h2p
            rw [mul_assoc, hmul] at this; exact_mod_cast this
      have hcent_lim : Tendsto (fun n ↦ dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))
          atTop (𝓝 z') := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hη_tendsto.eventually (gt_mem_nhds hε)] with n hn
        rw [dist_eq_norm]
        exact (norm_dyadicCenter_gridCell_sub _ _).trans_lt hn
      have hL_cont : ContinuousAt d.L z' :=
        (d.hL_diff j).continuousOn.continuousAt
          ((isOpen_gridThickening d.cc.M₀ (d.cc.fillCells j)).mem_nhds hz'_U)
      have hL_lim : Tendsto (fun n ↦ d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z')))
          atTop (𝓝 (d.L z')) := hL_cont.tendsto.comp hcent_lim
      have hW_lim : Tendsto (fun n ↦ W_seq (φ n) (gridCell (idx (φ n)) z')) atTop
          (𝓝 (Φ z').re) :=
        ((Complex.continuous_re.tendsto _).comp (hΦ_lim z' hz'_V)).congr fun n ↦ by simp [Φ_seq]
      have hv_lim : Tendsto (fun n ↦ v_seq (φ n) (gridCell (idx (φ n)) z')) atTop
          (𝓝 (Φ z').im) :=
        ((Complex.continuous_im.tendsto _).comp (hΦ_lim z' hz'_V)).congr fun n ↦ by simp [Φ_seq]
      constructor
      · have hdiff_lim : Tendsto (fun n ↦ |W_seq (φ n) (gridCell (idx (φ n)) z') -
            (d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))).re|) atTop
            (𝓝 |(Φ z').re - (d.L z').re|) :=
          (hW_lim.sub ((Complex.continuous_re.tendsto _).comp hL_lim)).abs
        have hbd_lim : Tendsto (fun n ↦ potentialBound δ + C_u * dyadicSide (idx (φ n))) atTop
            (𝓝 (potentialBound δ)) := by
          simpa using tendsto_const_nhds.add (hη_tendsto.const_mul C_u)
        refine le_of_tendsto_of_tendsto hdiff_lim hbd_lim (Eventually.of_forall fun n ↦ ?_)
        have hcp_sq : dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z') ∈
            dyadicSquare w.1 w.2 := by
          rw [← biUnion_gridRefineSquare_eq (hw_le n) w.2]
          exact Set.mem_biUnion (hcell_w n) (dyadicCenter_mem_square _ _)
        have hcp_U : dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z') ∈
            gridThickening d.cc.M₀ (d.cc.fillCells j) :=
          d.cc.hU_sup j (Set.mem_biUnion (d.cc.hA2_sub j hw) hcp_sq)
        have hcp_D : gridCell (idx (φ n)) z' ∈ diskGrid (idx (φ n)) :=
          mem_diskGrid_iff.mpr (dyadicSquare_subset_VOpen_of_A2 d j hw hcp_sq).1
        have hB1 : (7 / 8 : ℝ) * δ ≤
            ‖blaschkeProduct u₁ A₁ (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))‖ :=
          (d.hB₂_U j _ hcp_U).2
        have hu0_eq :
            truncLogPotential δ u₁ A₁ (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z')) =
            (d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))).re := by
          have hne : blaschkeProduct u₁ A₁
              (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z')) ≠ 0 :=
            norm_pos_iff.mp (by linarith)
          simp only [truncLogPotential_def]
          simp only [hne, ↓reduceIte]
          rw [logTrunc_eq_id_of_ge hδ0 (Real.log_le_log (by positivity) (by linarith)),
            d.hL_re_eq j _ hcp_U]
        have hU_err := (hspec (φ n)).2.2.2.1 _ hcp_D
        have hF_bd := (hspec (φ n)).2.2.2.2.2.2.1 (gridCell (idx (φ n)) z')
        rw [hu0_eq] at hU_err
        dsimp [W_seq]
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hU_err).1, (abs_le.mp hU_err).2,
          hF_bd.1, hF_bd.2, potentialBound_pos hδ0 hδ1]
      · have him_lim : Tendsto (fun n ↦ |v_seq (φ n) (gridCell (idx (φ n)) z') -
            (d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))).im - c_seq (φ n) j|) atTop
            (𝓝 |(Φ z').im - (d.L z').im - c j|) :=
          ((hv_lim.sub ((Complex.continuous_im.tendsto _).comp hL_lim)).sub (hc_lim j)).abs
        refine le_of_tendsto him_lim (Eventually.of_forall fun n ↦ ?_)
        have hcol := (hspec (φ n)).2.2.2.2.2.2.2.2.2 j w hw _ (hcell_w n)
        have heq : v_seq (φ n) (gridCell (idx (φ n)) z') -
            (d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))).im - c_seq (φ n) j =
            v_raw (φ n) (gridCell (idx (φ n)) z') -
            (d.L (dyadicCenter (idx (φ n)) (gridCell (idx (φ n)) z'))).im - c_raw (φ n) j := by
          dsimp [v_seq, c_seq]; simp only [hw_ne, ↓reduceIte]; ring
        rw [heq]; exact hcol
    -- Extend from the strict interior of `dyadicSquare w.1 w.2` to its closure by continuity.
    let seq_z : ℕ → ℂ := fun m ↦
      (1 - (1 : ℝ) / ((m : ℝ) + 2)) • z + ((1 : ℝ) / ((m : ℝ) + 2)) • dyadicCenter w.1 w.2
    have hseq_tend : Tendsto seq_z atTop (𝓝 z) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun m : ℕ ↦ (1 - (1 : ℝ) / ((m : ℝ) + 2)) • z +
          ((1 : ℝ) / ((m : ℝ) + 2)) • dyadicCenter w.1 w.2) atTop
          (𝓝 (((1 : ℝ) - 0) • z + (0 : ℝ) • dyadicCenter w.1 w.2)) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const z).add
          (h0.smul_const (dyadicCenter w.1 w.2))
      simpa [seq_z] using h1
    have hseq_strict : ∀ m, |(Φ (seq_z m)).re - (d.L (seq_z m)).re| ≤ potentialBound δ ∧
        |(Φ (seq_z m)).im - (d.L (seq_z m)).im - c j| ≤ conjCollarBound δ := fun m ↦ by
      set t : ℝ := 1 / ((m : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      have hs : 0 < dyadicSide w.1 := dyadicSide_pos w.1
      have hre : (seq_z m).re =
          (1 - t) * z.re + t * (((w.2.1 : ℝ) + 1 / 2) * dyadicSide w.1) := by
        dsimp only [seq_z, t]
        rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        simp [wCenter_def]
      have him : (seq_z m).im =
          (1 - t) * z.im + t * (((w.2.2 : ℝ) + 1 / 2) * dyadicSide w.1) := by
        dsimp only [seq_z, t]
        rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
        simp [wCenter_def]
      exact hstrict_bd (seq_z m) (by rw [hre]; nlinarith [hz.1, hs])
        (by rw [hre]; nlinarith [hz.2.1, hs]) (by rw [him]; nlinarith [hz.2.2.1, hs])
        (by rw [him]; nlinarith [hz.2.2.2, hs])
    have hz_V : z ∈ VOpen d := dyadicSquare_subset_VOpen_of_A2 d j hw hz
    have hz_U : z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) :=
      d.cc.hU_sup j (Set.mem_biUnion (d.cc.hA2_sub j hw) hz)
    have hΦ_at : ContinuousAt Φ z := hΦ_cont.continuousAt ((isOpen_VOpen d).mem_nhds hz_V)
    have hL_at : ContinuousAt d.L z :=
      (d.hL_diff j).continuousOn.continuousAt
        ((isOpen_gridThickening d.cc.M₀ (d.cc.fillCells j)).mem_nhds hz_U)
    have hre_t : Tendsto (fun m ↦ |(Φ (seq_z m)).re - (d.L (seq_z m)).re|) atTop
        (𝓝 |(Φ z).re - (d.L z).re|) :=
      (((Complex.continuous_re.tendsto _).comp (hΦ_at.tendsto.comp hseq_tend)).sub
        ((Complex.continuous_re.tendsto _).comp (hL_at.tendsto.comp hseq_tend))).abs
    have him_t : Tendsto (fun m ↦ |(Φ (seq_z m)).im - (d.L (seq_z m)).im - c j|) atTop
        (𝓝 |(Φ z).im - (d.L z).im - c j|) :=
      ((((Complex.continuous_im.tendsto _).comp (hΦ_at.tendsto.comp hseq_tend)).sub
        ((Complex.continuous_im.tendsto _).comp (hL_at.tendsto.comp hseq_tend))).sub
        tendsto_const_nhds).abs
    exact ⟨le_of_tendsto hre_t (Eventually.of_forall fun m ↦ (hseq_strict m).1),
      le_of_tendsto him_t (Eventually.of_forall fun m ↦ (hseq_strict m).2)⟩

end Complex
