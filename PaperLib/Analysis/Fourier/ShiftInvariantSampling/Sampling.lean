module

public import PaperLib.Analysis.Fourier.ShiftInvariantSampling.ZeroDensity

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Sampling Inequalities and Critical-Density Sharpness in Gaussian Shift-Invariant Spaces

Gröchenig--Romero--Stöckler two-sided `ℓ^∞(ℤ)` sampling inequality on uniformly discrete subsets
`Γ ⊆ ℝ` satisfying `D⁻(Γ) > β⁻¹`, proved by Beurling translation-shift compactness and
supercritical zero-density uniqueness, together with the alternating half-integer counterexample
establishing sharpness at the critical density `D⁻(Γ) = β⁻¹`.

## Main declarations

- `PaperLib.Real.exists_sampling_bounds_gaussianShiftSeries`: two-sided `ℓ^∞(ℤ)` sampling
  inequality on uniformly discrete sets `Γ ⊆ ℝ` with
  `ENNReal.ofReal β⁻¹ < PaperLib.Real.lowerBeurlingDensity Γ`.
- `PaperLib.Real.gaussianShiftSeries_alternating_mul_intCast_add_half`,
  `PaperLib.Real.exists_nonzero_memℓp_gaussianShiftSeries_eq_zero_on_critical`: vanishing of the
  bounded alternating Gaussian shift series on the shifted half-integer lattice of critical
  Beurling density `β⁻¹`.

## References

- K. Gröchenig, J. L. Romero, and J. Stöckler, *Sampling theorems for shift-invariant spaces,
  Gabor frames, and totally positive functions*, Invent. Math. **211** (2018), no. 3,
  1119–1148, `doi:10.1007/s00222-017-0760-2`.
- K. Gröchenig, *Foundations of Time–Frequency Analysis*, Applied and Numerical Harmonic Analysis,
  Birkhäuser, 2001, `doi:10.1007/978-1-4612-0003-1`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Applied and Numerical Harmonic
  Analysis, Birkhäuser, 2003, `doi:10.1007/978-0-8176-8224-8`.
- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space. I*,
  J. Reine Angew. Math. **429** (1992), 91–106, `doi:10.1515/crll.1992.429.91`.
- H. J. Landau, *Necessary density conditions for sampling and interpolation of certain entire
  functions*, Acta Math. **117** (1967), 37–52, `doi:10.1007/bf02395039`.
-/

public section

open _root_.Complex _root_.Real Filter Metric Set
open PaperLib.Complex
open scoped ENNReal Topology

namespace PaperLib.Real

/-! ### 1. Gröchenig--Romero--Stöckler Two-Sided `ℓ^∞` Sampling Inequality -/

private lemma subsingleton_inter_dyadic_cell {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) (j : ℤ) :
    (Γ ∩ Set.Ico ((j : ℝ) * (δ / 2)) (((j : ℝ) + 1) * (δ / 2))).Subsingleton := by
  have hδ : 0 < δ := hΓ.pos
  intro x hx y hy
  by_contra hne
  have hdist : δ ≤ |x - y| := by simpa [_root_.Real.dist_eq] using hΓ.le_dist hx.1 hy.1 hne
  have habs : |x - y| < δ / 2 := abs_lt.mpr ⟨by linarith [hx.2.1, hy.2.2],
    by linarith [hx.2.2, hy.2.1]⟩
  linarith

private noncomputable def cellCode {δ : ℝ} (hδ : 0 < δ) (Γ : Set ℝ) (j : ℤ) :
    Bool × Set.Icc (0 : ℝ) (δ / 2) := by
  classical
  exact if hne : (Γ ∩ Set.Ico ((j : ℝ) * (δ / 2)) (((j : ℝ) + 1) * (δ / 2))).Nonempty then
    (true, ⟨hne.some - (j : ℝ) * (δ / 2), by
      have hmem := hne.some_mem.2
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩)
  else
    (false, ⟨0, le_rfl, (half_pos hδ).le⟩)

private lemma cellCode_fst_eq_true_iff {δ : ℝ} (hδ : 0 < δ) (Γ : Set ℝ) (j : ℤ) :
    (cellCode hδ Γ j).1 = true ↔
      (Γ ∩ Set.Ico ((j : ℝ) * (δ / 2)) (((j : ℝ) + 1) * (δ / 2))).Nonempty := by
  classical
  dsimp only [cellCode]
  split_ifs with hne <;> simp [hne]

private lemma cellCode_point_mem_of_fst_eq_true {δ : ℝ} (hδ : 0 < δ) (Γ : Set ℝ) (j : ℤ)
    (ht : (cellCode hδ Γ j).1 = true) :
    (j : ℝ) * (δ / 2) + ((cellCode hδ Γ j).2 : ℝ) ∈
      Γ ∩ Set.Ico ((j : ℝ) * (δ / 2)) (((j : ℝ) + 1) * (δ / 2)) := by
  classical
  have hne := (cellCode_fst_eq_true_iff hδ Γ j).mp ht
  have hval : ((cellCode hδ Γ j).2 : ℝ) = hne.some - (j : ℝ) * (δ / 2) := by
    dsimp only [cellCode]
    rw [dite_eq_left hne]
  rw [hval, add_sub_cancel]
  exact hne.some_mem

private lemma tendsto_gaussianShiftSeries_seq {lam : ℝ} (hlam : 0 < lam)
    {c_seq : ℕ → ℤ → ℂ} {c_lim : ℤ → ℂ} (hc_bd : ∀ m k, ‖c_seq m k‖ ≤ 1)
    (hc_lim : ∀ k, Tendsto (fun m ↦ c_seq m k) atTop (𝓝 (c_lim k)))
    {x_seq : ℕ → ℝ} {x_lim : ℝ} {L : ℝ} (hx_bd : ∀ m, |x_seq m| ≤ L)
    (hx_lim : Tendsto x_seq atTop (𝓝 x_lim)) :
    Tendsto (fun m ↦ gaussianShiftSeries 1 lam (c_seq m) (x_seq m)) atTop
      (𝓝 (gaussianShiftSeries 1 lam c_lim x_lim)) := by
  simp only [gaussianShiftSeries_def, one_mul]
  have hsum_maj : Summable fun k : ℤ ↦
      _root_.Real.exp (2 * lam * L ^ 2) * _root_.Real.exp (-(lam / 2) * (k : ℝ) ^ 2) := by
    have h0 := PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq
      one_ne_zero (half_pos hlam) 0 0
    refine (h0.mul_left (_root_.Real.exp (2 * lam * L ^ 2))).congr fun k ↦ ?_
    simp
  refine tendsto_tsum_of_dominated_convergence hsum_maj (fun k ↦ ?_)
    (Eventually.of_forall fun m k ↦ ?_)
  · have hcont :
        Continuous fun x : ℝ ↦ ((_root_.Real.exp (-lam * (x - (k : ℝ)) ^ 2) : ℝ) : ℂ) := by
      fun_prop
    exact (hc_lim k).mul (hcont.tendsto x_lim |>.comp hx_lim)
  · rw [norm_mul, _root_.Complex.norm_real,
      _root_.Real.norm_of_nonneg (_root_.Real.exp_nonneg _)]
    have hxL : x_seq m ^ 2 ≤ L ^ 2 := by
      nlinarith [abs_nonneg (x_seq m), sq_abs (x_seq m), hx_bd m]
    have hcomp : -lam * (x_seq m - (k : ℝ)) ^ 2 ≤
        2 * lam * L ^ 2 + -(lam / 2) * (k : ℝ) ^ 2 := by
      have hsq : (k : ℝ) ^ 2 ≤ 2 * (x_seq m - (k : ℝ)) ^ 2 + 2 * x_seq m ^ 2 := by
        nlinarith [sq_nonneg ((x_seq m - (k : ℝ)) + x_seq m),
          sq_nonneg ((x_seq m - (k : ℝ)) - x_seq m)]
      nlinarith
    have hexp : _root_.Real.exp (-lam * (x_seq m - (k : ℝ)) ^ 2) ≤
        _root_.Real.exp (2 * lam * L ^ 2) * _root_.Real.exp (-(lam / 2) * (k : ℝ) ^ 2) := by
      rw [← _root_.Real.exp_add]; exact _root_.Real.exp_le_exp.mpr hcomp
    calc ‖c_seq m k‖ * _root_.Real.exp (-lam * (x_seq m - (k : ℝ)) ^ 2)
        ≤ 1 * (_root_.Real.exp (2 * lam * L ^ 2) *
            _root_.Real.exp (-(lam / 2) * (k : ℝ) ^ 2)) :=
          mul_le_mul (hc_bd m k) hexp (_root_.Real.exp_nonneg _) zero_le_one
      _ = _root_.Real.exp (2 * lam * L ^ 2) * _root_.Real.exp (-(lam / 2) * (k : ℝ) ^ 2) :=
          one_mul _

private lemma gaussianShiftSeries_one_shift_int (lam : ℝ) (c : ℤ → ℂ) (m : ℤ) (u : ℝ) :
    gaussianShiftSeries 1 lam (fun k ↦ c (k + m)) u =
      gaussianShiftSeries 1 lam c (u + (m : ℝ)) := by
  simp only [gaussianShiftSeries_def, one_mul]
  have hterm :
      (fun k : ℤ ↦ c (k + m) * ((_root_.Real.exp (-lam * (u - (k : ℝ)) ^ 2) : ℝ) : ℂ)) =
        fun k : ℤ ↦
          c (k + m) *
            ((_root_.Real.exp (-lam * ((u + (m : ℝ)) - ((k + m : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ) := by
    ext k; congr 3; push_cast; ring
  rw [hterm]
  exact (Equiv.addRight m).tsum_eq fun j : ℤ ↦
    c j * ((_root_.Real.exp (-lam * ((u + (m : ℝ)) - (j : ℝ)) ^ 2) : ℝ) : ℂ)

private lemma exists_shifted_counterexample_seq {lam δ D' R₀ : ℝ} (hlam : 0 < lam)
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hsep : Metric.IsUniformlyDiscreteWith δ Γ)
    (hcard : ∀ r ≥ R₀, ∀ x : ℝ,
      (⌈2 * D' * r⌉₊ : ℕ∞) ≤ (Γ ∩ Set.Icc (x - r) (x + r)).encard)
    (hno : ∀ B > 0, ∃ (c : ℤ → ℂ) (hc : Memℓp c ∞),
      B * sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries 1 lam c γ‖) '' Γ) <
        ‖(⟨c, hc⟩ : lp (fun _ : ℤ ↦ ℂ) ∞)‖)
    (n : ℕ) :
    ∃ (c : ℤ → ℂ) (Γn : Set ℝ),
      (∀ k : ℤ, ‖c k‖ ≤ 1) ∧ (1 / 2 : ℝ) ≤ ‖c 0‖ ∧
      Metric.IsUniformlyDiscreteWith δ Γn ∧
      (∀ r ≥ R₀, ∀ x : ℝ, (⌈2 * D' * r⌉₊ : ℕ∞) ≤ (Γn ∩ Set.Icc (x - r) (x + r)).encard) ∧
      (∀ u ∈ Γn, ‖gaussianShiftSeries 1 lam c u‖ ≤ 1 / ((n : ℝ) + 1)) := by
  obtain ⟨c₀, hc₀, hlt⟩ := hno ((n : ℝ) + 1) (by positivity)
  let clp : lp (fun _ : ℤ ↦ ℂ) ∞ := ⟨c₀, hc₀⟩
  have hsup_nn : 0 ≤ sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries 1 lam c₀ γ‖) '' Γ) := by
    rcases hΓ_ne with ⟨γ₀, hγ₀⟩
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_norm_gaussianShiftSeries_image zero_lt_one hlam hc₀ Γ)
        ⟨γ₀, hγ₀, rfl⟩)
  have hnorm_pos : 0 < ‖clp‖ := lt_of_le_of_lt (mul_nonneg (by positivity) hsup_nn) hlt
  let c₁ : ℤ → ℂ := fun k ↦ ((‖clp‖⁻¹ : ℝ) : ℂ) * c₀ k
  have hc₁_bd : ∀ k : ℤ, ‖c₁ k‖ ≤ 1 := fun k ↦ by
    dsimp [c₁]
    rw [norm_mul, _root_.Complex.norm_real,
      _root_.Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    exact (inv_mul_le_iff₀ hnorm_pos).mpr
      (by simpa [clp] using lp.norm_apply_le_norm ENNReal.top_ne_zero clp k)
  have hex_m : ∃ m : ℤ, (1 / 2 : ℝ) ≤ ‖c₁ m‖ := by
    by_contra! hall
    have hle_half : ‖clp‖ ≤ (1 / 2) * ‖clp‖ := by
      refine (lp.isLUB_norm clp).2 ?_
      rintro _ ⟨k, rfl⟩
      have hk : ‖((‖clp‖⁻¹ : ℝ) : ℂ) * c₀ k‖ < 1 / 2 := hall k
      rw [norm_mul, _root_.Complex.norm_real,
        _root_.Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_lt_iff₀ hnorm_pos, mul_comm] at hk
      exact hk.le
    linarith
  obtain ⟨m, hm⟩ := hex_m
  refine ⟨fun k ↦ c₁ (k + m), (· + (-(m : ℝ))) '' Γ, fun k ↦ hc₁_bd (k + m),
    by simpa using hm, isUniformlyDiscreteWith_image_add_right hsep (-(m : ℝ)), ?_, ?_⟩
  · intro r hr x
    have himg : ((· + (-(m : ℝ))) '' Γ) ∩ Set.Icc (x - r) (x + r) =
        (· + (-(m : ℝ))) ''
          (Γ ∩ Set.Icc ((x + (m : ℝ)) - r) ((x + (m : ℝ)) + r)) := by
      ext u
      simp only [mem_inter_iff, mem_image, mem_Icc]
      exact ⟨fun ⟨⟨y, hy, hyu⟩, _h1, _h2⟩ ↦ ⟨y, ⟨hy, by linarith, by linarith⟩, hyu⟩,
        fun ⟨y, ⟨hy, h1, h2⟩, hyu⟩ ↦ ⟨⟨y, hy, hyu⟩, by linarith, by linarith⟩⟩
    rw [himg, (add_left_injective (-(m : ℝ))).encard_image]
    exact hcard r hr (x + (m : ℝ))
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [gaussianShiftSeries_one_shift_int]
    have hcancel : γ + -(m : ℝ) + (m : ℝ) = γ := by ring
    rw [hcancel]
    have hc₁_eq : gaussianShiftSeries 1 lam c₁ γ =
        ((‖clp‖⁻¹ : ℝ) : ℂ) * gaussianShiftSeries 1 lam c₀ γ :=
      gaussianShiftSeries_smul 1 lam ((‖clp‖⁻¹ : ℝ) : ℂ) c₀ γ
    rw [hc₁_eq, norm_mul, _root_.Complex.norm_real,
      _root_.Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    have hγ_le : ‖gaussianShiftSeries 1 lam c₀ γ‖ ≤
        sSup ((fun y : ℝ ↦ ‖gaussianShiftSeries 1 lam c₀ y‖) '' Γ) :=
      le_csSup (bddAbove_norm_gaussianShiftSeries_image zero_lt_one hlam hc₀ Γ) ⟨γ, hγ, rfl⟩
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_mul_le_iff₀ hnorm_pos, mul_one_div, le_div_iff₀ hn1_pos]
    calc ‖gaussianShiftSeries 1 lam c₀ γ‖ * ((n : ℝ) + 1)
        = ((n : ℝ) + 1) * ‖gaussianShiftSeries 1 lam c₀ γ‖ := mul_comm _ _
      _ ≤ ((n : ℝ) + 1) * sSup ((fun y : ℝ ↦ ‖gaussianShiftSeries 1 lam c₀ y‖) '' Γ) :=
          mul_le_mul_of_nonneg_left hγ_le hn1_pos.le
      _ ≤ ‖clp‖ := hlt.le

private lemma le_lowerBeurlingDensity_cell_limit {δ D' R₀ : ℝ} (hδ : 0 < δ)
    {Γ_sub : ℕ → Set ℝ} (hΓ_sep : ∀ m, Metric.IsUniformlyDiscreteWith δ (Γ_sub m))
    (hΓ_card : ∀ m, ∀ r ≥ R₀, ∀ x : ℝ,
      (⌈2 * D' * r⌉₊ : ℕ∞) ≤ (Γ_sub m ∩ Set.Icc (x - r) (x + r)).encard)
    {cell_lim : ℤ → Bool × Set.Icc (0 : ℝ) (δ / 2)}
    (hb_ev : ∀ j : ℤ, ∀ᶠ m in atTop, (cellCode hδ (Γ_sub m) j).1 = (cell_lim j).1)
    (hγ_inj : Set.InjOn (fun j : ℤ ↦ (j : ℝ) * (δ / 2) + ((cell_lim j).2 : ℝ))
      {j : ℤ | (cell_lim j).1 = true}) :
    ENNReal.ofReal D' ≤
      lowerBeurlingDensity
        ((fun j : ℤ ↦ (j : ℝ) * (δ / 2) + ((cell_lim j).2 : ℝ)) ''
          {j : ℤ | (cell_lim j).1 = true}) := by
  let γ_star : ℤ → ℝ := fun j ↦ (j : ℝ) * (δ / 2) + ((cell_lim j).2 : ℝ)
  let J : Set ℤ := {j : ℤ | (cell_lim j).1 = true}
  let Γ_star : Set ℝ := γ_star '' J
  refine le_lowerBeurlingDensity_of_eventually_encard_ge (L := δ) (R₀ := R₀ + δ) fun r hr x ↦ ?_
  let r' : ℝ := r - δ
  have hr' : R₀ ≤ r' := by dsimp [r']; linarith
  let j_lo : ℤ := ⌊(x - r') / (δ / 2)⌋
  let j_hi : ℤ := ⌊(x + r') / (δ / 2)⌋
  let F : Finset ℤ := Finset.Icc j_lo j_hi
  have hF_ev : ∀ᶠ m in atTop, ∀ j ∈ F, (cellCode hδ (Γ_sub m) j).1 = (cell_lim j).1 :=
    (Filter.eventually_all_finset F).mpr fun j _ ↦ hb_ev j
  obtain ⟨m, hmF⟩ := hF_ev.exists
  let S : Set ℝ := Γ_sub m ∩ Set.Icc (x - r') (x + r')
  let ψ : ℝ → ℤ := fun u ↦ ⌊u / (δ / 2)⌋
  have hψ_cell : ∀ u : ℝ,
      u ∈ Set.Ico ((ψ u : ℝ) * (δ / 2)) (((ψ u : ℝ) + 1) * (δ / 2)) := fun u ↦
    ⟨(le_div_iff₀ (half_pos hδ)).mp (Int.floor_le _),
      (div_lt_iff₀ (half_pos hδ)).mp (Int.lt_floor_add_one _)⟩
  have hψ_F_J : ∀ u ∈ S, ψ u ∈ F ∧ ψ u ∈ J := by
    intro u ⟨huΓ, hu1, hu2⟩
    have hlo : j_lo ≤ ψ u := Int.floor_mono (div_le_div_of_nonneg_right hu1 (half_pos hδ).le)
    have hhi : ψ u ≤ j_hi := Int.floor_mono (div_le_div_of_nonneg_right hu2 (half_pos hδ).le)
    have hjF : ψ u ∈ F := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    have hne :
        (Γ_sub m ∩ Set.Ico ((ψ u : ℝ) * (δ / 2)) (((ψ u : ℝ) + 1) * (δ / 2))).Nonempty :=
      ⟨u, huΓ, hψ_cell u⟩
    have htrue := (cellCode_fst_eq_true_iff hδ (Γ_sub m) (ψ u)).mpr hne
    exact ⟨hjF, (hmF (ψ u) hjF).symm.trans htrue⟩
  have hMaps : Set.MapsTo (γ_star ∘ ψ) S (Γ_star ∩ Set.Icc (x - r) (x + r)) := by
    intro u hu
    obtain ⟨hjF, hjJ⟩ := hψ_F_J u hu
    rcases Finset.mem_Icc.mp hjF with ⟨hj1, hj2⟩
    have hlo_gt : (x - r') / (δ / 2) - 1 < (ψ u : ℝ) :=
      lt_of_lt_of_le (Int.sub_one_lt_floor _) (Int.cast_le.mpr hj1)
    have hhi_le : (ψ u : ℝ) ≤ (x + r') / (δ / 2) := (Int.cast_le.mpr hj2).trans (Int.floor_le _)
    have hlo_mul : x - r' - δ / 2 < (ψ u : ℝ) * (δ / 2) := by
      have := mul_lt_mul_of_pos_right hlo_gt (half_pos hδ)
      calc x - r' - δ / 2 = ((x - r') / (δ / 2) - 1) * (δ / 2) := by field_simp [hδ.ne']
        _ < (ψ u : ℝ) * (δ / 2) := this
    have hhi_mul : (ψ u : ℝ) * (δ / 2) ≤ x + r' := by
      have := mul_le_mul_of_nonneg_right hhi_le (half_pos hδ).le
      calc (ψ u : ℝ) * (δ / 2) ≤ ((x + r') / (δ / 2)) * (δ / 2) := this
        _ = x + r' := by field_simp [hδ.ne']
    have ht_mem := (cell_lim (ψ u)).2.2
    refine ⟨⟨ψ u, hjJ, rfl⟩, ?_, ?_⟩
    · dsimp [γ_star, r'] at *; linarith [ht_mem.1]
    · dsimp [γ_star, r'] at *; linarith [ht_mem.2]
  have hInj : Set.InjOn (γ_star ∘ ψ) S := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hjeq : ψ u₁ = ψ u₂ := hγ_inj (hψ_F_J u₁ hu₁).2 (hψ_F_J u₂ hu₂).2 heq
    have hu₁_mem :
        u₁ ∈ Γ_sub m ∩ Set.Ico ((ψ u₁ : ℝ) * (δ / 2)) (((ψ u₁ : ℝ) + 1) * (δ / 2)) :=
      ⟨hu₁.1, hψ_cell u₁⟩
    have hu₂_mem :
        u₂ ∈ Γ_sub m ∩ Set.Ico ((ψ u₁ : ℝ) * (δ / 2)) (((ψ u₁ : ℝ) + 1) * (δ / 2)) :=
      ⟨hu₂.1, hjeq ▸ hψ_cell u₂⟩
    exact subsingleton_inter_dyadic_cell (hΓ_sep m) (ψ u₁) hu₁_mem hu₂_mem
  have henc_le : S.encard ≤ (Γ_star ∩ Set.Icc (x - r) (x + r)).encard := by
    rw [← hInj.encard_image]
    exact encard_le_encard hMaps.image_subset
  have henc_lb := (hΓ_card m r' hr' x).trans henc_le
  calc ENNReal.ofReal (2 * D' * (r - δ))
      ≤ ENNReal.ofReal (⌈2 * D' * r'⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ = ((⌈2 * D' * r'⌉₊ : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    _ ≤ ((Γ_star ∩ Set.Icc (x - r) (x + r)).encard : ℝ≥0∞) := ENat.toENNReal_mono henc_lb

private lemma exists_lower_sampling_bound_one {lam δ : ℝ} (hlam : 0 < lam) {Γ : Set ℝ}
    (hsep : Metric.IsUniformlyDiscreteWith δ Γ)
    (hdens : (1 : ℝ≥0∞) < lowerBeurlingDensity Γ) :
    ∃ B > 0, ∀ (c : ℤ → ℂ) (hc : Memℓp c ∞),
      ‖(⟨c, hc⟩ : lp (fun _ : ℤ ↦ ℂ) ∞)‖ ≤
        B * sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries 1 lam c γ‖) '' Γ) := by
  by_contra! hno
  have hδ : 0 < δ := hsep.pos
  have hΓ_ne : Γ.Nonempty := nonempty_of_pos_lowerBeurlingDensity (zero_lt_one.trans hdens)
  obtain ⟨D', hD'1, R₀, _, hcard⟩ :=
    exists_uniform_encard_ge_of_lt_lowerBeurlingDensity zero_le_one (by simpa using hdens)
  choose c_seq Γ_seq hc_bd hc0_ge hΓ_sep hΓ_card hΓ_small using
    exists_shifted_counterexample_seq hlam hΓ_ne hsep hcard hno
  let Ball1 := Metric.closedBall (0 : ℂ) 1
  let IccCell := Set.Icc (0 : ℝ) (δ / 2)
  have _ : CompactSpace Ball1 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have _ : CompactSpace IccCell := isCompact_iff_compactSpace.mp isCompact_Icc
  let state : ℕ → (ℤ → Ball1) × (ℤ → Bool × IccCell) := fun n ↦
    (fun k ↦ ⟨c_seq n k,
      by simpa [Ball1, Metric.mem_closedBall, dist_zero_right] using hc_bd n k⟩,
      fun j ↦ cellCode hδ (Γ_seq n) j)
  obtain ⟨⟨c_lim_sub, cell_lim⟩, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq state
  let c_star : ℤ → ℂ := fun k ↦ (c_lim_sub k : ℂ)
  have hc_star_bd : ∀ k : ℤ, ‖c_star k‖ ≤ 1 := fun k ↦ by
    have hmem : c_star k ∈ Metric.closedBall (0 : ℂ) 1 := (c_lim_sub k).2
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hc_star_mem : Memℓp c_star ∞ := memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; exact hc_star_bd k⟩
  have hc_conv : ∀ k : ℤ, Tendsto (fun m ↦ c_seq (φ m) k) atTop (𝓝 (c_star k)) := fun k ↦ by
    have hproj :
        Continuous fun s : (ℤ → Ball1) × (ℤ → Bool × IccCell) ↦ ((s.1 k : Ball1) : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)
    exact (hproj.tendsto _).comp hφ_tendsto
  have hc_star_zero : (1 / 2 : ℝ) ≤ ‖c_star 0‖ :=
    ge_of_tendsto (tendsto_norm.comp (hc_conv 0)) (Eventually.of_forall fun m ↦ hc0_ge (φ m))
  have hc_star_ne : c_star ≠ 0 := fun h0 ↦ by simp [h0] at hc_star_zero; linarith
  have hb_ev : ∀ j : ℤ, ∀ᶠ m in atTop, (cellCode hδ (Γ_seq (φ m)) j).1 = (cell_lim j).1 := by
    intro j
    have hproj : Continuous fun s : (ℤ → Ball1) × (ℤ → Bool × IccCell) ↦ (s.2 j).1 :=
      continuous_fst.comp ((continuous_apply j).comp continuous_snd)
    have ht := (hproj.tendsto _).comp hφ_tendsto
    exact ht ((isOpen_discrete {(cell_lim j).1}).mem_nhds rfl)
  have ht_conv : ∀ j : ℤ,
      Tendsto (fun m ↦ ((cellCode hδ (Γ_seq (φ m)) j).2 : ℝ)) atTop
        (𝓝 ((cell_lim j).2 : ℝ)) := fun j ↦ by
    have hproj : Continuous fun s : (ℤ → Ball1) × (ℤ → Bool × IccCell) ↦
        (((s.2 j).2 : IccCell) : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply j).comp continuous_snd))
    exact (hproj.tendsto _).comp hφ_tendsto
  let γ_star : ℤ → ℝ := fun j ↦ (j : ℝ) * (δ / 2) + ((cell_lim j).2 : ℝ)
  let J : Set ℤ := {j : ℤ | (cell_lim j).1 = true}
  let Γ_star : Set ℝ := γ_star '' J
  have hγ_star_zero : ∀ u ∈ Γ_star, gaussianShiftSeries 1 lam c_star u = 0 := by
    rintro _ ⟨j, hjJ, rfl⟩
    let x_m : ℕ → ℝ :=
      fun m ↦ (j : ℝ) * (δ / 2) + ((cellCode hδ (Γ_seq (φ m)) j).2 : ℝ)
    have hxm_conv : Tendsto x_m atTop (𝓝 (γ_star j)) := tendsto_const_nhds.add (ht_conv j)
    let L : ℝ := |(j : ℝ) * (δ / 2)| + δ / 2
    have hxm_bd : ∀ m : ℕ, |x_m m| ≤ L := fun m ↦ by
      have ht_mem := (cellCode hδ (Γ_seq (φ m)) j).2.2
      calc |x_m m| ≤ |(j : ℝ) * (δ / 2)| + |((cellCode hδ (Γ_seq (φ m)) j).2 : ℝ)| :=
            abs_add_le _ _
        _ ≤ |(j : ℝ) * (δ / 2)| + δ / 2 := by
            gcongr; rw [abs_of_nonneg ht_mem.1]; exact ht_mem.2
    have hf_conv := tendsto_gaussianShiftSeries_seq hlam
      (fun m k ↦ hc_bd (φ m) k) hc_conv hxm_bd hxm_conv
    have hf_zero : Tendsto (fun m ↦ gaussianShiftSeries 1 lam (c_seq (φ m)) (x_m m))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      filter_upwards [hb_ev j] with m hm
      have htrue : (cellCode hδ (Γ_seq (φ m)) j).1 = true := hm.trans hjJ
      have hmem := (cellCode_point_mem_of_fst_eq_true hδ (Γ_seq (φ m)) j htrue).1
      have hsmall := hΓ_small (φ m) (x_m m) hmem
      have hm_le : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1
      exact hsmall.trans (one_div_le_one_div_of_le (by positivity) hm_le)
    exact tendsto_nhds_unique hf_conv hf_zero
  have hγ_star_inj : Set.InjOn γ_star J := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hsep_lim : δ ≤ |γ_star j₁ - γ_star j₂| := by
      let x₁ : ℕ → ℝ :=
        fun m ↦ (j₁ : ℝ) * (δ / 2) + ((cellCode hδ (Γ_seq (φ m)) j₁).2 : ℝ)
      let x₂ : ℕ → ℝ :=
        fun m ↦ (j₂ : ℝ) * (δ / 2) + ((cellCode hδ (Γ_seq (φ m)) j₂).2 : ℝ)
      have hconv_diff :
          Tendsto (fun m ↦ |x₁ m - x₂ m|) atTop (𝓝 |γ_star j₁ - γ_star j₂|) :=
        continuous_abs.tendsto _ |>.comp
          ((tendsto_const_nhds.add (ht_conv j₁)).sub (tendsto_const_nhds.add (ht_conv j₂)))
      refine ge_of_tendsto hconv_diff ?_
      filter_upwards [hb_ev j₁, hb_ev j₂] with m hm₁ hm₂
      have hmem₁ := cellCode_point_mem_of_fst_eq_true hδ (Γ_seq (φ m)) j₁ (hm₁.trans hj₁)
      have hmem₂ := cellCode_point_mem_of_fst_eq_true hδ (Γ_seq (φ m)) j₂ (hm₂.trans hj₂)
      have hx_ne : x₁ m ≠ x₂ m := by
        intro hxeq
        dsimp only [x₁, x₂] at hxeq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hj_le : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [hmem₁.2.2, hmem₂.2.1, mul_le_mul_of_nonneg_right hj_le (half_pos hδ).le]
        · have hj_le : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [hmem₂.2.2, hmem₁.2.1, mul_le_mul_of_nonneg_right hj_le (half_pos hδ).le]
      simpa [_root_.Real.dist_eq] using (hΓ_sep (φ m)).le_dist hmem₁.1 hmem₂.1 hx_ne
    rw [heq, sub_self, abs_zero] at hsep_lim
    linarith
  have hdens_star : ENNReal.ofReal (1 : ℝ)⁻¹ < lowerBeurlingDensity Γ_star := by
    rw [inv_one]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hD'1).trans_le
      (le_lowerBeurlingDensity_cell_limit hδ (fun m ↦ hΓ_sep (φ m))
        (fun m ↦ hΓ_card (φ m)) hb_ev hγ_star_inj)
  exact hc_star_ne (eq_zero_of_gaussianShiftSeries_eq_zero_on zero_lt_one hlam
    (PaperLib.Complex.HasPolyGrowthSeq.of_memℓp_infty hc_star_mem) hdens_star hγ_star_zero)

/-- **Gröchenig--Romero--Stöckler `ℓ^∞` Sampling Theorem**: for every uniformly discrete subset
`Γ ⊆ ℝ` with lower linear Beurling density strictly greater than `β⁻¹`, there exist constants
`A, B > 0` such that the supremum of `‖PaperLib.Real.gaussianShiftSeries β lam c γ‖` over
`γ ∈ Γ` is two-sided equivalent to the `ℓ^∞(ℤ)` norm of `c`. -/
theorem exists_sampling_bounds_gaussianShiftSeries {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {Γ : Set ℝ} (hsep : Metric.IsUniformlyDiscrete Γ)
    (hdens : ENNReal.ofReal β⁻¹ < lowerBeurlingDensity Γ) :
    ∃ A > 0, ∃ B > 0, ∀ (c : ℤ → ℂ) (hc : Memℓp c ∞),
      A * sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries β lam c γ‖) '' Γ) ≤
          ‖(⟨c, hc⟩ : lp (fun _ : ℤ ↦ ℂ) ∞)‖ ∧
        ‖(⟨c, hc⟩ : lp (fun _ : ℤ ↦ ℂ) ∞)‖ ≤
          B * sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries β lam c γ‖) '' Γ) := by
  have hΓ_ne : Γ.Nonempty := nonempty_of_pos_lowerBeurlingDensity
    ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hβ)).trans hdens)
  obtain ⟨M, hM_pos, hM⟩ := exists_pos_norm_gaussianShiftSeries_le hβ hlam
  obtain ⟨δ₀, hδ₀⟩ := hsep
  let Γ' : Set ℝ := (β⁻¹ * ·) '' Γ
  have hsep' : Metric.IsUniformlyDiscreteWith (|β⁻¹| * δ₀) Γ' :=
    isUniformlyDiscreteWith_image_mul_left (inv_ne_zero hβ.ne') hδ₀
  have hdens' : (1 : ℝ≥0∞) < lowerBeurlingDensity Γ' := by
    rw [lowerBeurlingDensity_image_mul_left (inv_pos.mpr hβ), inv_inv]
    have hβ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr hβ
    calc (1 : ℝ≥0∞) = ENNReal.ofReal β⁻¹ * ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hβ).le, inv_mul_cancel₀ hβ.ne', ENNReal.ofReal_one]
      _ < lowerBeurlingDensity Γ * ENNReal.ofReal β :=
          ENNReal.mul_lt_mul_left hβ_pos.ne' ENNReal.ofReal_ne_top hdens
      _ = ENNReal.ofReal β * lowerBeurlingDensity Γ := mul_comm _ _
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_lower_sampling_bound_one (mul_pos (sq_pos_of_pos hβ) hlam) hsep' hdens'
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, B, hB_pos, fun c hc ↦ ⟨?_, ?_⟩⟩
  · have hsup_le : sSup ((fun γ : ℝ ↦ ‖gaussianShiftSeries β lam c γ‖) '' Γ) ≤
        M * ‖(⟨c, hc⟩ : lp (fun _ : ℤ ↦ ℂ) ∞)‖ := by
      refine csSup_le (hΓ_ne.image _) ?_
      rintro _ ⟨γ, _, rfl⟩
      exact hM c hc γ
    exact (inv_mul_le_iff₀ hM_pos).mpr hsup_le
  · have himg : (fun u : ℝ ↦ ‖gaussianShiftSeries 1 (β ^ 2 * lam) c u‖) '' Γ' =
        (fun γ : ℝ ↦ ‖gaussianShiftSeries β lam c γ‖) '' Γ := by
      ext y
      simp only [Γ', mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨γ, hγ, ?_⟩
        rw [← gaussianShiftSeries_mul β lam c (β⁻¹ * γ), mul_inv_cancel_left₀ hβ.ne']
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨β⁻¹ * γ, ⟨γ, hγ, rfl⟩, ?_⟩
        rw [← gaussianShiftSeries_mul β lam c (β⁻¹ * γ), mul_inv_cancel_left₀ hβ.ne']
    simpa only [himg] using hB c hc

/-! ### 2. Sharpness at the Critical Density `D⁻(Γ) = β⁻¹` -/

/-- The bounded alternating sequence `k ↦ (-1) ^ k` has vanishing
`PaperLib.Real.gaussianShiftSeries` at every point `β * m + β / 2` (`m : ℤ`) of the shifted
half-integer lattice. -/
theorem gaussianShiftSeries_alternating_mul_intCast_add_half {β lam : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (m : ℤ) :
    gaussianShiftSeries β lam (fun k : ℤ ↦ (-1 : ℂ) ^ k) (β * (m : ℝ) + β / 2) = 0 := by
  let c : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k
  have hc_poly : PaperLib.Complex.HasPolyGrowthSeq c := by
    rw [PaperLib.Complex.hasPolyGrowthSeq_iff]
    exact ⟨1, zero_le_one, 0, fun k ↦ by simp [c]⟩
  let x : ℝ := β * (m : ℝ) + β / 2
  let f : ℤ → ℂ :=
    fun k ↦ c k * ((_root_.Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ)
  have hsum : HasSum f (gaussianShiftSeries β lam c x) := by
    rw [gaussianShiftSeries_def]
    exact (summable_gaussianShiftSeries hβ hlam hc_poly x).hasSum
  have hshift : HasSum (fun k : ℤ ↦ f (2 * m + 1 - k)) (gaussianShiftSeries β lam c x) :=
    ((Equiv.subLeft (2 * m + 1)).hasSum_iff).mpr hsum
  have hanti : (fun k : ℤ ↦ f (2 * m + 1 - k)) = fun k : ℤ ↦ -f k := by
    ext k
    dsimp [f, c, x]
    have hsq : (β * (m : ℝ) + β / 2 - β * ((2 * m + 1 - k : ℤ) : ℝ)) ^ 2 =
        (β * (m : ℝ) + β / 2 - β * (k : ℝ)) ^ 2 := by
      push_cast; ring
    have hpow : (-1 : ℂ) ^ (2 * m + 1 - k) = -((-1 : ℂ) ^ k) := by
      have hexp : 2 * m + 1 - k = 2 * (m - k) + k + 1 := by ring
      rw [hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
      ring
    rw [hsq, hpow, neg_mul]
  rw [hanti] at hshift
  have heq : gaussianShiftSeries β lam c x = -gaussianShiftSeries β lam c x :=
    hshift.unique hsum.neg
  have htwo : (2 : ℂ) * gaussianShiftSeries β lam c x = 0 := by
    calc (2 : ℂ) * gaussianShiftSeries β lam c x
        = gaussianShiftSeries β lam c x + gaussianShiftSeries β lam c x := two_mul _
      _ = gaussianShiftSeries β lam c x + (-gaussianShiftSeries β lam c x) := by
          conv_lhs => rhs; rw [heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Critical-Density Sharpness Counterexample**: at the critical density `D⁻(Γ) = β⁻¹`, there
exist a nonzero bounded sequence `c ∈ ℓ^∞(ℤ)` and a uniformly discrete subset `Γ ⊆ ℝ` with
`PaperLib.Real.lowerBeurlingDensity Γ = ENNReal.ofReal β⁻¹` on which
`PaperLib.Real.gaussianShiftSeries β lam c` vanishes identically. -/
theorem exists_nonzero_memℓp_gaussianShiftSeries_eq_zero_on_critical {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) :
    ∃ (c : ℤ → ℂ) (Γ : Set ℝ),
      Memℓp c ∞ ∧ c ≠ 0 ∧ Metric.IsUniformlyDiscrete Γ ∧
        lowerBeurlingDensity Γ = ENNReal.ofReal β⁻¹ ∧
        ∀ γ ∈ Γ, gaussianShiftSeries β lam c γ = 0 := by
  let c : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k
  let Γ : Set ℝ := Set.range fun m : ℤ ↦ β * (m : ℝ) + β / 2
  have hc_mem : Memℓp c ∞ := memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; simp [c]⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    simp [c] at this
  have hΓ_sep : Metric.IsUniformlyDiscrete Γ :=
    isUniformlyDiscrete_range_mul_intCast_add hβ.ne' (β / 2)
  have hΓ_dens : lowerBeurlingDensity Γ = ENNReal.ofReal β⁻¹ := by
    simpa [Γ, abs_of_pos hβ] using lowerBeurlingDensity_range_mul_intCast_add hβ.ne' (β / 2)
  refine ⟨c, Γ, hc_mem, hc_ne, hΓ_sep, hΓ_dens, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact gaussianShiftSeries_alternating_mul_intCast_add_half hβ hlam m

end PaperLib.Real
