module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.LocalBounds

import PaperLib.Analysis.Pseudodifferential.PseudodifferentialHyperbolic.CaseTwoBounds

/-!
# Proof of the Fefferman–Phong Lower Bound (1978)

This module assembles the complete proof under standard Lean axioms of the Fefferman–Phong lower
bound
`TauCeti.Symbol.feffermanPhong_lowerBound` in two stages:

1. **Semiclassical Fefferman–Phong inequality** (`semiclassical_feffermanPhong`), proved by
   induction on dimension `n`:
   - For `n = 0`, `phaseLaplacian a = 0`, so order-4 Anti-Wick positivity
     (`exists_antiWick_order4_lowerBound`) yields the result immediately.
   - For `n = m + 1`, we partition phase space at the Calderón–Zygmund scale
     `ρ = fpScale a M_sc` (`exists_phaseSpace_partition`), attach Case 0 / Case 1 / Case 2 local
     models (`LocalBounds`, `CaseTwoBounds`), control the global Weyl localization remainders
     uniformly in `S⁰₀,₀`
     (`PaperLib.Analysis.PseudodifferentialHyperbolic.exists_weylSandwich_sub_mul_sq_bounds`,
     `exists_bound_quadTau_S00`), and pass to the limit along a finite exhaustion of the
     countable covering set `P`.
2. **Reduction of `S²_{\mathrm{unif}}` to the semiclassical theorem**
   (`feffermanPhong_lowerBound_proof`):
   - Convert Kohn–Nirenberg (`τ = 1`) to Weyl (`τ = 1/2`) quantization via
     `re_quadTau_one_sub_half` and `symbolRealPhase_mixedCrossDeriv_sq_S00`.
   - Decompose into dyadic Littlewood–Paley shells (`tendsto_quadHalf_lp_partial`,
     `exists_lp_conv_remainder_S00`, `quadHalf_fourierMultiplier_eq`), symplectically rescale
     each shell to `S(s_j⁴, s_j⁻² |dz|²)` (`quadTau_schwartzDilate`,
     `exists_lp_rescaled_S4_bounds`), apply `semiclassical_feffermanPhong`, and sum via
     `lp_plancherel_sum_le`.
-/

open MeasureTheory SchwartzMap FourierTransform Real Metric Filter
open scoped ContDiff FourierTransform InnerProductSpace Topology

public section

namespace TauCeti.Symbol

open PaperLib (fourierConvSymbol quadHalf_fourierMultiplier_eq)

section LocalizationAssembly

/-- Finite-sum linearity of `quadTau` on polynomially bounded measurable symbols. -/
private theorem quadTau_sum_symbol {ι : Type*} {n : ℕ} (τ : ℝ) (S : Finset ι)
    (g : ι → CoordinateSpace (n + n) → ℂ)
    (hg_meas : ∀ x ∈ S, AEStronglyMeasurable (g x) volume)
    (hg_poly : ∀ x ∈ S, ∃ (C : ℝ) (M : ℕ), ∀ z, ‖g x z‖ ≤ C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ (fun z ↦ ∑ x ∈ S, g x z) u v = ∑ x ∈ S, quadTau τ (g x) u v := by
  simp_rw [quadTau_def]
  have hmul : (fun z ↦ (∑ x ∈ S, g x z) * wignerTau τ u v z) =
      fun z ↦ ∑ x ∈ S, g x z * wignerTau τ u v z :=
    funext fun z ↦ Finset.sum_mul S (fun x ↦ g x z) (wignerTau τ u v z)
  rw [hmul, integral_finsetSum S fun x hx ↦ by
    obtain ⟨C, M, hC⟩ := hg_poly x hx
    exact integrable_mul_wignerTau_of_poly τ u v (hg_meas x hx) hC]

/-- Exhaustion convergence for `quadTau (1 / 2)` along a countable phase-space partition of unity
`∑_x ψ_x² = 1` with locally finite supports. -/
private theorem tendsto_quadHalf_exhaust {n : ℕ} {c : ℝ} (hc0 : 0 < c)
    {ρ : CoordinateSpace (n + n) → ℝ} (hρ_pos : ∀ z, 0 < ρ z)
    {P : Set (CoordinateSpace (n + n))} (hP_count : P.Countable)
    (φ : P → 𝓢(CoordinateSpace (n + n), ℂ))
    (hφ_real : ∀ x y, (φ x y).im = 0 ∧ 0 ≤ (φ x y).re)
    (hφ_supp : ∀ x y, c < ‖y‖ → φ x y = 0)
    (hF : ∀ w, ∃ F : Finset P,
      (∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1) ∧
      (∑ x ∈ F,
        schwartzRescaleBump x.1 (hρ_pos x.1) (φ x) w *
        schwartzRescaleBump x.1 (hρ_pos x.1) (φ x) w) = 1) :
    ∃ e : ℕ → P, Function.Surjective e ∧
      ∀ (f : CoordinateSpace (n + n) → ℂ) (C : ℝ) (M : ℕ),
        AEStronglyMeasurable f volume →
        (∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ M) →
        ∀ u : 𝓢(CoordinateSpace n, ℂ),
          let ψ : P → 𝓢(CoordinateSpace (n + n), ℂ) :=
            fun x ↦ schwartzRescaleBump x.1 (hρ_pos x.1) (φ x)
          Tendsto (fun k : ℕ ↦ quadTau (1 / 2)
              (fun z ↦ (∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z) * f z) u u)
            atTop (𝓝 (quadTau (1 / 2) f u u)) := by
  classical
  let ψ : P → 𝓢(CoordinateSpace (n + n), ℂ) :=
    fun x ↦ schwartzRescaleBump x.1 (hρ_pos x.1) (φ x)
  have hP_ne : Nonempty P := by
    obtain ⟨F, _, hFsum⟩ := hF 0
    by_contra h
    have hFempty : F = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ h ⟨x⟩
    rw [hFempty, Finset.sum_empty] at hFsum
    exact zero_ne_one hFsum
  obtain ⟨e, he_surj⟩ := @exists_surjective_nat P hP_ne (Set.countable_coe_iff.2 hP_count)
  have hψ_real : ∀ x z, (ψ x z).im = 0 ∧ 0 ≤ (ψ x z).re := fun x z ↦ by
    dsimp only [ψ]
    rw [schwartzRescaleBump_apply]
    exact hφ_real x _
  have hψ_sq : ∀ x z, ψ x z * ψ x z = (((ψ x z).re ^ 2 : ℝ) : ℂ) := fun x z ↦ by
    have him : (ψ x z).im = 0 := (hψ_real x z).1
    have hre : ψ x z = ((ψ x z).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    conv_lhs => rw [hre]
    push_cast; ring
  have hψ_zero : ∀ x z, 2 * c * ρ x.1 < ‖z - x.1‖ → ψ x z = 0 := fun x z hz ↦ by
    dsimp only [ψ]
    rw [schwartzRescaleBump_apply]
    refine hφ_supp x _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hρ_pos x.1).le)]
    have h1 : 2 * c < (ρ x.1)⁻¹ * ‖z - x.1‖ := by
      have h2 := mul_lt_mul_of_pos_left hz (inv_pos.2 (hρ_pos x.1))
      have h3 : (ρ x.1)⁻¹ * (2 * c * ρ x.1) = 2 * c := by
        field_simp [(hρ_pos x.1).ne']
      linarith
    linarith
  refine ⟨e, he_surj, fun f C M hf_meas hf_bd u ↦ ?_⟩
  dsimp only
  simp_rw [quadTau_def]
  have hsum_bd : ∀ (S : Finset P) (z : CoordinateSpace (n + n)),
      ‖∑ x ∈ S, ψ x z * ψ x z‖ ≤ 1 := fun S z ↦ by
    obtain ⟨F, hF_iff, hF_sum⟩ := hF z
    have hS_eq : ∑ x ∈ S, ψ x z * ψ x z = ((∑ x ∈ S, (ψ x z).re ^ 2 : ℝ) : ℂ) := by
      simp_rw [hψ_sq]; rw [← Complex.ofReal_sum]
    have hF_re : ∑ x ∈ F, (ψ x z).re ^ 2 = 1 := by
      have h1 : ∑ x ∈ F, ψ x z * ψ x z = ((∑ x ∈ F, (ψ x z).re ^ 2 : ℝ) : ℂ) := by
        simp_rw [hψ_sq]; rw [← Complex.ofReal_sum]
      have h2 := congrArg Complex.re (h1.symm.trans hF_sum)
      rw [Complex.ofReal_re, Complex.one_re] at h2
      exact h2
    rw [hS_eq, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)]
    have hsub : ∑ x ∈ S, (ψ x z).re ^ 2 = ∑ x ∈ S ∩ F, (ψ x z).re ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hxS hxnot ↦ ?_
      have hxnotF : x ∉ F := fun hFmem ↦ hxnot (Finset.mem_inter.2 ⟨hxS, hFmem⟩)
      have hgt : 2 * c * ρ x.1 < ‖z - x.1‖ := not_le.1 fun hle ↦ hxnotF ((hF_iff x).2 hle)
      rw [hψ_zero x z hgt, Complex.zero_re, zero_pow two_ne_zero]
    rw [hsub, ← hF_re]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ sq_nonneg _
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun z ↦ (max C 0) * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u u z‖)) ?_ ?_ ?_ ?_
  · intro k
    have hsum_cont : Continuous (fun z ↦ ∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z) :=
      continuous_finsetSum _ fun x _ ↦ (ψ x).continuous.mul (ψ x).continuous
    exact ((hsum_cont.aestronglyMeasurable.mul hf_meas).mul
      (continuous_wignerTau (1 / 2) u u).aestronglyMeasurable)
  · exact (integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u u M).const_mul (max C 0)
  · intro k
    refine .of_forall fun z ↦ ?_
    rw [norm_mul, norm_mul]
    have h1 := hsum_bd ((Finset.range k).image e) z
    have h2 : ‖f z‖ ≤ max C 0 * (1 + ‖z‖) ^ M :=
      (hf_bd z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z‖ * ‖f z‖ *
          ‖wignerTau (1 / 2) u u z‖
        ≤ 1 * (max C 0 * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u u z‖ := by gcongr
      _ = max C 0 * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u u z‖) := by ring
  · refine .of_forall fun z ↦ ?_
    obtain ⟨F, hF_iff, hF_sum⟩ := hF z
    let K : ℕ := F.sup fun x ↦ Classical.choose (he_surj x) + 1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hF_sub : F ⊆ (Finset.range k).image e := fun x hxF ↦ by
      refine Finset.mem_image.2 ⟨Classical.choose (he_surj x), Finset.mem_range.2 ?_,
        Classical.choose_spec (he_surj x)⟩
      have hle : Classical.choose (he_surj x) + 1 ≤ K :=
        Finset.le_sup (f := fun y ↦ Classical.choose (he_surj y) + 1) hxF
      omega
    have hsum_eq : ∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z = 1 := by
      rw [← hF_sum]
      symm
      refine Finset.sum_subset hF_sub fun x _ hxnotF ↦ ?_
      have hgt : 2 * c * ρ x.1 < ‖z - x.1‖ := not_le.1 fun hle ↦ hxnotF ((hF_iff x).2 hle)
      rw [hψ_zero x z hgt, zero_mul]
    rw [hsum_eq, one_mul]

/-- Uniform `S⁰₀,₀` derivative bound for any finite sum of Weyl localization remainders
`R_x = (ψ_x #_W g_x #_W ψ_x) - ψ_x² g_x`, splitting at each `z` into on-support (`≤ 60^{2n}`
terms) and off-support (summable decay `≤ C_dec`) contributions. -/
private theorem uniform_S00_sum_weylSandwich_rem {n : ℕ} {c : ℝ}
    {ρ : CoordinateSpace (n + n) → ℝ} (hρ1 : ∀ z, 1 ≤ ρ z)
    {P : Set (CoordinateSpace (n + n))} (φ : P → 𝓢(CoordinateSpace (n + n), ℂ))
    {K_loc : ℕ} {C_on C_off C_dec B_φ M_a : ℝ}
    (hCon0 : 0 ≤ C_on) (hCoff0 : 0 ≤ C_off)
    (hBφ0 : 0 ≤ B_φ) (hMa0 : 0 ≤ M_a)
    (hφ_supp : ∀ x y, c < ‖y‖ → φ x y = 0)
    (hφ_bd : ∀ x k, k ≤ K_loc → ∀ y, ‖iteratedFDeriv ℝ k (φ x) y‖ ≤ B_φ)
    (hF : ∀ w, ∃ F : Finset P, F.card ≤ 60 ^ (2 * n) ∧
      (∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1))
    (hdec : ∀ w, Summable (fun x : P ↦ (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ∧
      (∑' x : P, (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ≤ C_dec)
    (hloc : ∀ (a : CoordinateSpace (n + n) → ℂ) (z₀ : CoordinateSpace (n + n))
      (ρ₀ M_a B_φ : ℝ) (_hρ : 1 ≤ ρ₀) (φ₀ : 𝓢(CoordinateSpace (n + n), ℂ)),
      0 ≤ M_a → 0 ≤ B_φ →
      ContDiff ℝ ((2 * n + 1 : ℕ) + 4 : ℕ∞) a →
      (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a z₀‖ ≤ M_a * ρ₀ ^ (4 - j)) →
      (∀ j, 4 ≤ j → j ≤ (2 * n + 1) + 4 →
        ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M_a) →
      (∀ z, c < ‖z‖ → φ₀ z = 0) →
      (∀ k ≤ K_loc, ∀ z, ‖iteratedFDeriv ℝ k φ₀ z‖ ≤ B_φ) →
      let ψ₀ := schwartzRescaleBump z₀ (by linarith : 0 < ρ₀) φ₀
      let R := fun z ↦ weylSandwich ψ₀ a ψ₀ z - ψ₀ z * ψ₀ z * a z
      ContDiff ℝ (2 * n + 1 : ℕ) R ∧
      (∀ k ≤ 2 * n + 1, ∀ z, ‖z - z₀‖ ≤ 2 * c * ρ₀ →
        ‖iteratedFDeriv ℝ k R z‖ ≤ C_on * M_a * B_φ ^ 2) ∧
      (∀ k ≤ 2 * n + 1, ∀ z, 2 * c * ρ₀ ≤ ‖z - z₀‖ →
        ‖iteratedFDeriv ℝ k R z‖ ≤
          C_off * M_a * B_φ ^ 2 * (1 + ‖z - z₀‖) ^ (-(2 * n + 1 : ℝ))))
    (g : P → CoordinateSpace (n + n) → ℂ)
    (hg_cd : ∀ x, ContDiff ℝ ∞ (g x))
    (hg_lo : ∀ x, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (g x) x.1‖ ≤ M_a * (ρ x.1) ^ (4 - j))
    (hg_hi : ∀ x, ∀ j, 4 ≤ j → j ≤ 2 * n + 5 →
      ∀ z, ‖iteratedFDeriv ℝ j (g x) z‖ ≤ M_a)
    (S : Finset P) :
    let ψ : P → 𝓢(CoordinateSpace (n + n), ℂ) :=
      fun x ↦ schwartzRescaleBump x.1 (lt_of_lt_of_le zero_lt_one (hρ1 x.1)) (φ x)
    let R : P → CoordinateSpace (n + n) → ℂ :=
      fun x z ↦ weylSandwich (ψ x) (g x) (ψ x) z - ψ x z * ψ x z * g x z
    ContDiff ℝ (2 * n + 1) (fun z ↦ ∑ x ∈ S, R x z) ∧
      ∀ k ≤ 2 * n + 1, ∀ z,
        ‖iteratedFDeriv ℝ k (fun w ↦ ∑ x ∈ S, R x w) z‖ ≤
          ((60 : ℝ) ^ (2 * n) * C_on + C_off * C_dec) * M_a * B_φ ^ 2 := by
  classical
  intro ψ R
  have hRx : ∀ x : P,
      ContDiff ℝ (2 * n + 1 : ℕ) (R x) ∧
      (∀ k ≤ 2 * n + 1, ∀ z, ‖z - x.1‖ ≤ 2 * c * ρ x.1 →
        ‖iteratedFDeriv ℝ k (R x) z‖ ≤ C_on * M_a * B_φ ^ 2) ∧
      (∀ k ≤ 2 * n + 1, ∀ z, 2 * c * ρ x.1 ≤ ‖z - x.1‖ →
        ‖iteratedFDeriv ℝ k (R x) z‖ ≤
          C_off * M_a * B_φ ^ 2 * (1 + ‖z - x.1‖) ^ (-(2 * n + 1 : ℝ))) := fun x ↦
    hloc (g x) x.1 (ρ x.1) M_a B_φ (hρ1 x.1) (φ x) hMa0 hBφ0
      ((hg_cd x).of_le (by exact_mod_cast le_top)) (hg_lo x)
      (fun j hj1 hj2 z ↦ hg_hi x j hj1 (by omega) z) (hφ_supp x) (hφ_bd x)
  have hcast : (2 * n + 1 : WithTop ℕ∞) = ((2 * n + 1 : ℕ) : WithTop ℕ∞) := by
    push_cast; rfl
  refine ⟨hcast ▸ ContDiff.sum fun x _ ↦ (hRx x).1, fun k hk z ↦ ?_⟩
  have hcd_k : ∀ x ∈ S, ContDiff ℝ (k : ℕ∞) (R x) := fun x _ ↦
    (hRx x).1.of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 hk))
  rw [iteratedFDeriv_sum hcd_k, Finset.sum_apply]
  obtain ⟨F, hF_card, hF_iff⟩ := hF z
  obtain ⟨hdec_sum, hdec_le⟩ := hdec z
  calc ‖∑ x ∈ S, iteratedFDeriv ℝ k (R x) z‖
      ≤ ∑ x ∈ S, ‖iteratedFDeriv ℝ k (R x) z‖ := norm_sum_le _ _
    _ = ∑ x ∈ S.filter (· ∈ F), ‖iteratedFDeriv ℝ k (R x) z‖ +
          ∑ x ∈ S.filter (· ∉ F), ‖iteratedFDeriv ℝ k (R x) z‖ :=
        (Finset.sum_filter_add_sum_filter_not S (· ∈ F) _).symm
    _ ≤ (60 : ℝ) ^ (2 * n) * (C_on * M_a * B_φ ^ 2) +
          (C_off * M_a * B_φ ^ 2) * C_dec := by
        refine add_le_add ?_ ?_
        · calc ∑ x ∈ S.filter (· ∈ F), ‖iteratedFDeriv ℝ k (R x) z‖
              ≤ ∑ _x ∈ S.filter (· ∈ F), C_on * M_a * B_φ ^ 2 :=
                Finset.sum_le_sum fun x hx ↦
                  (hRx x).2.1 k hk z ((hF_iff x).1 (Finset.mem_filter.1 hx).2)
            _ = ((S.filter (· ∈ F)).card : ℝ) * (C_on * M_a * B_φ ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (F.card : ℝ) * (C_on * M_a * B_φ ^ 2) := by
                have hsub : S.filter (· ∈ F) ⊆ F := fun x hx ↦ (Finset.mem_filter.1 hx).2
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub))
                  (by positivity)
            _ ≤ (60 : ℝ) ^ (2 * n) * (C_on * M_a * B_φ ^ 2) := by
                have hfc : (F.card : ℝ) ≤ (60 : ℝ) ^ (2 * n) := by exact_mod_cast hF_card
                exact mul_le_mul_of_nonneg_right hfc (by positivity)
        · calc ∑ x ∈ S.filter (· ∉ F), ‖iteratedFDeriv ℝ k (R x) z‖
              ≤ ∑ x ∈ S.filter (· ∉ F),
                  (C_off * M_a * B_φ ^ 2) * (1 + ‖z - x.1‖) ^ (-(2 * n + 1 : ℝ)) := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hgt : 2 * c * ρ x.1 ≤ ‖z - x.1‖ := le_of_not_ge fun hle ↦
                  (Finset.mem_filter.1 hx).2 ((hF_iff x).2 hle)
                exact (hRx x).2.2 k hk z hgt
            _ = (C_off * M_a * B_φ ^ 2) *
                  ∑ x ∈ S.filter (· ∉ F), (1 + ‖z - x.1‖) ^ (-(2 * n + 1 : ℝ)) := by
                rw [Finset.mul_sum]
            _ ≤ (C_off * M_a * B_φ ^ 2) *
                  ∑' x : P, (1 + ‖z - x.1‖) ^ (-(2 * n + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (hdec_sum.sum_le_tsum _ fun x _ ↦ by positivity) (by positivity)
            _ ≤ (C_off * M_a * B_φ ^ 2) * C_dec :=
                mul_le_mul_of_nonneg_left hdec_le (by positivity)
    _ = ((60 : ℝ) ^ (2 * n) * C_on + C_off * C_dec) * M_a * B_φ ^ 2 := by ring

end LocalizationAssembly

/-! ### Semiclassical Fefferman–Phong Theorem by Induction on Dimension -/

section SemiclassicalInduction

/-- **Semiclassical Fefferman–Phong lower bound**: for every dimension `n : ℕ` and nonnegative
derivative-bound sequence `M : ℕ → ℝ`, there exists `C ≥ 0` (independent of `R ≥ 1` and
`a`) such that every smooth nonnegative symbol `a` with `‖D^k a z‖ ≤ M k * R^{4 - k}`
satisfies `-(Re Q_{1/2}(a; u, u)) ≤ C ‖u‖_{L²}²`. -/
theorem semiclassical_feffermanPhong (n : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : ℝ), 1 ≤ R →
      ∀ (a : CoordinateSpace (n + n) → ℝ),
        ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
        (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
        ∀ u : 𝓢(CoordinateSpace n, ℂ),
          -(quadTau (1 / 2) (fun z ↦ (a z : ℂ)) u u).re ≤
            C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  induction n generalizing M with
  | zero =>
    obtain ⟨C_aw, hCaw0, hCaw⟩ := exists_antiWick_order4_lowerBound 0
    let B : ℝ := M 4 + M 5
    have hB0 : 0 ≤ B := add_nonneg (hM 4) (hM 5)
    refine ⟨C_aw * B, mul_nonneg hCaw0 hB0, fun R hR a ha hnn haM u ↦ ?_⟩
    have hlap0 : ∀ z : CoordinateSpace (0 + 0), phaseLaplacian a z = 0 := fun z ↦ by
      have hle := norm_iteratedFDeriv_phaseLaplacian_le (n := 0) (j := 0)
        (ha.of_le (WithTop.coe_le_coe.2 le_top)) z
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, zero_mul] at hle
      exact norm_le_zero_iff.1 hle
    have ha_cd5 : ContDiff ℝ ((2 * 0 + 5 : ℕ) : ℕ∞) a :=
      ha.of_le (WithTop.coe_le_coe.2 le_top)
    have hsub_nn : ∀ z, 0 ≤ a z - (8 * π)⁻¹ * phaseLaplacian a z := fun z ↦ by
      rw [hlap0 z, mul_zero, sub_zero]; exact hnn z
    have hderiv_bd : ∀ k, 4 ≤ k → k ≤ 2 * 0 + 5 →
        ∀ z, ‖iteratedFDeriv ℝ k a z‖ ≤ B := by
      intro k hk1 hk2 z
      have hpow : R ^ (4 - (k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hR (by omega)
      have h1 : ‖iteratedFDeriv ℝ k a z‖ ≤ M k := by
        calc ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ)) := haM k z
          _ ≤ M k * 1 := mul_le_mul_of_nonneg_left hpow (hM k)
          _ = M k := mul_one _
      interval_cases k
      · exact h1.trans (by dsimp only [B]; linarith [hM 5])
      · exact h1.trans (by dsimp only [B]; linarith [hM 4])
    exact hCaw a ha_cd5 hsub_nn B hB0 hderiv_bd u
  | succ m ih =>
    classical
    obtain ⟨M_slice, hMsl0, hCase2⟩ :=
      PaperLib.Analysis.Pseudodifferential.exists_local_case2_model m M hM
    obtain ⟨C_slice, hCsl0, hIH⟩ := ih M_slice hMsl0
    obtain ⟨R₂, M_loc2, C₂, hR₂1, hMloc2, hC₂0, hModel2⟩ := hCase2 C_slice hCsl0 hIH
    obtain ⟨R₁, M_loc1, C₁, hR₁1, hMloc1, hC₁0, hModel1⟩ :=
      exists_local_case1_model (m + 1) M hM
    let R₀ : ℝ := max R₁ R₂
    have hR₀1 : 1 ≤ R₀ := le_trans hR₁1 (le_max_left _ _)
    obtain ⟨M_loc0, C₀, hMloc0, hC₀0, hModel0⟩ :=
      exists_local_case0_model (m + 1) M hM R₀ hR₀1
    let M_loc : ℝ := max 1 (max M_loc0 (max M_loc1 M_loc2))
    have hMloc1_le : 1 ≤ M_loc := le_max_left _ _
    have hMloc0_nn : 0 ≤ M_loc := le_trans zero_le_one hMloc1_le
    let C_loc : ℝ := max C₀ (max C₁ C₂)
    have hCloc0 : 0 ≤ C_loc := le_trans hC₀0 (le_max_left _ _)
    have hc8 : fpCovRadius ≤ 1 / 8 := by rw [fpCovRadius_eq]; norm_num
    obtain ⟨C_dec, B_part, hCdec0, hBpart0, hPart⟩ :=
      exists_phaseSpace_partition (m + 1) fpCovRadius_pos hc8
    obtain ⟨K_loc, C_on, C_off, hCon0, hCoff0, hLoc_gen⟩ :=
      PaperLib.Analysis.PseudodifferentialHyperbolic.exists_weylSandwich_sub_mul_sq_bounds
        (m + 1) fpCovRadius_pos 4 (2 * (m + 1) + 1) one_pos (2 * (↑(m + 1) : ℝ) + 1)
    let hLoc : ∀ (a' : CoordinateSpace ((m + 1) + (m + 1)) → ℂ)
        (z₀ : CoordinateSpace ((m + 1) + (m + 1))) (ρ₀ M_a B_φ : ℝ) (_hρ : 1 ≤ ρ₀)
        (φ₀ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ)),
        0 ≤ M_a → 0 ≤ B_φ →
        ContDiff ℝ ((2 * (m + 1) + 1 : ℕ) + 4 : ℕ∞) a' →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a' z₀‖ ≤ M_a * ρ₀ ^ (4 - j)) →
        (∀ j, 4 ≤ j → j ≤ (2 * (m + 1) + 1) + 4 →
          ∀ z, ‖iteratedFDeriv ℝ j a' z‖ ≤ M_a) →
        (∀ z, fpCovRadius < ‖z‖ → φ₀ z = 0) →
        (∀ k ≤ K_loc, ∀ z, ‖iteratedFDeriv ℝ k φ₀ z‖ ≤ B_φ) →
        let ψ₀ := schwartzRescaleBump z₀ (by linarith : 0 < ρ₀) φ₀
        let R := fun z ↦ weylSandwich ψ₀ a' ψ₀ z - ψ₀ z * ψ₀ z * a' z
        ContDiff ℝ (2 * (m + 1) + 1 : ℕ) R ∧
        (∀ k ≤ 2 * (m + 1) + 1, ∀ z, ‖z - z₀‖ ≤ 2 * fpCovRadius * ρ₀ →
          ‖iteratedFDeriv ℝ k R z‖ ≤ C_on * M_a * B_φ ^ 2) ∧
        (∀ k ≤ 2 * (m + 1) + 1, ∀ z, 2 * fpCovRadius * ρ₀ ≤ ‖z - z₀‖ →
          ‖iteratedFDeriv ℝ k R z‖ ≤
            C_off * M_a * B_φ ^ 2 * (1 + ‖z - z₀‖) ^ (-(2 * (↑(m + 1) : ℝ) + 1))) :=
      fun a' z₀ ρ₀ M_a B_φ hρ φ₀ hMa hB ha' hbase htop hsupp hderiv ↦ by
        have hres := hLoc_gen a' z₀ ρ₀ M_a B_φ hρ φ₀ hMa hB
          (ha'.of_le (by norm_cast; omega))
          (fun j hj ↦ hbase j (by omega))
          (fun j hj1 hj2 z ↦ htop j hj1 (by omega) z)
          hsupp hderiv
        simpa only [show max (((4 : ℕ) : ℤ) - 4) (-2) = (0 : ℤ) by norm_num,
          zpow_zero, mul_one] using hres
    obtain ⟨C_cv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 (m + 1)
    let B_φ : ℝ := B_part K_loc
    have hBφ0 : 0 ≤ B_φ := hBpart0 K_loc
    let B_rem : ℝ := ((60 : ℝ) ^ (2 * (m + 1)) * C_on + C_off * C_dec) * B_φ ^ 2
    have hBrem0 : 0 ≤ B_rem := by positivity
    let C_err : ℝ := C_cv * (B_rem * M_loc) + C_loc * (C_cv * B_rem)
    let C_tot : ℝ := C_loc + C_err
    refine ⟨C_tot, by positivity, fun R hR a ha hnn haM u ↦ ?_⟩
    set M_sc : ℝ := fpScaleBound M
    have hMsc_pos : 0 < M_sc := fpScaleBound_pos M
    have hD4_a : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc := fun z ↦ by
      have h4 := haM 4 z
      simp only [Nat.cast_ofNat, sub_self, zpow_zero, mul_one] at h4
      exact h4.trans (le_fpScaleBound_of_le_four M le_rfl)
    let ρ : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fpScale a M_sc
    have hρ1 : ∀ z, 1 ≤ ρ z := fun z ↦ one_le_fpScale a M_sc z
    have hρ_pos : ∀ z, 0 < ρ z := fun z ↦ fpScale_pos a M_sc z
    have hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖ := fun z w ↦
      fpScale_lipschitz (ha.of_le (by norm_num)) hnn hMsc_pos hD4_a z w
    obtain ⟨P, φ, hP_count, hφ_real, hφ_supp, hφ_bd, hF, _, _, hdec⟩ :=
      hPart ρ hρ1 hρ_lip
    let ψ : P → 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
      fun x ↦ schwartzRescaleBump x.1 (hρ_pos x.1) (φ x)
    have hψ_conj : ∀ x : P, schwartzConj (ψ x) = ψ x := fun x ↦ by
      ext z
      rw [schwartzConj_apply]
      dsimp only [ψ]
      rw [schwartzRescaleBump_apply]
      exact Complex.conj_eq_iff_im.2 (hφ_real x _).1
    have hψ_zero_out : ∀ x z, fpCovRadius * ρ x.1 < ‖z - x.1‖ → ψ x z = 0 := by
      intro x z hz
      dsimp only [ψ]
      rw [schwartzRescaleBump_apply]
      refine hφ_supp x _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hρ_pos x.1).le)]
      have h1 := mul_lt_mul_of_pos_left hz (inv_pos.2 (hρ_pos x.1))
      have h2 : (ρ x.1)⁻¹ * (fpCovRadius * ρ x.1) = fpCovRadius := by
        field_simp [(hρ_pos x.1).ne']
      linarith
    -- Choose a unified local model `a_x` at every covering point `x : P`.
    have hlocal_ex : ∀ x : P, ∃ a_x : CoordinateSpace ((m + 1) + (m + 1)) → ℝ,
        ContDiff ℝ ∞ a_x ∧
        (∀ z, ‖z - x.1‖ ≤ fpCovRadius * ρ x.1 → a_x z = a z) ∧
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a_x x.1‖ ≤ M_loc * (ρ x.1) ^ (4 - j)) ∧
        (∀ j, 4 ≤ j → j ≤ 2 * (m + 1) + 5 →
          ∀ z, ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_loc) ∧
        (∀ v : 𝓢(CoordinateSpace (m + 1), ℂ),
          -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) v v).re ≤
            C_loc * ‖v.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2) := by
      intro x
      by_cases hcase0 : ρ x.1 ≤ R₀
      · obtain ⟨a_x, hcd, hmatch, hlo, hhi, hlb⟩ := hModel0 R hR a ha hnn haM x.1 hcase0
        have hMle : M_loc0 ≤ M_loc := (le_max_left _ _).trans (le_max_right _ _)
        have hCle : C₀ ≤ C_loc := le_max_left _ _
        refine ⟨a_x, hcd, hmatch,
          fun j hj ↦ (hlo j hj).trans
            (mul_le_mul_of_nonneg_right hMle (pow_nonneg (hρ_pos x.1).le _)),
          fun j hj1 hj2 z ↦ (hhi j hj1 hj2 z).trans hMle,
          fun v ↦ (hlb v).trans (mul_le_mul_of_nonneg_right hCle (sq_nonneg _))⟩
      · push Not at hcase0
        by_cases hcase1 : fpDelta0 * M_sc * (ρ x.1) ^ 4 ≤ a x.1
        · obtain ⟨a_x, hcd, hmatch, hlo, hhi, hlb⟩ :=
            hModel1 R hR a ha hnn haM x.1 ((le_max_left R₁ R₂).trans hcase0.le) hcase1
          have hMle : M_loc1 ≤ M_loc :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hCle : C₁ ≤ C_loc := (le_max_left _ _).trans (le_max_right _ _)
          refine ⟨a_x, hcd, hmatch,
            fun j hj ↦ (hlo j hj).trans
              (mul_le_mul_of_nonneg_right hMle (pow_nonneg (hρ_pos x.1).le _)),
            fun j hj1 hj2 z ↦ (hhi j hj1 hj2 z).trans hMle,
            fun v ↦ (hlb v).trans (mul_le_mul_of_nonneg_right hCle (sq_nonneg _))⟩
        · push Not at hcase1
          have hgt1 : 1 < ρ x.1 := lt_of_le_of_lt hR₀1 hcase0
          have htri := fpScale_trichotomy (ha.of_le (by norm_num)) hnn hMsc_pos hD4_a hgt1
          have hD2 : fpDelta2 * M_sc * (ρ x.1) ^ 2 ≤ ‖iteratedFDeriv ℝ 2 a x.1‖ :=
            htri.resolve_left (not_le.2 hcase1)
          obtain ⟨a_x, hcd, hmatch, hlo, hhi, hlb⟩ :=
            hModel2 R hR a ha hnn haM x.1 ((le_max_right R₁ R₂).trans hcase0.le) hcase1 hD2
          have hMle : M_loc2 ≤ M_loc :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hCle : C₂ ≤ C_loc := (le_max_right _ _).trans (le_max_right _ _)
          refine ⟨a_x, hcd, hmatch,
            fun j hj ↦ (hlo j hj).trans
              (mul_le_mul_of_nonneg_right hMle (pow_nonneg (hρ_pos x.1).le _)),
            fun j hj1 hj2 z ↦ (hhi j hj1 hj2 z).trans hMle,
            fun v ↦ (hlb v).trans (mul_le_mul_of_nonneg_right hCle (sq_nonneg _))⟩
    choose a_loc ha_cd ha_match ha_lo ha_hi ha_lb using hlocal_ex
    -- Polynomial bound for `a` and each local model `a_loc x`.
    obtain ⟨C_a, hCa0, hCa⟩ := exists_poly_bound_of_norm_iteratedFDeriv_le (m := 4)
      (ha.of_le (by norm_num)) hMsc_pos.le hD4_a
    have ha_c_poly : ∀ z, ‖(a z : ℂ)‖ ≤ C_a * (1 + ‖z‖) ^ 4 := fun z ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hCa z
    have haloc_poly : ∀ x : P, ∃ C_x : ℝ,
        ∀ z, ‖(a_loc x z : ℂ)‖ ≤ C_x * (1 + ‖z‖) ^ 4 := by
      intro x
      obtain ⟨Cx, _, hCx⟩ := exists_poly_bound_of_norm_iteratedFDeriv_le (m := 4)
        ((ha_cd x).of_le (by norm_num)) hMloc0_nn (ha_hi x 4 le_rfl (by omega))
      exact ⟨Cx, fun z ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hCx z⟩
    have hψ_bd : ∀ x : P, ∃ B_x : ℝ, 0 ≤ B_x ∧ ∀ z, ‖ψ x z‖ ≤ B_x := by
      intro x
      obtain ⟨C, hC⟩ := (ψ x).decay' 0 0
      refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
      have h0 := hC z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
    let R_a : P → CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun x z ↦
      weylSandwich (ψ x) (fun w ↦ (a_loc x w : ℂ)) (ψ x) z -
        ψ x z * ψ x z * (a_loc x z : ℂ)
    let R_1 : P → CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun x z ↦
      weylSandwich (ψ x) (fun _ ↦ (1 : ℂ)) (ψ x) z - ψ x z * ψ x z * (1 : ℂ)
    have hRa_S00 : ∀ S : Finset P,
        ContDiff ℝ (2 * (m + 1) + 1) (fun z ↦ ∑ x ∈ S, R_a x z) ∧
        ∀ k ≤ 2 * (m + 1) + 1, ∀ z,
          ‖iteratedFDeriv ℝ k (fun w ↦ ∑ x ∈ S, R_a x w) z‖ ≤
            B_rem * M_loc := fun S ↦ by
      have hres := uniform_S00_sum_weylSandwich_rem hρ1 φ hCon0 hCoff0
        hBφ0 hMloc0_nn hφ_supp (fun x k hk y ↦ hφ_bd K_loc x k hk y)
        (fun w ↦ let ⟨F, hcard, hiff, _⟩ := hF w; ⟨F, hcard, hiff⟩) hdec hLoc
        (fun x z ↦ (a_loc x z : ℂ))
        (fun x ↦ Complex.ofRealCLM.contDiff.comp (ha_cd x))
        (fun x j hj ↦ by
          have hcomp : (fun w ↦ (a_loc x w : ℂ)) = Complex.ofRealLI ∘ a_loc x := rfl
          rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (ha_cd x).contDiffAt
            (by simp)]
          exact ha_lo x j hj)
        (fun x j hj1 hj2 z ↦ by
          have hcomp : (fun w ↦ (a_loc x w : ℂ)) = Complex.ofRealLI ∘ a_loc x := rfl
          rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (ha_cd x).contDiffAt
            (by simp)]
          exact ha_hi x j hj1 hj2 z) S
      refine ⟨hres.1, fun k hk z ↦ (hres.2 k hk z).trans_eq (by dsimp only [B_rem]; ring)⟩
    have hR1_S00 : ∀ S : Finset P,
        ContDiff ℝ (2 * (m + 1) + 1) (fun z ↦ ∑ x ∈ S, R_1 x z) ∧
        ∀ k ≤ 2 * (m + 1) + 1, ∀ z,
          ‖iteratedFDeriv ℝ k (fun w ↦ ∑ x ∈ S, R_1 x w) z‖ ≤ B_rem := fun S ↦ by
      have hres := uniform_S00_sum_weylSandwich_rem hρ1 φ hCon0 hCoff0
        hBφ0 zero_le_one hφ_supp (fun x k hk y ↦ hφ_bd K_loc x k hk y)
        (fun w ↦ let ⟨F, hcard, hiff, _⟩ := hF w; ⟨F, hcard, hiff⟩) hdec hLoc
        (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ contDiff_const)
        (fun x j hj ↦ by
          cases j with
          | zero =>
            rw [norm_iteratedFDeriv_zero, norm_one, one_mul]
            exact one_le_pow₀ (hρ1 x.1)
          | succ j =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]
            exact mul_nonneg zero_le_one (pow_nonneg (hρ_pos x.1).le _))
        (fun _ j hj1 _ z ↦ by
          rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
          exact zero_le_one) S
      refine ⟨hres.1, fun k hk z ↦ (hres.2 k hk z).trans_eq (by dsimp only [B_rem]; ring)⟩
    -- Obtain the exhaustion enumeration `e : ℕ → P`.
    obtain ⟨e, _, hexhaust⟩ := tendsto_quadHalf_exhaust fpCovRadius_pos
      (fun z ↦ by linarith [hρ1 z]) hP_count φ hφ_real hφ_supp
      (fun w ↦ let ⟨F, _, hiff, hsum⟩ := hF w; ⟨F, hiff, hsum⟩)
    -- Uniform finite-exhaustion inequality for every `k : ℕ`.
    have hfin_bound : ∀ k : ℕ,
        let S := (Finset.range k).image e;
        -(quadTau (1 / 2) (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (a z : ℂ)) u u).re ≤
          C_loc * (quadTau (1 / 2) (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (1 : ℂ)) u u).re +
            C_err * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
      intro k
      let S := (Finset.range k).image e
      have hψa_eq : ∀ x : P, ∀ z,
          ψ x z * ψ x z * (a_loc x z : ℂ) = ψ x z * ψ x z * (a z : ℂ) := fun x z ↦ by
        by_cases hz : ‖z - x.1‖ ≤ fpCovRadius * ρ x.1
        · rw [ha_match x z hz]
        · push Not at hz; rw [hψ_zero_out x z hz]; ring
      -- Identity for the localized sum of `a_loc x`.
      have hsum_a : ∑ x ∈ S,
            quadTau (1 / 2) (fun z ↦ (a_loc x z : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u) =
          quadTau (1 / 2) (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (a z : ℂ)) u u +
            quadTau (1 / 2) (fun z ↦ ∑ x ∈ S, R_a x z) u u := by
        have hterm : ∀ x ∈ S,
            quadTau (1 / 2) (fun z ↦ (a_loc x z : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u) =
              quadTau (1 / 2) (fun z ↦ ψ x z * ψ x z * (a z : ℂ) + R_a x z) u u := by
          intro x _
          obtain ⟨Cx, hCx⟩ := haloc_poly x
          rw [quadHalf_weylOp_both (a := fun z ↦ (a_loc x z : ℂ))
            (Complex.continuous_ofReal.comp (ha_cd x).continuous).aestronglyMeasurable
            hCx (ψ x) (ψ x) u u, hψ_conj x]
          congr 1; funext z; dsimp only [R_a]; rw [hψa_eq x z]; ring
        rw [Finset.sum_congr rfl hterm,
          ← quadTau_sum_symbol (1 / 2) S (fun x z ↦ ψ x z * ψ x z * (a z : ℂ) + R_a x z)
          (fun x _ ↦ (((ψ x).continuous.mul (ψ x).continuous).mul
            (Complex.continuous_ofReal.comp ha.continuous)).aestronglyMeasurable.add
            ((hRa_S00 {x}).1.continuous.congr
              (fun z ↦ by simp only [Finset.sum_singleton])).aestronglyMeasurable)
          (fun x _ ↦ by
            obtain ⟨Bx, hBx0, hBx⟩ := hψ_bd x
            refine ⟨Bx ^ 2 * C_a + B_rem * M_loc, 4, fun z ↦ ?_⟩
            have h1 : ‖ψ x z * ψ x z * (a z : ℂ)‖ ≤ Bx ^ 2 * C_a * (1 + ‖z‖) ^ 4 := by
              rw [norm_mul, norm_mul]
              calc ‖ψ x z‖ * ‖ψ x z‖ * ‖(a z : ℂ)‖
                  ≤ Bx * Bx * (C_a * (1 + ‖z‖) ^ 4) := by
                    gcongr
                    · exact hBx z
                    · exact hBx z
                    · exact ha_c_poly z
                _ = Bx ^ 2 * C_a * (1 + ‖z‖) ^ 4 := by ring
            have h2 : ‖R_a x z‖ ≤ B_rem * M_loc := by
              have h0 := (hRa_S00 {x}).2 0 (Nat.zero_le _) z
              simpa [norm_iteratedFDeriv_zero] using h0
            have h1z : (1 : ℝ) ≤ (1 + ‖z‖) ^ 4 :=
              one_le_pow₀ (by linarith [norm_nonneg z])
            calc ‖ψ x z * ψ x z * (a z : ℂ) + R_a x z‖
                ≤ ‖ψ x z * ψ x z * (a z : ℂ)‖ + ‖R_a x z‖ := norm_add_le _ _
              _ ≤ Bx ^ 2 * C_a * (1 + ‖z‖) ^ 4 + (B_rem * M_loc) * (1 + ‖z‖) ^ 4 := by
                  nlinarith [mul_nonneg hBrem0 hMloc0_nn]
              _ = (Bx ^ 2 * C_a + B_rem * M_loc) * (1 + ‖z‖) ^ 4 := by ring) u u]
        have hsplit_eq : (fun z ↦ ∑ x ∈ S, (ψ x z * ψ x z * (a z : ℂ) + R_a x z)) =
            fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (a z : ℂ) + ∑ x ∈ S, R_a x z :=
          funext fun z ↦ by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hsplit_eq]
        have hSa_meas : AEStronglyMeasurable
            (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (a z : ℂ)) volume :=
          ((continuous_finsetSum S fun x _ ↦
            (ψ x).continuous.mul (ψ x).continuous).mul
            (Complex.continuous_ofReal.comp ha.continuous)).aestronglyMeasurable
        have hSa_poly : ∃ C_s, ∀ z,
            ‖(∑ x ∈ S, ψ x z * ψ x z) * (a z : ℂ)‖ ≤ C_s * (1 + ‖z‖) ^ 4 := by
          choose Bψ hBψ0 hBψ using hψ_bd
          refine ⟨(∑ x ∈ S, Bψ x ^ 2) * C_a, fun z ↦ ?_⟩
          rw [norm_mul]
          have h1 : ‖∑ x ∈ S, ψ x z * ψ x z‖ ≤ ∑ x ∈ S, Bψ x ^ 2 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by
              rw [norm_mul, sq]; exact mul_le_mul (hBψ x z) (hBψ x z) (norm_nonneg _) (hBψ0 x))
          calc ‖∑ x ∈ S, ψ x z * ψ x z‖ * ‖(a z : ℂ)‖
              ≤ (∑ x ∈ S, Bψ x ^ 2) * (C_a * (1 + ‖z‖) ^ 4) :=
                mul_le_mul h1 (ha_c_poly z) (norm_nonneg _)
                  (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
            _ = (∑ x ∈ S, Bψ x ^ 2) * C_a * (1 + ‖z‖) ^ 4 := by ring
        obtain ⟨C_s, hCs⟩ := hSa_poly
        exact quadTau_add_symbol (1 / 2) hSa_meas (hRa_S00 S).1.continuous.aestronglyMeasurable
          hCs (Cg := B_rem * M_loc) (Mg := 0) (fun z ↦ by
            rw [pow_zero, mul_one]
            have h0 := (hRa_S00 S).2 0 (Nat.zero_le _) z
            rwa [norm_iteratedFDeriv_zero] at h0) u u
      -- Identity for the localized sum of `1` (`∑ ‖ψ_x^w u‖₂²`).
      have hsum_one : ∑ x ∈ S,
            quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u) =
          quadTau (1 / 2) (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (1 : ℂ)) u u +
            quadTau (1 / 2) (fun z ↦ ∑ x ∈ S, R_1 x z) u u := by
        have hterm : ∀ x ∈ S,
            quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u) =
              quadTau (1 / 2) (fun z ↦ ψ x z * ψ x z * (1 : ℂ) + R_1 x z) u u := by
          intro x _
          rw [quadHalf_weylOp_both continuous_const.aestronglyMeasurable
            (C := 1) (M := 0) (fun _ ↦ by simp) (ψ x) (ψ x) u u, hψ_conj x]
          congr 1; funext z; dsimp only [R_1]; ring
        rw [Finset.sum_congr rfl hterm,
          ← quadTau_sum_symbol (1 / 2) S (fun x z ↦ ψ x z * ψ x z * (1 : ℂ) + R_1 x z)
          (fun x _ ↦ (((ψ x).continuous.mul (ψ x).continuous).mul
            continuous_const).aestronglyMeasurable.add
            ((hR1_S00 {x}).1.continuous.congr
              (fun z ↦ by simp only [Finset.sum_singleton])).aestronglyMeasurable)
          (fun x _ ↦ by
            obtain ⟨Bx, hBx0, hBx⟩ := hψ_bd x
            refine ⟨Bx ^ 2 + B_rem, 0, fun z ↦ ?_⟩
            rw [pow_zero, mul_one, mul_one]
            have h1 : ‖ψ x z * ψ x z‖ ≤ Bx ^ 2 := by
              rw [norm_mul, sq]
              exact mul_le_mul (hBx z) (hBx z) (norm_nonneg _) hBx0
            have h2 : ‖R_1 x z‖ ≤ B_rem := by
              have h0 := (hR1_S00 {x}).2 0 (Nat.zero_le _) z
              simpa [norm_iteratedFDeriv_zero] using h0
            linarith [norm_add_le (ψ x z * ψ x z) (R_1 x z)]) u u]
        have hsplit_eq : (fun z ↦ ∑ x ∈ S, (ψ x z * ψ x z * (1 : ℂ) + R_1 x z)) =
            fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (1 : ℂ) + ∑ x ∈ S, R_1 x z :=
          funext fun z ↦ by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hsplit_eq]
        have hS1_meas : AEStronglyMeasurable
            (fun z ↦ (∑ x ∈ S, ψ x z * ψ x z) * (1 : ℂ)) volume :=
          ((continuous_finsetSum S fun x _ ↦
            (ψ x).continuous.mul (ψ x).continuous).mul continuous_const).aestronglyMeasurable
        choose Bψ hBψ0 hBψ using hψ_bd
        have hS1_poly : ∀ z, ‖(∑ x ∈ S, ψ x z * ψ x z) * (1 : ℂ)‖ ≤
            (∑ x ∈ S, Bψ x ^ 2) * (1 + ‖z‖) ^ 0 := fun z ↦ by
          rw [pow_zero, mul_one, mul_one]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by
            rw [norm_mul, sq]; exact mul_le_mul (hBψ x z) (hBψ x z) (norm_nonneg _) (hBψ0 x))
        exact quadTau_add_symbol (1 / 2) hS1_meas (hR1_S00 S).1.continuous.aestronglyMeasurable
          hS1_poly (Cg := B_rem) (Mg := 0) (fun z ↦ by
            rw [pow_zero, mul_one]
            have h0 := (hR1_S00 S).2 0 (Nat.zero_le _) z
            rwa [norm_iteratedFDeriv_zero] at h0) u u
      -- Apply the local lower bound to each `x ∈ S` and sum.
      have hloc_sum : -(∑ x ∈ S,
            quadTau (1 / 2) (fun z ↦ (a_loc x z : ℂ))
              (weylOp (ψ x) u) (weylOp (ψ x) u)).re ≤
          C_loc * (∑ x ∈ S,
            quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u)).re := by
        rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have h1 := ha_lb x (weylOp (ψ x) u)
        have h2 : (quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) (weylOp (ψ x) u) (weylOp (ψ x) u)).re =
            ‖(weylOp (ψ x) u).toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
          rw [quadTau_half_one_self, ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h2]; exact h1
      -- Bound both remainder sums in `S⁰₀,₀`.
      have hRa_bd : ‖quadTau (1 / 2) (fun z ↦ ∑ x ∈ S, R_a x z) u u‖ ≤
          C_cv * (B_rem * M_loc) *
            ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
        have hq := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ _ (hRa_S00 S).1 (B_rem * M_loc)
          (mul_nonneg hBrem0 hMloc0_nn) (hRa_S00 S).2 u u
        exact hq.trans_eq (by ring)
      have hR1_bd : ‖quadTau (1 / 2) (fun z ↦ ∑ x ∈ S, R_1 x z) u u‖ ≤
          C_cv * B_rem * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
        have hq := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ _ (hR1_S00 S).1 B_rem hBrem0
          (hR1_S00 S).2 u u
        exact hq.trans_eq (by ring)
      rw [hsum_a, hsum_one, Complex.add_re, Complex.add_re] at hloc_sum
      have hRa_re := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hRa_bd)
      have hR1_re := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hR1_bd)
      have hR1_mul : C_loc * (quadTau (1 / 2) (fun z ↦ ∑ x ∈ S, R_1 x z) u u).re ≤
          C_loc * (C_cv * B_rem *
            ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hR1_re hCloc0
      dsimp only [C_err]
      linarith
    -- Pass to the limit `k → ∞` along the exhaustion.
    have ht_a : Tendsto (fun k : ℕ ↦
          -(quadTau (1 / 2)
            (fun z ↦ (∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z) * (a z : ℂ)) u u).re)
        atTop (𝓝 (-(quadTau (1 / 2) (fun z ↦ (a z : ℂ)) u u).re)) :=
      (continuous_neg.comp Complex.continuous_re).continuousAt.tendsto.comp
        (hexhaust (fun z ↦ (a z : ℂ)) C_a 4
          (Complex.continuous_ofReal.comp ha.continuous).aestronglyMeasurable ha_c_poly u)
    have ht_1 : Tendsto (fun k : ℕ ↦
          C_loc * (quadTau (1 / 2)
            (fun z ↦ (∑ x ∈ (Finset.range k).image e, ψ x z * ψ x z) * (1 : ℂ)) u u).re +
          C_err * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2)
        atTop (𝓝 (C_tot * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2)) := by
      have hlim : C_loc * (quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) u u).re +
            C_err * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 =
          C_tot * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
        rw [quadTau_half_one_self, ← Complex.ofReal_pow, Complex.ofReal_re]
        dsimp only [C_tot]; ring
      rw [← hlim]
      have hcont : Continuous (fun w : ℂ ↦ C_loc * w.re +
          C_err * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2) :=
        (continuous_const.mul Complex.continuous_re).add continuous_const
      exact hcont.continuousAt.tendsto.comp
        (hexhaust (fun _ ↦ (1 : ℂ)) 1 0 continuous_const.aestronglyMeasurable
          (fun _ ↦ by simp) u)
    exact le_of_tendsto_of_tendsto ht_a ht_1 (.of_forall hfin_bound)

end SemiclassicalInduction

/-! ### Proof of the Canonical Fefferman–Phong Lower Bound -/

section MainTheorem

/-- Helper: symplectic rescaling `schwartzDilate hr` composed with `schwartzDilate (inv_pos hr)`
is the identity on Schwartz space. -/
private lemma schwartzDilate_inv_self {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzDilate hr (schwartzDilate (inv_pos.2 hr) u) = u := by
  ext x
  rw [schwartzDilate_apply, schwartzDilate_apply, smul_smul, Real.inv_rpow hr.le,
    mul_inv_cancel₀ (by positivity), one_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Complete proof under standard Lean axioms of the canonical Fefferman–Phong lower bound for
uniform scalar
symbols `a ∈ S²_{\mathrm{unif}}(ℝⁿ)`. -/
theorem feffermanPhong_lowerBound_proof {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z)
    (hnn : ∀ z, 0 ≤ (a.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  let f : CoordinateSpace (n + n) → ℝ := symbolRealPhase a
  have hf_cd : ContDiff ℝ ∞ f := contDiff_symbolRealPhase a
  have hf_poly : ∀ k ≤ 4, ∃ C M,
      ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C * (1 + ‖z‖) ^ M :=
    symbolRealPhase_poly_bounds a ha
  obtain ⟨C_cv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 n
  -- Stage 1: Kohn–Nirenberg (`τ = 1`) to Weyl (`τ = 1/2`) conversion bound.
  let g : CoordinateSpace (n + n) → ℝ :=
    mixedCrossDeriv (A := ℝ) (mixedCrossDeriv (A := ℝ) f)
  obtain ⟨hg_cd, B_kn, hBkn0, hBkn⟩ :=
    symbolRealPhase_mixedCrossDeriv_sq_S00 a ha (max 2 (2 * n + 1))
  let gc : CoordinateSpace (n + n) → ℂ := fun z ↦ (g z : ℂ)
  have hgc_cd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg_cd
  have hgc_bd : ∀ k ≤ max 2 (2 * n + 1), ∀ z, ‖iteratedFDeriv ℝ k gc z‖ ≤ B_kn := by
    intro k hk z
    have hcomp : gc = Complex.ofRealLI ∘ g := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg_cd.contDiffAt (by simp)]
    exact hBkn k hk z
  have hkn_diff : ∀ u : 𝓢(CoordinateSpace n, ℂ),
      |(quadTau 1 (fun z ↦ (f z : ℂ)) u u).re -
        (quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re| ≤
        C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    intro u
    rw [re_quadTau_one_sub_half (hf_cd.of_le (by norm_num)) hf_poly u]
    have hcast : (2 * n + 1 : WithTop ℕ∞) = ((2 * n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast; rfl
    have hgc_cv : ContDiff ℝ (2 * n + 1) gc :=
      hcast ▸ hgc_cd.of_le (WithTop.coe_le_coe.2 le_top)
    have hint_bd : ∀ τ ∈ Set.uIoc (1 / 2 : ℝ) 1,
        ‖(1 - τ) * (quadTau τ gc u u).re‖ ≤
          C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
      intro τ hτ
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hτ
      have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
      have h1m : ‖1 - τ‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
      have hq := hCcv τ hτ01 gc hgc_cv B_kn hBkn0
        (fun k hk z ↦ hgc_bd k (hk.trans (le_max_right _ _)) z) u u
      have hq_re : ‖(quadTau τ gc u u).re‖ ≤
          C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hq.trans_eq (by ring))
      rw [norm_mul]
      exact (mul_le_mul h1m hq_re (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint_le : ‖∫ τ in (1 / 2 : ℝ)..1, (1 - τ) * (quadTau τ gc u u).re‖ ≤
        C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 *
          |1 - (1 / 2 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hint_bd
    have hpi : (0 : ℝ) ≤ 1 / (2 * π) ^ 2 := by positivity
    have hcoeff : 1 / (2 * π) ^ 2 * |1 - (1 / 2 : ℝ)| ≤ 1 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, abs_of_pos (by norm_num)]
      have h1 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
      have h2 : 1 / (2 * π) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    rw [abs_mul, abs_neg, abs_of_nonneg hpi, ← Real.norm_eq_abs]
    calc 1 / (2 * π) ^ 2 * ‖∫ τ in (1 / 2 : ℝ)..1, (1 - τ) * (quadTau τ gc u u).re‖
        ≤ 1 / (2 * π) ^ 2 *
            (C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 *
              |1 - (1 / 2 : ℝ)|) := mul_le_mul_of_nonneg_left hint_le hpi
      _ = (1 / (2 * π) ^ 2 * |1 - (1 / 2 : ℝ)|) *
            (C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) := by ring
      _ ≤ 1 * (C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = C_cv * B_kn * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := one_mul _
  -- Stage 2: Littlewood–Paley shell decomposition + symplectic dilation + semiclassical bound.
  obtain ⟨B_lp, hBlp0, hBlp⟩ := exists_lp_conv_remainder_S00 a ha (2 * n + 1)
  obtain ⟨M_lp, hMlp0, hMlp⟩ := exists_lp_rescaled_S4_bounds a ha
  obtain ⟨C_sc, hCsc0, hSC⟩ := semiclassical_feffermanPhong n M_lp hMlp0
  obtain ⟨C_f, M_f, hCf⟩ := hf_poly 0 (by omega)
  have hCf0 : 0 ≤ C_f := by
    have h0 := hCf 0; simp only [norm_iteratedFDeriv_zero, norm_zero, add_zero, one_pow,
      mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hf_bd : ∀ z, ‖(f z : ℂ)‖ ≤ C_f * (1 + ‖z‖) ^ M_f := fun z ↦ by
    rw [Complex.norm_real]
    have h0 := hCf z; rw [norm_iteratedFDeriv_zero] at h0; exact h0
  obtain ⟨B_χ0, hBχ0_nn, hBχ0⟩ := exists_norm_iteratedFDeriv_lpEnlarged_le n 0
  let C_total : ℝ := C_sc + C_cv * B_lp + C_cv * B_kn
  refine ⟨C_total, by positivity, fun u ↦ ?_⟩
  -- Bound the Weyl quadratic form via Littlewood–Paley partial sums.
  have hweyl_lb : -(quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re ≤
      (C_sc + C_cv * B_lp) * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    have hpart_lb : ∀ N : ℕ,
        -(quadTau (1 / 2)
          (fun z ↦ ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
            (f z : ℂ)) u u).re ≤
          (C_sc + C_cv * B_lp) * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
      intro N
      let F_shell : ℕ → CoordinateSpace (n + n) → ℂ := fun j w ↦
        ((lpEnlarged n j (phaseSnd w) * f w : ℝ) : ℂ)
      let G_conv : ℕ → CoordinateSpace (n + n) → ℂ := fun j ↦
        fourierConvSymbol (lpRootSchwartz n j) (F_shell j)
      have hF_meas : ∀ j, AEStronglyMeasurable (F_shell j) volume := fun j ↦
        (Complex.continuous_ofReal.comp
          (((contDiff_lpEnlarged n j).continuous.comp continuous_phaseSnd).mul
            hf_cd.continuous)).aestronglyMeasurable
      have hF_poly : ∀ j z,
          ‖F_shell j z‖ ≤ (B_χ0 * C_f) * (1 + ‖z‖) ^ M_f := fun j z ↦ by
        dsimp only [F_shell]
        rw [Complex.ofReal_mul, norm_mul, Complex.norm_real]
        have hχ := hBχ0 j (phaseSnd z)
        rw [norm_iteratedFDeriv_zero, pow_zero, div_one] at hχ
        calc ‖lpEnlarged n j (phaseSnd z)‖ * ‖(f z : ℂ)‖
            ≤ B_χ0 * (C_f * (1 + ‖z‖) ^ M_f) :=
              mul_le_mul hχ (hf_bd z) (norm_nonneg _) hBχ0_nn
          _ = B_χ0 * C_f * (1 + ‖z‖) ^ M_f := by ring
      have hlp_rem_cd : ∀ j, Continuous (lpConvRem a j) := fun j ↦ by
        have hsub : lpConvRem a j = fun z ↦
            (∑ i ∈ Finset.range (j + 1), lpConvRem a i z) -
              (∑ i ∈ Finset.range j, lpConvRem a i z) := funext fun z ↦ by
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        rw [hsub]
        exact (hBlp (j + 1)).1.continuous.sub (hBlp j).1.continuous
      have hlp_rem_bd : ∀ j z, ‖lpConvRem a j z‖ ≤ 2 * B_lp := fun j z ↦ by
        have h1 : ‖∑ i ∈ Finset.range (j + 1), lpConvRem a i z‖ ≤ B_lp := by
          have h0 := (hBlp (j + 1)).2 0 (Nat.zero_le _) z
          simpa [norm_iteratedFDeriv_zero] using h0
        have h2 : ‖∑ i ∈ Finset.range j, lpConvRem a i z‖ ≤ B_lp := by
          have h0 := (hBlp j).2 0 (Nat.zero_le _) z
          simpa [norm_iteratedFDeriv_zero] using h0
        have heq : lpConvRem a j z =
            (∑ i ∈ Finset.range (j + 1), lpConvRem a i z) -
              (∑ i ∈ Finset.range j, lpConvRem a i z) := by
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        rw [heq]
        linarith [norm_sub_le (∑ i ∈ Finset.range (j + 1), lpConvRem a i z)
          (∑ i ∈ Finset.range j, lpConvRem a i z)]
      have hG_eq : ∀ j z, G_conv j z =
          (lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (f z : ℂ) + lpConvRem a j z := fun j z ↦ by
        have h := lpConvRem_eq_fourierConvSymbol_sub a j z
        dsimp only [G_conv, F_shell, f]
        linear_combination h
      have hG_meas : ∀ j, AEStronglyMeasurable (G_conv j) volume := fun j ↦ by
        have hfun : G_conv j = fun z ↦
            (lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (f z : ℂ) + lpConvRem a j z :=
          funext (hG_eq j)
        rw [hfun]
        exact ((((Complex.continuous_ofReal.comp
          ((contDiff_lpRoot n j).continuous.comp continuous_phaseSnd)).pow 2).mul
          (Complex.continuous_ofReal.comp hf_cd.continuous)).add
          (hlp_rem_cd j)).aestronglyMeasurable
      have hG_poly : ∀ j, ∃ C M,
          ∀ z, ‖G_conv j z‖ ≤ C * (1 + ‖z‖) ^ M := fun j ↦ by
        refine ⟨C_f + 2 * B_lp, M_f, fun z ↦ ?_⟩
        rw [hG_eq j z]
        have hroot_le : lpRoot n j (phaseSnd z) ^ 2 ≤ 1 := by
          have h1 := sum_lpRoot_sq_le_one n (j + 1) (phaseSnd z)
          have h2 : lpRoot n j (phaseSnd z) ^ 2 ≤
              ∑ i ∈ Finset.range (j + 1), lpRoot n i (phaseSnd z) ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ lpRoot n i (phaseSnd z) ^ 2)
              (fun i _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self j))
          linarith
        have h1 : ‖(lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (f z : ℂ)‖ ≤
            C_f * (1 + ‖z‖) ^ M_f := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          calc lpRoot n j (phaseSnd z) ^ 2 * ‖(f z : ℂ)‖
              ≤ 1 * (C_f * (1 + ‖z‖) ^ M_f) :=
                mul_le_mul hroot_le (hf_bd z) (norm_nonneg _) zero_le_one
            _ = C_f * (1 + ‖z‖) ^ M_f := one_mul _
        have h1z : (1 : ℝ) ≤ (1 + ‖z‖) ^ M_f := one_le_pow₀ (by linarith [norm_nonneg z])
        calc ‖(lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (f z : ℂ) + lpConvRem a j z‖
            ≤ ‖(lpRoot n j (phaseSnd z) ^ 2 : ℂ) * (f z : ℂ)‖ + ‖lpConvRem a j z‖ :=
              norm_add_le _ _
          _ ≤ C_f * (1 + ‖z‖) ^ M_f + (2 * B_lp) * (1 + ‖z‖) ^ M_f := by
              nlinarith [hlp_rem_bd j z]
          _ = (C_f + 2 * B_lp) * (1 + ‖z‖) ^ M_f := by ring
      -- Split `∑_{j<N} Q(G_conv j)` into main partial sum + `S⁰₀,₀` convolution remainder.
      have hsum_split : ∑ j ∈ Finset.range N, quadTau (1 / 2) (G_conv j) u u =
          quadTau (1 / 2) (fun z ↦
            ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
              (f z : ℂ)) u u +
          quadTau (1 / 2) (fun z ↦ ∑ j ∈ Finset.range N, lpConvRem a j z) u u := by
        rw [← quadTau_sum_symbol (1 / 2) (Finset.range N) G_conv
          (fun j _ ↦ hG_meas j) (fun j _ ↦ hG_poly j) u u]
        have hfun : (fun z ↦ ∑ j ∈ Finset.range N, G_conv j z) = fun z ↦
            ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) * (f z : ℂ) +
              ∑ j ∈ Finset.range N, lpConvRem a j z := funext fun z ↦ by
          simp_rw [hG_eq, Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum,
            Complex.ofReal_pow]
        rw [hfun]
        have hmain_meas : AEStronglyMeasurable (fun z ↦
            ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
              (f z : ℂ)) volume :=
          ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ ↦
            ((contDiff_lpRoot n j).continuous.comp continuous_phaseSnd).pow 2)).mul
            (Complex.continuous_ofReal.comp hf_cd.continuous)).aestronglyMeasurable
        have hmain_poly : ∀ z,
            ‖((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
              (f z : ℂ)‖ ≤ C_f * (1 + ‖z‖) ^ M_f := fun z ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
          exact (mul_le_mul (sum_lpRoot_sq_le_one n N (phaseSnd z)) (hf_bd z)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact quadTau_add_symbol (1 / 2) hmain_meas (hBlp N).1.continuous.aestronglyMeasurable
          hmain_poly (Cg := B_lp) (Mg := 0) (fun z ↦ by
            rw [pow_zero, mul_one]
            have h0 := (hBlp N).2 0 (Nat.zero_le _) z
            rwa [norm_iteratedFDeriv_zero] at h0) u u
      -- Lower-bound each shell `j < N` via `quadHalf_fourierMultiplier_eq`,
      -- `quadTau_schwartzDilate`, and `semiclassical_feffermanPhong`.
      have hshell_lb : ∀ j : ℕ,
          -(quadTau (1 / 2) (G_conv j) u u).re ≤
            C_sc * ‖(SchwartzMap.fourierMultiplierCLM ℂ
              (lpRootSchwartz n j : _ → ℂ) u).toLp 2
              (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
        intro j
        let u_j : 𝓢(CoordinateSpace n, ℂ) :=
          SchwartzMap.fourierMultiplierCLM ℂ (lpRootSchwartz n j : _ → ℂ) u
        let v_j : 𝓢(CoordinateSpace n, ℂ) := schwartzDilate (inv_pos.2 (lpScale_pos j)) u_j
        have hG_eq_dil : quadTau (1 / 2) (G_conv j) u u =
            quadTau (1 / 2) (fun z ↦ (lpRescaledSymbol a j z : ℂ)) v_j v_j := by
          dsimp only [G_conv]
          rw [← quadHalf_fourierMultiplier_eq (lpRootSchwartz n j) (hF_meas j) (hF_poly j) u u]
          change quadTau (1 / 2) (F_shell j) u_j u_j = _
          rw [← schwartzDilate_inv_self (lpScale_pos j) u_j,
            quadTau_schwartzDilate (1 / 2) (lpScale_pos j) (F_shell j) v_j v_j]
          congr 1; funext z
          dsimp only [F_shell, f]
          rw [lpRescaledSymbol_apply, phaseSnd_phaseDilate]
        have hnorm_v : ‖v_j.toLp 2 (volume : Measure (CoordinateSpace n))‖ =
            ‖u_j.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
          norm_toLp_schwartzDilate (inv_pos.2 (lpScale_pos j)) u_j
        rw [hG_eq_dil, ← hnorm_v]
        exact hSC (lpScale j) (lpScale_ge_one j) (lpRescaledSymbol a j)
          (contDiff_lpRescaledSymbol a j) (lpRescaledSymbol_nonneg a hnn j) (hMlp j) v_j
      -- Sum the shell bounds via `lp_plancherel_sum_le` and bound the remainder
      -- via `exists_bound_quadTau_S00`.
      have hsum_shells : -(∑ j ∈ Finset.range N, quadTau (1 / 2) (G_conv j) u u).re ≤
          C_sc * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
        rw [Complex.re_sum, ← Finset.sum_neg_distrib]
        calc ∑ j ∈ Finset.range N, -(quadTau (1 / 2) (G_conv j) u u).re
            ≤ ∑ j ∈ Finset.range N,
                C_sc * ‖(SchwartzMap.fourierMultiplierCLM ℂ
                  (lpRootSchwartz n j : _ → ℂ) u).toLp 2
                  (volume : Measure (CoordinateSpace n))‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hshell_lb j
          _ = C_sc * ∑ j ∈ Finset.range N,
                ‖(SchwartzMap.fourierMultiplierCLM ℂ (lpRootSchwartz n j : _ → ℂ) u).toLp 2
                  (volume : Measure (CoordinateSpace n))‖ ^ 2 := by rw [← Finset.mul_sum]
          _ ≤ C_sc * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (lp_plancherel_sum_le N u) hCsc0
      have hcast : (2 * n + 1 : WithTop ℕ∞) = ((2 * n + 1 : ℕ) : WithTop ℕ∞) := by
        push_cast; rfl
      have hrem_bd :
          ‖quadTau (1 / 2) (fun z ↦ ∑ j ∈ Finset.range N, lpConvRem a j z) u u‖ ≤
          C_cv * B_lp * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
        have hq := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ _ (hcast ▸ (hBlp N).1)
          B_lp hBlp0 (hBlp N).2 u u
        exact hq.trans_eq (by ring)
      have hrem_re := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hrem_bd)
      rw [hsum_split, Complex.add_re] at hsum_shells
      linarith
    have ht_lp : Tendsto (fun N : ℕ ↦
          -(quadTau (1 / 2)
            (fun z ↦ ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
              (f z : ℂ)) u u).re)
        atTop (𝓝 (-(quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re)) :=
      (continuous_neg.comp Complex.continuous_re).continuousAt.tendsto.comp
        (tendsto_quadHalf_lp_partial a ha u)
    exact le_of_tendsto ht_lp (.of_forall hpart_lb)
  -- Combine Kohn–Nirenberg identity, conversion error, and Weyl lower bound.
  have hquant : (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      (quadTau 1 (fun z ↦ (f z : ℂ)) u u).re := by
    rw [re_quadTau_one_eq_quantize a ha u]
    congr 2; funext z; exact (symbolRealPhase_ofReal_eq a hadj z).symm
  rw [hquant]
  have hkn := (neg_le_abs _).trans (hkn_diff u)
  dsimp only [C_total]
  linarith

end MainTheorem

end TauCeti.Symbol

end
