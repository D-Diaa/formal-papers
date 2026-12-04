module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliMax
public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliPerturb

/-!
# Gluing Proof of the Bharali–Stensønes Bivariate Bumping Theorem

Combines:
* `BharaliPoly` (`linearPullbackBivar`, `exists_equiv_single_zero`,
  `isBumpableHomogeneousPSH_comp_equiv`) to normalize `u (![1, 0]) > 0`;
* `BharaliDegree.exists_harmonic_slopes_sum_lt_k` to extract the finite slope set `α : Fin r → ℂ`
  with local leading homogeneous terms `h j` and `∑ j, p j < k`;
* `NoellPerturb.exists_strictly_psh_homogeneous_perturbation` in dimension `1` (producing
  1D bumps `g j` pulled back to `H j z = g j ((z₀ - α_j z₁)^a_j * z₁^b_j)`) and in dimension `2`
  when `r = 0`;
* `BharaliPerturb.exists_exterior_psh_perturbation` (producing the exterior bump `G_ext`
  strictly PSH outside `avoidCone α (r₁ / 2)` with universal two-sided gap);
* `BharaliMax.perspMax` (perspective smooth maximum gluing `F j` and `F_ext` inside each cone
  `C_j(r₂)` while preserving homogeneity, smoothness off harmonic lines, and Levi positivity).
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

namespace Complex

private lemma norm_coord1_pos_of_lt_cone {α_j : ℂ} {ρ : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (h : ‖z.ofLp 0 - α_j * z.ofLp 1‖ < ρ * ‖z.ofLp 1‖) : 0 < ‖z.ofLp 1‖ := by
  by_contra h0
  have hz1 : ‖z.ofLp 1‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
  rw [hz1, mul_zero] at h
  exact (not_lt.mpr (norm_nonneg _)) h

private lemma isOpen_offSlope_pair (α_j : ℂ) :
    IsOpen {w : EuclideanSpace ℂ (Fin 2) | w.ofLp 0 ≠ α_j * w.ofLp 1 ∧ w.ofLp 1 ≠ 0} :=
  (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous)).inter
    (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous continuous_const)

private lemma continuous_of_hom_contDiffOn {n k : ℕ} (hk : 1 ≤ k)
    {G : EuclideanSpace ℂ (Fin n) → ℝ} (hG_hom : IsRealHomogeneous n (2 * k : ℝ) G)
    (hG_cont : ContinuousOn G ({0}ᶜ)) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hS_sub : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ({0}ᶜ) := fun u hu h0 ↦ by
      subst h0; simp at hu
    obtain ⟨M, hM⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn
        (hG_cont.mono hS_sub)
    let C : ℝ := max M 0
    have hC_nn : 0 ≤ C := le_max_right _ _
    have hG0 : G 0 = 0 := hG_hom.map_zero (by positivity)
    have hbd : ∀ w : EuclideanSpace ℂ (Fin n), ‖G w‖ ≤ C * ‖w‖ ^ (2 * k) := by
      intro w
      by_cases hw : w = 0
      · subst hw
        rw [hG0, Real.norm_eq_abs, abs_zero, norm_zero, zero_pow (show 2 * k ≠ 0 by omega),
          mul_zero]
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : EuclideanSpace ℂ (Fin n) := ‖w‖⁻¹ • w
        have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
        have hweq : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        have hsc : G w = ‖w‖ ^ (2 * k) * G u := by
          conv_lhs => rw [hweq]
          rw [hG_hom ‖w‖ hpos.le u, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast]
        rw [hsc, norm_mul, Real.norm_of_nonneg (pow_nonneg hpos.le _)]
        have hu_bd : ‖G u‖ ≤ C := (hM u hu).trans (le_max_left _ _)
        nlinarith [pow_nonneg hpos.le (2 * k)]
    rw [ContinuousAt, hG0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have hlim : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦ C * ‖w‖ ^ (2 * k))
        (𝓝 0) (𝓝 (C * ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ (2 * k))) :=
      (continuous_const.mul (continuous_norm.pow (2 * k))).continuousAt
    simpa [norm_zero, zero_pow (show 2 * k ≠ 0 by omega)] using hlim
  · exact hG_cont.continuousAt (isOpen_compl_singleton.mem_nhds hz)

private lemma re_leviForm_convex_comb_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f g : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v : E)
    (hLf : 0 ≤ (TauCeti.leviForm f z v v).re) (hLg : 0 ≤ (TauCeti.leviForm g z v v).re) :
    0 ≤ (TauCeti.leviForm (fun w ↦ (1 - t) * f w + t * g w) z v v).re := by
  have heq : (fun w ↦ (1 - t) * f w + t * g w) = (1 - t) • f + t • g := rfl
  have hf_sc : ContDiffAt ℝ 2 ((1 - t) • f) z := hf.const_smul (1 - t)
  have hg_sc : ContDiffAt ℝ 2 (t • g) z := hg.const_smul t
  rw [heq, TauCeti.leviForm_add hf_sc hg_sc, LinearMap.add_apply, LinearMap.add_apply,
    Complex.add_re, TauCeti.leviForm_smul, TauCeti.leviForm_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg (by linarith) hLf) (mul_nonneg ht0 hLg)

private lemma leviForm_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) (v : E) :
    (TauCeti.leviForm f z v v).re = (TauCeti.leviForm g z v v).re := by
  have h2 : fderiv ℝ (fderiv ℝ f) z = fderiv ℝ (fderiv ℝ g) z := h.fderiv.fderiv_eq
  simp only [TauCeti.re_leviForm_apply, h2]

private lemma liftUnivar_perturbation {l : ℕ} (hl : 1 ≤ l) {h : ℂ → ℝ} {c : ℕ → ℂ}
    (hh_eq : ∀ ζ, h ζ = univarMixedEval (2 * l) c ζ)
    (hc_sym : ∀ m ∈ Finset.Ico 1 (2 * l), c (2 * l - m) = conj (c m))
    (hcl : 0 < (c l).re)
    (hh_sm : ContDiff ℝ ∞ h)
    (hh_hom : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h (t • ζ) = t ^ (2 * l) * h ζ)
    (hh_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h ζ : EReal)) univ) :
    ∃ (g : EuclideanSpace ℂ (Fin 1) → ℝ) (η M : ℝ),
      0 < η ∧ η ≤ M ∧ ContDiff ℝ 2 g ∧ ContDiffOn ℝ ∞ g ({0}ᶜ) ∧
      IsRealHomogeneous 1 (2 * l : ℝ) g ∧
      (∀ w v, 0 ≤ (TauCeti.leviForm g w v v).re) ∧
      (∀ w, η * ‖w‖ ^ (2 * l) ≤ h (w.ofLp 0) - g w ∧
        h (w.ofLp 0) - g w ≤ M * ‖w‖ ^ (2 * l)) := by
  let h1 : EuclideanSpace ℂ (Fin 1) → ℝ := fun w ↦ h (w.ofLp 0)
  have hproj_c : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff
  have hh1_sm : ContDiff ℝ ∞ h1 := hh_sm.comp hproj_c
  have hh1_hom : IsRealHomogeneous 1 (2 * l : ℝ) h1 := by
    intro t ht w
    dsimp only [h1]
    have hsm : (t • w).ofLp 0 = t • w.ofLp 0 := by
      simp only [PiLp.smul_apply, Complex.real_smul]
    rw [hsm, hh_hom t ht (w.ofLp 0), show (2 * l : ℝ) = ((2 * l : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  have hh1_psh : IsPlurisubharmonicOn (fun w ↦ (h1 w : EReal)) univ :=
    (hh_psh.comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1))).mono
      (subset_univ _)
  have hh1_nh : ∀ v, ¬ IsHarmonicOnComplexLine 1 h1 v := by
    intro v
    have heq : h1 = fun z : EuclideanSpace ℂ (Fin 1) ↦ univarMixedEval (2 * l) c (z.ofLp 0) :=
      funext fun z ↦ hh_eq (z.ofLp 0)
    rw [heq]
    exact univarMixedEval_no_harmonic_line hl hc_sym hcl v
  obtain ⟨g, η, c_g, hη, hc_g, hg_c2, hg_inf, hg_hom, _, hg_gap, hg_levi, _⟩ :=
    exists_strictly_psh_homogeneous_perturbation (m := 0) hl hh1_psh hh1_sm hh1_hom hh1_nh
  have hdiff_cont : Continuous (fun w ↦ h1 w - g w) := hh1_sm.continuous.sub hg_c2.continuous
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 1)) 1).exists_bound_of_continuousOn
    hdiff_cont.continuousOn
  let M : ℝ := max B η
  have hη_le_M : η ≤ M := le_max_right _ _
  have hbd : ∀ w, η * ‖w‖ ^ (2 * l) ≤ h (w.ofLp 0) - g w ∧
      h (w.ofLp 0) - g w ≤ M * ‖w‖ ^ (2 * l) := by
    intro w
    refine ⟨by linarith [hg_gap w], ?_⟩
    by_cases hw : w = 0
    · subst hw
      have h10 : h1 0 = 0 := hh1_hom.map_zero (by positivity)
      have hg0 : g 0 = 0 := hg_hom.map_zero (by positivity)
      change h1 0 - g 0 ≤ M * ‖(0 : EuclideanSpace ℂ (Fin 1))‖ ^ (2 * l)
      rw [h10, hg0, sub_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : EuclideanSpace ℂ (Fin 1) := ‖w‖⁻¹ • w
      have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hweq : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hsc : ∀ (f : EuclideanSpace ℂ (Fin 1) → ℝ),
          IsRealHomogeneous 1 (2 * l : ℝ) f → f w = ‖w‖ ^ (2 * l) * f u := by
        intro f hf
        conv_lhs => rw [hweq]
        rw [hf ‖w‖ hpos.le u, show (2 * l : ℝ) = ((2 * l : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
      change h1 w - g w ≤ M * ‖w‖ ^ (2 * l)
      rw [hsc h1 hh1_hom, hsc g hg_hom, ← mul_sub]
      have hu_bd : h1 u - g u ≤ M :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB u hu)).trans (le_max_left _ _)
      nlinarith [pow_nonneg hpos.le (2 * l)]
  refine ⟨g, η, M, hη, hη_le_M, hg_c2, hg_inf, hg_hom, fun w v ↦ ?_, hbd⟩
  exact le_trans (by positivity) (hg_levi w v)

private lemma pullback_univar_props {k p l a b : ℕ} (hpk : 2 * p < 2 * k)
    (hp_eq : 2 * p = 2 * l * a) (hkp_eq : 2 * k - 2 * p = 2 * l * b) (α_j : ℂ)
    {g : EuclideanSpace ℂ (Fin 1) → ℝ} (hg_c2 : ContDiff ℝ 2 g) (hg_inf : ContDiffOn ℝ ∞ g ({0}ᶜ))
    (hg_hom : IsRealHomogeneous 1 (2 * l : ℝ) g)
    (hg_levi : ∀ w v, 0 ≤ (TauCeti.leviForm g w v v).re) :
    let Φ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 1) :=
      fun z ↦ ((z.ofLp 0 - α_j * z.ofLp 1) ^ a * z.ofLp 1 ^ b) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
    let H : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ g (Φ z)
    (∀ z, (Φ z).ofLp 0 = (z.ofLp 0 - α_j * z.ofLp 1) ^ a * z.ofLp 1 ^ b) ∧
    (∀ z, ‖Φ z‖ ^ (2 * l) =
      ‖z.ofLp 0 - α_j * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)) ∧
    ContDiff ℝ 2 H ∧
    ContDiffOn ℝ ∞ H {z | z.ofLp 0 ≠ α_j * z.ofLp 1 ∧ z.ofLp 1 ≠ 0} ∧
    IsRealHomogeneous 2 (2 * k : ℝ) H ∧
    (∀ z v, 0 ≤ (TauCeti.leviForm H z v v).re) := by
  intro Φ H
  have hcoord : ∀ z, (Φ z).ofLp 0 = (z.ofLp 0 - α_j * z.ofLp 1) ^ a * z.ofLp 1 ^ b := fun z ↦ by
    simp [Φ]
  have hnorm_Φ : ∀ z, ‖Φ z‖ = ‖(z.ofLp 0 - α_j * z.ofLp 1) ^ a * z.ofLp 1 ^ b‖ := fun z ↦ by
    simp [Φ, norm_smul]
  have hpow_Φ : ∀ z, ‖Φ z‖ ^ (2 * l) =
      ‖z.ofLp 0 - α_j * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := fun z ↦ by
    rw [hnorm_Φ z, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm a (2 * l), mul_comm b (2 * l), ← hp_eq, ← hkp_eq]
  have hΦ_C : ContDiff ℂ ∞ Φ := by
    have h0 : ContDiff ℂ ∞ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℂ ∞ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).contDiff
    exact (((h0.sub (contDiff_const.mul h1)).pow a).mul (h1.pow b)).smul contDiff_const
  have hΦ_R : ContDiff ℝ ∞ Φ := hΦ_C.restrict_scalars ℝ
  have hH_c2 : ContDiff ℝ 2 H := hg_c2.comp (hΦ_R.of_le (by simp))
  have hH_inf : ContDiffOn ℝ ∞ H {z | z.ofLp 0 ≠ α_j * z.ofLp 1 ∧ z.ofLp 1 ≠ 0} := by
    refine hg_inf.comp hΦ_R.contDiffOn fun z hz ↦ ?_
    change Φ z ≠ 0
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x.ofLp 0) h0
    simp only [hcoord z, PiLp.zero_apply, mul_eq_zero, pow_eq_zero_iff'] at h0'
    rcases h0' with ⟨hsub, _⟩ | ⟨hz1, _⟩
    · exact hz.1 (sub_eq_zero.mp hsub)
    · exact hz.2 hz1
  have hab : 2 * l * (a + b) = 2 * k := by rw [mul_add, ← hp_eq, ← hkp_eq]; omega
  have hH_hom : IsRealHomogeneous 2 (2 * k : ℝ) H := by
    intro t ht z
    have hΦ_sm : Φ (t • z) = (t ^ (a + b) : ℝ) • Φ z := by
      ext i; fin_cases i
      change (Φ (t • z)).ofLp 0 = ((t ^ (a + b) : ℝ) • Φ z).ofLp 0
      simp only [PiLp.smul_apply, Complex.real_smul, hcoord]
      have hsub : (t : ℂ) * z.ofLp 0 - α_j * ((t : ℂ) * z.ofLp 1) =
          (t : ℂ) * (z.ofLp 0 - α_j * z.ofLp 1) := by ring
      rw [hsub, mul_pow, mul_pow, Complex.ofReal_pow, pow_add]
      ring
    dsimp only [H]
    rw [hΦ_sm, hg_hom (t ^ (a + b)) (pow_nonneg ht _) (Φ z),
      show (2 * l : ℝ) = ((2 * l : ℕ) : ℝ) by push_cast; rfl,
      show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, mul_comm (a + b) (2 * l), hab]
  have hH_levi : ∀ z v, 0 ≤ (TauCeti.leviForm H z v v).re := fun z v ↦ by
    change 0 ≤ (TauCeti.leviForm (g ∘ Φ) z v v).re
    rw [TauCeti.leviForm_comp_apply hg_c2.contDiffAt (hΦ_C.of_le (by simp)).contDiffAt]
    exact hg_levi (Φ z) (fderiv ℂ Φ z v)
  exact ⟨hcoord, hpow_Φ, hH_c2, hH_inf, hH_hom, hH_levi⟩

/-- Core perspective-max gluing step taking opaque radii `r₁, r₂`, exterior bump `G_ext`,
and mixing weights `lam, θ, Δ, η_sm` so that kernel reduction stays completely flat. -/
private lemma glue_bumping_core {k r : ℕ} (hk : 1 ≤ k)
    (huniv : (Finset.univ : Finset (Fin r)).Nonempty)
    {P : EuclideanSpace ℂ (Fin 2) → ℝ} (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P)
    (hP_levi : ∀ z v, 0 ≤ (TauCeti.leviForm P z v v).re)
    {α : Fin r → ℂ} {p : Fin r → ℕ} {η C_P : Fin r → ℝ}
    (hη_pos : ∀ j, 0 < η j) (hCP_nn : ∀ j, 0 ≤ C_P j)
    {H : Fin r → EuclideanSpace ℂ (Fin 2) → ℝ}
    (hH_c2 : ∀ j, ContDiff ℝ 2 (H j))
    (hH_inf : ∀ j, ContDiffOn ℝ ∞ (H j) {z | z.ofLp 0 ≠ α j * z.ofLp 1 ∧ z.ofLp 1 ≠ 0})
    (hH_hom : ∀ j, IsRealHomogeneous 2 (2 * k : ℝ) (H j))
    (hH_levi : ∀ j z v, 0 ≤ (TauCeti.leviForm (H j) z v v).re)
    (hP_cone_bd : ∀ j (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
      |P z| ≤ C_P j * (‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
        ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)))
    {r₂ r₁ m_out : ℝ} (hr₂_pos : 0 < r₂) (hr₂_le_1 : r₂ ≤ 1)
    (hr₁_pos : 0 < r₁) (hr₁_lt_half : r₁ < r₂ / 2)
    (hcone_disj : ∀ (i j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α i * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ →
      ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ → i = j)
    (hPH_lo : ∀ j (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₂ * ‖z.ofLp 1‖ →
      (η j / 2) * (‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
        ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)) ≤ P z - H j z)
    (hPH_ann : ∀ j (z : EuclideanSpace ℂ (Fin 2)),
      (r₂ / 2) * ‖z.ofLp 1‖ ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖ →
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₂ * ‖z.ofLp 1‖ →
      m_out * ‖z‖ ^ (2 * k) ≤ P z - H j z)
    (hPH_in : ∀ j (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₁ * ‖z.ofLp 1‖ →
      P z - H j z ≤ (m_out / 100) * ‖z‖ ^ (2 * k))
    {G_ext : EuclideanSpace ℂ (Fin 2) → ℝ} {A_ext c_ext : ℝ}
    (hc_ext : 0 < c_ext) (hGext_inf : ContDiffOn ℝ ∞ G_ext ({0}ᶜ))
    (hGext_hom : IsRealHomogeneous 2 (2 * k : ℝ) G_ext)
    (hGext_bd : ∀ z, A_ext * ‖z‖ ^ (2 * k) ≤ P z - G_ext z ∧
      P z - G_ext z ≤ (20 / 3 : ℝ) * A_ext * ‖z‖ ^ (2 * k))
    (hGext_levi : ∀ z, z ≠ 0 → z ∉ avoidCone α (r₁ / 2) → ∀ v,
      c_ext * ‖z‖ ^ (2 * k - 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G_ext z v v).re)
    {lam θ Δ η_sm : ℝ} (hlam_pos : 0 < lam) (hlam_le_1 : lam ≤ 1)
    (hθ_pos : 0 < θ) (hθ_le_1 : θ ≤ 1) (hΔ_pos : 0 < Δ)
    (hΔ_θ : Δ = θ * A_ext) (hΔ_eq : Δ = lam * m_out / 20) (hηsm_eq : η_sm = Δ / 5) :
    ∃ (G : EuclideanSpace ℂ (Fin 2) → ℝ) (ε : ℝ), 0 < ε ∧ Continuous G ∧
      ContDiffOn ℝ ∞ G (offLines α) ∧ IsRealHomogeneous 2 (2 * k : ℝ) G ∧
      IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
      (∀ z, G z ≤ P z - ε * |P z|) ∧ (∀ z ∈ offLines α, G z < P z - ε * |P z|) := by
  classical
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hηsm_pos : 0 < η_sm := by linarith
  let W : Fin r → EuclideanSpace ℂ (Fin 2) → ℝ :=
    fun j z ↦ ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)
  have hW_nn : ∀ j z, 0 ≤ W j z := fun j z ↦ by positivity
  let s : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ (2 * k)
  have hs_sm : ContDiff ℝ ∞ s := by
    have heq : s = (fun t : ℝ ↦ t ^ k) ∘ (fun w : EuclideanSpace ℂ (Fin 2) ↦ ‖w‖ ^ 2) := by
      ext w; simp [s, ← pow_mul]
    rw [heq]
    exact (contDiff_id.pow k).comp (contDiff_norm_sq_euclidean 2)
  have hs_hom : IsRealHomogeneous 2 (2 * k : ℝ) s := by
    simpa [s, Nat.cast_mul, Nat.cast_ofNat] using isRealHomogeneous_norm_pow 2 (2 * k)
  have hs_levi : ∀ z v, 0 ≤ (TauCeti.leviForm s z v v).re := fun z v ↦ by
    have hbn := (re_leviForm_norm_even_pow_bounds
      ((contDiff_norm_sq_euclidean 2).of_le (by simp)) hk z v).1
    exact le_trans (by positivity) hbn
  let F_ext : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ (1 - θ) * P z + θ * G_ext z
  let F : Fin r → EuclideanSpace ℂ (Fin 2) → ℝ := fun j z ↦ (1 - lam) * P z + lam * H j z
  have hFext_gap : ∀ z, Δ * s z ≤ P z - F_ext z ∧ P z - F_ext z ≤ (20 / 3 : ℝ) * Δ * s z :=
    fun z ↦ by
      have hdiff : P z - F_ext z = θ * (P z - G_ext z) := by dsimp only [F_ext]; ring
      rw [hdiff, hΔ_θ]
      obtain ⟨h1, h2⟩ := hGext_bd z
      dsimp only [s]
      constructor <;> nlinarith
  have hFext_inf : ContDiffOn ℝ ∞ F_ext ({0}ᶜ) :=
    (contDiffOn_const.mul hP_sm.contDiffOn).add (contDiffOn_const.mul hGext_inf)
  have hFext_hom : IsRealHomogeneous 2 (2 * k : ℝ) F_ext :=
    (hP_hom.const_mul (1 - θ)).add (hGext_hom.const_mul θ)
  have hF_c2 : ∀ j, ContDiff ℝ 2 (F j) := fun j ↦
    (contDiff_const.mul hP_c2).add (contDiff_const.mul (hH_c2 j))
  have hF_inf : ∀ j, ContDiffOn ℝ ∞ (F j) {z | z.ofLp 0 ≠ α j * z.ofLp 1 ∧ z.ofLp 1 ≠ 0} :=
    fun j ↦ (contDiffOn_const.mul hP_sm.contDiffOn).add (contDiffOn_const.mul (hH_inf j))
  have hF_hom : ∀ j, IsRealHomogeneous 2 (2 * k : ℝ) (F j) := fun j ↦
    (hP_hom.const_mul (1 - lam)).add ((hH_hom j).const_mul lam)
  have hF_levi : ∀ j z v, 0 ≤ (TauCeti.leviForm (F j) z v v).re := fun j z v ↦
    re_leviForm_convex_comb_nonneg hlam_pos.le hlam_le_1 hP_c2.contDiffAt
      (hH_c2 j).contDiffAt v (hP_levi z v) (hH_levi j z v)
  have hFext_levi : ∀ z, z ≠ 0 → z ∉ avoidCone α (r₁ / 2) → ∀ v,
      0 ≤ (TauCeti.leviForm F_ext z v v).re := fun z hz hnot v ↦
    re_leviForm_convex_comb_nonneg hθ_pos.le hθ_le_1 hP_c2.contDiffAt
      ((hGext_inf.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).of_le (by simp)) v
      (hP_levi z v) (le_trans (by positivity) (hGext_levi z hz hnot v))
  let G : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦
    if hz : ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ then
      perspMax η_sm (F (Classical.choose hz)) F_ext s z
    else F_ext z
  have hG_cone : ∀ (j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ →
      G z = perspMax η_sm (F j) F_ext s z := by
    intro j z hz
    dsimp only [G]
    split_ifs with h
    · have hch : Classical.choose h = j := hcone_disj _ _ z (Classical.choose_spec h) hz
      rw [hch]
    · exact absurd ⟨j, hz⟩ h
  have hG_none : ∀ z : EuclideanSpace ℂ (Fin 2),
      (¬ ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖) → G z = F_ext z := by
    intro z hno
    dsimp only [G]
    split_ifs with h
    · exact absurd h hno
    · rfl
  have hG_in : ∀ (j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₁ * ‖z.ofLp 1‖ → G z = F j z := by
    intro j z hz
    have hz1_pos : 0 < ‖z.ofLp 1‖ := norm_coord1_pos_of_lt_cone hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz1_pos
    have hz_r2 : ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ := hz.trans (by nlinarith)
    rw [hG_cone j z hz_r2]
    have hs_pos : 0 < s z := pow_pos (norm_pos_iff.mpr hz_ne) (2 * k)
    have hσ_pos : 0 < η_sm * s z := mul_pos hηsm_pos hs_pos
    apply perspMax_eq_left hσ_pos
    have hdiff_j : P z - F j z = lam * (P z - H j z) := by dsimp only [F]; ring
    have hFj_le : P z - F j z ≤ (Δ / 5) * s z := by
      rw [hdiff_j]
      calc lam * (P z - H j z) ≤ lam * ((m_out / 100) * s z) :=
            mul_le_mul_of_nonneg_left (hPH_in j z hz.le) hlam_pos.le
        _ = (Δ / 5) * s z := by rw [hΔ_eq]; ring
    have hFe_ge : Δ * s z ≤ P z - F_ext z := (hFext_gap z).1
    have hΔs : 0 < Δ * s z := mul_pos hΔ_pos hs_pos
    rw [hηsm_eq]; linarith
  have hG_out : ∀ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 →
      (∀ j : Fin r, (r₂ / 2) * ‖z.ofLp 1‖ ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖) →
      G z = F_ext z := by
    intro z hz hfar
    by_cases hex : ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖
    · obtain ⟨j, hj⟩ := hex
      rw [hG_cone j z hj]
      have hs_pos : 0 < s z := pow_pos (norm_pos_iff.mpr hz) (2 * k)
      have hσ_pos : 0 < η_sm * s z := mul_pos hηsm_pos hs_pos
      apply perspMax_eq_right hσ_pos
      have hdiff_j : P z - F j z = lam * (P z - H j z) := by dsimp only [F]; ring
      have hFj_ge : 20 * Δ * s z ≤ P z - F j z := by
        rw [hdiff_j]
        calc 20 * Δ * s z = lam * (m_out * s z) := by rw [hΔ_eq]; ring
          _ ≤ lam * (P z - H j z) :=
              mul_le_mul_of_nonneg_left (hPH_ann j z (hfar j) hj.le) hlam_pos.le
      have hFe_le : P z - F_ext z ≤ (20 / 3 : ℝ) * Δ * s z := (hFext_gap z).2
      have hΔs : 0 < Δ * s z := mul_pos hΔ_pos hs_pos
      rw [hηsm_eq]; linarith
    · exact hG_none z hex
  have hG_hom : IsRealHomogeneous 2 (2 * k : ℝ) G := by
    intro t ht z
    by_cases ht0 : t = 0
    · subst ht0
      have hF0 : F_ext 0 = 0 := hFext_hom.map_zero (by positivity)
      have hG0 : G 0 = 0 := by
        rw [hG_none 0 (by simp), hF0]
      rw [zero_smul, hG0, Real.zero_rpow (by positivity), zero_mul]
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hsm_iff : ∀ j, ‖(t • z).ofLp 0 - α j * (t • z).ofLp 1‖ < r₂ * ‖(t • z).ofLp 1‖ ↔
        ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ := fun j ↦ by
      have h1 : (t • z).ofLp 0 - α j * (t • z).ofLp 1 =
          (t : ℂ) * (z.ofLp 0 - α j * z.ofLp 1) := by
        simp only [PiLp.smul_apply, Complex.real_smul]; ring
      have h2 : (t • z).ofLp 1 = (t : ℂ) * z.ofLp 1 := by
        simp only [PiLp.smul_apply, Complex.real_smul]
      rw [h1, h2, norm_mul, norm_mul, Complex.norm_of_nonneg ht, mul_left_comm]
      exact mul_lt_mul_iff_right₀ ht_pos
    by_cases hex : ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖
    · obtain ⟨j, hj⟩ := hex
      rw [hG_cone j z hj, hG_cone j (t • z) ((hsm_iff j).mpr hj)]
      have htp : 0 < t ^ (2 * k : ℝ) := Real.rpow_pos_of_pos ht_pos _
      exact perspMax_scale htp (hF_hom j t ht z) (hFext_hom t ht z) (hs_hom t ht z)
    · have hex' : ¬ ∃ j : Fin r,
          ‖(t • z).ofLp 0 - α j * (t • z).ofLp 1‖ < r₂ * ‖(t • z).ofLp 1‖ :=
        fun ⟨j, hj⟩ ↦ hex ⟨j, (hsm_iff j).mp hj⟩
      rw [hG_none (t • z) hex', hG_none z hex]
      exact hFext_hom t ht z
  let U_in : Fin r → Set (EuclideanSpace ℂ (Fin 2)) :=
    fun j ↦ {z | ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₁ * ‖z.ofLp 1‖}
  let U_mid : Fin r → Set (EuclideanSpace ℂ (Fin 2)) :=
    fun j ↦ {z | (r₁ / 2) * ‖z.ofLp 1‖ < ‖z.ofLp 0 - α j * z.ofLp 1‖ ∧
      ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖}
  let U_ext : Set (EuclideanSpace ℂ (Fin 2)) :=
    {z | z ≠ 0 ∧ ∀ j : Fin r, (r₂ / 2) * ‖z.ofLp 1‖ < ‖z.ofLp 0 - α j * z.ofLp 1‖}
  have hcoord_cont : ∀ j : Fin r,
      Continuous (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 0 - α j * z.ofLp 1‖) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.sub
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous)).norm
  have h1_cont : Continuous (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 1‖) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm
  have hUin_open : ∀ j, IsOpen (U_in j) := fun j ↦
    isOpen_lt (hcoord_cont j) (continuous_const.mul h1_cont)
  have hUmid_open : ∀ j, IsOpen (U_mid j) := fun j ↦
    (isOpen_lt (continuous_const.mul h1_cont) (hcoord_cont j)).inter
      (isOpen_lt (hcoord_cont j) (continuous_const.mul h1_cont))
  have hUext_open : IsOpen U_ext := by
    have heq : U_ext = ({(0 : EuclideanSpace ℂ (Fin 2))}ᶜ) ∩
        ⋂ j : Fin r, {z : EuclideanSpace ℂ (Fin 2) |
          (r₂ / 2) * ‖z.ofLp 1‖ < ‖z.ofLp 0 - α j * z.ofLp 1‖} := by
      ext z; simp [U_ext]
    rw [heq]
    exact isOpen_compl_singleton.inter (isOpen_iInter_of_finite fun j ↦
      isOpen_lt (continuous_const.mul h1_cont) (hcoord_cont j))
  have hcover : ∀ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 →
      z ∈ U_ext ∨ (∃ j : Fin r, z ∈ U_in j) ∨ (∃ j : Fin r, z ∈ U_mid j) := by
    intro z hz
    by_cases hE : ∀ j : Fin r, (r₂ / 2) * ‖z.ofLp 1‖ < ‖z.ofLp 0 - α j * z.ofLp 1‖
    · exact Or.inl ⟨hz, hE⟩
    · push Not at hE
      obtain ⟨j, hj⟩ := hE
      have hz1_pos : 0 < ‖z.ofLp 1‖ := by
        by_contra h0
        have hz1 : z.ofLp 1 = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
        rw [hz1, mul_zero, sub_zero, norm_zero, mul_zero] at hj
        have hz0 : z.ofLp 0 = 0 := norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
        apply hz; ext i; fin_cases i
        · exact hz0
        · exact hz1
      have hj_r2 : ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ :=
        hj.trans_lt (by nlinarith)
      by_cases hlt : ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₁ * ‖z.ofLp 1‖
      · exact Or.inr (Or.inl ⟨j, hlt⟩)
      · exact Or.inr (Or.inr ⟨j, by linarith [not_lt.mp hlt, mul_pos (half_pos hr₁_pos) hz1_pos],
          hj_r2⟩)
  have hG_local : ∀ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 →
      ContDiffAt ℝ 2 G z ∧
      (z ∈ offLines α → ContDiffAt ℝ ∞ G z) ∧
      (∀ v, 0 ≤ (TauCeti.leviForm G z v v).re) := by
    intro z hz
    rcases hcover z hz with hE | ⟨j, hI⟩ | ⟨j, hM⟩
    · have hev : G =ᶠ[𝓝 z] F_ext :=
        Filter.eventually_of_mem (hUext_open.mem_nhds hE) fun w hw ↦
          hG_out w hw.1 fun j ↦ (hw.2 j).le
      have hFe_at : ContDiffAt ℝ ∞ F_ext z :=
        hFext_inf.contDiffAt (isOpen_compl_singleton.mem_nhds hz)
      have hnot : z ∉ avoidCone α (r₁ / 2) := by
        rw [mem_avoidCone_iff]; push Not
        intro j; have := hE.2 j; nlinarith [norm_nonneg (z.ofLp 1)]
      refine ⟨(hFe_at.of_le (by simp)).congr_of_eventuallyEq hev,
        fun _ ↦ hFe_at.congr_of_eventuallyEq hev, fun v ↦ ?_⟩
      rw [leviForm_eq_of_eventuallyEq hev v]
      exact hFext_levi z hz hnot v
    · have hev : G =ᶠ[𝓝 z] F j :=
        Filter.eventually_of_mem ((hUin_open j).mem_nhds hI) fun w hw ↦ hG_in j w hw
      have hI' : ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₁ * ‖z.ofLp 1‖ := hI
      refine ⟨(hF_c2 j).contDiffAt.congr_of_eventuallyEq hev, fun hoff ↦ ?_, fun v ↦ ?_⟩
      · have hz1_ne : z.ofLp 1 ≠ 0 := norm_ne_zero_iff.mp (norm_coord1_pos_of_lt_cone hI').ne'
        have hz0_ne : z.ofLp 0 ≠ α j * z.ofLp 1 := ((mem_offLines_iff α).mp hoff).2 j
        exact ((hF_inf j).contDiffAt
          ((isOpen_offSlope_pair (α j)).mem_nhds ⟨hz0_ne, hz1_ne⟩)).congr_of_eventuallyEq hev
      · rw [leviForm_eq_of_eventuallyEq hev v]
        exact hF_levi j z v
    · have hev : G =ᶠ[𝓝 z] perspMax η_sm (F j) F_ext s :=
        Filter.eventually_of_mem ((hUmid_open j).mem_nhds hM) fun w hw ↦ hG_cone j w hw.2
      have hM1 : (r₁ / 2) * ‖z.ofLp 1‖ < ‖z.ofLp 0 - α j * z.ofLp 1‖ := hM.1
      have hM2 : ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ := hM.2
      have hz1_pos : 0 < ‖z.ofLp 1‖ := norm_coord1_pos_of_lt_cone hM2
      have hz1_ne : z.ofLp 1 ≠ 0 := norm_ne_zero_iff.mp hz1_pos.ne'
      have hz0_ne : z.ofLp 0 ≠ α j * z.ofLp 1 := by
        intro heq; rw [heq, sub_self, norm_zero] at hM1
        exact (not_lt.mpr (mul_nonneg (by positivity) hz1_pos.le)) hM1
      have hFj_inf_at : ContDiffAt ℝ ∞ (F j) z :=
        (hF_inf j).contDiffAt ((isOpen_offSlope_pair (α j)).mem_nhds ⟨hz0_ne, hz1_ne⟩)
      have hFe_inf_at : ContDiffAt ℝ ∞ F_ext z :=
        hFext_inf.contDiffAt (isOpen_compl_singleton.mem_nhds hz)
      have hs_pos : 0 < s z := pow_pos (norm_pos_iff.mpr hz) (2 * k)
      have hσ_ne : η_sm * s z ≠ 0 := (mul_pos hηsm_pos hs_pos).ne'
      have hpm_inf : ContDiffAt ℝ ∞ (perspMax η_sm (F j) F_ext s) z :=
        contDiffAt_perspMax le_rfl hFj_inf_at hFe_inf_at hs_sm.contDiffAt hσ_ne
      have hnot : z ∉ avoidCone α (r₁ / 2) := by
        rw [mem_avoidCone_iff]; push Not
        intro i
        by_cases hij : i = j
        · subst hij; exact hM1.le
        · have hnot_r2 : r₂ * ‖z.ofLp 1‖ ≤ ‖z.ofLp 0 - α i * z.ofLp 1‖ :=
            not_lt.mp fun hi ↦ hij (hcone_disj i j z hi hM2)
          nlinarith [hz1_pos]
      refine ⟨(hpm_inf.of_le (by simp)).congr_of_eventuallyEq hev,
        fun _ ↦ hpm_inf.congr_of_eventuallyEq hev, fun v ↦ ?_⟩
      rw [leviForm_eq_of_eventuallyEq hev v]
      exact re_leviForm_perspMax_nonneg (hF_c2 j).contDiffAt (hFe_inf_at.of_le (by simp))
        (hs_sm.of_le (by simp)).contDiffAt hηsm_pos hs_pos v
        (hF_levi j z v) (hFext_levi z hz hnot v) (hs_levi z v)
  have hG_c2_punct : ContDiffOn ℝ 2 G ({0}ᶜ) := fun z hz ↦ (hG_local z hz).1.contDiffWithinAt
  have hG_inf_off : ContDiffOn ℝ ∞ G (offLines α) := fun z hz ↦
    ((hG_local z ((mem_offLines_iff α).mp hz).1).2.1 hz).contDiffWithinAt
  have hG_cont : Continuous G := continuous_of_hom_contDiffOn hk hG_hom hG_c2_punct.continuousOn
  have hG_psh_punct : IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) ({0}ᶜ) :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_compl_singleton hG_c2_punct).2
      fun z hz v ↦ (hG_local z hz).2.2 v
  have hG_psh : IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ := by
    have hdiff_eq : (univ : Set (EuclideanSpace ℂ (Fin 2))) \ {0} = {0}ᶜ := by ext z; simp
    refine isPlurisubharmonicOn_of_sdiff_singleton (z₀ := 0) hG_cont.continuousOn ?_
    rw [hdiff_eq]
    exact hG_psh_punct
  obtain ⟨M_P, _, hMP_nn, _, hMP, _⟩ := bounds_of_contDiff_two_hom hk hP_c2 hP_hom
  let ε_cone : ℝ := Finset.univ.inf' huniv (fun j ↦ lam * (η j / 2) / (2 * (C_P j + 1)))
  have hεc_pos : 0 < ε_cone := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact div_pos (mul_pos hlam_pos (half_pos (hη_pos j))) (by linarith [hCP_nn j])
  let ε_ext : ℝ := (7 / 10 : ℝ) * Δ / (2 * (M_P + 1))
  have hεe_pos : 0 < ε_ext := div_pos (by positivity) (by linarith)
  let ε : ℝ := min ε_cone ε_ext
  have hε_pos : 0 < ε := lt_min hεc_pos hεe_pos
  have hεP_ext : ∀ z, ε * |P z| ≤ ((7 / 10 : ℝ) * Δ / 2) * s z := fun z ↦ by
    have h1 : ε ≤ ε_ext := min_le_right _ _
    have hfrac : ε_ext * M_P ≤ (7 / 10 : ℝ) * Δ / 2 := by
      dsimp only [ε_ext]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (M_P + 1))]
      nlinarith
    calc ε * |P z| ≤ ε_ext * (M_P * s z) := mul_le_mul h1 (hMP z) (abs_nonneg _) hεe_pos.le
      _ = (ε_ext * M_P) * s z := by ring
      _ ≤ ((7 / 10 : ℝ) * Δ / 2) * s z := mul_le_mul_of_nonneg_right hfrac (by positivity)
  have hgap_all : ∀ z,
      G z ≤ P z - ε * |P z| ∧ (z ∈ offLines α → G z < P z - ε * |P z|) := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hP0 : P 0 = 0 := hP_hom.map_zero (by positivity)
      have hG0 : G 0 = 0 := hG_hom.map_zero (by positivity)
      refine ⟨by rw [hP0, hG0, abs_zero, mul_zero, sub_zero], fun h ↦ ?_⟩
      exact (((mem_offLines_iff α).mp h).1 rfl).elim
    have hs_pos : 0 < s z := pow_pos (norm_pos_iff.mpr hz0) (2 * k)
    have hσ_pos : 0 < η_sm * s z := mul_pos hηsm_pos hs_pos
    by_cases hex : ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖
    · obtain ⟨j, hj⟩ := hex
      rw [hG_cone j z hj]
      by_cases hleft : η_sm * s z ≤ F j z - F_ext z
      · rw [perspMax_eq_left hσ_pos hleft]
        have hle1 : ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ :=
          hj.le.trans (by nlinarith [norm_nonneg (z.ofLp 1)])
        have hP_bd : |P z| ≤ C_P j * W j z := hP_cone_bd j z hle1
        have hPFj : lam * (η j / 2) * W j z ≤ P z - F j z := by
          have hdiff : P z - F j z = lam * (P z - H j z) := by dsimp only [F]; ring
          rw [hdiff, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hPH_lo j z hj.le) hlam_pos.le
        have hε_le : ε ≤ lam * (η j / 2) / (2 * (C_P j + 1)) :=
          (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
        have hεCP : ε * C_P j ≤ lam * (η j / 2) / 2 := by
          calc ε * C_P j ≤ (lam * (η j / 2) / (2 * (C_P j + 1))) * C_P j :=
                mul_le_mul_of_nonneg_right hε_le (hCP_nn j)
            _ ≤ lam * (η j / 2) / 2 := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hCP_nn j] :
                  (0 : ℝ) < 2 * (C_P j + 1))]
                nlinarith [mul_pos hlam_pos (half_pos (hη_pos j))]
        have hεP_W : ε * |P z| ≤ (lam * (η j / 2) / 2) * W j z := by
          calc ε * |P z| ≤ ε * (C_P j * W j z) := mul_le_mul_of_nonneg_left hP_bd hε_pos.le
            _ = (ε * C_P j) * W j z := by ring
            _ ≤ (lam * (η j / 2) / 2) * W j z := mul_le_mul_of_nonneg_right hεCP (hW_nn j z)
        have hcoeff_pos : 0 < lam * (η j / 2) / 2 :=
          half_pos (mul_pos hlam_pos (half_pos (hη_pos j)))
        refine ⟨by linarith [mul_nonneg hcoeff_pos.le (hW_nn j z)], fun hoff ↦ ?_⟩
        have hz1_pos : 0 < ‖z.ofLp 1‖ := norm_coord1_pos_of_lt_cone hj
        have hsub_pos : 0 < ‖z.ofLp 0 - α j * z.ofLp 1‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (((mem_offLines_iff α).mp hoff).2 j))
        have hW_pos : 0 < W j z := mul_pos (pow_pos hsub_pos _) (pow_pos hz1_pos _)
        linarith [mul_pos hcoeff_pos hW_pos]
      · have hlt_sm : F j z - F_ext z < η_sm * s z := not_le.mp hleft
        have hFe_ge : Δ * s z ≤ P z - F_ext z := (hFext_gap z).1
        have hFj_ge : (4 / 5 : ℝ) * Δ * s z ≤ P z - F j z := by rw [hηsm_eq] at hlt_sm; linarith
        have hmax_le : max (F j z) (F_ext z) ≤ P z - (4 / 5 : ℝ) * Δ * s z :=
          max_le (by linarith) (by linarith [mul_pos hΔ_pos hs_pos])
        have hpm_le : perspMax η_sm (F j) F_ext s z ≤ P z - (7 / 10 : ℝ) * Δ * s z := by
          have h1 := perspMax_le_max_add (a := F j) (b := F_ext) (s := s) hσ_pos
          have hηs : η_sm * s z = Δ / 5 * s z := by rw [hηsm_eq]
          linarith
        have h2 := hεP_ext z
        have hpos_gap : 0 < ((7 / 10 : ℝ) * Δ / 2) * s z := by positivity
        exact ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [hG_none z hex]
      have hFe_ge := (hFext_gap z).1
      have h2 := hεP_ext z
      have hpos_gap : 0 < ((7 / 10 : ℝ) * Δ / 2) * s z := by positivity
      exact ⟨by linarith [mul_pos hΔ_pos hs_pos], fun _ ↦ by linarith [mul_pos hΔ_pos hs_pos]⟩
  exact ⟨G, ε, hε_pos, hG_cont, hG_inf_off, hG_hom, hG_psh, fun z ↦ (hgap_all z).1,
    fun z hz ↦ (hgap_all z).2 hz⟩

private lemma bharali_normalized {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0])) :
    IsBumpableHomogeneousPSH 2 k (hermitianPart Q) := by
  classical
  let P : EuclideanSpace ℂ (Fin 2) → ℝ := hermitianPart Q
  have hP_sm : ContDiff ℝ ∞ P := contDiff_hermitianPart Q
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) P := isRealHomogeneous_hermitianPart_even hQ_deg
  have hP_levi : ∀ z v, 0 ≤ (TauCeti.leviForm P z v v).re := fun z v ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1
      hQ_psh z (mem_univ z) v
  obtain ⟨r, α, p, l, a, b, h, c, C_rem, C_P, hα_inj, hα_mem, _hsum, hspec⟩ :=
    exists_harmonic_slopes_sum_lt_k hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos
  by_cases hr0 : r = 0
  · subst hr0
    have hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine 2 P v := fun v hv ↦ by
      obtain ⟨j, _⟩ := (isHarmonicOnComplexLine_iff_exists_slope hk hQ_pf hQ_deg hQ_psh hu_pos
        hα_mem hv.1).mp hv
      exact Fin.elim0 j
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbump⟩ :=
      exists_strictly_psh_homogeneous_perturbation (m := 1) hk hQ_psh hP_sm hP_hom hno_harm
    exact hbump
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩
  have h_univar : ∀ j : Fin r,
      ∃ (g : EuclideanSpace ℂ (Fin 1) → ℝ) (η M : ℝ),
        0 < η ∧ η ≤ M ∧ ContDiff ℝ 2 g ∧ ContDiffOn ℝ ∞ g ({0}ᶜ) ∧
        IsRealHomogeneous 1 (2 * l j : ℝ) g ∧
        (∀ w v, 0 ≤ (TauCeti.leviForm g w v v).re) ∧
        (∀ w, η * ‖w‖ ^ (2 * l j) ≤ h j (w.ofLp 0) - g w ∧
          h j (w.ofLp 0) - g w ≤ M * ‖w‖ ^ (2 * l j)) := by
    intro j
    obtain ⟨_, _, hl1, _, _, _, _, _, hcl, _, _, hheq, hcsym, hhsm, hhhom, hhpsh, _, _, _⟩ :=
      hspec j
    exact liftUnivar_perturbation hl1 hheq hcsym hcl hhsm hhhom hhpsh
  choose g η M hη_pos hη_le_M hg_c2 hg_inf hg_hom hg_levi hg_bd using h_univar
  let Φ : Fin r → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 1) :=
    fun j z ↦ ((z.ofLp 0 - α j * z.ofLp 1) ^ a j * z.ofLp 1 ^ b j) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
  let H : Fin r → EuclideanSpace ℂ (Fin 2) → ℝ := fun j z ↦ g j (Φ j z)
  let W : Fin r → EuclideanSpace ℂ (Fin 2) → ℝ :=
    fun j z ↦ ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)
  have hW_nn : ∀ j z, 0 ≤ W j z := fun j z ↦ by positivity
  have hpb : ∀ j : Fin r,
      (∀ z, (Φ j z).ofLp 0 = (z.ofLp 0 - α j * z.ofLp 1) ^ a j * z.ofLp 1 ^ b j) ∧
      (∀ z, ‖Φ j z‖ ^ (2 * l j) = W j z) ∧
      ContDiff ℝ 2 (H j) ∧
      ContDiffOn ℝ ∞ (H j) {z | z.ofLp 0 ≠ α j * z.ofLp 1 ∧ z.ofLp 1 ≠ 0} ∧
      IsRealHomogeneous 2 (2 * k : ℝ) (H j) ∧
      (∀ z v, 0 ≤ (TauCeti.leviForm (H j) z v v).re) := fun j ↦ by
    obtain ⟨_, hpk, _, _, _, hpeq, hkpeq, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hspec j
    exact pullback_univar_props hpk hpeq hkpeq (α j) (hg_c2 j) (hg_inf j) (hg_hom j) (hg_levi j)
  have hd_sep_ex : ∃ d_sep : ℝ, 0 < d_sep ∧ ∀ i j : Fin r, i ≠ j → d_sep ≤ ‖α i - α j‖ := by
    let S_off := Finset.univ.filter (fun pq : Fin r × Fin r ↦ pq.1 ≠ pq.2)
    by_cases hne : S_off.Nonempty
    · refine ⟨S_off.inf' hne (fun pq ↦ ‖α pq.1 - α pq.2‖), ?_, fun i j hij ↦ ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro pq hpq
        have hne_pq : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h0 ↦ hne_pq (hα_inj h0)))
      · exact Finset.inf'_le (f := fun pq : Fin r × Fin r ↦ ‖α pq.1 - α pq.2‖)
          (s := S_off) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ S_off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [hne] at hmem; exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨d_sep, hd_sep_pos, hd_sep_le⟩ := hd_sep_ex
  let η_crem : ℝ := Finset.univ.inf' huniv (fun j ↦ η j / (2 * (C_rem j + 1)))
  have hη_crem_pos : 0 < η_crem := by
    rw [Finset.lt_inf'_iff]
    intro j _
    have hCnn : 0 ≤ C_rem j := (hspec j).2.2.2.2.2.2.2.2.2.1
    exact div_pos (hη_pos j) (by linarith)
  let r₂ : ℝ := min (min 1 (d_sep / 2)) η_crem
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂_le_1 : r₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂_sep : ∀ i j : Fin r, i ≠ j → 2 * r₂ ≤ ‖α i - α j‖ := fun i j hij ↦ by
    have h1 : r₂ ≤ d_sep / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hd_sep_le i j hij]
  have hr₂_rem : ∀ j : Fin r, C_rem j * r₂ ≤ η j / 2 := fun j ↦ by
    have hCnn : 0 ≤ C_rem j := (hspec j).2.2.2.2.2.2.2.2.2.1
    have h1 : r₂ ≤ η j / (2 * (C_rem j + 1)) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have h2 : C_rem j * r₂ ≤ C_rem j * (η j / (2 * (C_rem j + 1))) :=
      mul_le_mul_of_nonneg_left h1 hCnn
    have h3 : C_rem j * (η j / (2 * (C_rem j + 1))) ≤ η j / 2 := by
      have hd : (0 : ℝ) < 2 * (C_rem j + 1) := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hd]
      nlinarith [hη_pos j]
    exact h2.trans h3
  have hcone_disj : ∀ (i j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α i * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ →
      ‖z.ofLp 0 - α j * z.ofLp 1‖ < r₂ * ‖z.ofLp 1‖ → i = j := by
    intro i j z hi hj
    by_contra hij
    have hz1_pos : 0 < ‖z.ofLp 1‖ := norm_coord1_pos_of_lt_cone hi
    have htri : ‖α i - α j‖ * ‖z.ofLp 1‖ ≤
        ‖z.ofLp 0 - α i * z.ofLp 1‖ + ‖z.ofLp 0 - α j * z.ofLp 1‖ := by
      have heq : (α i - α j) * z.ofLp 1 =
          (z.ofLp 0 - α j * z.ofLp 1) - (z.ofLp 0 - α i * z.ofLp 1) := by ring
      calc ‖α i - α j‖ * ‖z.ofLp 1‖ = ‖(α i - α j) * z.ofLp 1‖ := (norm_mul _ _).symm
        _ = ‖(z.ofLp 0 - α j * z.ofLp 1) - (z.ofLp 0 - α i * z.ofLp 1)‖ := by rw [heq]
        _ ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖ + ‖z.ofLp 0 - α i * z.ofLp 1‖ := norm_sub_le _ _
        _ = ‖z.ofLp 0 - α i * z.ofLp 1‖ + ‖z.ofLp 0 - α j * z.ofLp 1‖ := add_comm _ _
    have hsep := mul_le_mul_of_nonneg_right (hr₂_sep i j hij) hz1_pos.le
    linarith
  have hPH_cone : ∀ (j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₂ * ‖z.ofLp 1‖ →
      (η j / 2) * W j z ≤ P z - H j z ∧ P z - H j z ≤ (M j + η j / 2) * W j z := by
    intro j z hz
    have hle1 : ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ :=
      hz.trans (by nlinarith [norm_nonneg (z.ofLp 1)])
    have hpk : 2 * p j < 2 * k := (hspec j).2.1
    have hCnn : 0 ≤ C_rem j := (hspec j).2.2.2.2.2.2.2.2.2.1
    have hrem := (hspec j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hle1
    have hrem_W : |P z - h j ((Φ j z).ofLp 0)| ≤ (η j / 2) * W j z := by
      rw [(hpb j).1 z]
      have hstep : C_rem j * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j + 1) *
            ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1) ≤ (η j / 2) * W j z := by
        have hsplit : 2 * k - 2 * p j - 1 + 1 = 2 * k - 2 * p j := by omega
        calc C_rem j * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j + 1) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1)
            = C_rem j * (‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
                ‖z.ofLp 0 - α j * z.ofLp 1‖) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1) := by
                rw [pow_succ]
          _ ≤ C_rem j * (‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) * (r₂ * ‖z.ofLp 1‖)) *
                ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1) := by gcongr
          _ = (C_rem j * r₂) * (‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
                (‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1) * ‖z.ofLp 1‖)) := by ring
          _ = (C_rem j * r₂) * W j z := by rw [← pow_succ, hsplit]
          _ ≤ (η j / 2) * W j z := mul_le_mul_of_nonneg_right (hr₂_rem j) (hW_nn j z)
      exact hrem.trans hstep
    have hgb := hg_bd j (Φ j z)
    rw [(hpb j).2.1 z] at hgb
    have habs := abs_le.mp hrem_W
    constructor <;> linarith
  let A_max : ℝ := Finset.univ.sup' huniv (fun j ↦ ‖α j‖)
  have hA_max_nn : 0 ≤ A_max :=
    (norm_nonneg (α ⟨0, Nat.pos_of_ne_zero hr0⟩)).trans
      (Finset.le_sup' (f := fun j : Fin r ↦ ‖α j‖)
        (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hr0⟩ : Fin r)))
  let K_sq : ℝ := (1 + A_max) ^ 2 + 1
  have hK_pos : 0 < K_sq := by positivity
  let η_lo : ℝ := Finset.univ.inf' huniv η
  have hη_lo_pos : 0 < η_lo := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hη_pos j
  let m_out : ℝ := (η_lo / 2) * (r₂ / 2) ^ (2 * k) * (1 / K_sq) ^ k
  have hm_out_pos : 0 < m_out := by positivity
  have hPH_ann : ∀ (j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      (r₂ / 2) * ‖z.ofLp 1‖ ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖ →
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₂ * ‖z.ofLp 1‖ →
      m_out * ‖z‖ ^ (2 * k) ≤ P z - H j z := by
    intro j z hlo hhi
    have hα_le : ‖α j‖ ≤ A_max := Finset.le_sup' (fun i ↦ ‖α i‖) (Finset.mem_univ j)
    have hz0_bd : ‖z.ofLp 0‖ ≤ (1 + A_max) * ‖z.ofLp 1‖ := by
      have htri : ‖z.ofLp 0‖ ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖ + ‖α j * z.ofLp 1‖ := by
        calc ‖z.ofLp 0‖ = ‖(z.ofLp 0 - α j * z.ofLp 1) + α j * z.ofLp 1‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_mul] at htri
      nlinarith [norm_nonneg (z.ofLp 1)]
    have hz_sq : ‖z‖ ^ 2 ≤ K_sq * ‖z.ofLp 1‖ ^ 2 := by
      have heq := EuclideanSpace.norm_sq_eq z
      rw [Fin.sum_univ_two] at heq
      have hsq0 : ‖z.ofLp 0‖ ^ 2 ≤ ((1 + A_max) * ‖z.ofLp 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz0_bd 2
      rw [heq]; dsimp only [K_sq]; nlinarith
    have hz1_sq : (1 / K_sq) * ‖z‖ ^ 2 ≤ ‖z.ofLp 1‖ ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hK_pos]; exact hz_sq
    have hz1_pow : (1 / K_sq) ^ k * ‖z‖ ^ (2 * k) ≤ ‖z.ofLp 1‖ ^ (2 * k) := by
      have h1 := pow_le_pow_left₀ (by positivity) hz1_sq k
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k] at h1
      simpa [mul_comm] using h1
    have hr2_half_le : r₂ / 2 ≤ 1 := by linarith
    have hpk_le : 2 * p j ≤ 2 * k := (hspec j).2.1.le
    have hpow_r : (r₂ / 2) ^ (2 * k) ≤ (r₂ / 2) ^ (2 * p j) :=
      pow_le_pow_of_le_one (by positivity) hr2_half_le hpk_le
    have hW_lo : (r₂ / 2) ^ (2 * k) * (1 / K_sq) ^ k * ‖z‖ ^ (2 * k) ≤ W j z := by
      have h1 : ((r₂ / 2) * ‖z.ofLp 1‖) ^ (2 * p j) ≤ ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) :=
        pow_le_pow_left₀ (by positivity) hlo _
      calc (r₂ / 2) ^ (2 * k) * (1 / K_sq) ^ k * ‖z‖ ^ (2 * k)
          = (r₂ / 2) ^ (2 * k) * ((1 / K_sq) ^ k * ‖z‖ ^ (2 * k)) := by ring
        _ ≤ (r₂ / 2) ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k) :=
            mul_le_mul hpow_r hz1_pow (by positivity) (by positivity)
        _ = (r₂ / 2) ^ (2 * p j) * (‖z.ofLp 1‖ ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)) := by
            rw [← pow_add, Nat.add_sub_of_le hpk_le]
        _ = ((r₂ / 2) * ‖z.ofLp 1‖) ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j) := by
            rw [mul_pow]; ring
        _ ≤ W j z := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hη_le : η_lo ≤ η j := Finset.inf'_le η (Finset.mem_univ j)
    calc m_out * ‖z‖ ^ (2 * k)
        = (η_lo / 2) * ((r₂ / 2) ^ (2 * k) * (1 / K_sq) ^ k * ‖z‖ ^ (2 * k)) := by
            dsimp only [m_out]; ring
      _ ≤ (η j / 2) * W j z :=
          mul_le_mul (by linarith) hW_lo (by positivity) (by linarith [hη_pos j])
      _ ≤ P z - H j z := (hPH_cone j z hhi).1
  let M_hi : ℝ := Finset.univ.sup' huniv (fun j ↦ M j + η j / 2)
  have hM_hi_pos : 0 < M_hi := by
    let j0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
    have h0 : 0 < M j0 + η j0 / 2 := by linarith [hη_pos j0, hη_le_M j0]
    exact h0.trans_le (Finset.le_sup' (fun j ↦ M j + η j / 2) (Finset.mem_univ j0))
  let r₁ : ℝ := min (r₂ / 4) (m_out / (100 * (M_hi + 1)))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt_half : r₁ < r₂ / 2 := by
    have h1 : r₁ ≤ r₂ / 4 := min_le_left _ _
    linarith
  have hr₁_le_1 : r₁ ≤ 1 := by linarith
  have hPH_in : ∀ (j : Fin r) (z : EuclideanSpace ℂ (Fin 2)),
      ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₁ * ‖z.ofLp 1‖ →
      P z - H j z ≤ (m_out / 100) * ‖z‖ ^ (2 * k) := by
    intro j z hz
    have hle_r2 : ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ r₂ * ‖z.ofLp 1‖ :=
      hz.trans (by nlinarith [norm_nonneg (z.ofLp 1)])
    have hp1 : 1 ≤ p j := (hspec j).1
    have hpk_le : 2 * p j ≤ 2 * k := (hspec j).2.1.le
    have hz1_le : ‖z.ofLp 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z (1 : Fin 2)
    have hW_hi : W j z ≤ r₁ * ‖z‖ ^ (2 * k) := by
      have h1 : ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) ≤ (r₁ * ‖z.ofLp 1‖) ^ (2 * p j) :=
        pow_le_pow_left₀ (norm_nonneg _) hz _
      have hr1_pow : r₁ ^ (2 * p j) ≤ r₁ := pow_le_of_le_one hr₁_pos.le hr₁_le_1 (by omega)
      have hz1_pow : ‖z.ofLp 1‖ ^ (2 * k) ≤ ‖z‖ ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) hz1_le _
      calc W j z ≤ (r₁ * ‖z.ofLp 1‖) ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = r₁ ^ (2 * p j) * (‖z.ofLp 1‖ ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)) := by
            rw [mul_pow]; ring
        _ = r₁ ^ (2 * p j) * ‖z.ofLp 1‖ ^ (2 * k) := by rw [← pow_add, Nat.add_sub_of_le hpk_le]
        _ ≤ r₁ * ‖z‖ ^ (2 * k) := mul_le_mul hr1_pow hz1_pow (by positivity) hr₁_pos.le
    have hMj_le : M j + η j / 2 ≤ M_hi :=
      Finset.le_sup' (fun i ↦ M i + η i / 2) (Finset.mem_univ j)
    have hMr1 : M_hi * r₁ ≤ m_out / 100 := by
      have h1 : r₁ ≤ m_out / (100 * (M_hi + 1)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hM_hi_pos.le
      have h3 : M_hi * (m_out / (100 * (M_hi + 1))) ≤ m_out / 100 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (M_hi + 1))]
        nlinarith [hm_out_pos]
      exact h2.trans h3
    calc P z - H j z ≤ (M j + η j / 2) * W j z := (hPH_cone j z hle_r2).2
      _ ≤ M_hi * (r₁ * ‖z‖ ^ (2 * k)) := mul_le_mul hMj_le hW_hi (hW_nn j z) hM_hi_pos.le
      _ = (M_hi * r₁) * ‖z‖ ^ (2 * k) := by ring
      _ ≤ (m_out / 100) * ‖z‖ ^ (2 * k) := mul_le_mul_of_nonneg_right hMr1 (by positivity)
  obtain ⟨G_ext, A_ext, c_ext, hA_ext, hc_ext, hGext_inf, hGext_hom, hGext_bd, hGext_levi⟩ :=
    exists_exterior_psh_perturbation hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos hα_mem (half_pos hr₁_pos)
  let lam : ℝ := min 1 (20 * A_ext / m_out)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_1 : lam ≤ 1 := min_le_left _ _
  let θ : ℝ := lam * m_out / (20 * A_ext)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one (by positivity)]
    exact (le_div_iff₀ hm_out_pos).mp (min_le_right _ _)
  let Δ : ℝ := θ * A_ext
  have hΔ_eq : Δ = lam * m_out / 20 := by dsimp only [Δ, θ]; field_simp
  have hΔ_pos : 0 < Δ := by positivity
  obtain ⟨G, ε, hε_pos, hG_cont, hG_inf_off, hG_hom, hG_psh, hle, hlt⟩ :=
    glue_bumping_core hk huniv hP_sm hP_hom hP_levi hη_pos
      (fun j ↦ (hspec j).2.2.2.2.2.2.2.2.2.2.1)
      (fun j ↦ (hpb j).2.2.1) (fun j ↦ (hpb j).2.2.2.1) (fun j ↦ (hpb j).2.2.2.2.1)
      (fun j ↦ (hpb j).2.2.2.2.2)
      (fun j z hz ↦ by
        have h := (hspec j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz
        exact h.trans_eq (mul_assoc _ _ _))
      hr₂_pos hr₂_le_1 hr₁_pos hr₁_lt_half hcone_disj
      (fun j z hz ↦ (hPH_cone j z hz).1) hPH_ann hPH_in hc_ext hGext_inf hGext_hom hGext_bd
      hGext_levi hlam_pos hlam_le_1 hθ_pos hθ_le_1 hΔ_pos rfl hΔ_eq rfl
  have hoff_eq := offLines_eq_not_harmonic hk hQ_pf hQ_deg hQ_psh hu_pos hα_mem
  refine ⟨G, ε, hε_pos, hG_cont, ?_, hG_hom, hG_psh, hle, fun z hz hnh ↦ ?_⟩
  · rwa [hoff_eq]
  · exact hlt z (hoff_eq ▸ ⟨hz, hnh⟩)

public section

/-- Complete proof under standard Lean axioms of `Complex.bharaliStensones_bivariateBumping`. -/
theorem bharaliStensones_bivariateBumping_proof {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (_hQ_ne : Q.support.Nonempty)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q)) :
    IsBumpableHomogeneousPSH 2 k (hermitianPart Q) := by
  obtain ⟨z₀, hz₀_pos⟩ := exists_pos_circAvgPoly_of_no_curve hk hQ_pf hQ_deg hQ_psh hQ_nc
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; subst h0
    have hzero : hermitianPart (circAvgPoly k Q) 0 = 0 := by
      have hsc := hermitianPart_circAvgPoly_smul k Q 0 0
      simp only [zero_smul, norm_zero, zero_pow (show 2 * k ≠ 0 by omega), zero_mul] at hsc
      exact hsc
    linarith
  obtain ⟨a₁, a₂, b₁, b₂, L, hL_eq, hL_e0⟩ := exists_equiv_single_zero z₀ hz₀_ne
  let Q' : BivarMixedPoly := linearPullbackBivar a₁ a₂ b₁ b₂ Q
  have hPQ' : hermitianPart Q' = hermitianPart Q ∘ L := by
    ext z
    simp only [Q', Function.comp_apply, hermitianPart_linearPullbackBivar, hL_eq]
  have hQ'_pf : IsPluriharmonicFreeBivarPoly Q' :=
    linearPullbackBivar_isPluriharmonicFree a₁ a₂ b₁ b₂ hQ_pf
  have hQ'_deg : ∀ a ∈ Q'.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k :=
    linearPullbackBivar_deg a₁ a₂ b₁ b₂ hQ_deg
  have hQ'_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q' z : EReal)) univ := by
    have hpull : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q (L z) : EReal)) univ :=
      (hQ_psh.comp_continuousLinearMap L.toContinuousLinearMap).mono (subset_univ _)
    exact hpull.congr fun z _ ↦ by simp only [hPQ', Function.comp_apply]
  have hQ'_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q') := fun hc ↦ by
    rw [hPQ'] at hc
    exact hQ_nc (hasHomogeneousHolomorphicHarmonicCurve_comp_equiv L hc)
  have hu'_pos : 0 < hermitianPart (circAvgPoly k Q') (WithLp.toLp 2 ![1, 0]) := by
    have he0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp
    rw [hermitianPart_circAvgPoly_eq_avg hk hQ'_pf hQ'_deg,
      show hermitianPart (circAvgPoly k Q) z₀ =
        (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
          hermitianPart Q (primRoot2k k ^ j • z₀) from
        hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg z₀] at *
    have hsum_eq : ∑ j ∈ Finset.range (2 * k),
          hermitianPart Q' (primRoot2k k ^ j • WithLp.toLp 2 ![1, 0]) =
        ∑ j ∈ Finset.range (2 * k), hermitianPart Q (primRoot2k k ^ j • z₀) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPQ', Function.comp_apply, map_smul, he0, hL_e0]
    rw [hsum_eq]
    exact hz₀_pos
  have hbump' : IsBumpableHomogeneousPSH 2 k (hermitianPart Q') :=
    bharali_normalized hk hQ'_pf hQ'_deg hQ'_psh hQ'_nc hu'_pos
  rw [hPQ'] at hbump'
  exact isBumpableHomogeneousPSH_comp_equiv L hbump'

end

end Complex
