module

public import PaperLib.Geometry.Riemannian.NashKuiperCorrugation

public section

open Filter Finset Metric Real Set
open scoped ContDiff Topology
noncomputable section

namespace TauCeti.NashKuiper

private lemma unif_fderiv {n N : ℕ} {B C : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    (hC : IsCompact C) (hCB : C ⊆ B) {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ ∞ u B) {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ y ∈ C, ∀ z ∈ C, ‖z - y‖ < r → ‖fderiv ℝ u z - fderiv ℝ u y‖ ≤ c / 8 := by
  obtain ⟨r, hr, h⟩ := uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous <|
      (hu.continuousOn_fderiv_of_isOpen hB (by simp)).mono hCB) (c / 8) (by positivity)
  exact ⟨r, hr, fun y hy z hz hd ↦ by rw [← dist_eq_norm] at hd ⊢; exact (h z hz y hy hd).le⟩

theorem exists_colorSubstep_corrugation {n N : ℕ} (hn : 0 < n)
    {B K K₁ : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B) (hK : IsCompact K)
    (hK₁ : IsCompact K₁) (hKB : K ⊆ B) (hK₁B : K₁ ⊆ B)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hu : ContDiffOn ℝ ∞ u B)
    (hu_inj : Set.InjOn u K₁) {c_min : ℝ} (hc : 0 < c_min)
    (hu_lb : ∀ y ∈ B, ∀ v, c_min * ‖v‖ ≤ ‖fderiv ℝ u y v‖) {δ : ℝ} (hδ : 0 < δ)
    {col : Fin n → Bool} {A : Finset (Fin n → ℤ)} (hcol : ∀ α ∈ A, gridColor α = col)
    (hcube_sub : ∀ α ∈ A, gridCubeOpen δ α ⊆ B) {w : (Fin n → ℤ) → EuclideanSpace ℝ (Fin N)}
    (hw : ∀ α ∈ A, ∀ y ∈ gridCubeOpen δ α, ∀ v, (1 / 2 : ℝ) ≤ ‖w α - fderiv ℝ u y v‖)
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_supp : tsupport a ⊆ K)
    (ha_nn : ∀ y, 0 ≤ a y) {M_a : ℝ} (hMa_nn : 0 ≤ M_a) (hMa_le : M_a ≤ c_min)
    (ha_bd : ∀ y, a y ≤ M_a) {ν τ η : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ u_new : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N),
      ContDiffOn ℝ ∞ u_new B ∧ (∀ y, y ∉ K → u_new y = u y) ∧ Set.InjOn u_new K₁ ∧
      (∀ y, ‖u_new y - u y‖ < ν) ∧
      (∀ y ∈ B, ‖fderiv ℝ u_new y - fderiv ℝ u y‖ ≤ (3 / 2 : ℝ) * M_a + η) ∧
      (∀ y ∈ B, ∀ v, |‖fderiv ℝ u_new y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 -
        (∑ α ∈ A, (gridPhi δ α y * a y) ^ 2) * v ⟨0, hn⟩ ^ 2| ≤
        ((M_a ^ 2 / (4 * c_min ^ 2)) * (∑ α ∈ A, (gridPhi δ α y * a y) ^ 2) + τ) * ‖v‖ ^ 2) ∧
      (∀ y ∈ B, ∀ v, ‖fderiv ℝ u y v‖ ^ 2 - τ * ‖v‖ ^ 2 ≤ ‖fderiv ℝ u_new y v‖ ^ 2) := by
  classical
  have hd {α β y} (hα : α ∈ A) (hβ : β ∈ A) (hne : β ≠ α) (hy : y ∈ gridCubeOpen δ α) :
      y ∉ gridCubeOpen δ β := fun h ↦ Set.disjoint_left.mp
    (disjoint_gridCubeOpen_of_same_gridColor hδ ((hcol α hα).trans (hcol β hβ).symm) hne.symm) hy h
  let aC α y := gridPhi δ α y * a y
  have haC α y : 0 ≤ aC α y ∧ aC α y ≤ M_a := let ⟨h0, h1⟩ := gridPhi_bounds δ α y
    ⟨by nlinarith only [h0, ha_nn y], by nlinarith only [h0, h1, ha_nn y, ha_bd y]⟩
  have haS α : ContDiffOn ℝ ∞ (aC α) (gridCubeOpen δ α) :=
    ((contDiff_gridPhi δ α).mul ha_sm).contDiffOn
  have mk (g : ∀ α ∈ A, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
      (hsm : ∀ α hα, ContDiffOn ℝ ∞ (g α hα) (gridCubeOpen δ α))
      (hz : ∀ α hα y, aC α y = 0 → g α hα y = 0) :
      ∃ S C L, ContDiff ℝ ∞ S ∧ (∀ y ∉ K, S y = 0 ∧ fderiv ℝ S y = 0) ∧
        (∀ y, (∀ α ∈ A, y ∉ gridCubeClosed δ α) → S y = 0) ∧
        (∀ α hα, ∀ y ∈ gridCubeOpen δ α, S y = g α hα y) ∧
        (∀ y, ‖S y‖ ≤ C) ∧ (∀ y, ‖fderiv ℝ S y‖ ≤ L) ∧
        (∀ y₁ y₂, ‖S y₂ - S y₁‖ ≤ L * ‖y₂ - y₁‖) := by
    let t α y := if h : α ∈ A then if y ∈ gridCubeOpen δ α then g α h y else 0 else 0
    let S y := ∑ α ∈ A, t α y
    have h1 α hα y (hy : y ∉ gridCubeClosed δ α) :=
      hz α hα y (by simp [aC, gridPhi_eq_zero_of_notMem_closed hδ α hy])
    have hS : ContDiff ℝ ∞ S := ContDiff.sum fun α hα ↦ contDiff_iff_contDiffAt.mpr fun y ↦
      if hy : y ∈ gridCubeOpen δ α then
        ((hsm α hα).contDiffAt ((isOpen_gridCubeOpen δ α).mem_nhds hy)).congr_of_eventuallyEq
          (eventually_of_mem ((isOpen_gridCubeOpen δ α).mem_nhds hy) fun z h ↦ by
            simp only [t, hα, h, ↓reduceDIte, ↓reduceIte])
      else (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        (eventually_of_mem ((isCompact_gridCubeClosed hδ α).isClosed.isOpen_compl.mem_nhds
          fun h ↦ hy (gridCubeClosed_subset_open hδ α h)) fun z h ↦ by
            simp only [t, hα, ↓reduceDIte, h1 α hα z h, ite_self])
    have h0 {y} (hy : ∀ α hα, g α hα y = 0) : S y = 0 :=
      sum_eq_zero fun α hα ↦ by simp only [t, hα, ↓reduceDIte, hy α hα, ite_self]
    have h2 y (hy : y ∉ K) : S y = 0 := h0 fun α hα ↦ hz α hα y
      (by simp [aC, image_eq_zero_of_notMem_tsupport fun h ↦ hy (ha_supp h)])
    have h3 y (hy : y ∉ K) : fderiv ℝ S y = 0 := by
      have e : S =ᶠ[𝓝 y] fun _ ↦ 0 := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) h2
      simpa using e.fderiv_eq
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hS.continuous.continuousOn
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hS.continuous_fderiv (by simp)).continuousOn
    have hLb y : ‖fderiv ℝ S y‖ ≤ max L 0 :=
      if hy : y ∈ K then (hL y hy).trans (le_max_left _ _) else by simp [h3 y hy]
    refine ⟨S, max C 0, max L 0, hS, fun y hy ↦ ⟨h2 y hy, h3 y hy⟩,
      fun y hy ↦ h0 fun α hα ↦ h1 α hα y (hy α hα), fun α hα y hy ↦ ?_,
      fun y ↦ if hy : y ∈ K then (hC y hy).trans (le_max_left _ _) else by simp [h2 y hy], hLb,
      fun y₁ y₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hS.differentiable (by simp) z) (fun z _ ↦ hLb z) (Set.mem_univ _)
        (Set.mem_univ _)⟩
    dsimp only [S]
    rw [sum_eq_single α (fun β hβ hne ↦ by
      simp only [t, hβ, hd hα hβ hne hy, ↓reduceDIte, ↓reduceIte]) fun h ↦ absurd hα h]
    simp only [t, hα, hy, ↓reduceDIte, ↓reduceIte]
  have hf α (hα : α ∈ A) := exists_smoothNormalFrame hn (isOpen_gridCubeOpen δ α)
    (hu.mono (hcube_sub α hα)) hc (fun y hy ↦ hu_lb y (hcube_sub α hα hy)) (hw α hα)
  let ρ α hα := (hf α hα).choose; let τv α hα := (hf α hα).choose_spec.choose
  let ζv α hα := (hf α hα).choose_spec.choose_spec.choose
  have hsp α hα := (hf α hα).choose_spec.choose_spec.choose_spec
  obtain ⟨P, CP, LP, hPs, hPK, hPc, hPe, hCP, hLP, hPl⟩ := mk
    (fun α hα y ↦ (-((aC α y) ^ 2 / (4 * ρ α hα y))) • τv α hα y)
    (fun α hα ↦ (((haS α).pow 2).div (contDiffOn_const.mul (hsp α hα).1)
      fun y hy ↦ by linarith [(hsp α hα).2.2.2.1 y hy]).neg.smul (hsp α hα).2.1)
    (fun _ _ _ h ↦ by simp [h])
  obtain ⟨Q, CQ, LQ, hQs, hQK, hQc, hQe, hCQ, hLQ, hQl⟩ := mk
    (fun α hα y ↦ (sqrt 2 * aC α y) • ζv α hα y)
    (fun α hα ↦ (contDiffOn_const.mul (haS α)).smul (hsp α hα).2.2.1) (fun _ _ _ h ↦ by simp [h])
  obtain ⟨M0, hM0⟩ :=
    hK.exists_bound_of_continuousOn ((hu.continuousOn_fderiv_of_isOpen hB (by simp)).mono hKB)
  let Mu := max M0 0; have hMu0 : 0 ≤ Mu := le_max_right _ _
  obtain ⟨r, hr, hru⟩ := unif_fderiv hB (A.isCompact_biUnion fun α _ ↦ isCompact_gridCubeMid hδ α)
    (iUnion₂_subset fun α hα ↦ (gridCubeMid_subset_open hδ α).trans (hcube_sub α hα)) hu hc
  let r₀ := min r (δ / 16); have hr₀ : 0 < r₀ := lt_min hr (by positivity)
  obtain ⟨df, hdf, hdf_le⟩ : ∃ d > 0, ∀ y₁ ∈ K₁, ∀ y₂ ∈ K₁,
      r₀ ≤ ‖y₂ - y₁‖ → d ≤ ‖u y₂ - u y₁‖ := by
    let S := (K₁ ×ˢ K₁) ∩ {p | r₀ ≤ ‖p.2 - p.1‖}; have h1 := hu.continuousOn.mono hK₁B
    if hne : S.Nonempty then
      obtain ⟨p, hp, hmin⟩ := ((hK₁.prod hK₁).inter_right
        (isClosed_le continuous_const (by fun_prop))).exists_isMinOn hne
        ((h1.comp continuousOn_snd fun _ (h : _ ∈ S) ↦ h.1.2).sub
         (h1.comp continuousOn_fst fun _ (h : _ ∈ S) ↦ h.1.1)).norm
      exact ⟨‖u p.2 - u p.1‖, norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have h2 : r₀ ≤ ‖p.2 - p.1‖ := hp.2; simp [hu_inj hp.1.2 hp.1.1 h] at h2; linarith),
        fun y₁ h₁ y₂ h₂ h ↦ hmin (a := (y₁, y₂)) ⟨⟨h₁, h₂⟩, h⟩⟩
    else exact ⟨1, zero_lt_one, fun y₁ h₁ y₂ h₂ h ↦ (hne ⟨(y₁, y₂), ⟨h₁, h₂⟩, h⟩).elim⟩
  let c0 := min ν (df / 2); have hc0 : 0 < c0 := lt_min hν (by positivity)
  let ε := min η <| min (c_min / 8) <| min 1 (τ / (2 * (Mu + 3 / 2 * M_a) + 1))
  have hε : 0 < ε := lt_min hη <| lt_min (by positivity) <| lt_min zero_lt_one (by positivity)
  obtain ⟨lam, hl0, hlc, hlε⟩ : ∃ x > 0, (CP + CQ) / x < c0 ∧ (LP + LQ) / x ≤ ε := by
    let x := max 1 <| max ((CP + CQ + 1) / c0) ((LP + LQ) / ε)
    have h0 : 0 < x := zero_lt_one.trans_le (le_max_left _ _)
    exact ⟨x, h0, (div_lt_iff₀ h0).mpr <| by
        have h1 : (CP + CQ + 1) / c0 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
        linarith [(div_le_iff₀ hc0).mp h1],
      (div_le_iff₀ h0).mpr <| by
        have h1 : (LP + LQ) / ε ≤ x := (le_max_right _ _).trans (le_max_right _ _)
        linarith [(div_le_iff₀ hε).mp h1]⟩
  let j := EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n); let θ y := lam * j y
  have hj (v : EuclideanSpace ℝ (Fin n)) : j v = v ⟨0, hn⟩ := rfl
  let h y := lam⁻¹ • sin (2 * θ y) • P y + lam⁻¹ • sin (1 * θ y) • Q y
  let u_new y := u y + h y
  have hsc {a b A B} {x y : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
      ‖lam⁻¹ • sin a • x + lam⁻¹ • sin b • y‖ ≤ (A + B) / lam := by
    have h1 (t) (z : EuclideanSpace ℝ (Fin N)) {C} (hC : ‖z‖ ≤ C) :
        ‖lam⁻¹ • sin t • z‖ ≤ C / lam := by
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (inv_pos.mpr hl0),
        div_eq_inv_mul]; gcongr; nlinarith only [abs_sin_le_one t, norm_nonneg z, hC]
    rw [add_div]; exact (norm_add_le _ _).trans (add_le_add (h1 a x hx) (h1 b y hy))
  have hst (c : ℝ) {g : _ → EuclideanSpace ℝ (Fin N)} (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun z ↦ lam⁻¹ • sin (c * θ z) • g z) ∧
      ∀ y, HasFDerivAt (fun z ↦ lam⁻¹ • sin (c * θ z) • g z)
        (((c * cos (c * θ y)) • j).smulRight (g y) +
          lam⁻¹ • sin (c * θ y) • fderiv ℝ g y) y := by
    refine ⟨(contDiff_const (c := lam⁻¹)).smul ((contDiff_sin.comp
      ((contDiff_const (c := c)).mul <| (contDiff_const (c := lam)).mul j.contDiff)).smul hg),
      fun y ↦ ?_⟩
    convert (((hasDerivAt_sin (c * θ y)).comp_hasFDerivAt y
      ((j.hasFDerivAt.const_mul lam).const_mul c)).smul
      (hg.differentiable (by simp) y).hasFDerivAt).const_smul lam⁻¹ using 1
    · funext z; simp [smul_smul, θ]
    · ext v : 1
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        smul_add, smul_smul]; rw [add_comm]; congr 2; field_simp
  have horth {v τ ζ : EuclideanSpace ℝ (Fin N)} {s t : ℝ} (hτ : ‖τ‖ = 1) (hζ : ‖ζ‖ = 1)
      (hτζ : inner ℝ τ ζ = 0) (h1 : inner ℝ v τ = 0) (h2 : inner ℝ v ζ = 0) :
      ‖v + (s • τ + t • ζ)‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hτζ, norm_smul, norm_smul,
      norm_eq_abs, norm_eq_abs, hτ, hζ]; simp only [mul_one, sq_abs]; ring
  have hh0 y : ‖h y‖ < c0 := (hsc (hCP y) (hCQ y)).trans_lt hlc
  let F y v := (2 * cos (2 * θ y) * j v) • P y + (cos (θ y) * j v) • Q y
  let G y v := lam⁻¹ • sin (2 * θ y) • fderiv ℝ P y v + lam⁻¹ • sin (θ y) • fderiv ℝ Q y v
  have hfd y (hy : y ∈ B) v : fderiv ℝ u_new y v = fderiv ℝ u y v + F y v + G y v := by
    have h1 : fderiv ℝ u_new y = _ :=
      (((hu.contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.add
        (((hst 2 hPs).2 y).add ((hst 1 hQs).2 y))).fderiv
    rw [h1]; simp only [F, G, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, one_mul]; abel
  have hop {g : _ → EuclideanSpace ℝ (Fin N)} {y C} (v : EuclideanSpace ℝ (Fin n))
      (hC : ‖fderiv ℝ g y‖ ≤ C) : ‖fderiv ℝ g y v‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ g y).le_opNorm v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v))
  have hG y v : ‖G y v‖ ≤ ε * ‖v‖ :=
    ((hsc (hop v (hLP y)) (hop v (hLQ y))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hlε (norm_nonneg v))
  let Sa y := ∑ α ∈ A, aC α y ^ 2; have hSnn y : 0 ≤ Sa y := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hFG y v : ‖F y v‖ ≤ 3 / 2 * M_a * ‖v‖ ∧
      0 ≤ ‖fderiv ℝ u y v + F y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 - Sa y * v ⟨0, hn⟩ ^ 2 ∧
      ‖fderiv ℝ u y v + F y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 - Sa y * v ⟨0, hn⟩ ^ 2 ≤
        (M_a ^ 2 / (4 * c_min ^ 2)) * Sa y * ‖v‖ ^ 2 :=
    if hex : ∃ α ∈ A, y ∈ gridCubeOpen δ α then by
      obtain ⟨α, hα, hyα⟩ := hex; obtain ⟨_, _, _, hρ, hτn, hζn, hτζ, huζ, huτ⟩ := hsp α hα
      have h0 : Sa y = aC α y ^ 2 := sum_eq_single α (fun β hβ hne ↦ by
        simp [aC, gridPhi_eq_zero_of_notMem_closed hδ β fun h ↦
          hd hα hβ hne hyα (gridCubeClosed_subset_open hδ β h)]) fun h ↦ absurd hα h
      have hv0 : j v ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by
        simpa [norm_eq_abs, abs_of_nonneg (norm_nonneg v), hj] using PiLp.norm_apply_le v ⟨0, hn⟩)
      let r0 := ρ α hα y; have hr0 : 0 < r0 := hc.trans_le (hρ y hyα)
      let p := -(2 * cos (2 * θ y) * j v * (aC α y ^ 2 / (4 * r0)))
      let q := cos (θ y) * j v * (sqrt 2 * aC α y)
      have hF : F y v = p • τv α hα y + q • ζv α hα y := by
        simp only [F, hPe α hα y hyα, hQe α hα y hyα, smul_neg, neg_smul, smul_smul, p, q, r0]
      have h2 : ‖F y v‖ ^ 2 = p ^ 2 + q ^ 2 := by
        rw [hF]; simpa using horth (v := 0) (hτn y hyα) (hζn y hyα) (hτζ y hyα)
          (inner_zero_left _) (inner_zero_left _)
      have hq : q ^ 2 = 2 * cos (θ y) ^ 2 * (aC α y ^ 2 * j v ^ 2) := by
        simp only [q, mul_pow, sq_sqrt zero_le_two]; ring
      have := (haC α y).1; have := (haC α y).2; have : c_min ≤ r0 := hρ y hyα
      have h4 : p ^ 2 ≤ M_a ^ 2 / (4 * c_min ^ 2) * (aC α y ^ 2 * j v ^ 2) := by
        rw [show p ^ 2 = cos (2 * θ y) ^ 2 * (aC α y ^ 2 / (4 * r0 ^ 2)) *
            (aC α y ^ 2 * j v ^ 2) by simp only [p]; field_simp; ring,
          ← one_mul (M_a ^ 2 / (4 * c_min ^ 2))]; gcongr; exact cos_sq_le_one _
      have h5 : ‖fderiv ℝ u y v + F y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 - Sa y * v ⟨0, hn⟩ ^ 2 =
          p ^ 2 := by
        rw [h0, norm_add_sq_real, h2, hF, inner_add_right, inner_smul_right, inner_smul_right,
          huζ y hyα v, huτ y hyα v, hq]
        dsimp only [p, r0, ρ]; rw [hj, cos_two_mul]; field_simp [(hc.trans_le (hρ y hyα)).ne']; ring
      refine ⟨?_, by rw [h5]; exact sq_nonneg _,
        by rw [h5, h0, mul_assoc]; exact h4.trans (by gcongr)⟩
      have h1 : p ^ 2 ≤ 1 / 4 * (M_a ^ 2 * ‖v‖ ^ 2) := h4.trans
        (by rw [show (1 / 4 : ℝ) = c_min ^ 2 / (4 * c_min ^ 2) by field_simp]; gcongr)
      have h3 : q ^ 2 ≤ 2 * 1 * (M_a ^ 2 * ‖v‖ ^ 2) := by rw [hq]; gcongr; exact cos_sq_le_one _
      nlinarith only [h2, h1, h3, norm_nonneg (F y v), mul_nonneg hMa_nn (norm_nonneg v),
        show (3 / 2 * M_a * ‖v‖) ^ 2 = 9 / 4 * (M_a ^ 2 * ‖v‖ ^ 2) by ring]
    else by
      push Not at hex
      have h0 : ∀ α ∈ A, y ∉ gridCubeClosed δ α := fun α hα h ↦
        hex α hα (gridCubeClosed_subset_open hδ α h)
      have h1 : Sa y = 0 := sum_eq_zero fun α hα ↦ by
        simp [aC, gridPhi_eq_zero_of_notMem_closed hδ α (h0 α hα)]
      simpa [F, hPc y h0, hQc y h0, h1] using (by positivity : 0 ≤ 3 / 2 * M_a * ‖v‖)
  have hloc α (hα : α ∈ A) y₁ (hy₁ : y₁ ∈ gridCubeClosed δ α) y₂ (h1 : ‖y₂ - y₁‖ < r₀)
      (hne : y₁ ≠ y₂) : u_new y₁ ≠ u_new y₂ := by
    have hm1 := gridCubeClosed_subset_mid hδ α hy₁; have ho1 := gridCubeMid_subset_open hδ α hm1
    have hm2 := mem_gridCubeMid_of_mem_closed_of_norm_sub_le hy₁ (h1.le.trans (min_le_right _ _))
    obtain ⟨_, _, _, hρ, hτn, hζn, hτζ, huζ, huτ⟩ := hsp α hα; let Δ := y₂ - y₁
    let M := fderiv ℝ u y₁ Δ + ((sin (2 * θ y₂) - sin (2 * θ y₁)) / lam) • P y₁ +
      ((sin (θ y₂) - sin (θ y₁)) / lam) • Q y₁
    let Ru := u y₂ - u y₁ - fderiv ℝ u y₁ Δ
    let Rs := lam⁻¹ • sin (2 * θ y₂) • (P y₂ - P y₁) + lam⁻¹ • sin (θ y₂) • (Q y₂ - Q y₁)
    have hsp0 : u_new y₂ - u_new y₁ = M + Ru + Rs := by
      simp only [u_new, h, M, Ru, Rs, Δ, smul_sub, sub_smul, div_eq_inv_mul, mul_smul, one_mul]
      abel
    let r1 := ρ α hα y₁; have hr1 : 0 < r1 := hc.trans_le (hρ y₁ ho1)
    let d := (sin (2 * θ y₂) - sin (2 * θ y₁)) / lam * (aC α y₁ ^ 2 / (4 * r1))
    let vp := fderiv ℝ u y₁ Δ - (j Δ * r1) • τv α hα y₁
    have h2 : inner ℝ vp (τv α hα y₁) = 0 := by
      dsimp only [vp, r1]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, huτ y₁ ho1 Δ,
        real_inner_self_eq_norm_sq, hτn y₁ ho1, hj]; ring
    have h3 : inner ℝ vp (ζv α hα y₁) = 0 := by
      dsimp only [vp]
      rw [inner_sub_left, inner_smul_left, huζ y₁ ho1 Δ, hτζ y₁ ho1, mul_zero, sub_self]
    let s := j Δ * r1 - d; let t := (sin (θ y₂) - sin (θ y₁)) / lam * (sqrt 2 * aC α y₁)
    have h4 : ‖M‖ ^ 2 = ‖vp‖ ^ 2 + s ^ 2 + t ^ 2 := by
      rw [show M = vp + (s • τv α hα y₁ + t • ζv α hα y₁) by
        simp only [M, hPe α hα y₁ ho1, hQe α hα y₁ ho1, vp, s, t, d, r1, smul_neg, neg_smul,
          smul_smul, sub_smul]; abel]
      exact horth (hτn y₁ ho1) (hζn y₁ ho1) (hτζ y₁ ho1) h2 h3
    have h5 : ‖fderiv ℝ u y₁ Δ‖ ^ 2 = ‖vp‖ ^ 2 + (j Δ * r1) ^ 2 := by
      rw [show fderiv ℝ u y₁ Δ = vp + ((j Δ * r1) • τv α hα y₁ + (0 : ℝ) • ζv α hα y₁) by
        simp [vp], horth (hτn y₁ ho1) (hζn y₁ ho1) (hτζ y₁ ho1) h2 h3]; ring
    have h6 : |d| ≤ 1 / 2 * |j Δ * r1| := by
      have hl := lipschitzWith_sin.dist_le_mul (2 * θ y₂) (2 * θ y₁)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, show 2 * θ y₂ - 2 * θ y₁ =
        2 * lam * j Δ by simp only [θ, Δ, map_sub]; ring, abs_mul, abs_two, abs_of_pos hl0] at hl
      have := (haC α y₁).1
      rw [abs_mul, abs_div, abs_of_pos hl0,
        abs_of_nonneg (by positivity : 0 ≤ aC α y₁ ^ 2 / (4 * r1))]
      calc _ ≤ (2 * |j Δ|) * (r1 ^ 2 / (4 * r1)) := by
            gcongr
            · exact (div_le_iff₀ hl0).mpr (by linarith only [hl])
            · exact ((haC α y₁).2.trans hMa_le).trans (hρ y₁ ho1)
        _ = _ := by rw [abs_mul, abs_of_pos hr1]; field_simp; ring
    have h7 : 1 / 4 * (j Δ * r1) ^ 2 ≤ s ^ 2 := by
      have h1 : |j Δ * r1| ≤ |s| + |d| := by simpa [s] using abs_add_le s d
      have h2 := pow_le_pow_left₀ (by positivity)
        (show 1 / 2 * |j Δ * r1| ≤ |s| by linarith only [h1, h6]) 2
      simp only [mul_pow, sq_abs] at h2; linarith only [h2]
    have h8 : (c_min / 2 * ‖Δ‖) ^ 2 ≤ ‖M‖ ^ 2 := by
      linarith only [h4, h5, h7, sq_nonneg t, sq_nonneg ‖vp‖,
        show (c_min / 2 * ‖Δ‖) ^ 2 = 1 / 4 * (c_min * ‖Δ‖) ^ 2 by ring,
        pow_le_pow_left₀ (by positivity) (hu_lb y₁ (hcube_sub α hα ho1) Δ) 2]
    have hM : c_min / 2 * ‖Δ‖ ≤ ‖M‖ := by
      nlinarith only [h8, norm_nonneg M, mul_nonneg hc.le (norm_nonneg Δ)]
    have hRu : ‖Ru‖ ≤ c_min / 8 * ‖Δ‖ := by
      have h2 z (hz : z ∈ gridCubeMid δ α ∩ ball y₁ r₀) :=
        (hu.contDiffAt (hB.mem_nhds
          (hcube_sub α hα (gridCubeMid_subset_open hδ α hz.1)))).differentiableAt (by simp)
      have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z ↦ u z - fderiv ℝ u y₁ z)
        (fun z hz ↦ (h2 z hz).sub (fderiv ℝ u y₁).differentiableAt)
        (fun z hz ↦ by
          rw [fderiv_fun_sub (h2 z hz) (fderiv ℝ u y₁).differentiableAt, ContinuousLinearMap.fderiv]
          exact hru y₁ (mem_biUnion hα hm1) z (mem_biUnion hα hz.1)
            ((mem_ball_iff_norm.mp hz.2).trans_le (min_le_left _ _)))
        ((convex_gridCubeMid δ α).inter (convex_ball y₁ r₀))
        ⟨hm1, mem_ball_self hr₀⟩ ⟨hm2, mem_ball_iff_norm.mpr h1⟩
      rwa [show u y₂ - fderiv ℝ u y₁ y₂ - (u y₁ - fderiv ℝ u y₁ y₁) = Ru by
        simp only [Ru, Δ, map_sub]; abel] at h3
    have hRs : ‖Rs‖ ≤ c_min / 8 * ‖Δ‖ :=
      ((hsc (hPl y₁ y₂) (hQl y₁ y₂)).trans_eq (by ring)).trans <| mul_le_mul_of_nonneg_right
        (hlε.trans ((min_le_right _ _).trans (min_le_left _ _))) (norm_nonneg Δ)
    intro heq; have h0 : M + Ru + Rs = 0 := by rw [← hsp0, heq, sub_self]
    have h2 : ‖M‖ ≤ ‖Ru‖ + ‖Rs‖ := by
      rw [show M = -(Ru + Rs) by rw [← sub_zero M, ← h0]; abel, norm_neg]; exact norm_add_le _ _
    nlinarith only [hM, hRu, hRs, h2, hc, norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)]
  have hinj : InjOn u_new K₁ := fun y₁ hy₁ y₂ hy₂ heq ↦ by_contra fun hne ↦
    if h0 : r₀ ≤ ‖y₂ - y₁‖ then by
      have h1 : u y₂ - u y₁ = h y₁ - h y₂ := sub_eq_zero.mp <| by
        rw [show u y₂ - u y₁ - (h y₁ - h y₂) = u_new y₂ - u_new y₁ by dsimp [u_new]; abel,
          heq, sub_self]
      linarith [hdf_le y₁ hy₁ y₂ hy₂ h0, h1 ▸ norm_sub_le (h y₁) (h y₂),
        (hh0 y₁).trans_le (min_le_right _ _), (hh0 y₂).trans_le (min_le_right _ _)]
    else if h1 : ∃ α ∈ A, y₁ ∈ gridCubeClosed δ α then
      let ⟨α, hα, hc1⟩ := h1; hloc α hα y₁ hc1 y₂ (not_le.mp h0) hne heq
    else if h2 : ∃ α ∈ A, y₂ ∈ gridCubeClosed δ α then
      let ⟨α, hα, hc2⟩ := h2
      hloc α hα y₂ hc2 y₁ (by rw [norm_sub_rev]; exact not_le.mp h0) (Ne.symm hne) heq.symm
    else by
      push Not at h1 h2
      simp only [u_new, h, hPc y₁ h1, hQc y₁ h1, hPc y₂ h2, hQc y₂ h2, smul_zero, add_zero] at heq
      exact hne (hu_inj hy₁ hy₂ heq)
  have hrem y v : |2 * inner ℝ (fderiv ℝ u y v + F y v) (G y v) + ‖G y v‖ ^ 2| ≤ τ * ‖v‖ ^ 2 :=
    if hyK : y ∈ K then by
      have h1 : ‖fderiv ℝ u y v + F y v‖ ≤ (Mu + 3 / 2 * M_a) * ‖v‖ := by
        linarith only [norm_add_le (fderiv ℝ u y v) (F y v),
          hop v ((hM0 y hyK).trans (le_max_left M0 0)), (hFG y v).1]
      have h2 : ε ≤ 1 := (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
      have h3 : (2 * (Mu + 3 / 2 * M_a) + 1) * ε ≤ τ := (le_div_iff₀' (by positivity)).mp <|
        (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_right _ _)
      have h4 := hG y v
      calc _ ≤ |2 * inner ℝ (fderiv ℝ u y v + F y v) (G y v)| + |‖G y v‖ ^ 2| := abs_add_le _ _
        _ ≤ 2 * (((Mu + 3 / 2 * M_a) * ‖v‖) * (ε * ‖v‖)) + (ε * ‖v‖) ^ 2 := by
            rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖G y v‖)]
            gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        _ = (2 * (Mu + 3 / 2 * M_a) * ε + ε ^ 2) * ‖v‖ ^ 2 := by ring
        _ ≤ τ * ‖v‖ ^ 2 := by gcongr; nlinarith only [hε, h2, h3]
    else by
      rw [show G y v = 0 by simp [G, (hPK y hyK).2, (hQK y hyK).2]]
      simpa using (by positivity : 0 ≤ τ * ‖v‖ ^ 2)
  have hsq y (hy : y ∈ B) v : ‖fderiv ℝ u_new y v‖ ^ 2 = ‖fderiv ℝ u y v + F y v‖ ^ 2 +
      (2 * inner ℝ (fderiv ℝ u y v + F y v) (G y v) + ‖G y v‖ ^ 2) := by
    rw [hfd y hy v, norm_add_sq_real]; ring
  refine ⟨u_new, hu.add ((hst 2 hPs).1.add (hst 1 hQs).1).contDiffOn,
    fun y hy ↦ by simp [u_new, h, (hPK y hy).1, (hQK y hy).1], hinj,
    fun y ↦ by simpa [u_new] using (hh0 y).trans_le (min_le_left _ _),
    fun y hy ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [sub_apply, hfd y hy v, add_assoc, add_sub_cancel_left]
      have h1 := (norm_add_le (F y v) (G y v)).trans (add_le_add (hFG y v).1 (hG y v))
      nlinarith only [h1, show ε ≤ η from min_le_left _ _, norm_nonneg v],
    fun y hy v ↦ ?_, fun y hy v ↦ ?_⟩
  · obtain ⟨_, h1, h2⟩ := hFG y v; have h3 := abs_le.mp (hrem y v)
    have h4 : 0 ≤ M_a ^ 2 / (4 * c_min ^ 2) * Sa y * ‖v‖ ^ 2 := by positivity
    dsimp only [Sa, aC] at h1 h2 h4
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3.1, h3.2, h4, hsq y hy v]
  · have h1 := (hFG y v).2.1; have h2 : 0 ≤ Sa y * v ⟨0, hn⟩ ^ 2 := by positivity
    dsimp only [Sa, aC] at h1 h2; linarith only [h1, h2, (abs_le.mp (hrem y v)).1, hsq y hy v]

theorem exists_euclideanPrimitiveStep {n N : ℕ} (hn : 0 < n) (hN : n + 1 ≤ N)
    {B K K₁ : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B) (hK : IsCompact K)
    (hK₁ : IsCompact K₁) (hKB : K ⊆ B) (hK₁B : K₁ ⊆ B)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hu : ContDiffOn ℝ ∞ u B)
    (hu_inj : Set.InjOn u K₁) {c_min c_lb : ℝ} (hc : 0 < c_min) (hc_lt : c_min < c_lb)
    (hu_lb : ∀ y ∈ B, ∀ v, c_lb * ‖v‖ ≤ ‖fderiv ℝ u y v‖) {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ContDiff ℝ ∞ a) (ha_supp : tsupport a ⊆ K) (ha_nn : ∀ y, 0 ≤ a y) {M_a : ℝ}
    (hMa_nn : 0 ≤ M_a) (hMa_small : M_a ≤ c_min / (16 * (2 : ℝ) ^ n)) (ha_bd : ∀ y, a y ≤ M_a)
    {ν τ η : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ u_new : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N),
      ContDiffOn ℝ ∞ u_new B ∧ (∀ y, y ∉ K → u_new y = u y) ∧ Set.InjOn u_new K₁ ∧
      (∀ y, ‖u_new y - u y‖ < ν) ∧
      (∀ y ∈ B, ‖fderiv ℝ u_new y - fderiv ℝ u y‖ ≤ (2 : ℝ) ^ n * ((3 / 2 : ℝ) * M_a) + η) ∧
      (∀ y ∈ B, ∀ v, |‖fderiv ℝ u_new y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 - a y ^ 2 * v ⟨0, hn⟩ ^ 2| ≤
        ((M_a ^ 2 / (4 * c_min ^ 2)) * a y ^ 2 + τ) * ‖v‖ ^ 2) ∧
      (∀ y ∈ B, ∀ v, ‖fderiv ℝ u y v‖ ^ 2 - τ * ‖v‖ ^ 2 ≤ ‖fderiv ℝ u_new y v‖ ^ 2) := by
  classical
  let p2 : ℝ := (2 : ℝ) ^ n; have hp2 : 0 < p2 := by positivity
  have hMa : M_a ≤ c_min := hMa_small.trans ((div_le_iff₀ (by positivity)).mpr
    (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]))
  obtain ⟨r₁, hr₁, hK₂⟩ := hK.exists_cthickening_subset_open hB hKB
  obtain ⟨r₂, hr₂, huc⟩ := unif_fderiv hB hK.cthickening hK₂ hu hc
  let r := min r₁ (r₂ / 2); have hr : 0 < r := lt_min hr₁ (by linarith)
  have hm {y z} (hy : y ∈ K) (hd : ‖z - y‖ ≤ r) := mem_cthickening_of_dist_le z y r₁ K hy
    (by rw [dist_eq_norm]; exact hd.trans (min_le_left _ _))
  let δ := r / (2 * sqrt n); have hδ : 0 < δ := by positivity
  have hd : sqrt n * (3 / 2 * δ) ≤ r := by
    have : (0 : ℝ) < sqrt n := by positivity
    dsimp only [δ]; field_simp; linarith
  obtain ⟨A, hAm, _, hAs⟩ := exists_finset_gridPhi_sum_sq_eq_one hδ hK
  let yC α := if h : α ∈ A then (hAm α h).choose else 0
  have hyC α (h : α ∈ A) : yC α ∈ gridCubeOpen δ α ∧ yC α ∈ K := by
    simp only [yC, h, ↓reduceDIte]; exact (hAm α h).choose_spec
  have hAsb α (hα : α ∈ A) : gridCubeOpen δ α ⊆ B := fun y hy ↦
    hK₂ (hm (hyC α hα).2 ((norm_sub_le_of_mem_gridCubeOpen hδ hy (hyC α hα).1).trans hd))
  have hwu α := exists_unit_orth_range hN (fderiv ℝ u (yC α)); let w α := (hwu α).choose
  have hwd α v : 1 ≤ ‖w α - fderiv ℝ u (yC α) v‖ := by
    have : ‖w α - fderiv ℝ u (yC α) v‖ ^ 2 = 1 + ‖fderiv ℝ u (yC α) v‖ ^ 2 := by
      rw [norm_sub_rev, norm_sub_sq_real, (hwu α).choose_spec.1, (hwu α).choose_spec.2 v]; ring
    nlinarith only [this, norm_nonneg (w α - fderiv ℝ u (yC α) v), sq_nonneg ‖fderiv ℝ u (yC α) v‖]
  let ν₀ := ν / (2 * p2); let τ₀ := min (τ / p2) (((c_lb ^ 2 - c_min ^ 2) / 2) / p2)
  let η₀ := min (η / p2) ((c_min / 32) / p2); have hgap : 0 < c_lb ^ 2 - c_min ^ 2 := by nlinarith
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (by positivity)
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hpm {x y : ℝ} : p2 * min (x / p2) (y / p2) ≤ x ∧ p2 * min (x / p2) (y / p2) ≤ y :=
    ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) hp2.le).trans_eq (by field_simp),
     (mul_le_mul_of_nonneg_left (min_le_right _ _) hp2.le).trans_eq (by field_simp)⟩
  have hτ1 : p2 * τ₀ ≤ τ := hpm.1; have hτ2 : p2 * τ₀ ≤ (c_lb ^ 2 - c_min ^ 2) / 2 := hpm.2
  have hη1 : p2 * η₀ ≤ η := hpm.1; have hη2 : p2 * η₀ ≤ c_min / 32 := hpm.2
  have hηb : p2 * (3 / 2 * M_a + η₀) ≤ c_min / 8 := by
    nlinarith [hMa_small, hη2, show p2 * (c_min / (16 * p2)) = c_min / 16 by field_simp]
  let Φ (S : Finset (Fin n → Bool)) y :=
    ∑ α ∈ A.filter (fun α ↦ gridColor α ∈ S), (gridPhi δ α y * a y) ^ 2
  have hstep (S : Finset (Fin n → Bool)) :
      ∃ u₁, ContDiffOn ℝ ∞ u₁ B ∧ (∀ y ∉ K, u₁ y = u y) ∧ InjOn u₁ K₁ ∧
        (∀ y, ‖u₁ y - u y‖ ≤ (S.card : ℝ) * ν₀) ∧
        (∀ y ∈ B, ‖fderiv ℝ u₁ y - fderiv ℝ u y‖ ≤ (S.card : ℝ) * (3 / 2 * M_a + η₀)) ∧
        (∀ y ∈ B, ∀ v, |‖fderiv ℝ u₁ y v‖ ^ 2 - ‖fderiv ℝ u y v‖ ^ 2 - Φ S y * v ⟨0, hn⟩ ^ 2| ≤
          ((M_a ^ 2 / (4 * c_min ^ 2)) * Φ S y + (S.card : ℝ) * τ₀) * ‖v‖ ^ 2) ∧
        (∀ y ∈ B, ∀ v, ‖fderiv ℝ u y v‖ ^ 2 - (S.card : ℝ) * τ₀ * ‖v‖ ^ 2 ≤
          ‖fderiv ℝ u₁ y v‖ ^ 2) := Finset.induction_on S
    ⟨u, hu, fun _ _ ↦ rfl, hu_inj, fun _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ _ ↦ by simp [Φ], fun _ _ _ ↦ by simp⟩
    fun col S hcs ⟨u₁, h1, h2, h3, h4, h5, h6, h7⟩ ↦ by
    have hSc : (S.card : ℝ) ≤ p2 := by
      dsimp only [p2]; exact_mod_cast (card_le_univ S).trans_eq (by simp)
    have hlb y (hy : y ∈ B) v : c_min * ‖v‖ ≤ ‖fderiv ℝ u₁ y v‖ := by
      have h8 : (S.card : ℝ) * τ₀ ≤ c_lb ^ 2 - c_min ^ 2 := by nlinarith only [hSc, hτ₀, hτ2, hgap]
      have h9 : (c_min * ‖v‖) ^ 2 ≤ ‖fderiv ℝ u₁ y v‖ ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (by nlinarith [norm_nonneg v]) (hu_lb y hy v) 2,
          mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖v‖), h7 y hy v]
      nlinarith only [h9, norm_nonneg (fderiv ℝ u₁ y v), mul_nonneg hc.le (norm_nonneg v)]
    let Ac := A.filter fun α ↦ gridColor α = col
    have hhw α (hα : α ∈ Ac) y (hy : y ∈ gridCubeOpen δ α) v : 1 / 2 ≤ ‖w α - fderiv ℝ u₁ y v‖ := by
      have hαA := (mem_filter.mp hα).1
      have h8 := (norm_sub_le_of_mem_gridCubeOpen hδ hy (hyC α hαA).1).trans hd
      have h9 := huc (yC α) (self_subset_cthickening K (hyC α hαA).2) y
        (hm (hyC α hαA).2 h8) (h8.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
      have h0 := (h5 y (hAsb α hαA hy)).trans
        ((mul_le_mul_of_nonneg_right hSc (by positivity)).trans hηb)
      have ht := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ u₁ y) (fderiv ℝ u y)
        (fderiv ℝ u (yC α))
      linarith [dist_range_ge_of_norm_sub_le hc le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hlb y (hAsb α hαA hy)) (hwu α).choose_spec.1 (hwd α) (by linarith) v]
    obtain ⟨u₂, g1, g2, g3, g4, g5, g6, g7⟩ :=
      exists_colorSubstep_corrugation hn hB hK hK₁ hKB hK₁B h1 h3 hc hlb hδ
        (fun α hα ↦ (mem_filter.mp hα).2) (fun α hα ↦ hAsb α (mem_filter.mp hα).1)
        hhw ha_sm ha_supp ha_nn hMa_nn hMa ha_bd (by positivity : 0 < ν₀) hτ₀ hη₀
    have h8 : ((insert col S).card : ℝ) = (S.card : ℝ) + 1 := by simp [hcs]
    have h9 y : Φ (insert col S) y = ∑ α ∈ Ac, (gridPhi δ α y * a y) ^ 2 + Φ S y := by
      simp only [Φ, Ac, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun α _ ↦ by by_cases h1 : gridColor α = col <;> simp [h1, hcs]
    refine ⟨u₂, g1, fun y hy ↦ (g2 y hy).trans (h2 y hy), g3,
      fun y ↦ by
        rw [h8]; linarith [norm_sub_le_norm_sub_add_norm_sub (u₂ y) (u₁ y) (u y), g4 y, h4 y],
      fun y hy ↦ by
        rw [h8]
        linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ u₂ y) (fderiv ℝ u₁ y) (fderiv ℝ u y),
          g5 y hy, h5 y hy],
      fun y hy v ↦ ?_,
      fun y hy v ↦ by rw [h8, add_mul, add_mul, one_mul]; linarith [h7 y hy v, g7 y hy v]⟩
    rw [h8, h9 y, abs_le]; have ha1 := abs_le.mp (g6 y hy v); have ha2 := abs_le.mp (h6 y hy v)
    simp only [add_mul, mul_add, one_mul] at ha1 ha2 ⊢; constructor <;> linarith
  obtain ⟨u₁, h1, h2, h3, h4, h5, h6, h7⟩ := hstep Finset.univ
  rw [show ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = p2 by simp [p2]] at h4 h5 h6 h7
  have h9 y : Φ Finset.univ y = a y ^ 2 := by
    simp only [Φ, sum_filter, Finset.mem_univ, ↓reduceIte, mul_pow, ← sum_mul]
    exact if hy : y ∈ K then by rw [hAs y hy, one_mul]
      else by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ha_supp h)]
  refine ⟨u₁, h1, h2, h3,
    fun y ↦ (h4 y).trans_lt (by dsimp only [ν₀]; field_simp; linarith),
    fun y hy ↦ by linarith [h5 y hy, mul_add p2 (3 / 2 * M_a) η₀, hη1],
    fun y hy v ↦ (h9 y ▸ h6 y hy v).trans (by gcongr),
    fun y hy v ↦ by nlinarith only [h7 y hy v, hτ1, sq_nonneg ‖v‖]⟩

end TauCeti.NashKuiper

end
