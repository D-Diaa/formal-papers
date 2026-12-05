module

public import PaperLib.Geometry.StrebelDessinModuli.ConeRingDomains

/-!
# Inverse Correspondence Between `(3π, 3π, 3π, 3π)` Cone Metrics and Strebel Differentials

Establishes both existence and uniqueness of the unit-residue four-simple-zero Jenkins--Strebel
quadratic differential `strebelOfConeMetric g` whose canonical cone spherical metric equals a given
`g : FourThreePiConeMetric`, together with its Möbius equivariance and a reusable meromorphic
rigidity theorem for `SlitDevAtlas`.

## Main declarations

* `SlitDevAtlas.isDiagOrAntiDiag_conj_of_meromorphic_eqOn_ball`: if a globally meromorphic
  quadratic differential agrees with `quadDiffOfDev (W • B.f)` on a ball in the slit plane, then
  all four conjugated monodromies `(B.conj W hW).R i` are diagonal or anti-diagonal and the
  differential has the same meromorphic germs and orders everywhere as `(B.conj W hW).quadDiff`.
* `SlitDevAtlas.quadDiff_diag_residue`: at a diagonal cone point `B.s i`, `B.quadDiff` has
  quadratic residue `-9 / (16 π²)`.
* `eq_of_strebelConeMetric_eq`: injectivity of `strebelConeMetric`.
* `exists_strebel_of_coneMetric`: surjectivity of `strebelConeMetric`.
* `strebelOfConeMetric`: exact two-sided Möbius-equivariant inverse of `strebelConeMetric`.
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups
open PaperLib.Geometry.StrebelDessinModuli

namespace TauCeti.RiemannSurface

/-! ### 1. Meromorphic Identity Helpers and Spherical Developing Map Lemmas -/

private lemma meromorphicOn_quadDiffOfDev {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) (hρ : ∀ z ∈ U, 0 < ρ z) :
    MeromorphicOn (quadDiffOfDev f) U := by
  intro z hz
  by_cases hpol : f z = ((0 : ℂ) : OnePoint ℂ) ∨ f z = ∞
  · obtain ⟨_, g, hg_an, _, hev⟩ := quadDiffOfDev_pole_at_zero_or_infty hUo hf hz (hρ z hz) hpol
    exact _root_.MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-2, g, hg_an, hev⟩
  · push Not at hpol
    exact (quadDiffOfDev_analyticAt_ne_zero hUo hf hz (hρ z hz) hpol.2 hpol.1).1.meromorphicAt

private lemma meromorphicOn_coeff_affineChart {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : ∀ x : OnePoint ℂ, q.MeromorphicAt x) (U : Set ℂ) :
    MeromorphicOn (q.coeff affineChart) U := fun z _ ↦ by
  have hm := (QuadraticDifferential.meromorphicAt_def q (z : OnePoint ℂ)).mp (hq (z : OnePoint ℂ))
  simpa only [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hm

private lemma meromorphicOn_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {U : Set ℂ}
    (hUc : IsConnected U) (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq : f =ᶠ[𝓝[≠] z₀] g) :
    ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g := by
  have hsub : MeromorphicOn (f - g) U := hf.sub hg
  have htop : _root_.meromorphicOrderAt (f - g) z₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact heq.mono fun t ht ↦ sub_eq_zero.mpr ht
  intro z hz
  have htop_z : _root_.meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hne
    exact (hsub.exists_meromorphicOrderAt_ne_top_iff_forall hUc).mp ⟨⟨z, hz⟩, hne⟩ ⟨z₀, hz₀⟩ htop
  exact (meromorphicOrderAt_eq_top_iff.mp htop_z).mono fun t ht ↦ sub_eq_zero.mp ht

private lemma exists_nonpolar_in_open {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hUo : IsOpen U) (hVo : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hf : IsSphericalDevMap ρ f U) (hρ : ∀ z ∈ U, 0 < ρ z) :
    ∃ z ∈ V, f z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f z ≠ ∞ := by
  obtain ⟨z₁, hz₁⟩ := hVne
  by_cases hpol : f z₁ = ((0 : ℂ) : OnePoint ℂ) ∨ f z₁ = ∞
  · obtain ⟨havoid, _⟩ := quadDiffOfDev_pole_at_zero_or_infty hUo hf (hVU hz₁)
      (hρ z₁ (hVU hz₁)) hpol
    have hmem : V ∩ {w : ℂ | f w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f w ≠ ∞} ∈ 𝓝[≠] z₁ :=
      Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hz₁)) havoid
    obtain ⟨z, hzV, hzne⟩ := Filter.Eventually.exists hmem
    exact ⟨z, hzV, hzne⟩
  · push Not at hpol
    exact ⟨z₁, hz₁, hpol⟩

private lemma exists_two_nonpolar_in_open {ρ : ℂ → ℝ} {f₁ f₂ : ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hUo : IsOpen U) (hVo : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hf₁ : IsSphericalDevMap ρ f₁ U) (hf₂ : IsSphericalDevMap ρ f₂ U)
    (hρ : ∀ z ∈ U, 0 < ρ z) :
    ∃ z ∈ V, f₁ z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f₁ z ≠ ∞ ∧
      f₂ z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f₂ z ≠ ∞ := by
  obtain ⟨z₁, hz₁, hf₁0, hf₁inf⟩ := exists_nonpolar_in_open hUo hVo hVne hVU hf₁ hρ
  let V' : Set ℂ := V ∩ f₁ ⁻¹' ({((0 : ℂ) : OnePoint ℂ)}ᶜ ∩ {∞}ᶜ)
  have hV'o : IsOpen V' := by
    have hcont : ContinuousOn f₁ V := (hf₁.1.mono hVU).continuousOn
    exact hcont.isOpen_inter_preimage hVo (isOpen_ne.inter isOpen_ne)
  have hV'ne : V'.Nonempty := ⟨z₁, hz₁, hf₁0, hf₁inf⟩
  obtain ⟨z, hzV', hf₂0, hf₂inf⟩ :=
    exists_nonpolar_in_open hUo hV'o hV'ne (inter_subset_left.trans hVU) hf₂ hρ
  exact ⟨z, hzV'.1, hzV'.2.1, hzV'.2.2, hf₂0, hf₂inf⟩

private lemma coeff_invChart_eventuallyEq_of_affineChart
    {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    (hq₁ : ∀ x : OnePoint ℂ, q₁.MeromorphicAt x) (hq₂ : ∀ x : OnePoint ℂ, q₂.MeromorphicAt x)
    (haff : ∀ z : ℂ, q₁.coeff affineChart =ᶠ[𝓝[≠] z] q₂.coeff affineChart) :
    q₁.coeff invChart =ᶠ[𝓝[≠] (0 : ℂ)] q₂.coeff invChart := by
  have hm₁ : _root_.MeromorphicAt (q₁.coeff invChart) 0 := by
    have h := (QuadraticDifferential.meromorphicAt_def q₁ ∞).mp (hq₁ ∞)
    simpa only [OnePoint.chartAt_infty, OnePoint.invChart_infty] using h
  have hm₂ : _root_.MeromorphicAt (q₂.coeff invChart) 0 := by
    have h := (QuadraticDifferential.meromorphicAt_def q₂ ∞).mp (hq₂ ∞)
    simpa only [OnePoint.chartAt_infty, OnePoint.invChart_infty] using h
  rcases (hm₁.sub hm₂).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exact hzero.mono fun w hw ↦ sub_eq_zero.mp hw
  · exfalso
    rw [Filter.Eventually, mem_nhdsWithin_iff] at hne
    obtain ⟨r, hr, hsub⟩ := hne
    let u₀ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hu₀_ne : u₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hcont_inv : ContinuousAt (fun v : ℂ ↦ v⁻¹) u₀⁻¹ := continuousAt_inv₀ (inv_ne_zero hu₀_ne)
    have hmem_ball : (fun v : ℂ ↦ v⁻¹) ⁻¹' (ball (0 : ℂ) r \ {0}) ∈ 𝓝 u₀⁻¹ := by
      refine hcont_inv.preimage_mem_nhds ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ?_)
      rw [inv_inv]
      refine ⟨?_, hu₀_ne⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hev : ∀ᶠ v in 𝓝[≠] u₀⁻¹, v⁻¹ ∈ ball (0 : ℂ) r \ {0} ∧
        q₁.coeff affineChart v = q₂.coeff affineChart v :=
      Filter.Eventually.and (nhdsWithin_le_nhds hmem_ball) (haff u₀⁻¹)
    obtain ⟨v, ⟨hv_ball, hv_inv_ne⟩, hv_eq⟩ := hev.exists
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_inv_ne (by simp [h0])
    have hinv_mem :
        (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
      have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ)
      rwa [OnePoint.chartAt_infty] at h
    have hv_aff_src :
        (v : OnePoint ℂ) ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty v
    have hv_inv_src :
        (v : OnePoint ℂ) ∈ (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]; exact fun h ↦ hv_ne (OnePoint.coe_injective h)
    have htr₁ := q₁.coeff_eq_coeff_mul_deriv_sq affineChart_mem_maxAtlas hinv_mem
      hv_aff_src hv_inv_src
    have htr₂ := q₂.coeff_eq_coeff_mul_deriv_sq affineChart_mem_maxAtlas hinv_mem
      hv_aff_src hv_inv_src
    rw [OnePoint.affineChart_coe, OnePoint.invChart_coe] at htr₁ htr₂
    have hne_v : q₁.coeff invChart v⁻¹ - q₂.coeff invChart v⁻¹ ≠ 0 :=
      hsub ⟨hv_ball, hv_inv_ne⟩
    exact hne_v (sub_eq_zero.mpr (by rw [htr₁, htr₂, hv_eq]))

private lemma order_eq_of_affineChart_eventuallyEq {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    (hq₁ : ∀ x : OnePoint ℂ, q₁.MeromorphicAt x) (hq₂ : ∀ x : OnePoint ℂ, q₂.MeromorphicAt x)
    (haff : ∀ z : ℂ, q₁.coeff affineChart =ᶠ[𝓝[≠] z] q₂.coeff affineChart) (x : OnePoint ℂ) :
    q₁.order x = q₂.order x := by
  cases x with
  | coe z =>
    rw [QuadraticDifferential.order_def, QuadraticDifferential.order_def,
      OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    exact _root_.meromorphicOrderAt_congr (haff z)
  | infty =>
    rw [QuadraticDifferential.order_def, QuadraticDifferential.order_def,
      OnePoint.chartAt_infty, OnePoint.invChart_infty]
    exact _root_.meromorphicOrderAt_congr (coeff_invChart_eventuallyEq_of_affineChart hq₁ hq₂ haff)

private lemma quadDiff_eq_of_affineChart_eventuallyEq {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    (hq₁ : ∀ x : OnePoint ℂ, q₁.MeromorphicAt x) (hq₂ : ∀ x : OnePoint ℂ, q₂.MeromorphicAt x)
    (hhol₁ : ∀ x : OnePoint ℂ, 0 ≤ q₁.order x → q₁.HolomorphicAt x)
    (hhol₂ : ∀ x : OnePoint ℂ, 0 ≤ q₂.order x → q₂.HolomorphicAt x)
    (hzero₁ : ∀ x : OnePoint ℂ, q₁.order x < 0 → q₁ x = 0)
    (hzero₂ : ∀ x : OnePoint ℂ, q₂.order x < 0 → q₂ x = 0)
    (haff : ∀ z : ℂ, q₁.coeff affineChart =ᶠ[𝓝[≠] z] q₂.coeff affineChart) :
    q₁ = q₂ := by
  have hinv := coeff_invChart_eventuallyEq_of_affineChart hq₁ hq₂ haff
  have hord := order_eq_of_affineChart_eventuallyEq hq₁ hq₂ haff
  ext1 x
  by_cases hneg : q₁.order x < 0
  · rw [hzero₁ x hneg, hzero₂ x (hord x ▸ hneg)]
  · push Not at hneg
    have hsub_hol : (q₁ - q₂).HolomorphicAt x :=
      (hhol₁ x hneg).sub (hhol₂ x (hord x ▸ hneg))
    have hsub_top : (q₁ - q₂).order x = ⊤ := by
      cases x with
      | coe z =>
        rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
          QuadraticDifferential.coeff_sub, meromorphicOrderAt_eq_top_iff]
        exact (haff z).mono fun t ht ↦ sub_eq_zero.mpr ht
      | infty =>
        rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
          QuadraticDifferential.coeff_sub, meromorphicOrderAt_eq_top_iff]
        exact hinv.mono fun t ht ↦ sub_eq_zero.mpr ht
    have hsub_zero : (q₁ - q₂) x = 0 :=
      apply_eq_zero_of_holomorphicAt_of_order_eq_top' hsub_hol hsub_top
    exact sub_eq_zero.mp (by simpa using hsub_zero)

private lemma z₀_mem_slitPlaneOf {g : FourThreePiConeMetric} (B : SlitDevAtlas g) :
    B.z₀ ∈ slitPlaneOf B.s B.u := by
  rw [mem_slitPlaneOf_iff]
  intro i hi
  have hneg : B.z₀ - B.s i = -(‖B.s i - B.z₀‖ : ℂ) * B.u i := by
    linear_combination -B.s_sub_z₀ i
  have h1 : (B.z₀ - B.s i) * star (B.u i) = -(‖B.s i - B.z₀‖ : ℂ) := by
    rw [hneg, mul_assoc, B.u_mul_star i, mul_one]
  have hre : 0 ≤ ((B.z₀ - B.s i) * star (B.u i)).re := hi.1
  rw [h1] at hre
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [B.s_dist_pos i]

private lemma starConvex_slitPlaneOf {g : FourThreePiConeMetric} (B : SlitDevAtlas g) :
    StarConvex ℝ B.z₀ (slitPlaneOf B.s B.u) := by
  intro z hz a b ha hb hab hmem
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
  obtain ⟨t, ht, htz⟩ := (mem_coneRay_iff (B.u_norm i)).mp hi
  have hw_sub : a • B.z₀ + b • z - B.z₀ = (b : ℂ) * (z - B.z₀) := by
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    linear_combination B.z₀ * habC
  have hrad : (b : ℂ) * (z - B.z₀) = ((‖B.s i - B.z₀‖ + t : ℝ) : ℂ) * B.u i := by
    push_cast
    linear_combination -hw_sub + htz + B.s_sub_z₀ i
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hbp
    · simp only [Complex.ofReal_zero, zero_mul] at hrad
      have hu_ne : B.u i ≠ 0 := by
        intro h0; have := B.u_norm i; rw [h0, norm_zero] at this; norm_num at this
      have hnz : ((‖B.s i - B.z₀‖ + t : ℝ) : ℂ) * B.u i ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [B.s_dist_pos i])) hu_ne
      exact absurd hrad.symm hnz
    · exact hbp
  have hb_le : b ≤ 1 := by linarith
  have ht' : 0 ≤ (‖B.s i - B.z₀‖ + t) / b - ‖B.s i - B.z₀‖ := by
    rw [sub_nonneg, le_div_iff₀ hb_pos]
    nlinarith [B.s_dist_pos i]
  have hz_ray : z ∈ coneRay (B.s i) (B.u i) := by
    rw [mem_coneRay_iff (B.u_norm i)]
    refine ⟨(‖B.s i - B.z₀‖ + t) / b - ‖B.s i - B.z₀‖, ht', ?_⟩
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hdiv : z - B.z₀ = (((‖B.s i - B.z₀‖ + t) / b : ℝ) : ℂ) * B.u i := by
      apply mul_left_cancel₀ hbC
      rw [hrad, ← mul_assoc]
      congr 1; push_cast; field_simp [hbC]
    push_cast at hdiv ⊢
    linear_combination hdiv - B.s_sub_z₀ i
  exact hz (Set.mem_iUnion.mpr ⟨i, hz_ray⟩)

private lemma exists_log_in_cone_strip {g : FourThreePiConeMetric} (B : SlitDevAtlas g) (i : Fin 4)
    {r : ℝ} {z : ℂ} (hz : z ∈ ball (B.s i) r) (hne : z ≠ B.s i) :
    ∃ w : ℂ, B.s i + Complex.exp w = z ∧ w.re < Real.log r ∧
      B.θ i ≤ w.im ∧ w.im < B.θ i + 2 * Real.pi := by
  have hsub : z - B.s i ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖z - B.s i‖ := norm_pos_iff.mpr hsub
  have hnorm_lt : ‖z - B.s i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let α₀ : ℝ := Complex.arg (z - B.s i)
  let α : ℝ := if B.θ i ≤ α₀ then α₀ else α₀ + 2 * Real.pi
  have hα_lo : B.θ i ≤ α := by
    by_cases h : B.θ i ≤ α₀
    · simp [α, h]
    · simp only [α, h, ↓reduceIte]
      have := Complex.neg_pi_lt_arg (z - B.s i)
      have := (B.θ_mem i).2
      linarith
  have hα_hi : α < B.θ i + 2 * Real.pi := by
    by_cases h : B.θ i ≤ α₀
    · simp only [α, h, ↓reduceIte]
      have := Complex.arg_le_pi (z - B.s i)
      have := (B.θ_mem i).1
      linarith
    · simp only [α, h, ↓reduceIte]
      push Not at h; linarith
  refine ⟨(Real.log ‖z - B.s i‖ : ℂ) + (α : ℂ) * I, ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
    have hexp : Complex.exp ((α : ℂ) * I) = Complex.exp ((α₀ : ℂ) * I) := by
      by_cases h : B.θ i ≤ α₀
      · simp [α, h]
      · simp only [α, h, ↓reduceIte]; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I (z - B.s i)]
    ring
  · simpa using Real.log_lt_log hnorm_pos hnorm_lt
  · simpa using hα_lo
  · simpa using hα_hi

private lemma quadDiff_coeff_at_add_exp_aux {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i)) (i : Fin 4)
    {w : ℂ} (hre : w.re < Real.log B.ε) (hlo : B.θ i ≤ w.im) (hhi : w.im < B.θ i + 2 * Real.pi)
    (hF0 : B.fLoc i w ≠ ((0 : ℂ) : OnePoint ℂ)) (hFinf : B.fLoc i w ≠ ∞) :
    B.quadDiff.coeff affineChart (B.s i + Complex.exp w) =
      -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (affineChart ∘ B.fLoc i) w /
          (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 := by
  rcases eq_or_lt_of_le hlo with hθeq | hθlt
  · have hzH : B.s i + Complex.exp w ∈ coneHalfStrip (B.s i) (B.u i) B.ε := by
      have hexp : (B.s i + Complex.exp w - B.s i) * star (B.u i) = (Real.exp w.re : ℂ) := by
        rw [add_sub_cancel_left, B.u_eq i, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        rw [Complex.ofReal_exp]
        congr 1; apply Complex.ext <;> simp [hθeq]
      change 0 < ((B.s i + Complex.exp w - B.s i) * star (B.u i)).re ∧
        |((B.s i + Complex.exp w - B.s i) * star (B.u i)).im| < B.ε
      rw [hexp]
      exact ⟨by simpa only [Complex.ofReal_re] using Real.exp_pos w.re,
        by simpa only [Complex.ofReal_im, abs_zero] using B.ε_pos⟩
    have hev_F : B.fLoc i =ᶠ[𝓝 w] fun t ↦ B.H i (B.s i + Complex.exp t) := by
      have hopen : IsOpen {t : ℂ | t.re < Real.log B.ε ∧ |t.im - B.θ i| < Real.pi / 4} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
            continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hre, by rw [← hθeq, sub_self, abs_zero]; positivity⟩]
        with t ht
      exact B.F_loc_eq_H i t ht.1 ht.2
    have hself_H : B.fLoc i w = B.H i (B.s i + Complex.exp w) := hev_F.self_of_nhds
    have hH0 : B.H i (B.s i + Complex.exp w) ≠ ((0 : ℂ) : OnePoint ℂ) := hself_H ▸ hF0
    have hHinf : B.H i (B.s i + Complex.exp w) ≠ ∞ := hself_H ▸ hFinf
    have hnp : ¬ B.IsPolar ((B.s i + Complex.exp w : ℂ) : OnePoint ℂ) := by
      rw [B.isPolar_coe_of_mem_halfStrip hR hzH]
      exact fun h ↦ h.elim hH0 hHinf
    rw [B.quadDiff_coeff_eq_H hR hzH hnp,
      ← quadDiffOfDev_comp_add_exp (isOpen_coneHalfStrip (B.s i) (B.u i) B.ε)
        (B.H_dev i).1 hzH hHinf]
    have haff_ev : (affineChart ∘ B.fLoc i) =ᶠ[𝓝 w]
        (affineChart ∘ fun t ↦ B.H i (B.s i + Complex.exp t)) :=
      hev_F.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
    rw [haff_ev.deriv_eq, hself_H]
  · have hzS : B.s i + Complex.exp w ∈ slitPlaneOf B.s B.u := B.add_exp_mem_slitPlane hre hθlt hhi
    have hev_F : B.fLoc i =ᶠ[𝓝 w] fun t ↦ B.f (B.s i + Complex.exp t) := by
      have hopen : IsOpen {t : ℂ | t.re < Real.log B.ε ∧ B.θ i < t.im ∧
          t.im < B.θ i + 2 * Real.pi} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))
      filter_upwards [hopen.mem_nhds ⟨hre, hθlt, hhi⟩] with t ht
      exact B.F_loc_eq_f i t ht.1 ht.2.1 ht.2.2
    have hself_f : B.fLoc i w = B.f (B.s i + Complex.exp w) := hev_F.self_of_nhds
    have hf0 : B.f (B.s i + Complex.exp w) ≠ ((0 : ℂ) : OnePoint ℂ) := hself_f ▸ hF0
    have hfinf : B.f (B.s i + Complex.exp w) ≠ ∞ := hself_f ▸ hFinf
    have hnp : ¬ B.IsPolar ((B.s i + Complex.exp w : ℂ) : OnePoint ℂ) := by
      rw [B.isPolar_coe_of_mem_slitPlane hzS]
      exact fun h ↦ h.elim hf0 hfinf
    rw [B.quadDiff_coeff_eq_f hzS hnp,
      ← quadDiffOfDev_comp_add_exp (isOpen_slitPlaneOf B.s B.u) B.f_dev.1 hzS hfinf]
    have haff_ev : (affineChart ∘ B.fLoc i) =ᶠ[𝓝 w]
        (affineChart ∘ fun t ↦ B.f (B.s i + Complex.exp t)) :=
      hev_F.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
    rw [haff_ev.deriv_eq, hself_f]

/-! ### 2. Reusable Meromorphic Rigidity for `SlitDevAtlas` -/

namespace SlitDevAtlas

/-- If a globally meromorphic quadratic differential `q` agrees with `quadDiffOfDev (W • B.f)` on
a ball inside `slitPlaneOf B.s B.u`, then `B' := B.conj W hW` has all four monodromies diagonal or
anti-diagonal, and `q` has the same meromorphic germs and orders as `B'.quadDiff` everywhere. -/
theorem isDiagOrAntiDiag_conj_of_meromorphic_eqOn_ball
    {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    {W : GL (Fin 2) ℂ} (hW : IsSU2 W)
    {q : QuadraticDifferential (OnePoint ℂ)}
    (hq_mero : ∀ x : OnePoint ℂ, q.MeromorphicAt x)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball z₀ r ⊆ slitPlaneOf B.s B.u)
    (heq : ∀ z ∈ ball z₀ r, q.coeff affineChart z = quadDiffOfDev (fun t ↦ W • B.f t) z) :
    (∀ i : Fin 4, IsDiagOrAntiDiagSU2 ((B.conj W hW).R i)) ∧
    (∀ z : ℂ, q.coeff affineChart =ᶠ[𝓝[≠] z] (B.conj W hW).quadDiff.coeff affineChart) ∧
    (∀ x : OnePoint ℂ, q.order x = (B.conj W hW).quadDiff.order x) := by
  let B' : SlitDevAtlas g := B.conj W hW
  have hB'0 : B'.aInf 0 = 1 := B.conj_A_inf_zero W hW
  have hslit_conn : IsConnected (slitPlaneOf B'.s B'.u) :=
    ((starConvex_slitPlaneOf B').isPathConnected (z₀_mem_slitPlaneOf B')).isConnected
  have hρ_slit : ∀ z ∈ slitPlaneOf B'.s B'.u, 0 < g.1.density z := fun z hz ↦
    g.1.density_pos z (B'.slit_avoid z hz)
  have heq_z₀ : q.coeff affineChart =ᶠ[𝓝[≠] z₀] quadDiffOfDev B'.f :=
    nhdsWithin_le_nhds (Filter.eventually_of_mem (ball_mem_nhds z₀ hr) heq)
  have hq_eq_f : ∀ z ∈ slitPlaneOf B'.s B'.u,
      q.coeff affineChart =ᶠ[𝓝[≠] z] quadDiffOfDev B'.f :=
    meromorphicOn_eventuallyEq_nhdsNE hslit_conn (meromorphicOn_coeff_affineChart hq_mero _)
      (meromorphicOn_quadDiffOfDev (isOpen_slitPlaneOf _ _) B'.f_dev hρ_slit)
      (hsub (mem_ball_self hr)) heq_z₀
  -- Step 1: Propagate across each half-strip to prove `IsDiagOrAntiDiagSU2 (B'.R i)`.
  have hR' : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B'.R i) := by
    intro i
    let U_i : Set ℂ := coneHalfStrip (B'.s i) (B'.u i) B'.ε
    have hUio : IsOpen U_i := isOpen_coneHalfStrip _ _ _
    have hρ_strip : ∀ z ∈ U_i, 0 < g.1.density z := fun z hz ↦
      g.1.density_pos z (B'.halfStrip_avoid i z hz)
    let z_pos : ℂ := B'.s i + ((1 : ℂ) + ((B'.ε / 2 : ℝ) : ℂ) * I) * B'.u i
    have hz_pos_mem : z_pos ∈ coneHalfStripPos (B'.s i) (B'.u i) B'.ε := by
      have h1 : (z_pos - B'.s i) * star (B'.u i) = (1 : ℂ) + ((B'.ε / 2 : ℝ) : ℂ) * I := by
        simp only [z_pos, add_sub_cancel_left]
        rw [mul_assoc, B'.u_mul_star i, mul_one]
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; simp
      · rw [h1]; simp [B'.ε_pos]
      · rw [h1]; simp; linarith [B'.ε_pos]
    have hz_pos_strip : z_pos ∈ U_i :=
      ⟨hz_pos_mem.1, by rw [abs_of_pos hz_pos_mem.2.1]; exact hz_pos_mem.2.2⟩
    have hz_pos_slit : z_pos ∈ slitPlaneOf B'.s B'.u := B'.halfStripPos_sub_slit i hz_pos_mem
    have hUi_conn : IsConnected U_i :=
      ⟨⟨z_pos, hz_pos_strip⟩, (convex_coneHalfStrip (B'.s i) (B'.u i) B'.ε).isPreconnected⟩
    have heq_pos : q.coeff affineChart =ᶠ[𝓝[≠] z_pos] quadDiffOfDev (B'.H i) := by
      refine (hq_eq_f z_pos hz_pos_slit).trans ?_
      filter_upwards [nhdsWithin_le_nhds
        ((isOpen_coneHalfStripPos (B'.s i) (B'.u i) B'.ε).mem_nhds hz_pos_mem)] with t ht
      refine quadDiffOfDev_congr ?_
      filter_upwards [(isOpen_coneHalfStripPos (B'.s i) (B'.u i) B'.ε).mem_nhds ht] with s hs
      exact (B'.H_eq_f_pos i s hs).symm
    have hq_eq_H : ∀ z ∈ U_i, q.coeff affineChart =ᶠ[𝓝[≠] z] quadDiffOfDev (B'.H i) :=
      meromorphicOn_eventuallyEq_nhdsNE hUi_conn (meromorphicOn_coeff_affineChart hq_mero _)
        (meromorphicOn_quadDiffOfDev hUio (B'.H_dev i) hρ_strip) hz_pos_strip heq_pos
    -- Pick a point in `coneHalfStripNeg` where neither `B'.H i` nor `B'.f` is `0` or `∞`.
    let V_neg : Set ℂ := coneHalfStripNeg (B'.s i) (B'.u i) B'.ε
    have hVno : IsOpen V_neg := isOpen_coneHalfStripNeg _ _ _
    have hVn_sub_strip : V_neg ⊆ U_i := fun z hz ↦
      ⟨hz.1, abs_lt.mpr ⟨hz.2.1, lt_trans hz.2.2 B'.ε_pos⟩⟩
    have hVn_sub_slit : V_neg ⊆ slitPlaneOf B'.s B'.u := B'.halfStripNeg_sub_slit i
    let z_neg0 : ℂ := B'.s i + ((1 : ℂ) - ((B'.ε / 2 : ℝ) : ℂ) * I) * B'.u i
    have hVn_ne : V_neg.Nonempty := ⟨z_neg0, by
      have h1 : (z_neg0 - B'.s i) * star (B'.u i) = (1 : ℂ) - ((B'.ε / 2 : ℝ) : ℂ) * I := by
        simp only [z_neg0, add_sub_cancel_left]
        rw [mul_assoc, B'.u_mul_star i, mul_one]
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; simp
      · rw [h1]; simp; linarith [B'.ε_pos]
      · rw [h1]; simp [B'.ε_pos]⟩
    have hρ_neg : ∀ z ∈ V_neg, 0 < g.1.density z := fun z hz ↦ hρ_strip z (hVn_sub_strip hz)
    obtain ⟨z_n, hzn_V, hH0, hHinf, hf0, hfinf⟩ := exists_two_nonpolar_in_open hVno hVno hVn_ne
      Subset.rfl ((B'.H_dev i).mono hVn_sub_strip) (B'.f_dev.mono hVn_sub_slit) hρ_neg
    rcases (B'.R_traceZero i).1 with ⟨a, b, hab, hR_eq⟩
    have hAinf : su2GL a b hab • B'.H i z_n ≠ ∞ := by
      rw [← hR_eq, ← B'.f_eq_R_H_neg i z_n hzn_V]; exact hfinf
    have hAzero : su2GL a b hab • B'.H i z_n ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rw [← hR_eq, ← B'.f_eq_R_H_neg i z_n hzn_V]; exact hf0
    have hder_ne : deriv (affineChart ∘ B'.H i) z_n ≠ 0 := by
      intro h0
      have hmet := (B'.H_dev i).2.1 z_n (hVn_sub_strip hzn_V) hHinf
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hmet
      linarith [hρ_neg z_n hzn_V]
    have hev_ne : quadDiffOfDev (fun t ↦ su2GL a b hab • B'.H i t) =ᶠ[𝓝[≠] z_n]
        quadDiffOfDev (B'.H i) := by
      have hf_RH : quadDiffOfDev (fun t ↦ su2GL a b hab • B'.H i t) =ᶠ[𝓝[≠] z_n]
          quadDiffOfDev B'.f := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [hVno.mem_nhds hzn_V] with t ht
        refine quadDiffOfDev_congr ?_
        filter_upwards [hVno.mem_nhds ht] with s hs
        rw [← hR_eq, ← B'.f_eq_R_H_neg i s hs]
      exact hf_RH.trans
        ((hq_eq_f z_n (hVn_sub_slit hzn_V)).symm.trans (hq_eq_H z_n (hVn_sub_strip hzn_V)))
    have han_L : ContinuousAt (quadDiffOfDev (fun t ↦ su2GL a b hab • B'.H i t)) z_n :=
      (quadDiffOfDev_analyticAt_ne_zero hVno
        (((B'.H_dev i).mono hVn_sub_strip).smul_su2 hVno (isSU2_su2GL a b hab)) hzn_V
        (hρ_neg z_n hzn_V) hAinf hAzero).1.continuousAt
    have han_R : ContinuousAt (quadDiffOfDev (B'.H i)) z_n :=
      (quadDiffOfDev_analyticAt_ne_zero hVno ((B'.H_dev i).mono hVn_sub_strip) hzn_V
        (hρ_neg z_n hzn_V) hHinf hH0).1.continuousAt
    have heq_at : quadDiffOfDev (fun t ↦ su2GL a b hab • B'.H i t) z_n =
        quadDiffOfDev (B'.H i) z_n :=
      tendsto_nhds_unique (han_L.tendsto.mono_left (nhdsWithin_le_nhds (s := {z_n}ᶜ)))
        ((han_R.tendsto.mono_left (nhdsWithin_le_nhds (s := {z_n}ᶜ))).congr' hev_ne.symm)
    have hev_nhds : ∀ᶠ t in 𝓝 z_n,
        quadDiffOfDev (fun s ↦ su2GL a b hab • B'.H i s) t = quadDiffOfDev (B'.H i) t :=
      (eventually_nhdsWithin_iff.mp hev_ne).mono fun t ht ↦
        (eq_or_ne t z_n).elim (fun h ↦ h ▸ heq_at) ht
    have hab0 : a = 0 ∨ b = 0 :=
      su2_diag_or_antiDiag_of_quadDiffOfDev_eq hUio (B'.H_dev i).1 (hVn_sub_strip hzn_V)
        hHinf hH0 hder_ne hab hAinf hAzero hev_nhds
    exact isDiagOrAntiDiagSU2_iff_su2GL.mpr ⟨a, b, hab, hR_eq, hab0⟩
  -- Step 2: `B'.quadDiff` is globally meromorphic and agrees with `q` near a non-polar point in
  -- `ball z₀ r`.
  have hB'_mero : ∀ x : OnePoint ℂ, B'.quadDiff.MeromorphicAt x := fun x ↦ by
    by_cases hx : ∃ i : Fin 4, x = (B'.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx
      rcases hR' i with hdiag | hanti
      · exact (B'.quadDiff_at_cone_diag hR' hdiag).1
      · exact (B'.quadDiff_at_cone_antiDiag hR' hanti).1.meromorphicAt
    · push Not at hx
      by_cases hpol : B'.IsPolar x
      · exact ((B'.quadDiff_local_away_from_cones hB'0 hR' hx).1 hpol).2.1
      · exact ((B'.quadDiff_local_away_from_cones hB'0 hR' hx).2 hpol).2.1
  obtain ⟨z₁, hz₁_ball, hf₁0, hf₁inf⟩ := exists_nonpolar_in_open (isOpen_slitPlaneOf _ _)
    isOpen_ball ⟨z₀, mem_ball_self hr⟩ hsub B'.f_dev hρ_slit
  have heq_z₁ : q.coeff affineChart =ᶠ[𝓝[≠] z₁] B'.quadDiff.coeff affineChart := by
    have hcont : ContinuousAt B'.f z₁ :=
      (B'.f_dev.1.mdifferentiableAt
        ((isOpen_slitPlaneOf _ _).mem_nhds (hsub hz₁_ball))).continuousAt
    refine nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_ball.mem_nhds hz₁_ball, hcont.eventually (isOpen_ne.mem_nhds hf₁0),
      hcont.eventually (isOpen_ne.mem_nhds hf₁inf)] with t ht ht0 htinf
    have hnp : ¬ B'.IsPolar (t : OnePoint ℂ) := by
      rw [B'.isPolar_coe_of_mem_slitPlane (hsub ht)]
      exact fun h ↦ h.elim ht0 htinf
    rw [heq t ht, B'.quadDiff_coeff_eq_f (hsub ht) hnp]
    rfl
  have hall_aff : ∀ z : ℂ, q.coeff affineChart =ᶠ[𝓝[≠] z] B'.quadDiff.coeff affineChart :=
    fun z ↦ meromorphicOn_eventuallyEq_nhdsNE isConnected_univ
      (meromorphicOn_coeff_affineChart hq_mero univ)
      (meromorphicOn_coeff_affineChart hB'_mero univ) (mem_univ z₁) heq_z₁ z (mem_univ z)
  exact ⟨hR', hall_aff, order_eq_of_affineChart_eventuallyEq hq_mero hB'_mero hall_aff⟩

/-- At a cone point `B.s i` with diagonal monodromy `B.R i`, `(z - B.s i)² * B.quadDiff_aff(z)`
tends to `-9 / (16 π²)` as `z → B.s i`. -/
theorem quadDiff_diag_residue {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (hR : ∀ j : Fin 4, IsDiagOrAntiDiagSU2 (B.R j))
    {i : Fin 4} (hdiag : IsDiagSU2 (B.R i)) :
    Tendsto (fun z : ℂ ↦ (z - B.s i) ^ 2 * B.quadDiff.coeff affineChart z)
      (𝓝[≠] B.s i) (𝓝 (-(9 / (16 * (Real.pi : ℂ) ^ 2)))) := by
  obtain ⟨a, b, hab, hUinv, h0⟩ := su2_zero_of_conj_diag (B.U_su2 i) isSU2_one
    (B.U_diag i).1 (B.U_diag i).2.1 (B.U_diag i).2.2 (by simpa using hdiag)
  have hF_eq : ∀ w : ℂ, w.re < Real.log (B.r₂ i) →
      B.fLoc i w = su2GL a b hab •
        ((Complex.exp ((3 / 2 : ℂ) * w) * B.K i (B.s i + Complex.exp w) : ℂ) : OnePoint ℂ) := by
    intro w hw
    have h1 : (1 : GL (Fin 2) ℂ) * (B.U i)⁻¹ = su2GL a b hab := hUinv
    rw [one_mul] at h1
    rw [← h1, ← B.U_F_loc_eq i w hw, inv_smul_smul]
  obtain ⟨r₃, hr₃_pos, hr₃_le, hA_eq, hlim⟩ :=
    quadDiffOfDev_residue_of_diag_or_antiDiag (B.r₂_pos i) (B.K_diff i) (B.K_ne i) hab h0 hF_eq
  have hr₃_le_ε : r₃ ≤ B.ε := hr₃_le.trans (B.r₂_le i)
  have hlim_eq : -((3 / 2 : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) =
      -(9 / (16 * (Real.pi : ℂ) ^ 2)) := by ring
  rw [hlim_eq] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (B.s i) hr₃_pos), self_mem_nhdsWithin]
    with z hz hzs
  obtain ⟨w, hw_eq, hw_re, hw_lo, hw_hi⟩ := exists_log_in_cone_strip B i hz hzs
  obtain ⟨hFinf, hF0, hval⟩ := hA_eq w hw_re
  have hre_ε : w.re < Real.log B.ε := lt_of_lt_of_le hw_re (Real.log_le_log hr₃_pos hr₃_le_ε)
  rw [← hw_eq, quadDiff_coeff_at_add_exp_aux B hR i hre_ε hw_lo hw_hi hF0 hFinf,
    add_sub_cancel_left]
  have hLHS : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ B.fLoc i) w /
        (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 =
      quadDiffOfDev (B.fLoc i) w / (Complex.exp w) ^ 2 := by
    change _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (affineChart ∘ B.fLoc i) w / affineChart (B.fLoc i w)) ^ 2 /
      (Complex.exp w) ^ 2
    ring
  rw [hLHS, hval, _root_.zpow_neg, zpow_ofNat]
  field_simp [Complex.exp_ne_zero w]

end SlitDevAtlas

/-! ### 3. Uniqueness and Existence of the Inverse Strebel Differential -/

private lemma exists_nonConePoint (g : FourThreePiConeMetric) :
    ∃ z₀ : ℂ, (z₀ : OnePoint ℂ) ∉ g.1.divisor.support := by
  let S : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (g.1.divisor.support : Set (OnePoint ℂ))
  have hS_fin : S.Finite := g.1.divisor.support.finite_toSet.preimage
    (OnePoint.coe_injective.injOn)
  obtain ⟨z₀, _, hz₀⟩ := (Set.infinite_univ.sdiff hS_fin).nonempty
  exact ⟨z₀, hz₀⟩

private lemma eq_of_strebelConeMetric_eq_of_atlas
    {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i))
    {q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}}
    (hmg : strebelConeMetric q = g) :
    q.1 = B.quadDiff := by
  obtain ⟨P, _, hst, _⟩ := q.2
  let D : RingAtlas q.1 P := RingAtlas.ofIsStrebelOn hst
  -- Find a finite point in `slitPlaneOf B.s B.u ∩ D.U p` for some `p : P`.
  let z_slit : ℂ := B.s 0 + ((1 : ℂ) + ((B.ε / 2 : ℝ) : ℂ) * I) * B.u 0
  have hz_slit_mem : z_slit ∈ slitPlaneOf B.s B.u := by
    apply B.halfStripPos_sub_slit 0
    have h1 : (z_slit - B.s 0) * star (B.u 0) = (1 : ℂ) + ((B.ε / 2 : ℝ) : ℂ) * I := by
      simp only [z_slit, add_sub_cancel_left]; rw [mul_assoc, B.u_mul_star 0, mul_one]
    exact ⟨by rw [h1]; simp, by rw [h1]; simp [B.ε_pos],
      by rw [h1]; simp; linarith [B.ε_pos]⟩
  have hS_open : IsOpen (((↑) : ℂ → OnePoint ℂ) '' slitPlaneOf B.s B.u) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_slitPlaneOf B.s B.u)
  obtain ⟨_, ⟨z₁, hz₁_slit, rfl⟩, hz₁_U⟩ := D.dense_iUnion.inter_open_nonempty
    (((↑) : ℂ → OnePoint ℂ) '' slitPlaneOf B.s B.u) hS_open
    ⟨(z_slit : OnePoint ℂ), z_slit, hz_slit_mem, rfl⟩
  obtain ⟨p, hz₁_p⟩ := Set.mem_iUnion.mp hz₁_U
  let W₀ : Set ℂ := slitPlaneOf B.s B.u ∩ ((↑) : ℂ → OnePoint ℂ) ⁻¹' D.U p
  have hW₀_open : IsOpen W₀ :=
    (isOpen_slitPlaneOf _ _).inter ((D.isOpen_mem p).1.preimage OnePoint.continuous_coe)
  -- Pick `z₀ ∈ W₀` avoiding `p.1` (and `r > 0` with `ball z₀ r ⊆ W₀` avoiding `p.1`).
  have hex_z₀ : ∃ z₀ ∈ W₀, (z₀ : OnePoint ℂ) ≠ p.1 := by
    by_cases hp : (z₁ : OnePoint ℂ) = p.1
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hW₀_open z₁ ⟨hz₁_slit, hz₁_p⟩
      refine ⟨z₁ + ((δ / 2 : ℝ) : ℂ), hδ_sub ?_, fun h ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · have hzero : ((δ / 2 : ℝ) : ℂ) = 0 := by
          have := OnePoint.coe_injective (h.trans hp.symm)
          linear_combination this
        have : (δ / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hzero
        linarith
    · exact ⟨z₁, ⟨hz₁_slit, hz₁_p⟩, hp⟩
  obtain ⟨z₀, hz₀_W₀, hz₀_nep⟩ := hex_z₀
  let W₁ : Set ℂ := W₀ ∩ {z : ℂ | (z : OnePoint ℂ) ≠ p.1}
  have hW₁_open : IsOpen W₁ :=
    hW₀_open.inter (isOpen_ne.preimage OnePoint.continuous_coe)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hW₁_open z₀ ⟨hz₀_W₀, hz₀_nep⟩
  have hball_slit : ball z₀ r ⊆ slitPlaneOf B.s B.u := fun z hz ↦ (hr_sub hz).1.1
  have hball_U : ∀ z ∈ ball z₀ r, (z : OnePoint ℂ) ∈ D.U p := fun z hz ↦ (hr_sub hz).1.2
  have hball_nep : ∀ z ∈ ball z₀ r, (z : OnePoint ℂ) ≠ p.1 := fun z hz ↦ (hr_sub hz).2
  -- Define `f_q z := (D.ψ p z : OnePoint ℂ)` on `ball z₀ r`; it is a developing map for `g`.
  let f_q : ℂ → OnePoint ℂ := fun z ↦ (D.ψ p (z : OnePoint ℂ) : OnePoint ℂ)
  have hf_q_dev : IsSphericalDevMap g.1.density f_q (ball z₀ r) := by
    refine ⟨fun z hz ↦ ?_, fun z hz _ ↦ ?_, fun z _ hinf' ↦ absurd hinf' (OnePoint.coe_ne_infty _)⟩
    · exact ((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp z
        (D.differentiableAt_ψ_coe p (hball_U z hz)).mdifferentiableAt |>.mdifferentiableWithinAt
    · have haff_eq : affineChart ∘ f_q = fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ) :=
        funext fun u ↦ OnePoint.affineChart_coe _
      rw [haff_eq, OnePoint.affineChart_coe, ← strebelDensityOf_of_mem D (hball_U z hz),
        ← strebelConeMetric_density_eq q hst D, hmg]
  have hρ_ball : ∀ z ∈ ball z₀ r, 0 < g.1.density z := fun z hz ↦
    g.1.density_pos z (B.slit_avoid z (hball_slit hz))
  obtain ⟨W, hW, hW_eq⟩ := psu2_rigidity_onePoint isOpen_ball (convex_ball z₀ r).isPreconnected
    ⟨z₀, mem_ball_self hr⟩ hρ_ball (B.f_dev.mono hball_slit) hf_q_dev
  have hq_eq_ball : ∀ z ∈ ball z₀ r,
      q.1.coeff affineChart z = quadDiffOfDev (fun t ↦ W • B.f t) z := by
    intro z hz
    have hev_fq : (fun t ↦ W • B.f t) =ᶠ[𝓝 z] f_q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun t ht ↦ (hW_eq t ht).symm
    rw [quadDiffOfDev_congr hev_fq]
    change q.1.coeff affineChart z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ f_q) z / affineChart (f_q z)) ^ 2
    have haff_eq : affineChart ∘ f_q = fun u : ℂ ↦ D.ψ p (u : OnePoint ℂ) :=
      funext fun u ↦ OnePoint.affineChart_coe _
    rw [haff_eq, OnePoint.affineChart_coe]
    have hsq := D.deriv_ψ_coe_sq p (hball_U z hz) (hball_nep z hz)
    have hψ_ne : D.ψ p (z : OnePoint ℂ) ≠ 0 :=
      mt (D.ψ_eq_zero_iff p (hball_U z hz)).mp (hball_nep z hz)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_pow, hsq]
    field_simp [hpi_ne, hψ_ne]
  obtain ⟨hR', hall_aff, hord_eq⟩ :=
    B.isDiagOrAntiDiag_conj_of_meromorphic_eqOn_ball hW hst.meromorphicAt hr hball_slit hq_eq_ball
  let B' : SlitDevAtlas g := B.conj W hW
  -- None of `B'.R i` can be diagonal since `q.1` has order `+1` at `B.s i`.
  have hanti' : ∀ i : Fin 4, IsAntiDiagSU2 (B'.R i) := by
    intro i
    rcases hR' i with hdiag | ha
    · exfalso
      have hs_mem : (B.s i : OnePoint ℂ) ∈ g.1.divisor.support :=
        (B.support_eq (B.s i)).mpr ⟨i, rfl⟩
      have hdiv_eq : g.1.divisor = fourThreePiDivisor q.1.zeroFinset := by
        rw [← hmg, strebelConeMetric_divisor, strebelConeDivisorOf_eq_fourThreePiDivisor q.2]
      have hs_zero : (B.s i : OnePoint ℂ) ∈ q.1.zeroFinset := by
        rwa [hdiv_eq, support_fourThreePiDivisor] at hs_mem
      have hpos_ord : (0 : WithTop ℤ) < q.1.order (B.s i : OnePoint ℂ) :=
        (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hs_zero
      have hdiag_ord : B'.quadDiff.order (B.s i : OnePoint ℂ) = (-2 : ℤ) :=
        (B'.quadDiff_at_cone_diag hR' hdiag).2
      rw [hord_eq (B.s i : OnePoint ℂ), hdiag_ord] at hpos_ord
      exact absurd hpos_ord (by decide)
    · exact ha
  -- By non-collinearity of `B.R`, `W` itself must be diagonal or anti-diagonal!
  obtain ⟨i₀, hne1, hne2⟩ := exists_noncollinear_antiDiag B hanti
  have hW_diag : IsDiagOrAntiDiagSU2 W :=
    isDiagOrAntiDiagSU2_of_conj_two_antiDiag (hanti 0) (hanti i₀) hW hne1 hne2
      (hanti' 0) (hanti' i₀)
  -- Therefore `q.1` agrees with `B.quadDiff` near a non-polar point in `ball z₀ r`,
  -- hence everywhere.
  obtain ⟨hB_mero, hB_nt, _, hB_hol_off, hB_ring, _, _, _⟩ := B.quadDiff_profile h0 hanti
  have hρ_slit : ∀ z ∈ slitPlaneOf B.s B.u, 0 < g.1.density z := fun z hz ↦
    g.1.density_pos z (B.slit_avoid z hz)
  obtain ⟨z₂, hz₂_ball, hf₂0, hf₂inf⟩ := exists_nonpolar_in_open (isOpen_slitPlaneOf _ _)
    isOpen_ball ⟨z₀, mem_ball_self hr⟩ hball_slit B.f_dev hρ_slit
  have heq_B_z₂ : q.1.coeff affineChart =ᶠ[𝓝[≠] z₂] B.quadDiff.coeff affineChart := by
    have hcont : ContinuousAt B.f z₂ :=
      (B.f_dev.1.mdifferentiableAt ((isOpen_slitPlaneOf _ _).mem_nhds
        (hball_slit hz₂_ball))).continuousAt
    refine nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_ball.mem_nhds hz₂_ball, hcont.eventually (isOpen_ne.mem_nhds hf₂0),
      hcont.eventually (isOpen_ne.mem_nhds hf₂inf)] with t ht ht0 htinf
    have hnp : ¬ B.IsPolar (t : OnePoint ℂ) := by
      rw [B.isPolar_coe_of_mem_slitPlane (hball_slit ht)]
      exact fun h ↦ h.elim ht0 htinf
    rw [hq_eq_ball t ht,
      quadDiffOfDev_smul_of_diagOrAntiDiag (isOpen_slitPlaneOf _ _) B.f_dev.1 (hball_slit ht)
        htinf ht0 hW_diag,
      B.quadDiff_coeff_eq_f (hball_slit ht) hnp]
  have hall_B : ∀ z : ℂ, q.1.coeff affineChart =ᶠ[𝓝[≠] z] B.quadDiff.coeff affineChart :=
    fun z ↦ meromorphicOn_eventuallyEq_nhdsNE isConnected_univ
      (meromorphicOn_coeff_affineChart hst.meromorphicAt univ)
      (meromorphicOn_coeff_affineChart hB_mero univ) (mem_univ z₂) heq_B_z₂ z (mem_univ z)
  refine quadDiff_eq_of_affineChart_eventuallyEq hst.meromorphicAt hB_mero
    (fun x hx ↦ hst.holomorphicAt_of_notMem fun hxP ↦
      not_lt.mpr hx ((QuadraticDifferential.mem_poleFinset_iff hst.meromorphicAt
        hst.order_ne_top).mp (hst.poleFinset_eq.symm ▸ hxP)))
    (fun x hx ↦ hB_hol_off x fun hxP ↦
      not_lt.mpr hx ((QuadraticDifferential.mem_poleFinset_iff hB_mero hB_nt).mp hxP))
    (fun x hx ↦ hst.apply_eq_zero (hst.poleFinset_eq ▸
      (QuadraticDifferential.mem_poleFinset_iff hst.meromorphicAt hst.order_ne_top).mpr hx))
    (fun x hx ↦ (hB_ring x ((QuadraticDifferential.mem_poleFinset_iff hB_mero hB_nt).mpr hx)).2)
    hall_B

/-- Uniqueness (injectivity): two unit-residue four-simple-zero Strebel differentials inducing the
same cone spherical metric are equal. -/
theorem eq_of_strebelConeMetric_eq
    {q₁ q₂ : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}}
    (h : strebelConeMetric q₁ = strebelConeMetric q₂) : q₁ = q₂ := by
  let g : FourThreePiConeMetric := strebelConeMetric q₁
  obtain ⟨z₀, hz₀⟩ := exists_nonConePoint g
  let A : GL (Fin 2) ℂ := mkGL2 z₀ 1 1 0 (by norm_num)
  have hA_inf : A • (∞ : OnePoint ℂ) = (z₀ : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]
    simp [A]
  have hinf_pb : (∞ : OnePoint ℂ) ∉ (g.pullback A).1.divisor.support := by
    rw [FourThreePiConeMetric.val_pullback, Finsupp.mem_support_iff,
      ConeSphericalMetric.divisor_pullback_apply, hA_inf, ← Finsupp.mem_support_iff]
    exact hz₀
  let q₁' : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
    ⟨q₁.1.pullback (mobiusDiffeomorph A), q₁.2.pullback_mobiusDiffeomorph A⟩
  let q₂' : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
    ⟨q₂.1.pullback (mobiusDiffeomorph A), q₂.2.pullback_mobiusDiffeomorph A⟩
  have hmg₁ : strebelConeMetric q₁' = g.pullback A := strebelConeMetric_pullback q₁ A
  have hmg₂ : strebelConeMetric q₂' = g.pullback A := by
    rw [strebelConeMetric_pullback q₂ A, ← h]
  obtain ⟨B, h0, hanti⟩ := exists_antiDiag_slitDevAtlas (g.pullback A) hinf_pb
  have hq₁'_eq : q₁'.1 = B.quadDiff := eq_of_strebelConeMetric_eq_of_atlas B h0 hanti hmg₁
  have hq₂'_eq : q₂'.1 = B.quadDiff := eq_of_strebelConeMetric_eq_of_atlas B h0 hanti hmg₂
  have hpb_eq : q₁.1.pullback (mobiusDiffeomorph A) = q₂.1.pullback (mobiusDiffeomorph A) :=
    hq₁'_eq.trans hq₂'_eq.symm
  have hcomp_id :
      (mobiusDiffeomorph A : OnePoint ℂ → OnePoint ℂ) ∘ mobiusDiffeomorph A⁻¹ = id :=
    funext fun x ↦ by simp
  apply Subtype.ext
  calc q₁.1 = (q₁.1.pullback (mobiusDiffeomorph A)).pullback (mobiusDiffeomorph A⁻¹) := by
        rw [← QuadraticDifferential.pullback_comp _
          ((mobiusDiffeomorph A⁻¹).contMDiff.mdifferentiable (by simp))
          ((mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp)), hcomp_id,
          QuadraticDifferential.pullback_id]
    _ = (q₂.1.pullback (mobiusDiffeomorph A)).pullback (mobiusDiffeomorph A⁻¹) := by rw [hpb_eq]
    _ = q₂.1 := by
        rw [← QuadraticDifferential.pullback_comp _
          ((mobiusDiffeomorph A⁻¹).contMDiff.mdifferentiable (by simp))
          ((mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp)), hcomp_id,
          QuadraticDifferential.pullback_id]

/-- Existence (surjectivity): every `(3π, 3π, 3π, 3π)` cone spherical metric is realized as
`strebelConeMetric q` for a unit-residue four-simple-zero Strebel quadratic differential `q`. -/
theorem exists_strebel_of_coneMetric (g : FourThreePiConeMetric) :
    ∃ q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q},
      strebelConeMetric q = g := by
  obtain ⟨z₀, hz₀⟩ := exists_nonConePoint g
  let A : GL (Fin 2) ℂ := mkGL2 z₀ 1 1 0 (by norm_num)
  have hA_inf : A • (∞ : OnePoint ℂ) = (z₀ : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [A]
  have hinf_pb : (∞ : OnePoint ℂ) ∉ (g.pullback A).1.divisor.support := by
    rw [FourThreePiConeMetric.val_pullback, Finsupp.mem_support_iff,
      ConeSphericalMetric.divisor_pullback_apply, hA_inf, ← Finsupp.mem_support_iff]
    exact hz₀
  obtain ⟨B, h0, hanti⟩ := exists_antiDiag_slitDevAtlas (g.pullback A) hinf_pb
  obtain ⟨hq', hmet'⟩ :=
    PaperLib.Geometry.StrebelDessinModuli.quadDiff_isStrebel_and_metric_eq B h0 hanti
  let q' : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
    ⟨B.quadDiff, hq'⟩
  refine ⟨⟨q'.1.pullback (mobiusDiffeomorph A⁻¹), q'.2.pullback_mobiusDiffeomorph A⁻¹⟩, ?_⟩
  rw [strebelConeMetric_pullback q' A⁻¹, hmet']
  apply Subtype.ext
  rw [FourThreePiConeMetric.val_pullback, FourThreePiConeMetric.val_pullback,
    ConeSphericalMetric.pullback_mul, mul_inv_cancel, ConeSphericalMetric.pullback_one]

/-- The canonical inverse map sending each `(3π, 3π, 3π, 3π)` cone spherical metric to the unique
unit-residue four-simple-zero Strebel differential realizing it. -/
@[expose] def strebelOfConeMetric (g : FourThreePiConeMetric) :
    {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
  Classical.choose (exists_strebel_of_coneMetric g)

@[simp] theorem strebelConeMetric_strebelOfConeMetric (g : FourThreePiConeMetric) :
    strebelConeMetric (strebelOfConeMetric g) = g :=
  Classical.choose_spec (exists_strebel_of_coneMetric g)

@[simp] theorem strebelOfConeMetric_strebelConeMetric
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    strebelOfConeMetric (strebelConeMetric q) = q :=
  eq_of_strebelConeMetric_eq (strebelConeMetric_strebelOfConeMetric (strebelConeMetric q))

/-- Strict `GL (Fin 2) ℂ` Möbius equivariance of `strebelOfConeMetric`. -/
@[simp] theorem strebelOfConeMetric_pullback (g : FourThreePiConeMetric) (A : GL (Fin 2) ℂ) :
    (strebelOfConeMetric (g.pullback A)).1 =
      (strebelOfConeMetric g).1.pullback (mobiusDiffeomorph A) := by
  let q' : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
    ⟨(strebelOfConeMetric g).1.pullback (mobiusDiffeomorph A),
      (strebelOfConeMetric g).2.pullback_mobiusDiffeomorph A⟩
  have hmet : strebelConeMetric q' = g.pullback A := by
    rw [strebelConeMetric_pullback (strebelOfConeMetric g) A,
      strebelConeMetric_strebelOfConeMetric]
  exact congrArg Subtype.val (eq_of_strebelConeMetric_eq
    ((strebelConeMetric_strebelOfConeMetric (g.pullback A)).trans hmet.symm))

end TauCeti.RiemannSurface
