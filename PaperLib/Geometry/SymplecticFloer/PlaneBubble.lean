/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.DarbouxCompactness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Rescaled plane bubble extraction and neck oscillation

Building on `PaperLib.Geometry.SymplecticFloer.DarbouxCompactness`, this module establishes the
core analytic ingredients for rescaling a bubbling sequence of smooth `J`-holomorphic curves on a
disc `ball 0 R ⊆ ℂ` and controlling annular necks:

1. `exists_minimal_energy_ball`: chooses a near-minimal radius ball capturing threshold energy `θ`.
2. `DarbouxAtlas.neck_energy_decay_and_oscillation`: combines manifold neck trapping with
   exponential annular energy decay and Euclidean annular oscillation.
3. `DarbouxAtlas.exists_rescaled_plane_limit`: rescales around `(c k, lam k)` and diagonalizes
   to extract a finite bubbling set `Z' ⊆ closedBall 0 1` and a global finite-energy limit plane
   `w_inf : ℂ → M`.

It also provides auxiliary convergence lemmas (`tendsto_stereoSphere_atTop_southPole`,
`tendsto_apply_of_compact_mapsTo`, and `DarbouxAtlas.mem_source_and_norm_le_of_tendsto`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6–4.7.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff EuclideanSpace Manifold Real RealInnerProductSpace

namespace TauCeti

/-! ### Minimal-energy ball selection and stereographic limit at infinity -/

/-- **Near-minimal energy ball selection.**
If `f : ℂ → ℝ` is continuous and nonnegative on `ball 0 R`, `4 * ε₀ < R`, and
`0 < θ ≤ ∫ z in ball 0 (ε₀ / 4), f z`, then there exist `c ∈ closedBall 0 (ε₀ / 2)` and
`lam ∈ Ioo 0 (ε₀ / 2)` such that:
1. `θ ≤ ∫ z in ball c lam, f z`,
2. every ball of radius `lam / 2` centered in `closedBall 0 (ε₀ / 2)` has integral `< θ`, and
3. `lam < 2 * δ` whenever some ball of radius `δ > 0` centered in `closedBall 0 (ε₀ / 2)` has
   integral `≥ θ`. -/
theorem exists_minimal_energy_ball {f : ℂ → ℝ} {R ε₀ θ : ℝ}
    (hε₀ : 0 < ε₀) (h4R : 4 * ε₀ < R) (hθ : 0 < θ)
    (hf_cont : ContinuousOn f (ball (0 : ℂ) R))
    (hball0 : θ ≤ ∫ z in ball (0 : ℂ) (ε₀ / 4), f z) :
    ∃ (c : ℂ) (lam : ℝ), c ∈ closedBall (0 : ℂ) (ε₀ / 2) ∧ 0 < lam ∧ lam < ε₀ / 2 ∧
      θ ≤ ∫ z in ball c lam, f z ∧
      (∀ c' ∈ closedBall (0 : ℂ) (ε₀ / 2), ∫ z in ball c' (lam / 2), f z < θ) ∧
      (∀ δ > 0, (∃ c' ∈ closedBall (0 : ℂ) (ε₀ / 2), θ ≤ ∫ z in ball c' δ, f z) →
        lam < 2 * δ) := by
  let S : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ c ∈ closedBall (0 : ℂ) (ε₀ / 2), θ ≤ ∫ z in ball c r, f z}
  have hS_ne : S.Nonempty :=
    ⟨ε₀ / 4, by positivity, 0, mem_closedBall_self (by positivity), hball0⟩
  have hcb_sub : closedBall (0 : ℂ) (2 * ε₀) ⊆ ball (0 : ℂ) R :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (2 * ε₀)).exists_bound_of_continuousOn
    (hf_cont.mono hcb_sub)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_min : ℝ := min (ε₀ / 2) (√(θ / (Real.pi * M)))
  have hr_min_pos : 0 < r_min :=
    lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hS_lb : ∀ r ∈ S, r_min ≤ r := by
    intro r ⟨hr_pos, c, hc, hθ_le⟩
    by_contra hlt
    push Not at hlt
    have hr_half : r < ε₀ / 2 := hlt.trans_le (min_le_left _ _)
    have hr_sq : r < √(θ / (Real.pi * M)) := hlt.trans_le (min_le_right _ _)
    have hball_sub : ball c r ⊆ closedBall (0 : ℂ) (2 * ε₀) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_zero_right] at hc
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (z - c) c
      linarith
    have hint_f : IntegrableOn f (ball c r) :=
      ((hf_cont.mono hcb_sub).integrableOn_compact (isCompact_closedBall _ _)).mono_set hball_sub
    have hle_M : ∫ z in ball c r, f z ≤ ∫ _ in ball c r, M := by
      refine setIntegral_mono_on hint_f (integrableOn_const (measure_ball_lt_top.ne))
        measurableSet_ball fun z hz ↦ ?_
      have h1 : f z ≤ ‖f z‖ := le_abs_self (f z)
      exact h1.trans ((hM₀ z (hball_sub hz)).trans (le_max_left _ _))
    have hconst : ∫ _ in ball c r, M = r ^ 2 * Real.pi * M := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_ball]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
    have hsq_lt : r ^ 2 < θ / (Real.pi * M) := by
      have h1 := mul_self_lt_mul_self hr_pos.le hr_sq
      simpa [sq, Real.mul_self_sqrt (by positivity : 0 ≤ θ / (Real.pi * M))] using h1
    have hmul_lt : r ^ 2 * (Real.pi * M) < θ := (lt_div_iff₀ (by positivity)).mp hsq_lt
    linarith
  have hS_bdd : BddBelow S := ⟨r_min, hS_lb⟩
  have hinf_pos : 0 < sInf S := lt_of_lt_of_le hr_min_pos (le_csInf hS_ne hS_lb)
  have hinf_le : sInf S ≤ ε₀ / 4 := csInf_le hS_bdd ⟨by positivity, 0,
    mem_closedBall_self (by positivity), hball0⟩
  obtain ⟨lam, hlam_S, hlam_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < 2 * sInf S)
  obtain ⟨hlam_pos, c, hc, hlam_int⟩ := hlam_S
  refine ⟨c, lam, hc, hlam_pos, by linarith, hlam_int, fun c' hc' ↦ ?_, fun δ hδ hδ_ex ↦ ?_⟩
  · by_contra hge
    push Not at hge
    have hmem : lam / 2 ∈ S := ⟨half_pos hlam_pos, c', hc', hge⟩
    have hle : sInf S ≤ lam / 2 := csInf_le hS_bdd hmem
    linarith
  · have hle : sInf S ≤ δ := csInf_le hS_bdd ⟨hδ, hδ_ex⟩
    linarith

/-- Inverse stereographic projection sends `+(t : ℂ)` to `southPole` as `t → +∞`. -/
theorem tendsto_stereoSphere_atTop_southPole :
    Tendsto (fun t : ℝ ↦ stereoSphere (t : ℂ)) atTop (𝓝 southPole) := by
  have hinv_zero : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨ε⁻¹ + 1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hgt : ε⁻¹ < t := by linarith
    rw [dist_zero_right, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (inv_lt_comm₀ ht_pos hε).mpr hgt
  have hcont : ContinuousAt stereoSouth 0 := contMDiff_stereoSouth.continuous.continuousAt
  have hcont' : Tendsto stereoSouth (𝓝 (0 : ℂ)) (𝓝 southPole) := by
    simpa [stereoSouth_zero] using hcont.tendsto
  refine (hcont'.comp hinv_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hne : (t : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  simpa [Function.comp_apply, inv_inv] using stereoSouth_eq_stereoSphere_inv hne

/-- Compact-open convergence on an open set `D ⊆ ℂ` implies joint evaluation convergence along
convergent sequences `p k → p₀ ∈ D`. -/
theorem tendsto_apply_of_compact_mapsTo {M : Type*} [TopologicalSpace M] {D : Set ℂ} (hD : IsOpen D)
    {u : ℕ → ℂ → M} {u_inf : ℂ → M} (hu_cont : ContinuousOn u_inf D)
    (hco : ∀ K, IsCompact K → K ⊆ D →
      ∀ V, IsOpen V → MapsTo u_inf K V → ∀ᶠ k in atTop, MapsTo (u k) K V)
    {p : ℕ → ℂ} {p₀ : ℂ} (hp₀ : p₀ ∈ D) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun k ↦ u k (p k)) atTop (𝓝 (u_inf p₀)) := by
  rw [_root_.tendsto_nhds]
  intro V hV hVp₀
  have hcont_at : ContinuousAt u_inf p₀ := hu_cont.continuousAt (hD.mem_nhds hp₀)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hD.mem_nhds hp₀) (hcont_at.preimage_mem_nhds (hV.mem_nhds hVp₀)))
  have hcb_sub : closedBall p₀ (ρ / 2) ⊆ D := fun z hz ↦
    (hρ_sub (closedBall_subset_ball (by linarith) hz)).1
  have hcb_maps : MapsTo u_inf (closedBall p₀ (ρ / 2)) V := fun z hz ↦
    (hρ_sub (closedBall_subset_ball (by linarith) hz)).2
  have hev1 := hco (closedBall p₀ (ρ / 2)) (isCompact_closedBall _ _) hcb_sub V hV hcb_maps
  have hev2 : ∀ᶠ k in atTop, p k ∈ closedBall p₀ (ρ / 2) :=
    hp.eventually (closedBall_mem_nhds p₀ (half_pos hρ))
  filter_upwards [hev1, hev2] with k hk1 hk2
  exact hk1 hk2

/-! ### Neck decay, chart convergence, and rescaled plane extraction -/

section BubbleExtraction

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

/-- If `p k → q` in `M` and eventually `p k` stays inside `(A.ψ i)⁻¹(closedBall 0 (3 * A.r i))`,
then `q` also lies in `(A.ψ i).source` with `‖A.ψ i q‖ ≤ 3 * A.r i` and `A.ψ i (p k) → A.ψ i q`. -/
theorem DarbouxAtlas.mem_source_and_norm_le_of_tendsto (A : DarbouxAtlas σ J) (i : Fin A.N)
    {p : ℕ → M} {q : M} (hp : Tendsto p atTop (𝓝 q))
    (hcap : ∀ᶠ k in atTop, p k ∈ (A.ψ i).source ∧ ‖A.ψ i (p k)‖ ≤ 3 * A.r i) :
    q ∈ (A.ψ i).source ∧ ‖A.ψ i q‖ ≤ 3 * A.r i ∧
      Tendsto (fun k ↦ A.ψ i (p k)) atTop (𝓝 (A.ψ i q)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcap
  let K : Set (SymplSpace A.n) := closedBall (0 : SymplSpace A.n) (3 * A.r i)
  have hK_mem : ∀ k, A.ψ i (p (k + N)) ∈ K := fun k ↦ by
    simpa [K, mem_closedBall, dist_zero_right] using (hN (k + N) (Nat.le_add_left N k)).2
  obtain ⟨y, hyK, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : SymplSpace A.n) (3 * A.r i)).tendsto_subseq hK_mem
  have hy_tgt : y ∈ (A.ψ i).target :=
    A.hclosed i (closedBall_subset_closedBall (by linarith [A.hr i]) hyK)
  have hcs : ContinuousAt (A.ψ i).symm y :=
    (A.ψ i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
      ((A.ψ i).open_target.mem_nhds hy_tgt)
  have hlim1 : Tendsto (fun k ↦ p (φ k + N)) atTop (𝓝 ((A.ψ i).symm y)) := by
    refine (hcs.tendsto.comp hy_lim).congr fun k ↦ ?_
    exact (A.ψ i).left_inv (hN (φ k + N) (Nat.le_add_left N (φ k))).1
  have hlim2 : Tendsto (fun k ↦ p (φ k + N)) atTop (𝓝 q) :=
    hp.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  have hq_eq : q = (A.ψ i).symm y := tendsto_nhds_unique hlim2 hlim1
  have hq_src : q ∈ (A.ψ i).source := by rw [hq_eq]; exact (A.ψ i).map_target hy_tgt
  have hq_val : A.ψ i q = y := by rw [hq_eq]; exact (A.ψ i).right_inv hy_tgt
  have hq_nrm : ‖A.ψ i q‖ ≤ 3 * A.r i := by
    rw [hq_val]; simpa [K, mem_closedBall, dist_zero_right] using hyK
  have hcont : ContinuousAt (A.ψ i) q :=
    (A.ψ i).toOpenPartialHomeomorph.continuousOn_toFun.continuousAt
      ((A.ψ i).open_source.mem_nhds hq_src)
  exact ⟨hq_src, hq_nrm, hcont.tendsto.comp hp⟩

/-- **Combined manifold neck trapping, exponential energy decay, and oscillation decay.**
On a `J`-holomorphic annulus `{a / 2 < |z - z₀| < 2 * b}` with small energy `E` and basepoint
`u (z₀ + b)` in `(A.ψ i)⁻¹(ball 0 (A.r i))`, shrinking by `S ≥ 4` (with `4 * S^2 * a ≤ b`) traps
the closed annulus `{a ≤ |z - z₀| ≤ b}` in `(A.ψ i)⁻¹(ball 0 (3 * A.r i))` and exponentially decays
both the energy on `{S * a ≤ |z - z₀| ≤ b / S}` and the chart oscillation on
`{2 * S * a ≤ |z - z₀| ≤ b / (2 * S)}`. -/
theorem DarbouxAtlas.neck_energy_decay_and_oscillation
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) :
    ∃ δ_neck > 0,
      let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
      let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
      0 < β ∧ 0 < C_osc ∧
      ∀ {u : ℂ → M} {z₀ : ℂ} {a b S : ℝ} {i : Fin A.N},
        0 < a → 4 ≤ S → 4 * S ^ 2 * a ≤ b →
        ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b} →
        (∀ z, a / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * b →
          IsPseudoholomorphicAt complexAlmostComplexStructure J u z) →
        IntegrableOn (complexAreaDensity σ u) {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b} →
        (∫ z in {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}, complexAreaDensity σ u z) < δ_neck →
        u (z₀ + (b : ℂ)) ∈ (A.ψ i).source →
        ‖A.ψ i (u (z₀ + (b : ℂ)))‖ < A.r i →
        (∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
          u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i) ∧
        (∫ z in {z | S * a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b / S}, complexAreaDensity σ u z) ≤
          (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) *
            (∫ z in {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}, complexAreaDensity σ u z) ∧
        (∀ z₁ z₂, 2 * S * a ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ b / (2 * S) →
          2 * S * a ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b / (2 * S) →
          ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤
            C_osc * √(Real.exp (-β * Real.log S) *
              ((∫ z in {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b},
                complexAreaDensity σ u z) / A.cTame))) := by
  obtain ⟨δ₀, hδ₀, _, _, hneck⟩ := A.exists_manifold_neck_oscillation htame
  let δ_neck : ℝ := min δ₀ (A.cTame * A.deltaEuc)
  have hδ_neck : 0 < δ_neck := lt_min hδ₀ (mul_pos A.hc_tame A.hδ_euc)
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  have hc := A.hc_tame
  have hβ_pos : 0 < β := by positivity
  let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
  have hC_osc_pos : 0 < C_osc := by positivity
  refine ⟨δ_neck, hδ_neck, hβ_pos, hC_osc_pos, ?_⟩
  intro u z₀ a b S i ha hS hSab hu_sm hu_hol hu_int hE_lt hbase_src hbase_nrm
  have hS_pos : 0 < S := by linarith
  have hS2 : 16 ≤ S ^ 2 := by nlinarith
  have hab_lt : a < b := by nlinarith
  let Ω := {z : ℂ | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  set E := ∫ z in Ω, complexAreaDensity σ u z
  have hE_lt0 : E < δ₀ := hE_lt.trans_le (min_le_left _ _)
  have hE_lte : E < A.cTame * A.deltaEuc := hE_lt.trans_le (min_le_right _ _)
  have hnn : ∀ z ∈ Ω, 0 ≤ complexAreaDensity σ u z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol z hz.1 hz.2)
  have htrap : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i :=
    (hneck ha hab_lt.le hu_sm hu_hol hu_int hE_lt0 hbase_src hbase_nrm).1
  let A_big := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  let A_mid := {z : ℂ | S * a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b / S}
  have hA_big_closed : IsClosed A_big :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hA_big_comp : IsCompact A_big := (isCompact_closedBall z₀ b).of_isClosed_subset hA_big_closed
    (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
  have hA_mid_closed : IsClosed A_mid :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hA_big_sub : A_big ⊆ Ω := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA_mid_sub_big : A_mid ⊆ A_big := fun z hz ↦
    ⟨by nlinarith [hz.1], hz.2.trans (div_le_self (by linarith) (by linarith))⟩
  let g : ℂ → SymplSpace A.n := A.ψ i ∘ u
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  have hg_cd (z : ℂ) (hz : z ∈ A_big) : ContDiffAt ℝ 3 g z := by
    have hu_at := hu_sm.contMDiffAt (hΩ_open.mem_nhds (hA_big_sub hz))
    have hψ_at := (A.ψ i).contMDiffOn_toFun.contMDiffAt
      ((A.ψ i).open_source.mem_nhds (htrap z hz.1 hz.2).1)
    exact (contMDiffAt_iff_contDiffAt.mp (hψ_at.comp z hu_at)).of_le (by simp)
  have hg_CR (z : ℂ) (hz : z ∈ A_big) : fderiv ℝ g z I = Ji (g z) (fderiv ℝ g z 1) :=
    A.fderiv_comp_I_eq i (hu_hol z (hA_big_sub hz).1 (hA_big_sub hz).2) (htrap z hz.1 hz.2).1
  have hg_mem (z : ℂ) (hz : z ∈ A_big) : g z ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) := by
    simpa [g, mem_closedBall, dist_zero_right] using (htrap z hz.1 hz.2).2.le
  have hg_tame (z : ℂ) (hz : z ∈ A_big) (v : SymplSpace A.n) :
      A.cTame * ‖v‖ ^ 2 ≤ stdSympL2 A.n v (Ji (g z) v) :=
    A.htame_chart i (g z) (hg_mem z hz) v
  have hg_J (z : ℂ) (hz : z ∈ A_big) : ‖Ji (g z)‖ ≤ A.boundJ :=
    A.hnorm_J i (g z) (hg_mem z hz)
  have hlog_mem : Real.log S ∈ Icc (0 : ℝ) (Real.log (b / a) / 2) := by
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    rw [le_div_iff₀ two_pos]
    have h2log : 2 * Real.log S = Real.log (S ^ 2) := by rw [Real.log_pow]; ring
    rw [mul_comm, h2log]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ ha).mpr (by nlinarith))
  have hdecay := annular_neck_energy_decay (om := stdSympL2 A.n) (J₀ := stdJ0L2 A.n)
    (u := g) (J := Ji) (z₀ := z₀) (a := a) (b := b) (c := A.cTame) (M := A.boundJ)
    (t := Real.log S) (stdSympL2_apply_stdJ0L2 A.n) ha hab_lt A.hc_tame
    (by linarith [A.hM_J]) hlog_mem (fun z hz ↦ (hg_cd z hz).of_le (by norm_num))
    hg_CR hg_tame hg_J
  have hA_mid_eq : {z : ℂ | a * Real.exp (Real.log S) ≤ ‖z - z₀‖ ∧
      ‖z - z₀‖ ≤ b * Real.exp (-Real.log S)} = A_mid := by
    ext z
    rw [Real.exp_log hS_pos, Real.exp_neg, Real.exp_log hS_pos, mul_comm a S, ← div_eq_mul_inv]
  rw [hA_mid_eq] at hdecay
  have hg_int_big : IntegrableOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) A_big :=
    (show ContinuousOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) A_big from fun z hz ↦
      ((((hg_cd z hz).continuousAt_fderiv (by norm_num)).clm_apply
        continuousAt_const).norm.pow 2).continuousWithinAt).integrableOn_compact hA_big_comp
  have hE_big_le : ∫ z in A_big, ‖fderiv ℝ g z 1‖ ^ 2 ≤ E / A.cTame := by
    have hmono : ∫ z in A_big, ‖fderiv ℝ g z 1‖ ^ 2 ≤
        ∫ z in A_big, complexAreaDensity σ u z / A.cTame := by
      refine setIntegral_mono_on hg_int_big ((hu_int.mono_set hA_big_sub).div_const A.cTame)
        hA_big_closed.measurableSet fun z hz ↦ ?_
      have hc1 := A.c_tame_mul_sq_le_complexAreaDensity i
        (hu_hol z (hA_big_sub hz).1 (hA_big_sub hz).2) (htrap z hz.1 hz.2).1 (hg_mem z hz)
      exact (le_div_iff₀ A.hc_tame).mpr (by linarith)
    rw [integral_div] at hmono
    exact hmono.trans (div_le_div_of_nonneg_right
      (setIntegral_mono_set hu_int (ae_restrict_of_forall_mem hΩ_open.measurableSet hnn)
        hA_big_sub.eventuallySubset) A.hc_tame.le)
  have hE_mid_euc : ∫ z in A_mid, ‖fderiv ℝ g z 1‖ ^ 2 ≤
      Real.exp (-β * Real.log S) * (E / A.cTame) :=
    hdecay.trans (mul_le_mul_of_nonneg_left hE_big_le (Real.exp_pos _).le)
  have hE_mid_dens : ∫ z in A_mid, complexAreaDensity σ u z ≤
      (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * E := by
    have hmono : ∫ z in A_mid, complexAreaDensity σ u z ≤
        ∫ z in A_mid, A.boundJ * ‖fderiv ℝ g z 1‖ ^ 2 := by
      refine setIntegral_mono_on (hu_int.mono_set (hA_mid_sub_big.trans hA_big_sub))
        ((hg_int_big.mono_set hA_mid_sub_big).const_mul A.boundJ)
        hA_mid_closed.measurableSet fun z hz ↦ ?_
      exact A.complexAreaDensity_le_M_J_mul_sq i
        (hu_hol z (hA_big_sub (hA_mid_sub_big hz)).1 (hA_big_sub (hA_mid_sub_big hz)).2)
        (htrap z (hA_mid_sub_big hz).1 (hA_mid_sub_big hz).2).1 (hg_mem z (hA_mid_sub_big hz))
    rw [integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hE_mid_euc (by linarith [A.hM_J] : 0 ≤ A.boundJ)
    calc ∫ z in A_mid, complexAreaDensity σ u z
        ≤ A.boundJ * (Real.exp (-β * Real.log S) * (E / A.cTame)) := hmono.trans hmul
      _ = (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * E := by ring
  refine ⟨htrap, hE_mid_dens, fun z₁ z₂ h1a h1b h2a h2b ↦ ?_⟩
  have h4Sa : 4 * (S * a) ≤ b / S := by
    rw [le_div_iff₀ hS_pos]
    nlinarith
  have hE_mid_lt : ∫ z in A_mid, ‖fderiv ℝ g z 1‖ ^ 2 < A.deltaEuc := by
    have hexp_le : Real.exp (-β * Real.log S) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    have hE_nn : 0 ≤ E / A.cTame :=
      div_nonneg (setIntegral_nonneg hΩ_open.measurableSet hnn) A.hc_tame.le
    have h1 : Real.exp (-β * Real.log S) * (E / A.cTame) ≤ E / A.cTame :=
      mul_le_of_le_one_left hE_nn hexp_le
    exact (hE_mid_euc.trans h1).trans_lt ((div_lt_iff₀ A.hc_tame).mpr (by linarith))
  have hosc := annular_neck_oscillation_le (om := stdSympL2 A.n) (J₀ := stdJ0L2 A.n)
    (u := g) (J := Ji) (z₀ := z₀) (a := S * a) (b := b / S) (c := A.cTame) (M := A.boundJ)
    (δ_euc := A.deltaEuc) (stdSympL2_apply_stdJ0L2 A.n) (mul_pos hS_pos ha) h4Sa A.hc_tame
    (by linarith [A.hM_J]) (fun z hz ↦ hg_cd z (hA_mid_sub_big hz))
    (fun z hz ↦ hg_CR z (hA_mid_sub_big hz)) (fun z hz ↦ hg_tame z (hA_mid_sub_big hz))
    (fun z hz ↦ hg_J z (hA_mid_sub_big hz))
    (fun z ρ hρ hcb hlt ↦
      A.hmean_euc i hρ.le
        (fun w hw ↦ (hg_cd w (hA_mid_sub_big (hcb (ball_subset_closedBall hw)))).contDiffWithinAt)
        (fun w hw ↦ (((hg_cd w (hA_mid_sub_big (hcb hw))).continuousAt_fderiv
          (by norm_num)).clm_apply continuousAt_const).continuousWithinAt)
        (fun w hw ↦ hg_CR w (hA_mid_sub_big (hcb (ball_subset_closedBall hw))))
        (fun w hw ↦ hg_mem w (hA_mid_sub_big (hcb (ball_subset_closedBall hw)))) hlt)
    hE_mid_lt z₁ z₂ (by linarith) (by rw [div_div, mul_comm S 2]; exact h1b)
    (by linarith) (by rw [div_div, mul_comm S 2]; exact h2b)
  exact hosc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE_mid_euc) hC_osc_pos.le)

/-- **Global rescaled plane limit with bubbling finset.**
Given smooth `J`-holomorphic curves `u k` on `ball 0 R` with energy `≤ E`, rescaling centers
`c k → 0` and scales `0 < lam k → 0` such that the neck `ball (c k) (2 * ε₀) \ ball (c k) (lam k)`
eventually carries energy `< η < δ_M`, there exist a subsequence `φ`, a finite bubbling set
`Z' ⊆ closedBall 0 1`, and a global smooth finite-energy `J`-holomorphic plane `w_inf : ℂ → M`
such that the rescaled curves `w k z := u (φ k) (c (φ k) + lam (φ k) * z)` concentrate energy
`≥ δ_M` at every `z ∈ Z'` and converge to `w_inf` in compact-open and `L¹_loc` topologies on
`ℂ \ Z'`. -/
theorem DarbouxAtlas.exists_rescaled_plane_limit [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {δ_M C_M : ℝ} (hδ_M : 0 < δ_M) (hC_M : 0 < C_M)
    (hmean : ∀ {v : ℂ → M} {z₀ : ℂ} {r : ℝ}, 0 < r →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball z₀ r) →
      (∀ z ∈ ball z₀ r, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) →
      IntegrableOn (complexAreaDensity σ v) (ball z₀ r) →
      (∫ z in ball z₀ r, complexAreaDensity σ v z) < δ_M →
      r ^ 2 * complexAreaDensity σ v z₀ ≤ C_M * ∫ z in ball z₀ r, complexAreaDensity σ v z)
    {R ε₀ η E : ℝ} (hε₀ : 0 < ε₀) (h4R : 4 * ε₀ < R) (hη_lt : η < δ_M)
    {u : ℕ → ℂ → M} (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) (ball (0 : ℂ) R))
    (hu_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u k)) (ball (0 : ℂ) R))
    (hE_bd : ∀ k, ∫ z in ball (0 : ℂ) R, complexAreaDensity σ (u k) z ≤ E)
    {c : ℕ → ℂ} {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hc_lim : Tendsto c atTop (𝓝 (0 : ℂ))) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hneck_lt : ∀ᶠ k in atTop,
      ∫ z in ball (c k) (2 * ε₀) \ ball (c k) (lam k), complexAreaDensity σ (u k) z < η) :
    ∃ (φ : ℕ → ℕ) (Z' : Finset ℂ) (w_inf : ℂ → M),
      StrictMono φ ∧
      (Z' : Set ℂ) ⊆ closedBall (0 : ℂ) 1 ∧
      ContMDiff 𝓘(ℝ, ℂ) I' ∞ w_inf ∧
      IsPseudoholomorphic complexAlmostComplexStructure J w_inf ∧
      Integrable (complexAreaDensity σ w_inf) ∧
      (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ k in atTop,
        δ_M ≤ ∫ y in ball z ε ∩ ball (0 : ℂ) 2,
          complexAreaDensity σ (fun w ↦ u (φ k) (c (φ k) + (lam (φ k) : ℂ) * w)) y) ∧
      (∀ K, IsCompact K → K ⊆ (Z' : Set ℂ)ᶜ →
        (∀ V, IsOpen V → MapsTo w_inf K V →
          ∀ᶠ k in atTop, MapsTo (fun w ↦ u (φ k) (c (φ k) + (lam (φ k) : ℂ) * w)) K V) ∧
        Tendsto (fun k ↦ ∫ y in K,
          |complexAreaDensity σ (fun w ↦ u (φ k) (c (φ k) + (lam (φ k) : ℂ) * w)) y -
            complexAreaDensity σ w_inf y|) atTop (𝓝 0)) := by
  classical
  have hR_pos : 0 < R := by linarith
  have hE_nn : 0 ≤ E := by
    have hnn0 : 0 ≤ ∫ z in ball (0 : ℂ) R, complexAreaDensity σ (u 0) z :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol 0 z hz)
    linarith [hE_bd 0]
  let W : ℕ → ℂ → M := fun k z ↦ u k (c k + (lam k : ℂ) * z)
  have hW_maps : ∀ rad > 0, ∀ᶠ k in atTop,
      ∀ z ∈ ball (0 : ℂ) rad, c k + (lam k : ℂ) * z ∈ ball (0 : ℂ) (2 * ε₀) := by
    intro rad hrad
    have h1 : ∀ᶠ k in atTop, ‖c k‖ < ε₀ := by
      have := Metric.tendsto_nhds.1 hc_lim ε₀ hε₀
      simpa only [dist_zero_right] using this
    have h2 : ∀ᶠ k in atTop, lam k < ε₀ / rad := by
      have := Metric.tendsto_nhds.1 hlam_lim (ε₀ / rad) (div_pos hε₀ hrad)
      filter_upwards [this] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos k)] at hk
      exact hk
    filter_upwards [h1, h2] with k hck hlk z hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    have hmul : lam k * ‖z‖ < ε₀ := by
      calc lam k * ‖z‖ ≤ lam k * rad := mul_le_mul_of_nonneg_left hz.le (hlam_pos k).le
        _ < (ε₀ / rad) * rad := mul_lt_mul_of_pos_right hlk hrad
        _ = ε₀ := div_mul_cancel₀ ε₀ hrad.ne'
    calc ‖c k + (lam k : ℂ) * z‖ ≤ ‖c k‖ + ‖(lam k : ℂ) * z‖ := norm_add_le _ _
      _ = ‖c k‖ + lam k * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le]
      _ < 2 * ε₀ := by linarith
  have h2ε_sub : ball (0 : ℂ) (2 * ε₀) ⊆ ball (0 : ℂ) R := ball_subset_ball (by linarith)
  have hW_ball_data : ∀ (k : ℕ) (rad : ℝ), 0 < rad →
      (∀ z ∈ ball (0 : ℂ) rad, c k + (lam k : ℂ) * z ∈ ball (0 : ℂ) R) →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (W k) (ball (0 : ℂ) rad) ∧
      (∀ z ∈ ball (0 : ℂ) rad, IsPseudoholomorphicAt complexAlmostComplexStructure J (W k) z) ∧
      IntegrableOn (complexAreaDensity σ (W k)) (ball (0 : ℂ) rad) ∧
      ∫ z in ball (0 : ℂ) rad, complexAreaDensity σ (W k) z ≤ E := by
    intro k rad _ hmap
    have haff_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ c k + (lam k : ℂ) * z) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (W k) (ball (0 : ℂ) rad) :=
      (hu_sm k).comp haff_sm.contMDiffOn hmap
    have hhol : ∀ z ∈ ball (0 : ℂ) rad,
        IsPseudoholomorphicAt complexAlmostComplexStructure J (W k) z := fun z hz ↦ by
      have h1 := isPseudoholomorphicAt_comp_affine (lam := lam k) (z₀ := c k) (w := z)
        (hu_hol k _ (by simpa [Complex.real_smul] using hmap z hz))
      simpa [W, Complex.real_smul] using h1
    have hsub_img : ball (c k) (lam k * rad) ⊆ ball (0 : ℂ) R := by
      rw [← image_affine_ball (c k) (hlam_pos k)]
      rintro _ ⟨z, hz, rfl⟩
      simpa [Complex.real_smul] using hmap z hz
    have hint_W : IntegrableOn (complexAreaDensity σ (W k)) (ball (0 : ℂ) rad) := by
      refine (integrableOn_and_setIntegral_le_of_compact_exhaustion isOpen_ball
        (continuousOn_complexAreaDensity isOpen_ball hsm)
        (fun z hz ↦ complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hhol z hz))
        hE_nn fun K hK hKsub ↦ ?_).1
      have hK_img : (fun z : ℂ ↦ c k + lam k • z) '' K ⊆ ball (0 : ℂ) R := by
        rintro _ ⟨z, hz, rfl⟩
        simpa [Complex.real_smul] using hmap z (hKsub hz)
      have h1 : ∫ z in K, complexAreaDensity σ (W k) z =
          ∫ y in (fun z : ℂ ↦ c k + lam k • z) '' K, complexAreaDensity σ (u k) y := by
        rw [← setIntegral_sq_mul_comp_affine hK.measurableSet (c k) (hlam_pos k)]
        refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
        have hmd := (hu_hol k _
          (by simpa [Complex.real_smul] using hmap z (hKsub hz))).mdifferentiableAt
        simpa [W, Complex.real_smul] using
          complexAreaDensity_comp_affine σ (z₀ := c k) (w := z) (lam := lam k) hmd
      rw [h1]
      exact (setIntegral_mono_set (hu_int k)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz))
        hK_img.eventuallySubset).trans (hE_bd k)
    have harea : ∫ z in ball (0 : ℂ) rad, complexAreaDensity σ (W k) z =
        ∫ y in ball (c k) (lam k * rad), complexAreaDensity σ (u k) y := by
      simpa [W, Complex.real_smul] using
        setIntegral_ball_complexAreaDensity_comp_affine σ (z₀ := c k) (R := rad) (hlam_pos k)
          (fun z hz ↦ (hu_hol k _ (hsub_img hz)).mdifferentiableAt)
    have hle_E : ∫ z in ball (0 : ℂ) rad, complexAreaDensity σ (W k) z ≤ E := by
      rw [harea]
      exact (setIntegral_mono_set (hu_int k)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz))
        hsub_img.eventuallySubset).trans (hE_bd k)
    exact ⟨hsm, hhol, hint_W, hle_E⟩
  -- Step 1: Pass to tail `k ≥ N₀` where `ball 0 2` maps into `ball 0 (2 * ε₀)` and neck `< η`.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hW_maps 2 two_pos).and hneck_lt)
  have hdata0 : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (W (k + N₀)) (ball (0 : ℂ) 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2,
        IsPseudoholomorphicAt complexAlmostComplexStructure J (W (k + N₀)) z) ∧
      IntegrableOn (complexAreaDensity σ (W (k + N₀))) (ball (0 : ℂ) 2) ∧
      ∫ z in ball (0 : ℂ) 2, complexAreaDensity σ (W (k + N₀)) z ≤ E := fun k ↦
    hW_ball_data (k + N₀) 2 two_pos fun z hz ↦
      h2ε_sub ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1 z hz)
  -- Step 2: Apply `exists_subseq_bubbling_finset_of_mean_value` on `ball 0 2`.
  obtain ⟨ψ₁, Z', w₀, hw₀_sm, hψ₁_mono, hZ'_sub2, hZ'_conc, hw₀_hol, -, -, hco0, hL1_0⟩ :=
    A.exists_subseq_bubbling_finset_of_mean_value htame hδ_M hC_M hmean isOpen_ball
      (fun k ↦ (hdata0 k).1) (fun k ↦ (hdata0 k).2.1) (fun k ↦ (hdata0 k).2.2.1)
      (fun k ↦ (hdata0 k).2.2.2)
  let τ : ℕ → ℕ := fun k ↦ ψ₁ k + N₀
  have hτ_mono : StrictMono τ := fun a b hab ↦ Nat.add_lt_add_right (hψ₁_mono hab) N₀
  -- Step 3: Balls outside `closedBall 0 1` map into the neck and have energy `< η`.
  have hneck_ball : ∀ (z : ℂ) (ρ : ℝ), 0 < ρ → 1 < ‖z‖ - ρ →
      ∀ᶠ k in atTop,
        (∀ y ∈ ball z ρ, c k + (lam k : ℂ) * y ∈ ball (0 : ℂ) R) ∧
        ∫ y in ball z ρ, complexAreaDensity σ (W k) y < η := by
    intro z ρ hρ h1lt
    have hrad_pos : 0 < ‖z‖ + ρ := by linarith [norm_nonneg z]
    have h1 : ∀ᶠ k in atTop, lam k * (‖z‖ + ρ) < 2 * ε₀ := by
      have := Metric.tendsto_nhds.1 hlam_lim (2 * ε₀ / (‖z‖ + ρ)) (by positivity)
      filter_upwards [this] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos k)] at hk
      exact (lt_div_iff₀ hrad_pos).mp hk
    filter_upwards [h1, hW_maps (‖z‖ + ρ) hrad_pos, hneck_lt] with k hlk hmap hnk
    have hsub_nk : ∀ y ∈ ball z ρ,
        c k + (lam k : ℂ) * y ∈ ball (c k) (2 * ε₀) \ ball (c k) (lam k) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hyl : 1 < ‖y‖ := by
        have htri : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
          rw [norm_sub_rev, add_comm]
          simpa [sub_add_cancel] using norm_add_le (z - y) y
        linarith
      have hyu : ‖y‖ < ‖z‖ + ρ := by
        have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
        linarith
      have hdist : ‖(c k + (lam k : ℂ) * y) - c k‖ = lam k * ‖y‖ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, hdist]
        exact (mul_lt_mul_of_pos_left hyu (hlam_pos k)).trans hlk
      · rw [mem_ball, dist_eq_norm, hdist, not_lt]
        exact le_mul_of_one_le_right (hlam_pos k).le hyl.le
    have hmapR : ∀ y ∈ ball z ρ, c k + (lam k : ℂ) * y ∈ ball (0 : ℂ) R := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have hyu : ‖y‖ < ‖z‖ + ρ := by
        have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
        linarith
      exact h2ε_sub (hmap y (by simpa [mem_ball, dist_zero_right] using hyu))
    refine ⟨hmapR, ?_⟩
    have himg : (fun y : ℂ ↦ c k + lam k • y) '' ball z ρ ⊆
        ball (c k) (2 * ε₀) \ ball (c k) (lam k) := by
      rintro _ ⟨y, hy, rfl⟩
      simpa [Complex.real_smul] using hsub_nk y hy
    have hball_eq : ∫ y in ball z ρ, complexAreaDensity σ (W k) y =
        ∫ w in (fun y : ℂ ↦ c k + lam k • y) '' ball z ρ,
          complexAreaDensity σ (u k) w := by
      rw [← setIntegral_sq_mul_comp_affine measurableSet_ball (c k) (hlam_pos k)]
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      have hmd := (hu_hol k _ (by simpa [Complex.real_smul] using hmapR y hy)).mdifferentiableAt
      simpa [W, Complex.real_smul] using
        complexAreaDensity_comp_affine σ (z₀ := c k) (w := y) (lam := lam k) hmd
    rw [hball_eq]
    have hnk_sub : ball (c k) (2 * ε₀) \ ball (c k) (lam k) ⊆ ball (0 : ℂ) R := by
      intro w hw
      have h1' : ‖w - c k‖ < 2 * ε₀ := by simpa [mem_ball, dist_eq_norm] using hw.1
      have hc_lt : ‖c k‖ < 2 * ε₀ := by
        have h0 := hmap 0 (mem_ball_self hrad_pos)
        simpa [mem_ball, dist_zero_right] using h0
      rw [mem_ball, dist_zero_right]
      have htri : ‖w‖ ≤ ‖w - c k‖ + ‖c k‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - c k) (c k)
      linarith
    have hle_nk := setIntegral_mono_set ((hu_int k).mono_set hnk_sub)
      (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun w hw ↦
        complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k w (hnk_sub hw)))
      himg.eventuallySubset
    exact hle_nk.trans_lt hnk
  have hZ'_cb : (Z' : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hz2 : ‖z‖ < 2 := by simpa [mem_ball, dist_zero_right] using hZ'_sub2 hz
    let ρ : ℝ := min ((‖z‖ - 1) / 2) ((2 - ‖z‖) / 2)
    have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
    have hball_sub2 : ball z ρ ⊆ ball (0 : ℂ) 2 := fun y hy ↦ by
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
      have hρ2 : ρ ≤ (2 - ‖z‖) / 2 := min_le_right _ _
      linarith
    have h1lt : 1 < ‖z‖ - ρ := by linarith [min_le_left ((‖z‖ - 1) / 2) ((2 - ‖z‖) / 2)]
    have hev1 := hZ'_conc z hz ρ hρ
    have hev2 := hτ_mono.tendsto_atTop.eventually (hneck_ball z ρ hρ h1lt)
    obtain ⟨k, hk1, -, hk2⟩ := (hev1.and hev2).exists
    rw [inter_eq_left.mpr hball_sub2] at hk1
    linarith
  -- Step 4: Uniform local energy density bounds on `D n := ball 0 (n + 2) \ Z'`.
  let D : ℕ → Set ℂ := fun n ↦ ball (0 : ℂ) ((n : ℝ) + 2) \ (Z' : Set ℂ)
  have hD_open : ∀ n, IsOpen (D n) := fun n ↦ isOpen_ball.sdiff Z'.finite_toSet.isClosed
  have htail_ex : ∀ n : ℕ, ∃ M_n : ℕ, ∀ k ≥ M_n,
      ∀ z ∈ ball (0 : ℂ) ((n : ℝ) + 2),
        c (τ k) + (lam (τ k) : ℂ) * z ∈ ball (0 : ℂ) (2 * ε₀) := fun n ↦
    eventually_atTop.mp (hτ_mono.tendsto_atTop.eventually (hW_maps ((n : ℝ) + 2) (by positivity)))
  choose M_n hM_n using htail_ex
  have hbd_D : ∀ (n : ℕ) (K : Set ℂ), IsCompact K → K ⊆ D n →
      ∃ B : ℝ, ∀ k, ∀ z ∈ K, complexAreaDensity σ (W (τ (k + M_n n))) z ≤ B := by
    intro n K hK hKD
    -- Every `z ∈ K` has `closedBall z (2 * r) ⊆ ball 0 (n + 2)` with energy eventually `< δ_M`.
    have hsmall_ball : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ ball (0 : ℂ) ((n : ℝ) + 2) ∧
        ∀ᶠ k in atTop, ∫ y in ball z (2 * r), complexAreaDensity σ (W (τ (k + M_n n))) y < δ_M := by
      intro z hz
      obtain ⟨rn, hrn, hrn_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z (hKD hz).1
      by_cases hnorm : ‖z‖ ≤ 3 / 2
      · have hzD0 : z ∈ ball (0 : ℂ) 2 \ (Z' : Set ℂ) :=
          ⟨by rw [mem_ball, dist_zero_right]; linarith, (hKD hz).2⟩
        obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp
          (isOpen_ball.sdiff Z'.finite_toSet.isClosed) z hzD0
        obtain ⟨Bw, hBw⟩ := (isCompact_closedBall z (r₀ / 2)).exists_bound_of_continuousOn
          ((continuousOn_complexAreaDensity isOpen_ball hw₀_sm).mono
            ((closedBall_subset_ball (by linarith)).trans (hr₀_sub.trans sdiff_subset)))
        let Bw' : ℝ := max Bw 1
        have hBw'_pos : 0 < Bw' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        let r : ℝ := min (min (r₀ / 4) (rn / 4)) (√(δ_M / (8 * Real.pi * Bw')))
        have hr : 0 < r :=
          lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.mpr (by positivity))
        have hr1 : r ≤ min (r₀ / 4) (rn / 4) := min_le_left _ _
        have hr_r0 : 2 * r ≤ r₀ / 2 := by linarith [hr1.trans (min_le_left _ _)]
        have hr_rn : 2 * r < rn := by linarith [hr1.trans (min_le_right _ _)]
        have hcb2r_sub : closedBall z (2 * r) ⊆ ball (0 : ℂ) 2 \ (Z' : Set ℂ) :=
          (closedBall_subset_ball (by linarith)).trans hr₀_sub
        have hlim_int := (tendsto_setIntegral_of_tendsto_abs_zero (S := ball z (2 * r))
          ball_subset_closedBall
          (fun k ↦ (hdata0 (ψ₁ k)).2.2.1.mono_set (hcb2r_sub.trans sdiff_subset))
          (((continuousOn_complexAreaDensity isOpen_ball hw₀_sm).mono
            (hcb2r_sub.trans sdiff_subset)).integrableOn_compact (isCompact_closedBall _ _))
          (hL1_0 (closedBall z (2 * r)) (isCompact_closedBall _ _) hcb2r_sub)).comp
          (tendsto_add_atTop_nat (M_n n))
        have hw₀_small : ∫ y in ball z (2 * r), complexAreaDensity σ w₀ y < δ_M := by
          have hle1 : ∫ y in ball z (2 * r), complexAreaDensity σ w₀ y ≤
              ∫ _ in ball z (2 * r), Bw' := by
            refine setIntegral_mono_on
              ((((continuousOn_complexAreaDensity isOpen_ball hw₀_sm).mono
                (hcb2r_sub.trans sdiff_subset)).integrableOn_compact
                (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
              (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun y hy ↦
                (le_abs_self _).trans ((hBw y
                  (closedBall_subset_closedBall hr_r0 (ball_subset_closedBall hy))).trans
                  (le_max_left _ _))
          have hconst : ∫ _ in ball z (2 * r), Bw' = (2 * r) ^ 2 * Real.pi * Bw' := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_ball]
            rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
              ENNReal.coe_toReal, NNReal.coe_real_pi]
          have hr_sq : r ^ 2 ≤ δ_M / (8 * Real.pi * Bw') := by
            have h1 := mul_self_le_mul_self hr.le (min_le_right _ _)
            simpa [sq, Real.mul_self_sqrt (by positivity : 0 ≤ δ_M / (8 * Real.pi * Bw'))] using h1
          have hmul : r ^ 2 * (8 * Real.pi * Bw') ≤ δ_M :=
            (le_div_iff₀ (by positivity)).mp hr_sq
          linarith
        refine ⟨r, hr, (closedBall_subset_ball hr_rn).trans hrn_sub, ?_⟩
        exact hlim_int.eventually (gt_mem_nhds hw₀_small)
      · push Not at hnorm
        let r : ℝ := min (1 / 8) (rn / 4)
        have hr : 0 < r := lt_min (by positivity) (by positivity)
        have hr_rn : 2 * r < rn := by linarith [min_le_right (1 / 8) (rn / 4)]
        have h1lt : 1 < ‖z‖ - 2 * r := by linarith [min_le_left (1 / 8) (rn / 4)]
        refine ⟨r, hr, (closedBall_subset_ball hr_rn).trans hrn_sub, ?_⟩
        have hev := (tendsto_add_atTop_nat (M_n n)).eventually
          (hτ_mono.tendsto_atTop.eventually (hneck_ball z (2 * r) (by positivity) h1lt))
        exact hev.mono fun k hk ↦ hk.2.trans hη_lt
    -- Convert small ball energy to a uniform pointwise density bound on `ball z r`.
    have hpt_bd : ∀ z : ℂ, ∃ r > 0, z ∈ K →
        ∃ B : ℝ, ∀ k, ∀ w ∈ ball z r, complexAreaDensity σ (W (τ (k + M_n n))) w ≤ B := by
      intro z
      by_cases hz : z ∈ K
      · obtain ⟨r, hr, hcb_sub, hev_lt⟩ := hsmall_ball z hz
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_lt
        have htail_bd : ∀ k ≥ K₁, ∀ w ∈ ball z r,
            complexAreaDensity σ (W (τ (k + M_n n))) w ≤ C_M * δ_M / r ^ 2 := by
          intro k hk w hw
          have hbw_sub : ball w r ⊆ ball z (2 * r) := fun y hy ↦ by
            rw [mem_ball, dist_eq_norm] at hy hw ⊢
            have htri : ‖y - z‖ ≤ ‖y - w‖ + ‖w - z‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (y - w) (w - z)
            linarith
          have h2r_sub : ball z (2 * r) ⊆ ball (0 : ℂ) ((n : ℝ) + 2) :=
            ball_subset_closedBall.trans hcb_sub
          have hdat := hW_ball_data (τ (k + M_n n)) ((n : ℝ) + 2) (by positivity)
            (fun y hy ↦ h2ε_sub (hM_n n (k + M_n n) (Nat.le_add_left _ _) y hy))
          have hE_le : ∫ y in ball w r, complexAreaDensity σ (W (τ (k + M_n n))) y ≤
              ∫ y in ball z (2 * r), complexAreaDensity σ (W (τ (k + M_n n))) y :=
            setIntegral_mono_set (hdat.2.2.1.mono_set h2r_sub)
              (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
                complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hdat.2.1 y (h2r_sub hy)))
              hbw_sub.eventuallySubset
          have hE_lt : ∫ y in ball w r, complexAreaDensity σ (W (τ (k + M_n n))) y < δ_M :=
            hE_le.trans_lt (hK₁ k hk)
          have hmv := hmean hr (hdat.1.mono (hbw_sub.trans h2r_sub))
            (fun y hy ↦ hdat.2.1 y (h2r_sub (hbw_sub hy)))
            (hdat.2.2.1.mono_set (hbw_sub.trans h2r_sub)) hE_lt
          rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
          exact hmv.trans (mul_le_mul_of_nonneg_left hE_lt.le hC_M.le)
        have hfin_bd : ∀ k : Fin K₁, ∃ Bk : ℝ, ∀ w ∈ ball z r,
            complexAreaDensity σ (W (τ (k.1 + M_n n))) w ≤ Bk := fun k ↦ by
          have hdat := hW_ball_data (τ (k.1 + M_n n)) ((n : ℝ) + 2) (by positivity)
            (fun y hy ↦ h2ε_sub (hM_n n (k.1 + M_n n) (Nat.le_add_left _ _) y hy))
          obtain ⟨Bk, hBk⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
            ((continuousOn_complexAreaDensity isOpen_ball hdat.1).mono
              ((closedBall_subset_closedBall (by linarith)).trans hcb_sub))
          exact ⟨Bk, fun w hw ↦ (le_abs_self _).trans (hBk w (ball_subset_closedBall hw))⟩
        choose Bk hBk using hfin_bd
        refine ⟨r, hr, fun _ ↦ ⟨max (C_M * δ_M / r ^ 2) (∑ j : Fin K₁, max (Bk j) 0),
          fun k w hw ↦ ?_⟩⟩
        by_cases hk : k < K₁
        · have h1 : complexAreaDensity σ (W (τ (k + M_n n))) w ≤ max (Bk ⟨k, hk⟩) 0 :=
            (hBk ⟨k, hk⟩ w hw).trans (le_max_left _ _)
          have h2 : max (Bk ⟨k, hk⟩) 0 ≤ ∑ j : Fin K₁, max (Bk j) 0 :=
            Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_univ (⟨k, hk⟩ : Fin K₁))
          exact (h1.trans h2).trans (le_max_right _ _)
        · push Not at hk
          exact (htail_bd k hk w hw).trans (le_max_left _ _)
      · exact ⟨1, one_pos, fun h ↦ (hz h).elim⟩
    choose r hr hB_ex using hpt_bd
    obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball (x := z) (ε := r z))
      (fun z hz ↦ mem_biUnion hz (mem_ball_self (hr z)))
    let s : Finset ℂ := htfin.toFinset
    choose Bz hBz using fun z : s ↦ hB_ex z.1 (htK (htfin.mem_toFinset.1 z.2))
    refine ⟨∑ z ∈ s.attach, max (Bz z) 0, fun k w hw ↦ ?_⟩
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (htcov hw)
    let zs : s := ⟨z, htfin.mem_toFinset.2 hzt⟩
    have h1 : complexAreaDensity σ (W (τ (k + M_n n))) w ≤ max (Bz zs) 0 :=
      (hBz zs k w hwz).trans (le_max_left _ _)
    exact h1.trans (Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_attach s zs))
  -- Step 5: Cantor diagonalization across `D n` (`n : ℕ`).
  let Q : ℕ → (ℕ → ℕ) → Prop := fun n ψ ↦
    ∃ (v : ℂ → M) (hv : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (D n)),
      (∀ z ∈ D n, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) ∧
      (∀ K, IsCompact K → K ⊆ D n →
        (∀ V, IsOpen V → MapsTo v K V → ∀ᶠ k in atTop, MapsTo (W (τ (ψ k))) K V) ∧
        Tendsto (fun k ↦ ∫ y in K,
          |complexAreaDensity σ (W (τ (ψ k))) y - complexAreaDensity σ v y|) atTop (𝓝 0))
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_Q⟩ := exists_diagonal_subseq Q
    (fun n ψ hψ ↦ by
      have hsub_ge : ∀ k, M_n n ≤ ψ (k + M_n n) := fun k ↦
        (Nat.le_add_left (M_n n) k).trans (hψ.id_le _)
      have hdata_n : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (W (τ (ψ (k + M_n n)))) (D n) ∧
          (∀ z ∈ D n,
            IsPseudoholomorphicAt complexAlmostComplexStructure J (W (τ (ψ (k + M_n n)))) z) :=
        fun k ↦ by
          have hd := hW_ball_data (τ (ψ (k + M_n n))) ((n : ℝ) + 2) (by positivity)
            (fun z hz ↦ h2ε_sub (hM_n n _ (hsub_ge k) z hz))
          exact ⟨hd.1.mono sdiff_subset, fun z hz ↦ hd.2.1 z hz.1⟩
      have hbd_n : ∀ K, IsCompact K → K ⊆ D n →
          ∃ B, ∀ k, ∀ z ∈ K, complexAreaDensity σ (W (τ (ψ (k + M_n n)))) z ≤ B := by
        intro K hK hKD
        obtain ⟨B, hB⟩ := hbd_D n K hK hKD
        refine ⟨B, fun k z hz ↦ ?_⟩
        have hidx : ψ (k + M_n n) = (ψ (k + M_n n) - M_n n) + M_n n := by
          have := hsub_ge k; omega
        rw [hidx]
        exact hB (ψ (k + M_n n) - M_n n) z hz
      obtain ⟨χ, v, hv, hχ_mono, hv_hol, hco_n, hL1_n⟩ :=
        A.exists_subseq_tendsto_of_locally_bounded (hD_open n)
          (fun k ↦ (hdata_n k).1) (fun k ↦ (hdata_n k).2) hbd_n
      refine ⟨fun k ↦ χ k + M_n n, fun a b hab ↦ Nat.add_lt_add_right (hχ_mono hab) _,
        v, hv, hv_hol, fun K hK hKD ↦ ⟨fun V hV hmaps ↦ ?_, hL1_n K hK hKD⟩⟩
      let K_sub : Set (D n) := Subtype.val ⁻¹' K
      have hK_sub_comp : IsCompact K_sub :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKD)
      have hmaps_sub : MapsTo (fun p : D n ↦ v p.1) K_sub V := fun p hp ↦ hmaps hp
      have hev := (ContinuousMap.tendsto_nhds_compactOpen.1 hco_n) K_sub hK_sub_comp V hV hmaps_sub
      filter_upwards [hev] with k hk z hz
      exact hk (show (⟨z, hKD hz⟩ : D n) ∈ K_sub from hz))
    (fun n ψ χ hχ hQ ↦ by
      obtain ⟨v, hv, hv_hol, hconv⟩ := hQ
      refine ⟨v, hv, hv_hol, fun K hK hKD ↦ ⟨fun V hV hmaps ↦ ?_, ?_⟩⟩
      · exact hχ.tendsto_atTop.eventually ((hconv K hK hKD).1 V hV hmaps)
      · exact (hconv K hK hKD).2.comp hχ.tendsto_atTop)
    (fun n m ψ hQ ↦ by
      obtain ⟨v, hv, hv_hol, hconv⟩ := hQ
      refine ⟨v, hv, hv_hol, fun K hK hKD ↦ ⟨fun V hV hmaps ↦ ?_, ?_⟩⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp ((hconv K hK hKD).1 V hV hmaps)
        exact eventually_atTop.mpr ⟨m + N, fun k hk ↦ by
          have hk' : k = m + (k - m) := by omega
          rw [hk']; exact hN (k - m) (by omega)⟩
      · have hlim := (hconv K hK hKD).2
        rw [← tendsto_add_atTop_iff_nat m]
        simpa only [add_comm m] using hlim)
  -- Step 6: Glue `v n` on `D n` and `w₀` on `ball 0 2` into a global `w_inf : ℂ → M`.
  choose vn hvn_sm hvn_hol hvn_conv using hψ₂_Q
  let φ : ℕ → ℕ := τ ∘ ψ₂
  have hφ_mono : StrictMono φ := hτ_mono.comp hψ₂_mono
  have hpt_vn : ∀ (n : ℕ), ∀ z ∈ D n, Tendsto (fun k ↦ W (φ k) z) atTop (𝓝 (vn n z)) := by
    intro n z hz
    rw [_root_.tendsto_nhds]
    intro V hV hVz
    have hev := (hvn_conv n {z} isCompact_singleton (singleton_subset_iff.mpr hz)).1 V hV
      (by simpa [MapsTo] using hVz)
    exact hev.mono fun k hk ↦ hk rfl
  have hpt_w0 : ∀ z ∈ ball (0 : ℂ) 2 \ (Z' : Set ℂ),
      Tendsto (fun k ↦ W (φ k) z) atTop (𝓝 (w₀ z)) := by
    intro z hz
    rw [_root_.tendsto_nhds]
    intro V hV hVz
    have hev := (ContinuousMap.tendsto_nhds_compactOpen.1
      (hco0.comp hψ₂_mono.tendsto_atTop)) {⟨z, hz⟩} isCompact_singleton V hV
      (by simpa [MapsTo] using hVz)
    exact hev.mono fun k hk ↦ hk rfl
  let w_inf : ℂ → M := fun z ↦ if z ∈ Z' then w₀ z else vn (Nat.floor ‖z‖) z
  have hmem_Dn : ∀ z : ℂ, z ∉ Z' → z ∈ D (Nat.floor ‖z‖) := fun z hz ↦ by
    refine ⟨?_, hz⟩
    rw [mem_ball, dist_zero_right]
    have hlt : ‖z‖ < (Nat.floor ‖z‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
    linarith
  have heq_vn : ∀ n, EqOn w_inf (vn n) (D n) := by
    intro n z hz
    have hnot : z ∉ Z' := hz.2
    have hw_def : w_inf z = vn (Nat.floor ‖z‖) z := ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    rw [hw_def]
    exact tendsto_nhds_unique (hpt_vn (Nat.floor ‖z‖) z (hmem_Dn z hnot)) (hpt_vn n z hz)
  have heq_w0 : EqOn w_inf w₀ (ball (0 : ℂ) 2) := by
    intro z hz
    by_cases hzZ : z ∈ Z'
    · simp [w_inf, hzZ]
    · have hzD : z ∈ ball (0 : ℂ) 2 \ (Z' : Set ℂ) := ⟨hz, hzZ⟩
      have hw_def : w_inf z = vn (Nat.floor ‖z‖) z := ite_eq_right_iff.mpr fun h ↦ (hzZ h).elim
      rw [hw_def]
      exact tendsto_nhds_unique (hpt_vn (Nat.floor ‖z‖) z (hmem_Dn z hzZ)) (hpt_w0 z hzD)
  have hw_inf_sm : ContMDiff 𝓘(ℝ, ℂ) I' ∞ w_inf := by
    intro z
    by_cases hzZ : z ∈ Z'
    · have hz2 : z ∈ ball (0 : ℂ) 2 := hZ'_sub2 hzZ
      exact (hw₀_sm.contMDiffAt (isOpen_ball.mem_nhds hz2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz2) heq_w0)
    · let n := Nat.floor ‖z‖
      have hzD : z ∈ D n := hmem_Dn z hzZ
      exact ((hvn_sm n).contMDiffAt ((hD_open n).mem_nhds hzD)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((hD_open n).mem_nhds hzD) (heq_vn n))
  have hw_inf_hol : IsPseudoholomorphic complexAlmostComplexStructure J w_inf := by
    rw [isPseudoholomorphic_iff]
    intro z
    by_cases hzZ : z ∈ Z'
    · have hz2 : z ∈ ball (0 : ℂ) 2 := hZ'_sub2 hzZ
      have h1 := hw₀_hol z hz2
      have hev : w_inf =ᶠ[𝓝 z] w₀ := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz2) heq_w0
      exact isPseudoholomorphicAt_of_hasMFDerivAt
        (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev)
        (by rw [hev.self_of_nhds]; exact h1.mfderiv_apply_commute)
    · let n := Nat.floor ‖z‖
      have hzD : z ∈ D n := hmem_Dn z hzZ
      have h1 := hvn_hol n z hzD
      have hev : w_inf =ᶠ[𝓝 z] vn n :=
        Filter.eventuallyEq_of_mem ((hD_open n).mem_nhds hzD) (heq_vn n)
      exact isPseudoholomorphicAt_of_hasMFDerivAt
        (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev)
        (by rw [hev.self_of_nhds]; exact h1.mfderiv_apply_commute)
  have hdens_vn : ∀ n, EqOn (complexAreaDensity σ w_inf) (complexAreaDensity σ (vn n)) (D n) := by
    intro n z hz
    have hev : w_inf =ᶠ[𝓝 z] vn n := Filter.eventuallyEq_of_mem ((hD_open n).mem_nhds hz) (heq_vn n)
    obtain ⟨i, hi_src, _⟩ := A.hcov (vn n z)
    have hwinf_src : w_inf z ∈ (A.ψ i).source := by rwa [heq_vn n hz]
    rw [A.complexAreaDensity_eq_stdSympL2 i (hw_inf_hol.isPseudoholomorphicAt z).mdifferentiableAt
        hwinf_src,
      A.complexAreaDensity_eq_stdSympL2 i (hvn_hol n z hz).mdifferentiableAt hi_src,
      (hev.fun_comp (A.ψ i)).fderiv_eq]
  -- Compact-open and `L¹` convergence on every compact `K ⊆ (Z')ᶜ`.
  have hconv_all : ∀ K, IsCompact K → K ⊆ (Z' : Set ℂ)ᶜ →
      (∀ V, IsOpen V → MapsTo w_inf K V → ∀ᶠ k in atTop, MapsTo (W (φ k)) K V) ∧
      Tendsto (fun k ↦ ∫ y in K,
        |complexAreaDensity σ (W (φ k)) y - complexAreaDensity σ w_inf y|) atTop (𝓝 0) := by
    intro K hK hKZ
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
    obtain ⟨n, hn⟩ := exists_nat_gt R₀
    have hKD : K ⊆ D n := fun z hz ↦
      ⟨ball_subset_ball (by linarith) (hR₀ hz), hKZ hz⟩
    refine ⟨fun V hV hmaps ↦ ?_, ?_⟩
    · refine (hvn_conv n K hK hKD).1 V hV fun z hz ↦ ?_
      rw [← heq_vn n (hKD hz)]; exact hmaps hz
    · have hcongr : ∀ k,
          ∫ y in K, |complexAreaDensity σ (W (φ k)) y - complexAreaDensity σ w_inf y| =
          ∫ y in K, |complexAreaDensity σ (W (φ k)) y - complexAreaDensity σ (vn n) y| := fun k ↦
        setIntegral_congr_fun hK.measurableSet fun z hz ↦ by rw [hdens_vn n (hKD hz)]
      simp_rw [hcongr]
      exact (hvn_conv n K hK hKD).2
  -- Global integrability of `complexAreaDensity σ w_inf` on `ℂ`.
  have hw_inf_int : Integrable (complexAreaDensity σ w_inf) := by
    have hopen_c : IsOpen ((Z' : Set ℂ)ᶜ) := Z'.finite_toSet.isClosed.isOpen_compl
    have hint_c : IntegrableOn (complexAreaDensity σ w_inf) ((Z' : Set ℂ)ᶜ) := by
      refine (integrableOn_and_setIntegral_le_of_compact_exhaustion hopen_c
        ((continuousOn_complexAreaDensity isOpen_univ hw_inf_sm.contMDiffOn).mono (subset_univ _))
        (fun z _ ↦ complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
          (hw_inf_hol.isPseudoholomorphicAt z))
        hE_nn fun K hK hKZ ↦ ?_).1
      obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
      obtain ⟨n, hn⟩ := exists_nat_gt R₀
      have hK_ball : K ⊆ ball (0 : ℂ) ((n : ℝ) + 2) :=
        hR₀.trans (ball_subset_ball (by linarith))
      have hev_le : ∀ᶠ k in atTop, ∫ y in K, complexAreaDensity σ (W (φ k)) y ≤ E := by
        refine eventually_atTop.mpr ⟨M_n n, fun k hk ↦ ?_⟩
        have hdat := hW_ball_data (φ k) ((n : ℝ) + 2) (by positivity)
          (fun z hz ↦ h2ε_sub (hM_n n (ψ₂ k) (hk.trans (hψ₂_mono.id_le k)) z hz))
        exact (setIntegral_mono_set hdat.2.2.1
          (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
            complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hdat.2.1 z hz))
          hK_ball.eventuallySubset).trans hdat.2.2.2
      have hlim_K : Tendsto (fun k ↦ ∫ y in K, complexAreaDensity σ (W (φ k)) y) atTop
          (𝓝 (∫ y in K, complexAreaDensity σ w_inf y)) := by
        rw [← tendsto_add_atTop_iff_nat (M_n n)]
        refine tendsto_setIntegral_of_tendsto_abs_zero Subset.rfl
          (fun k ↦ (hW_ball_data (φ (k + M_n n)) ((n : ℝ) + 2) (by positivity)
            (fun z hz ↦ h2ε_sub (hM_n n _
              ((Nat.le_add_left _ _).trans (hψ₂_mono.id_le _)) z hz))).2.2.1.mono_set hK_ball)
          (((continuousOn_complexAreaDensity isOpen_univ hw_inf_sm.contMDiffOn).mono
            (subset_univ _)).integrableOn_compact hK)
          ((hconv_all K hK hKZ).2.comp (tendsto_add_atTop_nat (M_n n)))
      exact le_of_tendsto hlim_K hev_le
    have hae : ((Z' : Set ℂ)ᶜ : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
      rw [compl_eq_univ_sdiff]
      exact sdiff_null_ae_eq_self (Z'.finite_toSet.measure_zero volume)
    rw [← integrableOn_univ, IntegrableOn, ← Measure.restrict_congr_set hae]
    exact hint_c
  refine ⟨φ, Z', w_inf, hφ_mono, hZ'_cb, hw_inf_sm, hw_inf_hol, hw_inf_int, ?_, hconv_all⟩
  intro z hz ε hε
  exact hψ₂_mono.tendsto_atTop.eventually (hZ'_conc z hz ε hε)


end BubbleExtraction

end TauCeti

end
