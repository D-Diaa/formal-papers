module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceJordanCut

import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Absorbing a Jordan Curve Inside a Single Cell

Given a `SurfaceDiskPatch` `P` and a Jordan curve `K` contained inside a single disk cell
`C ∈ P.cells` that meets `frontier C` in at most one point, we refine `P` (without changing
`P.carrier`) into a `SurfaceDiskPatch` `P'` whose graph locus contains `K`, with no cell interior
meeting `K` and every edge either contained in `K` or having its open interior disjoint from `K`.

The construction connects two points of `sphere 0 1 \ Γ` by straight radial segments to an interior
point `z₀ ∈ jordanInside Γ`, truncates each at its first hit on `Γ` (giving distinct points
`p, q ∈ Γ ∩ ball 0 1`), splits `C` along `seg₁ ++ Γ₁ ++ seg₂.symm`, subdivides at `{p, q}`, and
splits the remaining subcell(s) along `Γ₂` (or its two pieces separated by the unique possible
point of `Γ ∩ sphere 0 1`).
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-- Two distinct radial segments from `sphere (0 : ℂ) 1` to an interior point `z₀ ∈ ball (0 : ℂ) 1`
are disjoint except at their common endpoint `z₀` (`t = 1`). -/
private lemma radial_seg_disj_of_ne {z₀ u₁ u₂ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hu₁ : u₁ ∈ sphere (0 : ℂ) 1) (hu₂ : u₂ ∈ sphere (0 : ℂ) 1) (hne : u₁ ≠ u₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ < 1) (hs₂ : s₂ < 1) :
    (1 - s₁) • u₁ + s₁ • z₀ ≠ (1 - s₂) • u₂ + s₂ • z₀ := by
  intro hEq
  have h1 : (1 - s₁) • (u₁ - z₀) = (1 - s₂) • (u₂ - z₀) := by
    have h0 : (1 - s₁) • u₁ + s₁ • z₀ - z₀ = (1 - s₂) • u₂ + s₂ • z₀ - z₀ :=
      congrArg (· - z₀) hEq
    have hl : (1 - s₁) • u₁ + s₁ • z₀ - z₀ = (1 - s₁) • (u₁ - z₀) := by
      simp only [Complex.real_smul]; push_cast; ring
    have hr : (1 - s₂) • u₂ + s₂ • z₀ - z₀ = (1 - s₂) • (u₂ - z₀) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [← hl, ← hr]; exact h0
  let c : ℝ := (1 - s₂) / (1 - s₁)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hs₂) (sub_pos.mpr hs₁)
  have hu₁_eq : u₁ = z₀ + c • (u₂ - z₀) := by
    have hinv : u₁ - z₀ = c • (u₂ - z₀) := by
      have h0 : 1 - s₁ ≠ 0 := (sub_pos.mpr hs₁).ne'
      calc u₁ - z₀ = (1 - s₁)⁻¹ • ((1 - s₁) • (u₁ - z₀)) := by rw [inv_smul_smul₀ h0]
        _ = (1 - s₁)⁻¹ • ((1 - s₂) • (u₂ - z₀)) := by rw [h1]
        _ = c • (u₂ - z₀) := by rw [smul_smul]; congr 1; dsimp [c]; ring
    rw [← hinv]; abel
  let d : ℂ := u₂ - z₀
  have hnorm_sq : ∀ r : ℝ, ‖z₀ + r • d‖ ^ 2 =
      ‖z₀‖ ^ 2 + 2 * r * (z₀.re * d.re + z₀.im * d.im) + r ^ 2 * ‖d‖ ^ 2 := fun r ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hsq1 : ‖z₀ + c • d‖ ^ 2 = 1 := by
    rw [← hu₁_eq, mem_sphere_zero_iff_norm.mp hu₁, one_pow]
  have hsq2 : ‖z₀ + (1 : ℝ) • d‖ ^ 2 = 1 := by
    rw [one_smul, show z₀ + d = u₂ by dsimp [d]; abel, mem_sphere_zero_iff_norm.mp hu₂, one_pow]
  rw [hnorm_sq c] at hsq1
  rw [hnorm_sq 1, one_pow, one_mul, mul_one] at hsq2
  have hprod : (c - 1) * (1 - ‖z₀‖ ^ 2 + c * ‖d‖ ^ 2) = 0 := by nlinarith
  have hpos : 0 < 1 - ‖z₀‖ ^ 2 + c * ‖d‖ ^ 2 := by
    have hzlt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have h1 : ‖z₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₀]
    have h2 : 0 ≤ c * ‖d‖ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  rw [hc1, one_smul] at hu₁_eq
  exact hne (by simpa [d] using hu₁_eq)

/-- If a Jordan curve `K ⊆ C` lies inside a single cell `C ∈ P.cells` and meets `frontier C` in at
most one point, then `P` can be refined (preserving `P.carrier`) to a `SurfaceDiskPatch P'` whose
graph locus contains `K`, with no cell interior meeting `K` and every edge either contained in `K`
or having its open interior disjoint from `K`. -/
theorem SurfaceDiskPatch.exists_split_along_interior_jordan {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells)
    {eC : closedBall (0 : ℂ) 1 ≃ₜ C}
    (heC_int : (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
      {z | (z : ℂ) ∈ ball (0 : ℂ) 1} = interior C)
    (heC_fr : (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
      {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = frontier C)
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hΓ_cb : Γ ⊆ closedBall (0 : ℂ) 1)
    (hΓ_sph_sub : ∃ w₀ : ℂ, Γ ∩ sphere (0 : ℂ) 1 ⊆ {w₀}) :
    let K : Set S := (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ Γ}
    ∃ P' : SurfaceDiskPatch S,
      P'.carrier = P.carrier ∧
      K ⊆ P'.graph.locus ∧
      (∀ D ∈ P'.cells, Disjoint (interior D) K) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ K ∨ Disjoint (e \ (P'.graph.verts : Set S)) K) := by
  intro K
  obtain ⟨-, -, -, hfr_loc, -, -, hdisjC⟩ := P.cell_disk C hC
  -- Step 1: `filledHull Γ ⊆ closedBall 0 1` and pick `z₀ ∈ jordanInside Γ ⊆ ball 0 1`.
  have hfill_sub : TauCeti.filledHull Γ ⊆ closedBall (0 : ℂ) 1 := by
    have hsph := TauCeti.isJordanCurve_sphere (c := (0 : ℂ)) (r := 1) one_pos
    have hcb_eq : (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside (sphere (0 : ℂ) 1) := by
      rw [← TauCeti.filledHull_sphere 0 zero_le_one]
      ext z; exact TauCeti.mem_jordanOutside_iff.symm
    have hcb_self : TauCeti.filledHull (closedBall (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
      TauCeti.filledHull_eq_self (hcb_eq ▸ hsph.isConnected_jordanOutside.isPreconnected)
        (hcb_eq ▸ hsph.not_isBounded_jordanOutside)
    exact hcb_self ▸ TauCeti.filledHull_mono hΓ_cb
  obtain ⟨z₀, hz₀_in⟩ := hΓ.isConnected_jordanInside.nonempty
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
    have hsub := interior_maximal ((TauCeti.jordanInside_subset_filledHull Γ).trans hfill_sub)
      hΓ.isOpen_jordanInside
    have h0 := hsub hz₀_in
    rwa [interior_closedBall (0 : ℂ) one_ne_zero] at h0
  -- Step 2: Pick two distinct points `u₁, u₂ ∈ sphere 0 1 \ Γ` from `{1, -1, I}`.
  obtain ⟨w₀, hw₀_sub⟩ := hΓ_sph_sub
  have hu_pair : ∃ u₁ u₂ : ℂ, u₁ ∈ sphere (0 : ℂ) 1 ∧ u₂ ∈ sphere (0 : ℂ) 1 ∧
      u₁ ≠ u₂ ∧ u₁ ∉ Γ ∧ u₂ ∉ Γ := by
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hm1s : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hIs : Complex.I ∈ sphere (0 : ℂ) 1 := by simp
    have hne1m1 : (1 : ℂ) ≠ -1 := by norm_num
    have hne1I : (1 : ℂ) ≠ Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    have hnem1I : (-1 : ℂ) ≠ Complex.I := by intro h; have := congrArg Complex.im h; simp at this
    by_cases h1 : (1 : ℂ) ∈ Γ
    · have hw : (1 : ℂ) = w₀ := hw₀_sub ⟨h1, h1s⟩
      exact ⟨-1, Complex.I, hm1s, hIs, hnem1I,
        fun h ↦ hne1m1 (hw.trans (hw₀_sub ⟨h, hm1s⟩).symm),
        fun h ↦ hne1I (hw.trans (hw₀_sub ⟨h, hIs⟩).symm)⟩
    · by_cases hm1 : (-1 : ℂ) ∈ Γ
      · have hw : (-1 : ℂ) = w₀ := hw₀_sub ⟨hm1, hm1s⟩
        exact ⟨1, Complex.I, h1s, hIs, hne1I, h1,
          fun h ↦ hnem1I (hw.trans (hw₀_sub ⟨h, hIs⟩).symm)⟩
      · exact ⟨1, -1, h1s, hm1s, hne1m1, h1, hm1⟩
  obtain ⟨u₁, u₂, hu₁_sph, hu₂_sph, hu₁₂, hu₁Γ, hu₂Γ⟩ := hu_pair
  -- Step 3: For each `u ∈ sphere 0 1 \ Γ`, find the first hit `t ∈ Ioo 0 1` of `u → z₀` on `Γ`.
  have hfirst_hit : ∀ u : ℂ, u ∈ sphere (0 : ℂ) 1 → u ∉ Γ →
      ∃ t : I, (0 : ℝ) < t.1 ∧ t.1 < 1 ∧
        ((1 - t.1) • u + t.1 • z₀) ∈ Γ ∧
        ∀ s : I, s.1 < t.1 → ((1 - s.1) • u + s.1 • z₀) ∉ Γ := by
    intro u hu_sph huΓ
    let seg : I → ℂ := fun t ↦ (1 - t.1) • u + t.1 • z₀
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    let T : Set I := seg ⁻¹' Γ
    have hT_ne : T.Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      have hdisj : ∀ t : I, seg t ∉ Γ := fun t ht ↦ by
        have : t ∈ T := ht; rw [hne] at this; exact this
      have h0_out : seg 0 ∉ TauCeti.filledHull Γ := fun hf ↦ by
        have hu_eq : seg 0 = u := by simp [seg]
        rw [hu_eq] at hf
        have hin : u ∈ TauCeti.jordanInside Γ := TauCeti.mem_jordanInside_iff.mpr ⟨hf, huΓ⟩
        have hsub := interior_maximal ((TauCeti.jordanInside_subset_filledHull Γ).trans hfill_sub)
          hΓ.isOpen_jordanInside
        have hu_ball : u ∈ ball (0 : ℂ) 1 := by
          have := hsub hin; rwa [interior_closedBall (0 : ℂ) one_ne_zero] at this
        linarith [mem_ball_zero_iff.mp hu_ball, mem_sphere_zero_iff_norm.mp hu_sph]
      have h1_in : seg 1 ∈ TauCeti.jordanInside Γ := by simpa [seg] using hz₀_in
      let U₁ := seg ⁻¹' TauCeti.jordanInside Γ
      let U₂ := seg ⁻¹' (TauCeti.filledHull Γ)ᶜ
      have hcov : (univ : Set I) ⊆ U₁ ∪ U₂ := fun t _ ↦ by
        by_cases hf : seg t ∈ TauCeti.filledHull Γ
        · exact Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hf, hdisj t⟩)
        · exact Or.inr hf
      obtain ⟨t, -, ht1, ht2⟩ := isConnected_univ.isPreconnected U₁ U₂
        (hΓ.isOpen_jordanInside.preimage hseg_cont)
        (hΓ.isClosed.isClosed_filledHull.isOpen_compl.preimage hseg_cont)
        hcov ⟨1, mem_univ _, h1_in⟩ ⟨0, mem_univ _, h0_out⟩
      exact ht2 (TauCeti.jordanInside_subset_filledHull Γ ht1)
    have hT_comp : IsCompact T := isCompact_univ.of_isClosed_subset
      (hΓ.isClosed.preimage hseg_cont) (subset_univ _)
    obtain ⟨t, htT, ht_min⟩ := hT_comp.exists_isMinOn hT_ne continuous_subtype_val.continuousOn
    have ht_pos : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 fun h0 ↦ by
      have : t = 0 := Subtype.ext h0.symm
      rw [this] at htT; exact huΓ (by simpa [T, seg] using htT)
    have ht_lt1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦ by
      have : t = 1 := Subtype.ext h1
      rw [this] at htT
      exact (TauCeti.mem_jordanInside_iff.mp hz₀_in).2 (by simpa [T, seg] using htT)
    exact ⟨t, ht_pos, ht_lt1, htT, fun s hs hmem ↦ not_le.mpr hs (ht_min hmem)⟩
  obtain ⟨t₁, ht₁_pos, ht₁_lt1, hpΓ, hp_first⟩ := hfirst_hit u₁ hu₁_sph hu₁Γ
  obtain ⟨t₂, ht₂_pos, ht₂_lt1, hqΓ, hq_first⟩ := hfirst_hit u₂ hu₂_sph hu₂Γ
  let p : ℂ := (1 - t₁.1) • u₁ + t₁.1 • z₀
  let q : ℂ := (1 - t₂.1) • u₂ + t₂.1 • z₀
  have hseg_ball : ∀ (u : ℂ), u ∈ sphere (0 : ℂ) 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      (1 - s) • u + s • z₀ ∈ ball (0 : ℂ) 1 := fun u hu s hs0 hs1 ↦ by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le ((1 - s) • u) (s • z₀)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1),
      Real.norm_of_nonneg hs0.le, mem_sphere_zero_iff_norm.mp hu, mul_one] at htri
    have hz : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
    nlinarith
  have hp_ball : p ∈ ball (0 : ℂ) 1 := hseg_ball u₁ hu₁_sph t₁.1 ht₁_pos t₁.2.2
  have hq_ball : q ∈ ball (0 : ℂ) 1 := hseg_ball u₂ hu₂_sph t₂.1 ht₂_pos t₂.2.2
  have hpq : p ≠ q := radial_seg_disj_of_ne hz₀_ball hu₁_sph hu₂_sph hu₁₂ ht₁_lt1 ht₂_lt1
  let seg₁ : Path u₁ p :=
    { toFun := fun s ↦ (1 - (s.1 * t₁.1)) • u₁ + (s.1 * t₁.1) • z₀
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.mul continuous_const)).smul
          continuous_const).add
          ((continuous_subtype_val.mul continuous_const).smul continuous_const)
      source' := by simp
      target' := by simp [p] }
  let seg₂ : Path u₂ q :=
    { toFun := fun s ↦ (1 - (s.1 * t₂.1)) • u₂ + (s.1 * t₂.1) • z₀
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.mul continuous_const)).smul
          continuous_const).add
          ((continuous_subtype_val.mul continuous_const).smul continuous_const)
      source' := by simp
      target' := by simp [q] }
  have hseg₁_inj : Injective seg₁ := fun a b hEq ↦ Subtype.ext (by
    have h1 : (a.1 * t₁.1 - b.1 * t₁.1) • (z₀ - u₁) = 0 := by
      have hsub : seg₁ a - seg₁ b = 0 := sub_eq_zero.mpr hEq
      have hrw : seg₁ a - seg₁ b = (a.1 * t₁.1 - b.1 * t₁.1) • (z₀ - u₁) := by
        change ((1 - a.1 * t₁.1) • u₁ + (a.1 * t₁.1) • z₀) -
            ((1 - b.1 * t₁.1) • u₁ + (b.1 * t₁.1) • z₀) = _
        simp only [Complex.real_smul]; push_cast; ring
      rwa [← hrw]
    have hne : z₀ - u₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [mem_ball_zero_iff.mp (h ▸ hz₀_ball), mem_sphere_zero_iff_norm.mp hu₁_sph]
    have h0 := (smul_eq_zero.mp h1).resolve_right hne
    nlinarith)
  have hseg₂_inj : Injective seg₂ := fun a b hEq ↦ Subtype.ext (by
    have h1 : (a.1 * t₂.1 - b.1 * t₂.1) • (z₀ - u₂) = 0 := by
      have hsub : seg₂ a - seg₂ b = 0 := sub_eq_zero.mpr hEq
      have hrw : seg₂ a - seg₂ b = (a.1 * t₂.1 - b.1 * t₂.1) • (z₀ - u₂) := by
        change ((1 - a.1 * t₂.1) • u₂ + (a.1 * t₂.1) • z₀) -
            ((1 - b.1 * t₂.1) • u₂ + (b.1 * t₂.1) • z₀) = _
        simp only [Complex.real_smul]; push_cast; ring
      rwa [← hrw]
    have hne : z₀ - u₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [mem_ball_zero_iff.mp (h ▸ hz₀_ball), mem_sphere_zero_iff_norm.mp hu₂_sph]
    have h0 := (smul_eq_zero.mp h1).resolve_right hne
    nlinarith)
  have hseg₁₂_disj : Disjoint (range seg₁) (range seg₂) := by
    rw [disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact radial_seg_disj_of_ne hz₀_ball hu₁_sph hu₂_sph hu₁₂
      (by nlinarith [a.2.2, ht₁_lt1, ht₁_pos]) (by nlinarith [b.2.2, ht₂_lt1, ht₂_pos]) hb.symm
  have hseg₁_inter_Γ : range seg₁ ∩ Γ = {p} := by
    ext z; constructor
    · rintro ⟨⟨a, rfl⟩, hΓz⟩
      rcases eq_or_lt_of_le a.2.2 with ha1 | ha1
      · have : a = 1 := Subtype.ext ha1; rw [this, seg₁.target]; rfl
      · exfalso
        have hlt : a.1 * t₁.1 < t₁.1 := by nlinarith [ht₁_pos]
        exact hp_first ⟨a.1 * t₁.1, mul_nonneg a.2.1 ht₁_pos.le, by nlinarith [a.2.2, t₁.2.2]⟩
          hlt hΓz
    · rintro rfl; exact ⟨seg₁.target_mem_range, hpΓ⟩
  have hseg₂_inter_Γ : range seg₂ ∩ Γ = {q} := by
    ext z; constructor
    · rintro ⟨⟨b, rfl⟩, hΓz⟩
      rcases eq_or_lt_of_le b.2.2 with hb1 | hb1
      · have : b = 1 := Subtype.ext hb1; rw [this, seg₂.target]; rfl
      · exfalso
        have hlt : b.1 * t₂.1 < t₂.1 := by nlinarith [ht₂_pos]
        exact hq_first ⟨b.1 * t₂.1, mul_nonneg b.2.1 ht₂_pos.le, by nlinarith [b.2.2, t₂.2.2]⟩
          hlt hΓz
    · rintro rfl; exact ⟨seg₂.target_mem_range, hqΓ⟩
  -- Step 4: Split `Γ` at `p, q` into `Γ₁, Γ₂ : Path p q` where `Γ₁` avoids `sphere 0 1`.
  obtain ⟨α₁, α₂, hα₁_inj, hα₂_inj, hα_un, hα_inter⟩ :=
    TauCeti.exists_jordan_arcs_of_ne hΓ hpΓ hqΓ hpq
  have hchoose_arcs : ∃ Γ₁ Γ₂ : Path p q,
      Injective Γ₁ ∧ Injective Γ₂ ∧ range Γ₁ ∪ range Γ₂ = Γ ∧ range Γ₁ ∩ range Γ₂ = {p, q} ∧
      range Γ₁ ⊆ ball (0 : ℂ) 1 := by
    have hsub_ball : ∀ α : Path p q, range α ⊆ Γ →
        (w₀ ∉ range α ∨ w₀ ∉ sphere (0 : ℂ) 1) → range α ⊆ ball (0 : ℂ) 1 := by
      intro α hαΓ hw z hz
      have hz_cb : z ∈ closedBall (0 : ℂ) 1 := hΓ_cb (hαΓ hz)
      have hz_nsph : z ∉ sphere (0 : ℂ) 1 := fun hs ↦ by
        have hzw : z = w₀ := hw₀_sub ⟨hαΓ hz, hs⟩
        rcases hw with h1 | h2
        · exact h1 (hzw ▸ hz)
        · exact h2 (hzw ▸ hs)
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz_cb)
        (fun heq ↦ hz_nsph (mem_sphere_zero_iff_norm.mpr heq))
    by_cases hw1 : w₀ ∈ range α₁
    · by_cases hw2 : w₀ ∈ range α₂
      · have hw_nsph : w₀ ∉ sphere (0 : ℂ) 1 := fun hs ↦ by
          rcases (hα_inter.subset ⟨hw1, hw2⟩ : w₀ ∈ ({p, q} : Set ℂ)) with rfl | rfl
          · linarith [mem_ball_zero_iff.mp hp_ball, mem_sphere_zero_iff_norm.mp hs]
          · linarith [mem_ball_zero_iff.mp hq_ball, mem_sphere_zero_iff_norm.mp hs]
        exact ⟨α₁, α₂, hα₁_inj, hα₂_inj, hα_un, hα_inter,
          hsub_ball α₁ (hα_un ▸ subset_union_left) (Or.inr hw_nsph)⟩
      · exact ⟨α₂, α₁, hα₂_inj, hα₁_inj, by rw [union_comm, hα_un], by rw [inter_comm, hα_inter],
          hsub_ball α₂ (hα_un ▸ subset_union_right) (Or.inl hw2)⟩
    · exact ⟨α₁, α₂, hα₁_inj, hα₂_inj, hα_un, hα_inter,
        hsub_ball α₁ (hα_un ▸ subset_union_left) (Or.inl hw1)⟩
  obtain ⟨Γ₁, Γ₂, hΓ₁_inj, hΓ₂_inj, hΓ_un, hΓ_inter, hΓ₁_ball⟩ := hchoose_arcs
  have hΓ₁_sub : range Γ₁ ⊆ Γ := hΓ_un ▸ subset_union_left
  have hΓ₂_sub : range Γ₂ ⊆ Γ := hΓ_un ▸ subset_union_right
  -- Step 5: Build the 3-piece crosscut `δ_ℂ = (seg₁.trans Γ₁).trans seg₂.symm : Path u₁ u₂`.
  let δ_ℂ : Path u₁ u₂ := (seg₁.trans Γ₁).trans seg₂.symm
  have hseg₁Γ₁_inter : range seg₁ ∩ range Γ₁ = {p} := by
    refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hseg₁_inter_Γ.subset ⟨h1, hΓ₁_sub h2⟩) ?_
    rintro _ rfl; exact ⟨seg₁.target_mem_range, Γ₁.source_mem_range⟩
  have hseg₁Γ₁_inj : Injective (seg₁.trans Γ₁) :=
    injective_trans_of_inter_eq_singleton hseg₁_inj hΓ₁_inj hseg₁Γ₁_inter
  have hseg₁Γ₁_seg₂_inter : range (seg₁.trans Γ₁) ∩ range seg₂.symm = {q} := by
    rw [Path.trans_range, Path.symm_range]
    refine Subset.antisymm ?_
      (by rintro _ rfl; exact ⟨Or.inr Γ₁.target_mem_range, seg₂.target_mem_range⟩)
    rintro z ⟨h1 | h2, hs2⟩
    · exact (disjoint_left.mp hseg₁₂_disj h1 hs2).elim
    · exact hseg₂_inter_Γ.subset ⟨hs2, hΓ₁_sub h2⟩
  have hδℂ_inj : Injective δ_ℂ :=
    injective_trans_of_inter_eq_singleton hseg₁Γ₁_inj
      (fun s₁ s₂ h ↦ Subtype.ext (by
        have h' := congrArg Subtype.val (hseg₂_inj h)
        change 1 - s₁.1 = 1 - s₂.1 at h'; linarith)) hseg₁Γ₁_seg₂_inter
  have hδℂ_cb : ∀ s : I, δ_ℂ s ∈ closedBall (0 : ℂ) 1 := fun s ↦ by
    have hmem : δ_ℂ s ∈ range δ_ℂ := mem_range_self s
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
    rcases hmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨b, hb⟩
    · rw [← ha]
      exact convex_closedBall (0 : ℂ) 1 (sphere_subset_closedBall hu₁_sph)
        (ball_subset_closedBall hz₀_ball) (by nlinarith [a.2.2, t₁.2.2]) (mul_nonneg a.2.1 t₁.2.1)
        (sub_add_cancel _ _)
    · rw [← ha]; exact ball_subset_closedBall (hΓ₁_ball (mem_range_self a))
    · rw [← hb]
      exact convex_closedBall (0 : ℂ) 1 (sphere_subset_closedBall hu₂_sph)
        (ball_subset_closedBall hz₀_ball) (by nlinarith [b.2.2, t₂.2.2]) (mul_nonneg b.2.1 t₂.2.1)
        (sub_add_cancel _ _)
  have hδℂ_int : ∀ s ∈ Ioo (0 : I) 1, δ_ℂ s ∈ ball (0 : ℂ) 1 := fun s ⟨hs0, hs1⟩ ↦ by
    have hne0 : δ_ℂ s ≠ u₁ := fun h ↦ hs0.ne' (hδℂ_inj (h.trans δ_ℂ.source.symm))
    have hne1 : δ_ℂ s ≠ u₂ := fun h ↦ hs1.ne (hδℂ_inj (h.trans δ_ℂ.target.symm))
    have hmem : δ_ℂ s ∈ range δ_ℂ := mem_range_self s
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
    rcases hmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨b, hb⟩
    · rw [← ha]
      have ha0 : (0 : ℝ) < a.1 := lt_of_le_of_ne a.2.1 fun h0 ↦
        hne0 (ha.symm.trans (by have : a = 0 := Subtype.ext h0.symm; rw [this, seg₁.source]))
      exact hseg_ball u₁ hu₁_sph (a.1 * t₁.1) (mul_pos ha0 ht₁_pos) (by nlinarith [a.2.2, t₁.2.2])
    · exact ha ▸ hΓ₁_ball (mem_range_self a)
    · rw [← hb]
      have hb0 : (0 : ℝ) < b.1 := lt_of_le_of_ne b.2.1 fun h0 ↦
        hne1 (hb.symm.trans (by have : b = 0 := Subtype.ext h0.symm; rw [this, seg₂.source]))
      exact hseg_ball u₂ hu₂_sph (b.1 * t₂.1) (mul_pos hb0 ht₂_pos) (by nlinarith [b.2.2, t₂.2.2])
  -- Step 6: Subdivide at `{eC u₁, eC u₂}`, split `C` along `eC ∘ δ_ℂ`, subdivide at `{eC p, eC q}`.
  let embC : closedBall (0 : ℂ) 1 → S := fun z ↦ (eC z : S)
  have hembC_cont : Continuous embC := continuous_subtype_val.comp eC.continuous
  have hembC_inj : Injective embC := fun z₁ z₂ h ↦ eC.injective (Subtype.ext h)
  let su₁ : S := embC ⟨u₁, sphere_subset_closedBall hu₁_sph⟩
  let su₂ : S := embC ⟨u₂, sphere_subset_closedBall hu₂_sph⟩
  have hsu₁_loc : su₁ ∈ P.graph.locus :=
    hfr_loc (heC_fr ▸ ⟨⟨u₁, sphere_subset_closedBall hu₁_sph⟩, hu₁_sph, rfl⟩)
  have hsu₂_loc : su₂ ∈ P.graph.locus :=
    hfr_loc (heC_fr ▸ ⟨⟨u₂, sphere_subset_closedBall hu₂_sph⟩, hu₂_sph, rfl⟩)
  classical
  obtain ⟨P₁, hP₁_cells, hP₁_car, hP₁_verts, hP₁_loc, -⟩ :=
    P.exists_subdivide_finset ({su₁, su₂} : Finset S)
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hsu₁_loc
          · rw [Finset.mem_singleton.mp h2]; exact hsu₂_loc)
  let δ : Path su₁ su₂ :=
    { toFun := fun s ↦ embC ⟨δ_ℂ s, hδℂ_cb s⟩
      continuous_toFun := hembC_cont.comp (δ_ℂ.continuous.subtype_mk _)
      source' := congrArg embC (Subtype.ext δ_ℂ.source)
      target' := congrArg embC (Subtype.ext δ_ℂ.target) }
  have hδ_inj : Injective δ := fun s₁ s₂ h ↦ hδℂ_inj (congrArg Subtype.val (hembC_inj h))
  have hδ_int : δ '' Ioo (0 : I) 1 ⊆ interior C := by
    rintro _ ⟨s, hs, rfl⟩
    exact heC_int ▸ ⟨⟨δ_ℂ s, hδℂ_cb s⟩, hδℂ_int s hs, rfl⟩
  have hsu₁₂ : su₁ ≠ su₂ := fun h ↦ hu₁₂ (congrArg Subtype.val (hembC_inj h))
  have hsu₁V₁ : su₁ ∈ P₁.graph.verts :=
    Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp))
  have hsu₂V₁ : su₂ ∈ P₁.graph.verts :=
    Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp))
  obtain ⟨P₂, C₁, C₂, hP₂_verts, hP₂_edges, hP₂_cells, hC₁₂_ne, -, -, hC₁C₂_un, hC₁C₂_inter,
      hint_un, -, hP₂_car, hP₂_loc⟩ :=
    P₁.exists_split_crosscut (hP₁_cells ▸ hC) hsu₁V₁ hsu₂V₁ hsu₁₂ δ hδ_inj hδ_int
  let sp : S := embC ⟨p, ball_subset_closedBall hp_ball⟩
  let sq : S := embC ⟨q, ball_subset_closedBall hq_ball⟩
  have hsp_δ : sp ∈ range δ := by
    have hp_r : p ∈ range δ_ℂ := by
      rw [Path.trans_range, Path.trans_range]; exact Or.inl (Or.inl seg₁.target_mem_range)
    obtain ⟨s, hs⟩ := hp_r
    exact ⟨s, congrArg embC (Subtype.ext hs)⟩
  have hsq_δ : sq ∈ range δ := by
    have hq_r : q ∈ range δ_ℂ := by
      rw [Path.trans_range, Path.trans_range]; exact Or.inl (Or.inr Γ₁.target_mem_range)
    obtain ⟨s, hs⟩ := hq_r
    exact ⟨s, congrArg embC (Subtype.ext hs)⟩
  obtain ⟨P₃, hP₃_cells, hP₃_car, hP₃_verts, hP₃_loc, -⟩ :=
    P₂.exists_subdivide_finset ({sp, sq} : Finset S)
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hP₂_loc.symm ▸ Or.inr hsp_δ
          · rw [Finset.mem_singleton.mp h2]; exact hP₂_loc.symm ▸ Or.inr hsq_δ)
  have hC₁_mem3 : C₁ ∈ P₃.cells := hP₃_cells ▸ Finset.mem_coe.mp (hP₂_cells.symm ▸ Or.inl rfl)
  have hC₂_mem3 : C₂ ∈ P₃.cells :=
    hP₃_cells ▸ Finset.mem_coe.mp (hP₂_cells.symm ▸ Or.inr (Or.inl rfl))
  have hΓ₂_disj_δ : ∀ s ∈ Ioo (0 : I) 1, Γ₂ s ∉ range δ_ℂ := fun s ⟨hs0, hs1⟩ hmem ↦ by
    have hne_p : Γ₂ s ≠ p := fun h ↦ hs0.ne' (hΓ₂_inj (h.trans Γ₂.source.symm))
    have hne_q : Γ₂ s ≠ q := fun h ↦ hs1.ne (hΓ₂_inj (h.trans Γ₂.target.symm))
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
    rcases hmem with (h1 | h1) | h2
    · exact hne_p (hseg₁_inter_Γ.subset ⟨h1, hΓ₂_sub (mem_range_self s)⟩)
    · rcases (hΓ_inter.subset ⟨h1, mem_range_self s⟩ : Γ₂ s ∈ ({p, q} : Set ℂ)) with h | h
      exacts [hne_p h, hne_q h]
    · exact hne_q (hseg₂_inter_Γ.subset ⟨h2, hΓ₂_sub (mem_range_self s)⟩)
  -- Helper: any edge of a subdivision `Q` of `P₃` (with `sp, sq ∈ Q.graph.verts`,
  -- `Q.graph.locus = P₃.graph.locus`, and `K ∩ P.graph.locus ⊆ Q.graph.verts`) is either `⊆ K`
  -- or has open interior disjoint from `K`.
  let A₁ : Set S :=
    range (fun s : I ↦ embC ⟨Γ₁ s, ball_subset_closedBall (hΓ₁_ball (mem_range_self s))⟩)
  let A_seg₁ : Set S := range (fun s : I ↦ embC ⟨seg₁ s, convex_closedBall (0 : ℂ) 1
    (sphere_subset_closedBall hu₁_sph) (ball_subset_closedBall hz₀_ball)
    (by nlinarith [s.2.2, t₁.2.2]) (mul_nonneg s.2.1 t₁.2.1) (sub_add_cancel _ _)⟩)
  let A_seg₂ : Set S := range (fun s : I ↦ embC ⟨seg₂ s, convex_closedBall (0 : ℂ) 1
    (sphere_subset_closedBall hu₂_sph) (ball_subset_closedBall hz₀_ball)
    (by nlinarith [s.2.2, t₂.2.2]) (mul_nonneg s.2.1 t₂.2.1) (sub_add_cancel _ _)⟩)
  have hA₁_cl : IsClosed A₁ := (isCompact_range (hembC_cont.comp
    (Γ₁.continuous.subtype_mk _))).isClosed
  have hA₁_sub_K : A₁ ⊆ K := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨Γ₁ s, ball_subset_closedBall (hΓ₁_ball (mem_range_self s))⟩,
      hΓ₁_sub (mem_range_self s), rfl⟩
  have hA_seg₁_cl : IsClosed A_seg₁ := (isCompact_range (hembC_cont.comp
    (seg₁.continuous.subtype_mk _))).isClosed
  have hA_seg₂_cl : IsClosed A_seg₂ := (isCompact_range (hembC_cont.comp
    (seg₂.continuous.subtype_mk _))).isClosed
  have hA₂_cl : IsClosed (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂)) :=
    P.graph.isClosed_locus.union (hA_seg₁_cl.union hA_seg₂_cl)
  have hP₃_cov : P₃.graph.locus ⊆ A₁ ∪ (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂)) := by
    intro x hx
    rw [hP₃_loc, hP₂_loc, hP₁_loc] at hx
    rcases hx with hloc | ⟨s, rfl⟩
    · exact Or.inr (Or.inl hloc)
    · have hmem : δ_ℂ s ∈ range δ_ℂ := mem_range_self s
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
      rcases hmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨b, hb⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a, congrArg embC (Subtype.ext ha)⟩))
      · exact Or.inl ⟨a, congrArg embC (Subtype.ext ha)⟩
      · exact Or.inr (Or.inr (Or.inr ⟨b, congrArg embC (Subtype.ext hb)⟩))
  have hA₁A₂_inter : A₁ ∩ (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂)) ⊆ {sp, sq} := by
    rintro _ ⟨⟨s, rfl⟩, h2⟩
    rcases h2 with hloc | (⟨a, ha⟩ | ⟨b, hb⟩)
    · exfalso
      have hint : embC ⟨Γ₁ s, ball_subset_closedBall (hΓ₁_ball (mem_range_self s))⟩ ∈ interior C :=
        heC_int ▸ ⟨⟨Γ₁ s, ball_subset_closedBall (hΓ₁_ball (mem_range_self s))⟩,
          hΓ₁_ball (mem_range_self s), rfl⟩
      exact disjoint_left.mp hdisjC hint hloc
    · have hEq : seg₁ a = Γ₁ s := congrArg Subtype.val (hembC_inj ha)
      have hp_eq : Γ₁ s = p := hseg₁_inter_Γ.subset ⟨⟨a, hEq⟩, hΓ₁_sub (mem_range_self s)⟩
      left; exact congrArg embC (Subtype.ext hp_eq)
    · have hEq : seg₂ b = Γ₁ s := congrArg Subtype.val (hembC_inj hb)
      have hq_eq : Γ₁ s = q := hseg₂_inter_Γ.subset ⟨⟨b, hEq⟩, hΓ₁_sub (mem_range_self s)⟩
      right; exact congrArg embC (Subtype.ext hq_eq)
  have hedge_dichot : ∀ (Q : SurfaceDiskPatch S),
      Q.graph.locus = P₃.graph.locus →
      sp ∈ Q.graph.verts → sq ∈ Q.graph.verts →
      (K ∩ P.graph.locus ⊆ (Q.graph.verts : Set S)) →
      ∀ e ∈ Q.graph.edges, e ⊆ K ∨ Disjoint (e \ (Q.graph.verts : Set S)) K := by
    intro Q hQ_loc hspQ hsqQ hKlocQ e he
    have hedge_A₁ : e ⊆ A₁ ∨ Disjoint (e \ (Q.graph.verts : Set S)) A₁ := by
      by_cases hsub : e ⊆ A₁
      · exact Or.inl hsub
      · right; rw [disjoint_left]; intro x ⟨hxe, hxv⟩ hxA₁
        obtain ⟨a, haV, b, hbV, hab, γ, hγ_inj, rfl, hγV⟩ := Q.graph.edge_arc e he
        have hEq : range γ \ (Q.graph.verts : Set S) = γ '' Ioo (0 : I) 1 := by
          ext y; constructor
          · rintro ⟨⟨t, rfl⟩, hnv⟩
            refine ⟨t, ⟨show (0 : ℝ) < t.1 from lt_of_le_of_ne t.2.1 fun h0 ↦ hnv (by
              have : t = 0 := Subtype.ext h0.symm; rw [this, γ.source]; exact haV),
              show t.1 < 1 from lt_of_le_of_ne t.2.2 fun h1 ↦ hnv (by
              have : t = 1 := Subtype.ext h1; rw [this, γ.target]; exact hbV)⟩, rfl⟩
          · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
            refine ⟨mem_range_self t, fun hv ↦ ?_⟩
            rcases (hγV.subset ⟨mem_range_self t, hv⟩ : γ t ∈ ({a, b} : Set S)) with h | h
            · exact ht0.ne' (hγ_inj (h.trans γ.source.symm))
            · exact ht1.ne (hγ_inj (h.trans γ.target.symm))
        have hIoo_conn : IsConnected (Ioo (0 : I) 1) :=
          ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩,
            ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩⟩,
            isPreconnected_Ioo⟩
        have hconn : IsConnected (range γ \ (Q.graph.verts : Set S)) :=
          hEq ▸ hIoo_conn.image γ γ.continuous.continuousOn
        have hsub_cov : range γ \ (Q.graph.verts : Set S) ⊆
            A₁ ∪ (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂)) :=
          fun y hy ↦ hP₃_cov (hQ_loc ▸ Q.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range γ, he, hy.1⟩)
        have hdisj_int : Disjoint (range γ \ (Q.graph.verts : Set S))
            (A₁ ∩ (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂))) := by
          rw [disjoint_left]; intro y hy hinter
          rcases hA₁A₂_inter hinter with rfl | rfl
          exacts [hy.2 hspQ, hy.2 hsqQ]
        have hpart : range γ \ (Q.graph.verts : Set S) ⊆ A₁ := by
          rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
              A₁ (P.graph.locus ∪ (A_seg₁ ∪ A_seg₂)) hA₁_cl hA₂_cl hsub_cov
              hdisj_int.inter_eq with h1 | h2
          · exact h1
          · exact (disjoint_left.mp hdisj_int ⟨hxe, hxv⟩ ⟨hxA₁, h2 ⟨hxe, hxv⟩⟩).elim
        have hcl_sub : closure (range γ \ (Q.graph.verts : Set S)) ⊆ A₁ :=
          closure_minimal hpart hA₁_cl
        have hr_sub : range γ ⊆ closure (range γ \ (Q.graph.verts : Set S)) := by
          rw [hEq]
          rintro _ ⟨t, rfl⟩
          have ht_cl : t ∈ closure (Ioo (0 : I) 1) := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            let δ' := min (ε / 2) (1 / 4)
            have hδ_pos : 0 < δ' := lt_min (half_pos hε) (by norm_num)
            have hδ_le1 : δ' ≤ ε / 2 := min_le_left _ _
            have hδ_le2 : δ' ≤ 1 / 4 := min_le_right _ _
            rcases le_or_gt t.1 (1 / 2) with hle | hgt
            · refine ⟨⟨t.1 + δ', by linarith [t.2.1], by linarith⟩,
                ⟨show (0 : ℝ) < t.1 + δ' by linarith [t.2.1],
                 show t.1 + δ' < 1 by linarith⟩, ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 + δ') = -δ' by ring,
                abs_neg, abs_of_pos hδ_pos]; linarith
            · refine ⟨⟨t.1 - δ', by linarith, by linarith [t.2.2]⟩,
                ⟨show (0 : ℝ) < t.1 - δ' by linarith,
                 show t.1 - δ' < 1 by linarith [t.2.2]⟩, ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 - δ') = δ' by ring,
                abs_of_pos hδ_pos]; linarith
          exact image_closure_subset_closure_image γ.continuous ⟨t, ht_cl, rfl⟩
        exact hsub (hr_sub.trans hcl_sub)
    rcases hedge_A₁ with h1 | hdisjA₁
    · exact Or.inl (h1.trans hA₁_sub_K)
    · right; rw [disjoint_left]; intro x ⟨hxe, hxv⟩ hxK
      have hx_loc : x ∈ P₃.graph.locus :=
        hQ_loc ▸ Q.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩
      rw [hP₃_loc, hP₂_loc, hP₁_loc] at hx_loc
      rcases hx_loc with hxP | ⟨s, hs⟩
      · exact hxv (hKlocQ ⟨hxK, hxP⟩)
      · obtain ⟨z, hzΓ, hzEq⟩ := hxK
        have hδz : δ_ℂ s = (z : ℂ) := congrArg Subtype.val (hembC_inj (hs.trans hzEq.symm))
        have hmem : (z : ℂ) ∈ range δ_ℂ := ⟨s, hδz⟩
        rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
        rcases hmem with (hseg1 | hΓ1) | hseg2
        · have hzp : (z : ℂ) = p := hseg₁_inter_Γ.subset ⟨hseg1, hzΓ⟩
          exact hxv (by
            have : x = sp := hzEq.symm.trans (congrArg embC (Subtype.ext hzp))
            rw [this]; exact hspQ)
        · obtain ⟨a, ha⟩ := hΓ1
          exact disjoint_left.mp hdisjA₁ ⟨hxe, hxv⟩ ⟨a, (congrArg embC (Subtype.ext ha)).trans hzEq⟩
        · have hzq : (z : ℂ) = q := hseg₂_inter_Γ.subset ⟨hseg2, hzΓ⟩
          exact hxv (by
            have : x = sq := hzEq.symm.trans (congrArg embC (Subtype.ext hzq))
            rw [this]; exact hsqQ)
  -- Step 7: Split along `Γ₂` (in 1 piece if `Γ₂ '' Ioo 0 1 ⊆ ball 0 1`, or 2 pieces at `w₀`).
  have hsp_V3 : sp ∈ P₃.graph.verts := Finset.mem_coe.mp (hP₃_verts.symm ▸ Or.inl (by simp))
  have hsq_V3 : sq ∈ P₃.graph.verts := Finset.mem_coe.mp (hP₃_verts.symm ▸ Or.inl (by simp))
  have hspq : sp ≠ sq := fun h ↦ hpq (congrArg Subtype.val (hembC_inj h))
  have hA₁_loc3 : A₁ ⊆ P₃.graph.locus := by
    rintro _ ⟨s, rfl⟩
    rw [hP₃_loc, hP₂_loc]; right
    have hmem : Γ₁ s ∈ range δ_ℂ := by
      rw [Path.trans_range, Path.trans_range]; exact Or.inl (Or.inr (mem_range_self s))
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, congrArg embC (Subtype.ext ht)⟩
  by_cases hhit_sph : ∃ t : I, t ∈ Ioo (0 : I) 1 ∧ Γ₂ t ∈ sphere (0 : ℂ) 1
  · obtain ⟨t_w, ⟨htw0, htw1⟩, htw_sph⟩ := hhit_sph
    have htw_eq : Γ₂ t_w = w₀ := hw₀_sub ⟨hΓ₂_sub (mem_range_self t_w), htw_sph⟩
    let sw : S := embC ⟨Γ₂ t_w, sphere_subset_closedBall htw_sph⟩
    have hsw_loc : sw ∈ P₃.graph.locus := by
      rw [hP₃_loc, hP₂_loc, hP₁_loc]; left
      exact hfr_loc (heC_fr ▸ ⟨⟨Γ₂ t_w, sphere_subset_closedBall htw_sph⟩, htw_sph, rfl⟩)
    obtain ⟨P₄, hP₄_cells, hP₄_car, hP₄_verts, hP₄_loc, -⟩ :=
      P₃.exists_subdivide_finset ({sw} : Finset S)
        (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hsw_loc)
    have hsp_V4 : sp ∈ P₄.graph.verts := Finset.mem_coe.mp (hP₄_verts.symm ▸ Or.inr hsp_V3)
    have hsq_V4 : sq ∈ P₄.graph.verts := Finset.mem_coe.mp (hP₄_verts.symm ▸ Or.inr hsq_V3)
    have hsw_V4 : sw ∈ P₄.graph.verts := Finset.mem_coe.mp (hP₄_verts.symm ▸ Or.inl (by simp))
    have hspw : sp ≠ sw := fun h ↦ htw0.ne'
      (hΓ₂_inj ((congrArg Subtype.val (hembC_inj h)).symm.trans Γ₂.source.symm))
    have hswq : sw ≠ sq := fun h ↦ htw1.ne
      (hΓ₂_inj ((congrArg Subtype.val (hembC_inj h)).trans Γ₂.target.symm))
    let γ₂a : Path sp sw :=
      { toFun := fun s ↦ embC ⟨Γ₂ ⟨s.1 * t_w.1, mul_nonneg s.2.1 t_w.2.1,
          by nlinarith [s.2.1, s.2.2, t_w.2.1, t_w.2.2]⟩, hΓ_cb (hΓ₂_sub (mem_range_self _))⟩
        continuous_toFun := hembC_cont.comp ((Γ₂.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)).subtype_mk _)
        source' := by
          apply congrArg embC; apply Subtype.ext
          have h0 : (⟨(0 : I).1 * t_w.1, mul_nonneg (0 : I).2.1 t_w.2.1,
              by nlinarith [(0 : I).2.1, (0 : I).2.2, t_w.2.1, t_w.2.2]⟩ : I) = 0 :=
            Subtype.ext (by simp)
          change Γ₂ _ = p; rw [h0, Γ₂.source]
        target' := by
          apply congrArg embC; apply Subtype.ext
          have h1 : (⟨(1 : I).1 * t_w.1, mul_nonneg (1 : I).2.1 t_w.2.1,
              by nlinarith [(1 : I).2.1, (1 : I).2.2, t_w.2.1, t_w.2.2]⟩ : I) = t_w :=
            Subtype.ext (by simp)
          change Γ₂ _ = Γ₂ t_w; rw [h1] }
    let γ₂b : Path sw sq :=
      { toFun := fun s ↦ embC ⟨Γ₂ ⟨t_w.1 + s.1 * (1 - t_w.1),
          by nlinarith [s.2.1, t_w.2.1, t_w.2.2], by nlinarith [s.2.2, t_w.2.2]⟩,
          hΓ_cb (hΓ₂_sub (mem_range_self _))⟩
        continuous_toFun := hembC_cont.comp ((Γ₂.continuous.comp
          (Continuous.subtype_mk (continuous_const.add
            (continuous_subtype_val.mul continuous_const)) _)).subtype_mk _)
        source' := by
          apply congrArg embC; apply Subtype.ext
          have h0 : (⟨t_w.1 + (0 : I).1 * (1 - t_w.1),
              by nlinarith [(0 : I).2.1, t_w.2.1, t_w.2.2],
              by nlinarith [(0 : I).2.2, t_w.2.2]⟩ : I) = t_w := Subtype.ext (by simp)
          change Γ₂ _ = Γ₂ t_w; rw [h0]
        target' := by
          apply congrArg embC; apply Subtype.ext
          have h1 : (⟨t_w.1 + (1 : I).1 * (1 - t_w.1),
              by nlinarith [(1 : I).2.1, t_w.2.1, t_w.2.2],
              by nlinarith [(1 : I).2.2, t_w.2.2]⟩ : I) = 1 := Subtype.ext (by simp)
          change Γ₂ _ = q; rw [h1, Γ₂.target] }
    have hγ₂a_inj : Injective γ₂a := fun s₁ s₂ h ↦ Subtype.ext (by
      have h1 := congrArg Subtype.val (hΓ₂_inj (congrArg Subtype.val (hembC_inj h)))
      change s₁.1 * t_w.1 = s₂.1 * t_w.1 at h1
      have hpos : (0 : ℝ) < t_w.1 := htw0; nlinarith)
    have hγ₂b_inj : Injective γ₂b := fun s₁ s₂ h ↦ Subtype.ext (by
      have h1 := congrArg Subtype.val (hΓ₂_inj (congrArg Subtype.val (hembC_inj h)))
      change t_w.1 + s₁.1 * (1 - t_w.1) = t_w.1 + s₂.1 * (1 - t_w.1) at h1
      have hpos : (0 : ℝ) < 1 - t_w.1 := sub_pos.mpr htw1; nlinarith)
    have hΓ₂_ball_of_ne : ∀ u : I, u ∈ Ioo (0 : I) 1 → u ≠ t_w → Γ₂ u ∈ ball (0 : ℂ) 1 := by
      intro u _ hne
      have hcb := hΓ_cb (hΓ₂_sub (mem_range_self u))
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hcb) fun heq ↦ hne (hΓ₂_inj ?_)
      exact (hw₀_sub ⟨hΓ₂_sub (mem_range_self u),
        mem_sphere_zero_iff_norm.mpr heq⟩).trans htw_eq.symm
    have hγ₂a_in : γ₂a '' Ioo (0 : I) 1 ⊆ ⋃ D ∈ P₄.cells, interior D := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hs0' : (0 : ℝ) < s.1 := hs0; have hs1' : s.1 < 1 := hs1
      have htw0' : (0 : ℝ) < t_w.1 := htw0; have htw1' : t_w.1 < 1 := htw1
      let u : I := ⟨s.1 * t_w.1, mul_nonneg s.2.1 t_w.2.1,
        by nlinarith [s.2.1, s.2.2, t_w.2.1, t_w.2.2]⟩
      have hu_Ioo : u ∈ Ioo (0 : I) 1 :=
        ⟨show (0 : ℝ) < s.1 * t_w.1 by nlinarith, show s.1 * t_w.1 < 1 by nlinarith⟩
      have hu_ne : u ≠ t_w := fun h ↦ by
        have : s.1 * t_w.1 = t_w.1 := congrArg Subtype.val h; nlinarith
      have hxint : embC ⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩ ∈ interior C :=
        heC_int ▸ ⟨⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩, hΓ₂_ball_of_ne u hu_Ioo hu_ne, rfl⟩
      have hxnd : embC ⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩ ∉ range δ := fun ⟨t, ht⟩ ↦
        hΓ₂_disj_δ u hu_Ioo ⟨t, congrArg Subtype.val (hembC_inj ht)⟩
      rcases hint_un.symm.subset ⟨hxint, hxnd⟩ with h1 | h2
      · exact mem_iUnion₂.mpr ⟨C₁, hP₄_cells ▸ hC₁_mem3, h1⟩
      · exact mem_iUnion₂.mpr ⟨C₂, hP₄_cells ▸ hC₂_mem3, h2⟩
    obtain ⟨P₅, hP₅_car, hP₅_loc, hP₅_verts, hP₅_edges, hP₅_int⟩ :=
      P₄.exists_split_crosscut_in_union hsp_V4 hsw_V4 hspw γ₂a hγ₂a_inj hγ₂a_in
    have hγ₂b_in : γ₂b '' Ioo (0 : I) 1 ⊆ ⋃ D ∈ P₅.cells, interior D := by
      rw [hP₅_int]
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hs0' : (0 : ℝ) < s.1 := hs0; have hs1' : s.1 < 1 := hs1
      have htw0' : (0 : ℝ) < t_w.1 := htw0; have htw1' : t_w.1 < 1 := htw1
      let u : I := ⟨t_w.1 + s.1 * (1 - t_w.1), by nlinarith [s.2.1, t_w.2.1, t_w.2.2],
        by nlinarith [s.2.2, t_w.2.2]⟩
      have hu_Ioo : u ∈ Ioo (0 : I) 1 :=
        ⟨show (0 : ℝ) < t_w.1 + s.1 * (1 - t_w.1) by nlinarith,
         show t_w.1 + s.1 * (1 - t_w.1) < 1 by nlinarith⟩
      have hu_ne : u ≠ t_w := fun h ↦ by
        have : t_w.1 + s.1 * (1 - t_w.1) = t_w.1 := congrArg Subtype.val h; nlinarith
      refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
      · have hxint : embC ⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩ ∈ interior C :=
          heC_int ▸ ⟨⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩, hΓ₂_ball_of_ne u hu_Ioo hu_ne, rfl⟩
        have hxnd : embC ⟨Γ₂ u, hΓ_cb (hΓ₂_sub (mem_range_self u))⟩ ∉ range δ := fun ⟨t, ht⟩ ↦
          hΓ₂_disj_δ u hu_Ioo ⟨t, congrArg Subtype.val (hembC_inj ht)⟩
        rcases hint_un.symm.subset ⟨hxint, hxnd⟩ with h1 | h2
        · exact mem_iUnion₂.mpr ⟨C₁, hP₄_cells ▸ hC₁_mem3, h1⟩
        · exact mem_iUnion₂.mpr ⟨C₂, hP₄_cells ▸ hC₂_mem3, h2⟩
      · have h1 := congrArg Subtype.val (hΓ₂_inj (congrArg Subtype.val (hembC_inj ha)))
        change a.1 * t_w.1 = t_w.1 + s.1 * (1 - t_w.1) at h1
        nlinarith [a.2.2]
    obtain ⟨P', hP'_car, hP'_loc, hP'_verts, hP'_edges, -⟩ :=
      P₅.exists_split_crosscut_in_union (hP₅_verts ▸ hsw_V4) (hP₅_verts ▸ hsq_V4) hswq γ₂b
        hγ₂b_inj hγ₂b_in
    have hK_loc' : K ⊆ P'.graph.locus := by
      rintro _ ⟨z, hzΓ, rfl⟩
      rcases hΓ_un.symm.subset hzΓ with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hP'_loc, hP₅_loc, hP₄_loc]
        exact Or.inl (Or.inl (hA₁_loc3 ⟨s, congrArg embC (Subtype.ext hs)⟩))
      · rcases le_or_gt s.1 t_w.1 with hle | hgt
        · rw [hP'_loc, hP₅_loc]; left; right
          have htw_pos : (0 : ℝ) < t_w.1 := htw0
          let a : I := ⟨s.1 / t_w.1, div_nonneg s.2.1 htw_pos.le, (div_le_one htw_pos).mpr hle⟩
          refine ⟨a, congrArg embC (Subtype.ext ?_)⟩
          have ha : (⟨a.1 * t_w.1, mul_nonneg a.2.1 t_w.2.1,
              by nlinarith [a.2.1, a.2.2, t_w.2.1, t_w.2.2]⟩ : I) = s :=
            Subtype.ext (div_mul_cancel₀ s.1 htw_pos.ne')
          change Γ₂ _ = (z : ℂ); rw [ha, hs]
        · rw [hP'_loc]; right
          have hpos : (0 : ℝ) < 1 - t_w.1 := sub_pos.mpr htw1
          let b : I := ⟨(s.1 - t_w.1) / (1 - t_w.1), div_nonneg (by linarith) hpos.le,
            (div_le_one hpos).mpr (by linarith [s.2.2])⟩
          refine ⟨b, congrArg embC (Subtype.ext ?_)⟩
          have hb : (⟨t_w.1 + b.1 * (1 - t_w.1), by nlinarith [b.2.1, t_w.2.1, t_w.2.2],
              by nlinarith [b.2.2, t_w.2.2]⟩ : I) = s :=
            Subtype.ext (by dsimp [b]; rw [div_mul_cancel₀ _ hpos.ne']; ring)
          change Γ₂ _ = (z : ℂ); rw [hb, hs]
    refine ⟨P',
      hP'_car.trans (hP₅_car.trans (hP₄_car.trans (hP₃_car.trans (hP₂_car.trans hP₁_car)))),
      hK_loc', fun D hD ↦ ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, hdj⟩ := P'.cell_disk D hD
      exact hdj.mono_right hK_loc'
    · intro e he
      have hm : e ∈ (P'.graph.edges : Set (Set S)) := he
      rw [hP'_edges, hP₅_edges] at hm
      rcases hm with rfl | rfl | he4
      · left; rintro _ ⟨s, rfl⟩; exact ⟨_, hΓ₂_sub (mem_range_self _), rfl⟩
      · left; rintro _ ⟨s, rfl⟩; exact ⟨_, hΓ₂_sub (mem_range_self _), rfl⟩
      · rw [hP'_verts, hP₅_verts]
        refine hedge_dichot P₄ hP₄_loc hsp_V4 hsq_V4 ?_ e he4
        rintro _ ⟨⟨z, hzΓ, rfl⟩, hxP⟩
        have hzs : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
          by_contra hns
          have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2)
              fun heq ↦ hns (mem_sphere_zero_iff_norm.mpr heq)
          exact disjoint_left.mp hdisjC (heC_int ▸ ⟨z, hzb, rfl⟩) hxP
        have hzw : (z : ℂ) = Γ₂ t_w := (hw₀_sub ⟨hzΓ, hzs⟩).trans htw_eq.symm
        have heq_sw : embC z = sw := congrArg embC (Subtype.ext hzw)
        change embC z ∈ _; exact heq_sw.symm ▸ hsw_V4
  · push Not at hhit_sph
    let γ₂ : Path sp sq :=
      { toFun := fun s ↦ embC ⟨Γ₂ s, hΓ_cb (hΓ₂_sub (mem_range_self s))⟩
        continuous_toFun := hembC_cont.comp (Γ₂.continuous.subtype_mk _)
        source' := congrArg embC (Subtype.ext Γ₂.source)
        target' := congrArg embC (Subtype.ext Γ₂.target) }
    have hγ₂_inj : Injective γ₂ := fun s₁ s₂ h ↦ hΓ₂_inj (congrArg Subtype.val (hembC_inj h))
    have hγ₂_in : γ₂ '' Ioo (0 : I) 1 ⊆ ⋃ D ∈ P₃.cells, interior D := by
      rintro _ ⟨s, hs, rfl⟩
      have hsb : Γ₂ s ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hΓ_cb (hΓ₂_sub (mem_range_self s))))
          fun heq ↦ hhit_sph s hs (mem_sphere_zero_iff_norm.mpr heq)
      have hxint : embC ⟨Γ₂ s, hΓ_cb (hΓ₂_sub (mem_range_self s))⟩ ∈ interior C :=
        heC_int ▸ ⟨⟨Γ₂ s, hΓ_cb (hΓ₂_sub (mem_range_self s))⟩, hsb, rfl⟩
      have hxnd : embC ⟨Γ₂ s, hΓ_cb (hΓ₂_sub (mem_range_self s))⟩ ∉ range δ := fun ⟨t, ht⟩ ↦
        hΓ₂_disj_δ s hs ⟨t, congrArg Subtype.val (hembC_inj ht)⟩
      rcases hint_un.symm.subset ⟨hxint, hxnd⟩ with h1 | h2
      · exact mem_iUnion₂.mpr ⟨C₁, hC₁_mem3, h1⟩
      · exact mem_iUnion₂.mpr ⟨C₂, hC₂_mem3, h2⟩
    obtain ⟨P', hP'_car, hP'_loc, hP'_verts, hP'_edges, -⟩ :=
      P₃.exists_split_crosscut_in_union hsp_V3 hsq_V3 hspq γ₂ hγ₂_inj hγ₂_in
    have hK_loc' : K ⊆ P'.graph.locus := by
      rintro _ ⟨z, hzΓ, rfl⟩
      rw [hP'_loc]
      rcases hΓ_un.symm.subset hzΓ with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact Or.inl (hA₁_loc3 ⟨s, congrArg embC (Subtype.ext hs)⟩)
      · exact Or.inr ⟨s, congrArg embC (Subtype.ext hs)⟩
    refine ⟨P', hP'_car.trans (hP₃_car.trans (hP₂_car.trans hP₁_car)), hK_loc',
      fun D hD ↦ ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, hdj⟩ := P'.cell_disk D hD
      exact hdj.mono_right hK_loc'
    · intro e he
      have hm : e ∈ (P'.graph.edges : Set (Set S)) := he
      rw [hP'_edges] at hm
      rcases hm with rfl | he3
      · left; rintro _ ⟨s, rfl⟩; exact ⟨_, hΓ₂_sub (mem_range_self s), rfl⟩
      · rw [hP'_verts]
        refine hedge_dichot P₃ rfl hsp_V3 hsq_V3 ?_ e he3
        rintro _ ⟨⟨z, hzΓ, rfl⟩, hxP⟩
        exfalso
        have hzs : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
          by_contra hns
          have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2)
              fun heq ↦ hns (mem_sphere_zero_iff_norm.mpr heq)
          exact disjoint_left.mp hdisjC (heC_int ▸ ⟨z, hzb, rfl⟩) hxP
        rcases hΓ_un.symm.subset hzΓ with h1 | ⟨s, hs⟩
        · linarith [mem_ball_zero_iff.mp (hΓ₁_ball h1), mem_sphere_zero_iff_norm.mp hzs]
        · have hs0 : (0 : ℝ) < s.1 := lt_of_le_of_ne s.2.1 fun h0 ↦ by
            have : s = 0 := Subtype.ext h0.symm; rw [this, Γ₂.source] at hs
            linarith [mem_ball_zero_iff.mp hp_ball, mem_sphere_zero_iff_norm.mp (hs ▸ hzs)]
          have hs1 : s.1 < 1 := lt_of_le_of_ne s.2.2 fun h1 ↦ by
            have : s = 1 := Subtype.ext h1; rw [this, Γ₂.target] at hs
            linarith [mem_ball_zero_iff.mp hq_ball, mem_sphere_zero_iff_norm.mp (hs ▸ hzs)]
          exact hhit_sph s ⟨hs0, hs1⟩ (hs.symm ▸ hzs)

end Homeomorph.MappingClassGroup
