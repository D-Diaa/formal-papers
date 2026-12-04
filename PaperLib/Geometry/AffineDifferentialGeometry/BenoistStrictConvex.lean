module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone

import PaperLib.Geometry.AffineDifferentialGeometry.VinbergCharacteristic

/-!
# Benoist–Loftin Strict-Convexity Duality for Cocompact Sharp Convex Cones

Pure-proof under standard Lean axioms that for any sharp open convex cone `C ⊆ V` in a
finite-dimensional real normed
space `V` admitting a subgroup `Γ ≤ GL(ℝ, V)` acting cocompactly on `projectivizeCone C`,
`C` is strictly convex if and only if its open dual cone `openDualCone C` is strictly convex.

## Main declarations

- `TauCeti.isStrictlyConvexCone_openDualCone_of_cocompact`: strict convexity of `C` plus
  cocompactness of `Γ` on `projectivizeCone C` implies strict convexity of `openDualCone C`
  (via Benzécri–Benoist tangent-cone blowup at a non-`C¹` boundary ray).
- `TauCeti.isStrictlyConvexCone_iff_openDualCone_of_cocompact`: full equivalence
  `IsStrictlyConvexCone C ↔ IsStrictlyConvexCone (openDualCone C)` by combining the forward
  implication with Vinberg–Koszul dual cocompactness and finite-dimensional biduality.
-/

@[expose] public section

open Bornology Filter Function Metric Module Set Topology
open scoped LinearAlgebra.Projectivization Pointwise

namespace TauCeti

section BenoistStrictConvex

private lemma exists_dual_corner_data {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C)
    (hnot : ¬ IsStrictlyConvexCone (openDualCone C)) :
    ∃ (x₀ : V) (φ₁ φ₂ : StrongDual ℝ V),
      x₀ ≠ 0 ∧ x₀ ∈ frontier C ∧
      φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧
      φ₁ ∈ closure (openDualCone C) ∧ φ₂ ∈ closure (openDualCone C) ∧
      φ₁ x₀ = 0 ∧ φ₂ x₀ = 0 ∧
      (∀ c : ℝ, 0 < c → φ₂ ≠ c • φ₁) := by
  have hCd : IsSharpConvexCone (openDualCone C) := hC.isSharpConvexCone_openDualCone
  rw [isStrictlyConvexCone_iff_no_frontier_openSegment] at hnot
  push Not at hnot
  obtain ⟨φ₁, φ₂, hφ₁0, hφ₂0, hφ₁_fr, hφ₂_fr, t, ht, hcomb_fr, hnoncol⟩ := hnot hCd
  have hnot_open : (1 - t) • φ₁ + t • φ₂ ∉ openDualCone C := (hCd.frontier_eq ▸ hcomb_fr).2
  rw [mem_openDualCone_iff] at hnot_open
  push Not at hnot_open
  obtain ⟨x₀, hx₀0, hx₀_cl, hx₀_le⟩ := hnot_open
  have hφ₁_nn : 0 ≤ φ₁ x₀ := nonneg_of_mem_closure_openDualCone hφ₁_fr.1 hx₀_cl
  have hφ₂_nn : 0 ≤ φ₂ x₀ := nonneg_of_mem_closure_openDualCone hφ₂_fr.1 hx₀_cl
  simp only [add_apply, smul_apply, smul_eq_mul] at hx₀_le
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have ht2 : 0 < t := ht.1
  have hφ₁x₀ : φ₁ x₀ = 0 := by nlinarith
  have hφ₂x₀ : φ₂ x₀ = 0 := by nlinarith
  have hx₀_notC : x₀ ∉ C := fun hx₀C ↦
    (hC.mem_iff_forall_closure_openDualCone.mp hx₀C φ₁ hφ₁_fr.1 hφ₁0).ne' hφ₁x₀
  exact ⟨x₀, φ₁, φ₂, hx₀0, hC.frontier_eq.symm ▸ ⟨hx₀_cl, hx₀_notC⟩, hφ₁0, hφ₂0,
    hφ₁_fr.1, hφ₂_fr.1, hφ₁x₀, hφ₂x₀, hnoncol⟩

private lemma exists_separating_dir {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C)
    {x₀ : V} {φ₀ φ₁ φ₂ : StrongDual ℝ V}
    (hφ₀x₀ : φ₀ x₀ = 1) (hφ₁0 : φ₁ ≠ 0) (hφ₂0 : φ₂ ≠ 0)
    (hφ₁_cl : φ₁ ∈ closure (openDualCone C)) (hφ₂_cl : φ₂ ∈ closure (openDualCone C))
    (hφ₁x₀ : φ₁ x₀ = 0) (hφ₂x₀ : φ₂ x₀ = 0)
    (hnoncol : ∀ c : ℝ, 0 < c → φ₂ ≠ c • φ₁) :
    ∃ d : V, φ₀ d = 0 ∧ φ₁ d = 1 ∧ φ₂ d = -1 := by
  have hu₁ : ∃ u₁ : V, φ₀ u₁ = 0 ∧ φ₁ u₁ ≠ 0 := by
    by_contra! hall
    apply hφ₁0; ext v
    have hker : φ₀ (v - φ₀ v • x₀) = 0 := by simp [map_sub, map_smul, hφ₀x₀]
    have h0 := hall (v - φ₀ v • x₀) hker
    simp only [map_sub, map_smul, smul_eq_mul, hφ₁x₀, mul_zero, sub_zero] at h0
    simpa using h0
  obtain ⟨u₁', hu₁'0, hu₁'1⟩ := hu₁
  let u₁ : V := (φ₁ u₁')⁻¹ • u₁'
  have hu₁_0 : φ₀ u₁ = 0 := by simp [u₁, hu₁'0]
  have hu₁_1 : φ₁ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hu₁'1]
  have hu₂ : ∃ u₂ : V, φ₀ u₂ = 0 ∧ φ₂ u₂ - φ₂ u₁ * φ₁ u₂ ≠ 0 := by
    by_contra! hall
    have heq : φ₂ = (φ₂ u₁) • φ₁ := by
      ext v
      have hker : φ₀ (v - φ₀ v • x₀) = 0 := by simp [map_sub, map_smul, hφ₀x₀]
      have h0 := hall (v - φ₀ v • x₀) hker
      simp only [map_sub, map_smul, smul_eq_mul, hφ₁x₀, hφ₂x₀, mul_zero, sub_zero] at h0
      simp only [smul_apply, smul_eq_mul]
      linarith
    obtain ⟨v₀, hv₀C⟩ := hC.nonempty
    have h1pos : 0 < φ₁ v₀ := hC.mem_iff_forall_closure_openDualCone.mp hv₀C φ₁ hφ₁_cl hφ₁0
    have h2pos : 0 < φ₂ v₀ := hC.mem_iff_forall_closure_openDualCone.mp hv₀C φ₂ hφ₂_cl hφ₂0
    have hval : φ₂ v₀ = φ₂ u₁ * φ₁ v₀ := by
      simpa [smul_apply, smul_eq_mul] using congrArg (· v₀) heq
    have hc_pos : 0 < φ₂ u₁ := by nlinarith
    exact hnoncol (φ₂ u₁) hc_pos heq
  obtain ⟨u₂, hu₂_0, hu₂_ne⟩ := hu₂
  let w₂' : V := u₂ - φ₁ u₂ • u₁
  have hw₂'_0 : φ₀ w₂' = 0 := by simp [w₂', hu₂_0, hu₁_0]
  have hw₂'_1 : φ₁ w₂' = 0 := by simp [w₂', hu₁_1]
  have hw₂'_2 : φ₂ w₂' ≠ 0 := by
    simpa [w₂', map_sub, map_smul, smul_eq_mul, mul_comm] using hu₂_ne
  let w₂ : V := (φ₂ w₂')⁻¹ • w₂'
  have hw₂_0 : φ₀ w₂ = 0 := by simp [w₂, hw₂'_0]
  have hw₂_1 : φ₁ w₂ = 0 := by simp [w₂, hw₂'_1]
  have hw₂_2 : φ₂ w₂ = 1 := by simp [w₂, inv_mul_cancel₀ hw₂'_2]
  refine ⟨u₁ - (1 + φ₂ u₁) • w₂, ?_, ?_, ?_⟩
  · simp [hu₁_0, hw₂_0]
  · simp [hu₁_1, hw₂_1]
  · simp only [map_sub, map_smul, smul_eq_mul, hw₂_2, mul_one]; ring

/-- **Forward Benoist–Loftin Strict-Convexity Theorem**:
If `C ⊆ V` is a strictly convex sharp open cone in a finite-dimensional real normed space `V`
and `Γ ≤ GL(ℝ, V)` preserves `C` and acts cocompactly on `projectivizeCone C`, then
`openDualCone C` is strictly convex. -/
theorem isStrictlyConvexCone_openDualCone_of_cocompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hSC : IsStrictlyConvexCone C)
    {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hΓ_pres : ∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C)
    (hΓ_coc : ∃ K : Set (ℙ ℝ V), K ⊆ projectivizeCone C ∧ IsCompact K ∧
      ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.1 • K) :
    IsStrictlyConvexCone (openDualCone C) := by
  have hC : IsSharpConvexCone C := hSC.1
  by_contra hnot
  obtain ⟨x₀, φ₁, φ₂, hx₀0, hx₀_fr, hφ₁0, hφ₂0, hφ₁_cl, hφ₂_cl, hφ₁x₀, hφ₂x₀, hnoncol⟩ :=
    exists_dual_corner_data hC hnot
  obtain ⟨φ₀', hφ₀'⟩ := nonempty_openDualCone hC
  have hφ₀'x₀ : 0 < φ₀' x₀ := hφ₀' hx₀0 hx₀_fr.1
  let φ₀ : StrongDual ℝ V := (φ₀' x₀)⁻¹ • φ₀'
  have hφ₀ : φ₀ ∈ openDualCone C := smul_mem_openDualCone hφ₀' (inv_pos.mpr hφ₀'x₀)
  have hφ₀x₀ : φ₀ x₀ = 1 := by simp [φ₀, inv_mul_cancel₀ hφ₀'x₀.ne']
  obtain ⟨v₀, hv₀C, hv₀1⟩ := hC.nonempty_coneCrossSection hφ₀
  have hv₀1' : φ₀ v₀ = 1 := hv₀1
  let h₀ : V := v₀ - x₀
  have hφ₀h₀ : φ₀ h₀ = 0 := by simp [h₀, hv₀1', hφ₀x₀]
  obtain ⟨d, hd0, hd1, hd2⟩ :=
    exists_separating_dir hC hφ₀x₀ hφ₁0 hφ₂0 hφ₁_cl hφ₂_cl hφ₁x₀ hφ₂x₀ hnoncol
  let Sinv : ℝ → V →L[ℝ] V := fun t ↦
    t • ContinuousLinearMap.id ℝ V + (1 - t) • φ₀.smulRight x₀
  have hSinv_apply : ∀ (t : ℝ) (v : V), Sinv t v = t • v + (1 - t) • (φ₀ v • x₀) :=
    fun t v ↦ by simp [Sinv]
  have hφ₀_Sinv : ∀ (t : ℝ) (v : V), φ₀ (Sinv t v) = φ₀ v := fun t v ↦ by
    rw [hSinv_apply, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hφ₀x₀]; ring
  let Ct : ℝ → Set V := fun t ↦ Sinv t ⁻¹' C
  have hCt_one : Ct 1 = C := by
    ext v; simp [Ct, hSinv_apply]
  have hCt_mono : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → Ct t ⊆ Ct s := by
    intro s t hs hst v hv
    have hvC : Sinv t v ∈ C := hv
    have hφv : 0 < φ₀ v := by
      rw [← hφ₀_Sinv t v]; exact pos_of_mem_openDualCone hC hφ₀ hvC
    rcases hst.eq_or_lt with rfl | hlt
    · exact hvC
    · have hdecomp : Sinv s v = (s / t) • Sinv t v + ((1 - s / t) * φ₀ v) • x₀ := by
        have ht0 : t ≠ 0 := (hs.trans hlt).ne'
        rw [hSinv_apply, hSinv_apply, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          add_assoc, ← add_smul]
        congr 1
        · rw [div_mul_cancel₀ s ht0]
        · congr 1; field_simp [ht0]; ring
      change Sinv s v ∈ C
      rw [hdecomp]
      exact hC.add_closure_mem (hC.smul_mem hvC (div_pos hs (hs.trans hlt)))
        (hC.closure_smul_mem hx₀_fr.1
          (mul_nonneg (sub_nonneg.mpr ((div_le_one (hs.trans hlt)).mpr hst)) hφv.le))
  let Q : Set V := ⋃ (t : ℝ) (_ : 0 < t), Ct t
  have hQ_open : IsOpen Q :=
    isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ hC.isOpen.preimage (Sinv t).continuous
  let Kx : Set V := {h : V | φ₀ h = 0 ∧ ∃ s : ℝ, 0 < s ∧ x₀ + s • h ∈ C}
  have hmem_Q_iff : ∀ v : V, v ∈ Q ↔ 0 < φ₀ v ∧ v - φ₀ v • x₀ ∈ Kx := by
    intro v
    simp only [Q, mem_iUnion, exists_prop, Ct, mem_preimage, Kx, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, hvC⟩
      have hφv : 0 < φ₀ v := by
        rw [← hφ₀_Sinv t v]; exact pos_of_mem_openDualCone hC hφ₀ hvC
      refine ⟨hφv, by simp [map_sub, map_smul, hφ₀x₀], t / φ₀ v, div_pos ht hφv, ?_⟩
      have heq : x₀ + (t / φ₀ v) • (v - φ₀ v • x₀) = (φ₀ v)⁻¹ • Sinv t v := by
        rw [hSinv_apply, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : (t / φ₀ v) * φ₀ v = t := div_mul_cancel₀ t hφv.ne'
        have h2 : (φ₀ v)⁻¹ * (1 - t) * φ₀ v = 1 - t := by field_simp [hφv.ne']
        rw [h1, h2, sub_smul, one_smul]
        have h3 : (φ₀ v)⁻¹ * t = t / φ₀ v := by ring
        rw [h3]; abel
      rw [heq]
      exact hC.smul_mem hvC (inv_pos.mpr hφv)
    · rintro ⟨hφv, _, s, hs, hmemC⟩
      refine ⟨φ₀ v * s, mul_pos hφv hs, ?_⟩
      have heq : Sinv (φ₀ v * s) v = φ₀ v • (x₀ + s • (v - φ₀ v • x₀)) := by
        rw [hSinv_apply, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        rw [show (1 - φ₀ v * s) * φ₀ v = φ₀ v - φ₀ v * s * φ₀ v by ring, sub_smul]
        abel
      rw [heq]
      exact hC.smul_mem hmemC hφv
  have hKx_open_dir : ∀ h ∈ Kx, ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, |a| < ε → h + a • d ∈ Kx := by
    rintro h ⟨h0, s, hs, hmemC⟩
    have hcont : Continuous (fun a : ℝ ↦ x₀ + s • (h + a • d)) :=
      continuous_const.add
        (continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const)))
    have hopen : IsOpen {a : ℝ | x₀ + s • (h + a • d) ∈ C} := hC.isOpen.preimage hcont
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hmemC)
    refine ⟨ε, hε_pos, fun a ha ↦ ⟨by simp [h0, hd0], s, hs, hε_ball ?_⟩⟩
    simpa [mem_ball, dist_eq_norm, Real.norm_eq_abs] using ha
  have hKx_pos : ∀ h ∈ Kx, 0 < φ₁ h ∧ 0 < φ₂ h := by
    rintro h ⟨_, s, hs, hmemC⟩
    have h1 := hC.mem_iff_forall_closure_openDualCone.mp hmemC φ₁ hφ₁_cl hφ₁0
    have h2 := hC.mem_iff_forall_closure_openDualCone.mp hmemC φ₂ hφ₂_cl hφ₂0
    simp only [map_add, map_smul, smul_eq_mul, hφ₁x₀, hφ₂x₀, zero_add] at h1 h2
    exact ⟨pos_of_mul_pos_right h1 hs.le, pos_of_mul_pos_right h2 hs.le⟩
  have hh₀_Kx : h₀ ∈ Kx := ⟨hφ₀h₀, 1, zero_lt_one, by simpa [h₀] using hv₀C⟩
  have h0_not_Kx : (0 : V) ∉ Kx := by
    rintro ⟨_, s, _, hmem⟩
    simp only [smul_zero, add_zero] at hmem
    exact (hC.frontier_eq ▸ hx₀_fr).2 hmem
  let Ipos : Set ℝ := {s : ℝ | 0 ≤ s ∧ h₀ + s • d ∈ Kx}
  let Ineg : Set ℝ := {s : ℝ | 0 ≤ s ∧ h₀ - s • d ∈ Kx}
  have hIpos_ne : Ipos.Nonempty := ⟨0, le_rfl, by simpa using hh₀_Kx⟩
  have hIneg_ne : Ineg.Nonempty := ⟨0, le_rfl, by simpa using hh₀_Kx⟩
  have hIpos_bdd : BddAbove Ipos := ⟨φ₂ h₀, fun s hs ↦ by
    have h2 := (hKx_pos _ hs.2).2
    simp only [map_add, map_smul, smul_eq_mul, hd2] at h2; linarith⟩
  have hIneg_bdd : BddAbove Ineg := ⟨φ₁ h₀, fun s hs ↦ by
    have h1 := (hKx_pos _ hs.2).1
    simp only [map_sub, map_smul, smul_eq_mul, hd1] at h1; linarith⟩
  let s_pos : ℝ := sSup Ipos
  let s_neg : ℝ := sSup Ineg
  have hs_pos_gt : 0 < s_pos := by
    obtain ⟨ε, hε, hεK⟩ := hKx_open_dir h₀ hh₀_Kx
    have hmem : ε / 2 ∈ Ipos :=
      ⟨(half_pos hε).le, hεK (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)⟩
    exact (half_pos hε).trans_le (le_csSup hIpos_bdd hmem)
  have hs_neg_gt : 0 < s_neg := by
    obtain ⟨ε, hε, hεK⟩ := hKx_open_dir h₀ hh₀_Kx
    have hmem : ε / 2 ∈ Ineg := ⟨(half_pos hε).le, by
      simpa [sub_eq_add_neg, neg_smul] using
        hεK (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)⟩
    exact (half_pos hε).trans_le (le_csSup hIneg_bdd hmem)
  let h_pos : V := h₀ + s_pos • d
  let h_neg : V := h₀ - s_neg • d
  have hh_pos_not : h_pos ∉ Kx := by
    intro hmem
    obtain ⟨ε, hε, hεK⟩ := hKx_open_dir h_pos hmem
    have hmem' : s_pos + ε / 2 ∈ Ipos := by
      refine ⟨by linarith, ?_⟩
      have heq : h₀ + (s_pos + ε / 2) • d = h_pos + (ε / 2) • d := by
        simp [h_pos, add_smul, add_assoc]
      rw [heq]
      exact hεK (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
    linarith [le_csSup hIpos_bdd hmem']
  have hh_neg_not : h_neg ∉ Kx := by
    intro hmem
    obtain ⟨ε, hε, hεK⟩ := hKx_open_dir h_neg hmem
    have hmem' : s_neg + ε / 2 ∈ Ineg := by
      refine ⟨by linarith, ?_⟩
      have heq : h₀ - (s_neg + ε / 2) • d = h_neg + (-(ε / 2)) • d := by
        simp only [h_neg, add_smul, neg_smul]; abel
      rw [heq]
      exact hεK (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
    linarith [le_csSup hIneg_bdd hmem']
  have hfrQ_of_lim : ∀ {h : V}, φ₀ h = 0 → h ∉ Kx →
      (∃ seq : ℕ → V, (∀ k, seq k ∈ Kx) ∧ Tendsto seq atTop (𝓝 h)) →
      h ∈ frontier Q ∧ x₀ + h ∈ frontier Q := by
    rintro h hh0 hh_not ⟨seq, hseq_K, hseq_tend⟩
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hh_cl : h ∈ closure Q := by
      refine mem_closure_of_tendsto (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + seq k)
        (by simpa using (hinv_tend.smul_const x₀).add hseq_tend) (Eventually.of_forall fun k ↦ ?_)
      rw [hmem_Q_iff]
      have hpos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hφ : φ₀ (((k : ℝ) + 1)⁻¹ • x₀ + seq k) = ((k : ℝ) + 1)⁻¹ := by
        simp [map_add, map_smul, hφ₀x₀, (hseq_K k).1]
      rw [hφ]
      refine ⟨hpos, ?_⟩
      simpa using hseq_K k
    have hh_notQ : h ∉ Q := fun hQ ↦ (hmem_Q_iff h).mp hQ |>.1.ne' hh0
    have hxh_cl : x₀ + h ∈ closure Q := by
      refine mem_closure_of_tendsto (f := fun k : ℕ ↦ x₀ + seq k)
        (tendsto_const_nhds.add hseq_tend) (Eventually.of_forall fun k ↦ ?_)
      rw [hmem_Q_iff]
      have hφ : φ₀ (x₀ + seq k) = 1 := by simp [map_add, hφ₀x₀, (hseq_K k).1]
      rw [hφ]
      refine ⟨zero_lt_one, ?_⟩
      simpa using hseq_K k
    have hxh_notQ : x₀ + h ∉ Q := fun hQ ↦ by
      have hsub := ((hmem_Q_iff (x₀ + h)).mp hQ).2
      have hφ : φ₀ (x₀ + h) = 1 := by simp [map_add, hφ₀x₀, hh0]
      rw [hφ, one_smul, add_sub_cancel_left] at hsub
      exact hh_not hsub
    exact ⟨⟨hh_cl, by rwa [hQ_open.interior_eq]⟩, ⟨hxh_cl, by rwa [hQ_open.interior_eq]⟩⟩
  have hh_pos_fr : h_pos ∈ frontier Q ∧ x₀ + h_pos ∈ frontier Q := by
    refine hfrQ_of_lim (by simp [h_pos, hφ₀h₀, hd0]) hh_pos_not ?_
    have hex : ∀ k : ℕ, ∃ s ∈ Ipos, s_pos - ((k : ℝ) + 1)⁻¹ < s := fun k ↦
      exists_lt_of_lt_csSup hIpos_ne
        (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
    choose s hs_mem hs_gt using hex
    refine ⟨fun k ↦ h₀ + s k • d, fun k ↦ (hs_mem k).2, ?_⟩
    have hs_tend : Tendsto s atTop (𝓝 s_pos) := by
      have hlo : Tendsto (fun k : ℕ ↦ s_pos - ((k : ℝ) + 1)⁻¹) atTop (𝓝 s_pos) := by
        simpa using (tendsto_const_nhds (x := s_pos)).sub
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun k ↦ (hs_gt k).le) (fun k ↦ le_csSup hIpos_bdd (hs_mem k))
    exact tendsto_const_nhds.add (hs_tend.smul_const d)
  have hh_neg_fr : h_neg ∈ frontier Q ∧ x₀ + h_neg ∈ frontier Q := by
    refine hfrQ_of_lim (by simp [h_neg, hφ₀h₀, hd0]) hh_neg_not ?_
    have hex : ∀ k : ℕ, ∃ s ∈ Ineg, s_neg - ((k : ℝ) + 1)⁻¹ < s := fun k ↦
      exists_lt_of_lt_csSup hIneg_ne
        (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
    choose s hs_mem hs_gt using hex
    refine ⟨fun k ↦ h₀ - s k • d, fun k ↦ (hs_mem k).2, ?_⟩
    have hs_tend : Tendsto s atTop (𝓝 s_neg) := by
      have hlo : Tendsto (fun k : ℕ ↦ s_neg - ((k : ℝ) + 1)⁻¹) atTop (𝓝 s_neg) := by
        simpa using (tendsto_const_nhds (x := s_neg)).sub
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun k ↦ (hs_gt k).le) (fun k ↦ le_csSup hIneg_bdd (hs_mem k))
    exact tendsto_const_nhds.sub (hs_tend.smul_const d)
  have hx₀_frQ : x₀ ∈ frontier Q := by
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx₀_cl : x₀ ∈ closure Q := by
      refine mem_closure_of_tendsto (f := fun k : ℕ ↦ x₀ + ((k : ℝ) + 1)⁻¹ • h₀)
        (by simpa using tendsto_const_nhds.add (hinv_tend.smul_const h₀))
        (Eventually.of_forall fun k ↦ ?_)
      rw [hmem_Q_iff]
      have hφ : φ₀ (x₀ + ((k : ℝ) + 1)⁻¹ • h₀) = 1 := by simp [map_add, map_smul, hφ₀x₀, hφ₀h₀]
      rw [hφ]
      refine ⟨zero_lt_one, ?_⟩
      rw [one_smul, add_sub_cancel_left]
      refine ⟨by simp [hφ₀h₀], (k : ℝ) + 1, by positivity, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      simpa [h₀] using hv₀C
    have hx₀_notQ : x₀ ∉ Q := fun hQ ↦ by
      have hsub := ((hmem_Q_iff x₀).mp hQ).2
      rw [hφ₀x₀, one_smul, sub_self] at hsub
      exact h0_not_Kx hsub
    exact ⟨hx₀_cl, by rwa [hQ_open.interior_eq]⟩
  have hh₀_frQ : h₀ ∈ frontier Q := by
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hh₀_cl : h₀ ∈ closure Q := by
      refine mem_closure_of_tendsto (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + h₀)
        (by simpa using (hinv_tend.smul_const x₀).add tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ ?_)
      rw [hmem_Q_iff]
      have hpos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hφ : φ₀ (((k : ℝ) + 1)⁻¹ • x₀ + h₀) = ((k : ℝ) + 1)⁻¹ := by
        simp [map_add, map_smul, hφ₀x₀, hφ₀h₀]
      rw [hφ]
      exact ⟨hpos, by simpa using hh₀_Kx⟩
    have hh₀_notQ : h₀ ∉ Q := fun hQ ↦ (hmem_Q_iff h₀).mp hQ |>.1.ne' hφ₀h₀
    exact ⟨hh₀_cl, by rwa [hQ_open.interior_eq]⟩
  obtain ⟨K, hK_sub, hK_comp, hK_cov⟩ := hΓ_coc
  let Ksec : Set V :=
    {w : V | w ∈ closure (coneCrossSection C φ₀) ∧ ∃ hw : w ≠ 0, Projectivization.mk ℝ w hw ∈ K}
  have hKsec_sub : Ksec ⊆ C := by
    rintro w ⟨hw_cl, hw0, hwK⟩
    rw [hC.closure_coneCrossSection hφ₀] at hw_cl
    have hw_full : w ∈ fullCone C := hC.fullRadialLift_projectivizeCone ▸ ⟨hw0, hK_sub hwK⟩
    exact hw_full.elim id fun hnw ↦
      False.elim (hC.closure_lineFree hw0 hw_cl.1 (subset_closure hnw))
  have hKsec_comp : IsCompact Ksec := by
    refine (hC.isCompact_closure_coneCrossSection hφ₀).of_isClosed_subset ?_ (fun _ h ↦ h.1)
    refine IsSeqClosed.isClosed fun u w hu_mem hu_tend ↦ ?_
    have hw_cl : w ∈ closure (coneCrossSection C φ₀) :=
      isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall fun k ↦ (hu_mem k).1)
    have hw1 : φ₀ w = 1 := (hC.closure_coneCrossSection hφ₀ ▸ hw_cl).2
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    refine ⟨hw_cl, hw0, ?_⟩
    have htendP : Tendsto (fun k ↦ Projectivization.mk ℝ (u k) (hu_mem k).2.1) atTop
        (𝓝 (Projectivization.mk ℝ w hw0)) := by
      have := (Projectivization.continuous_mk' (K := ℝ)).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr hu_tend :
          Tendsto (fun k ↦ (⟨u k, (hu_mem k).2.1⟩ : {x : V // x ≠ 0})) atTop (𝓝 ⟨w, hw0⟩))
      simpa [Function.comp_def, Projectivization.mk'_eq_mk] using this
    exact hK_comp.isClosed.mem_of_tendsto htendP (Eventually.of_forall fun k ↦ (hu_mem k).2.2)
  let tk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ inv_pos.mpr (by positivity)
  have htk_le_one : ∀ k, tk k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpk_C : ∀ k, Sinv (tk k) v₀ ∈ C := fun k ↦
    hCt_mono (htk_pos k) (htk_le_one k) (hCt_one.symm ▸ hv₀C)
  have hex_γ : ∀ k : ℕ, ∃ γ : Γ,
      γ.1 • Projectivization.mk ℝ (Sinv (tk k) v₀) (hC.ne_zero (hpk_C k)) ∈ K := fun k ↦ by
    obtain ⟨γ', z, hzK, hcov⟩ :=
      hK_cov _ (mk_mem_projectivizeCone_of_mem (hC.ne_zero (hpk_C k)) (hpk_C k))
    refine ⟨γ'⁻¹, ?_⟩
    have h1 : γ'.1⁻¹ • Projectivization.mk ℝ (Sinv (tk k) v₀) (hC.ne_zero (hpk_C k)) = z := by
      rw [← hcov, inv_smul_smul]
    exact h1 ▸ hzK
  choose γ hγK using hex_γ
  let ck : ℕ → ℝ := fun k ↦ (φ₀ ((γ k).1 • Sinv (tk k) v₀))⁻¹
  have hck_pos : ∀ k, 0 < ck k := fun k ↦
    inv_pos.mpr (pos_of_mem_openDualCone hC hφ₀ (hΓ_pres (γ k).1 (γ k).2 _ (hpk_C k)))
  let Tk : ℕ → V →L[ℝ] V := fun k ↦
    ck k • ((LinearMap.toContinuousLinearMap (↑(γ k).1 : V →ₗ[ℝ] V)).comp (Sinv (tk k)))
  have hTk_mem_iff : ∀ k v, Tk k v ∈ C ↔ v ∈ Ct (tk k) := fun k v ↦ by
    have hval : Tk k v = ck k • ((γ k).1 • Sinv (tk k) v) := rfl
    rw [hval]
    constructor
    · intro hmem
      have h1 : (γ k).1 • Sinv (tk k) v ∈ C := by
        simpa [smul_smul, inv_mul_cancel₀ (hck_pos k).ne'] using
          hC.smul_mem hmem (inv_pos.mpr (hck_pos k))
      have h2 := hΓ_pres (γ k).1⁻¹ (Subgroup.inv_mem Γ (γ k).2) _ h1
      change Sinv (tk k) v ∈ C
      simpa using h2
    · intro hmem
      exact hC.smul_mem (hΓ_pres (γ k).1 (γ k).2 _ hmem) (hck_pos k)
  have hTk_v₀_Ksec : ∀ k, Tk k v₀ ∈ Ksec := fun k ↦ by
    have hmemC : Tk k v₀ ∈ C := (hTk_mem_iff k v₀).mpr (hpk_C k)
    have hφ1 : φ₀ (Tk k v₀) = 1 := by
      change φ₀ (ck k • ((γ k).1 • Sinv (tk k) v₀)) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀
        (pos_of_mem_openDualCone hC hφ₀ (hΓ_pres (γ k).1 (γ k).2 _ (hpk_C k))).ne']
    refine ⟨subset_closure ⟨hmemC, hφ1⟩, hC.ne_zero hmemC, ?_⟩
    have hmk : Projectivization.mk ℝ (Tk k v₀) (hC.ne_zero hmemC) =
        (γ k).1 • Projectivization.mk ℝ (Sinv (tk k) v₀) (hC.ne_zero (hpk_C k)) := by
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨ck k, rfl⟩
    exact hmk ▸ hγK k
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hC.isOpen v₀ hv₀C
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hC.isBounded_coneCrossSection hφ₀)
  have hM_nn : 0 ≤ M := (norm_nonneg v₀).trans (mem_closedBall_zero_iff.mp (hM ⟨hv₀C, hv₀1⟩))
  have hnorm_le_M : ∀ w ∈ C, ‖w‖ ≤ M * φ₀ w := fun w hw ↦ by
    have hpos : 0 < φ₀ w := pos_of_mem_openDualCone hC hφ₀ hw
    have hmem : (φ₀ w)⁻¹ • w ∈ coneCrossSection C φ₀ :=
      ⟨hC.smul_mem hw (inv_pos.mpr hpos), by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩
    have hle : ‖(φ₀ w)⁻¹ • w‖ ≤ M := mem_closedBall_zero_iff.mp (hM hmem)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    calc ‖w‖ = ((φ₀ w)⁻¹ * ‖w‖) * φ₀ w := by field_simp [hpos.ne']
      _ ≤ M * φ₀ w := mul_le_mul_of_nonneg_right hle hpos.le
  let B : ℝ := 6 * M / r
  have hB_nn : 0 ≤ B := div_nonneg (by linarith) hr_pos.le
  have hTk_norm : ∀ k, Tk k ∈ closedBall (0 : V →L[ℝ] V) B := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : V := (r / (2 * ‖x‖)) • x
      have hun : ‖u‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hxn.ne']
      have hplus_C : v₀ + u ∈ C := hr_ball <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hun]; linarith
      have hminus_C : v₀ - u ∈ C := hr_ball <| by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hun]; linarith
      have hTp : Tk k (v₀ + u) ∈ C :=
        (hTk_mem_iff k (v₀ + u)).mpr (hCt_mono (htk_pos k) (htk_le_one k) (hCt_one.symm ▸ hplus_C))
      have hTm : Tk k (v₀ - u) ∈ C :=
        (hTk_mem_iff k (v₀ - u)).mpr (hCt_mono (htk_pos k) (htk_le_one k) (hCt_one.symm ▸ hminus_C))
      have hφv₀ : φ₀ (Tk k v₀) = 1 :=
        (hC.closure_coneCrossSection hφ₀ ▸ (hTk_v₀_Ksec k).1).2
      have hsum : φ₀ (Tk k (v₀ + u)) + φ₀ (Tk k (v₀ - u)) = 2 := by
        rw [map_add, map_sub, map_add, map_sub, hφv₀]; ring
      have hφp_le : φ₀ (Tk k (v₀ + u)) ≤ 2 := by
        linarith [pos_of_mem_openDualCone hC hφ₀ hTm]
      have hnorm_p : ‖Tk k (v₀ + u)‖ ≤ 2 * M := (hnorm_le_M _ hTp).trans (by nlinarith)
      have hnorm_v₀ : ‖Tk k v₀‖ ≤ M := by
        simpa [hφv₀] using hnorm_le_M _ (hKsec_sub (hTk_v₀_Ksec k))
      have hnorm_u : ‖Tk k u‖ ≤ 3 * M := by
        have hEq : Tk k u = Tk k (v₀ + u) - Tk k v₀ := by rw [map_add, add_sub_cancel_left]
        rw [hEq]
        exact (norm_sub_le _ _).trans (by linarith)
      have hsc : (r / (2 * ‖x‖)) * ‖Tk k x‖ ≤ 3 * M := by
        simpa [u, map_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖x‖))]
          using hnorm_u
      have hden : 0 < 2 * ‖x‖ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsc (div_pos hden hr_pos).le
      have hsimp : (2 * ‖x‖ / r) * (r / (2 * ‖x‖) * ‖Tk k x‖) = ‖Tk k x‖ := by
        field_simp [hr_pos.ne', hden.ne']
      have hsimp2 : (2 * ‖x‖ / r) * (3 * M) = B * ‖x‖ := by
        dsimp only [B]; ring
      linarith
  have hprod_comp : IsCompact (closedBall (0 : V →L[ℝ] V) B ×ˢ Ksec) :=
    (isCompact_closedBall (0 : V →L[ℝ] V) B).prod hKsec_comp
  obtain ⟨⟨T, w₀⟩, ⟨_, hw₀_Ksec⟩, σ, hσ_mono, hσ_tend⟩ :=
    hprod_comp.tendsto_subseq (x := fun k ↦ (Tk k, Tk k v₀)) (fun k ↦ ⟨hTk_norm k, hTk_v₀_Ksec k⟩)
  have hT_tend : Tendsto (fun m ↦ Tk (σ m)) atTop (𝓝 T) :=
    continuous_fst.continuousAt.tendsto.comp hσ_tend
  have hw₀_tend : Tendsto (fun m ↦ Tk (σ m) v₀) atTop (𝓝 w₀) :=
    continuous_snd.continuousAt.tendsto.comp hσ_tend
  have hTv₀ : T v₀ = w₀ := tendsto_nhds_unique
    ((ContinuousLinearMap.apply ℝ V v₀).continuous.continuousAt.tendsto.comp hT_tend) hw₀_tend
  have hw₀_C : w₀ ∈ C := hKsec_sub hw₀_Ksec
  have hT_cl : ∀ v ∈ closure Q, T v ∈ closure C := by
    have hT_Q : T '' Q ⊆ closure C := by
      rintro _ ⟨v, hv, rfl⟩
      simp only [Q, mem_iUnion, exists_prop] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
      refine mem_closure_of_tendsto
        ((ContinuousLinearMap.apply ℝ V v).continuous.continuousAt.tendsto.comp hT_tend) ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hσm : (N : ℝ) ≤ (σ m : ℝ) := Nat.cast_le.mpr (hm.trans (hσ_mono.id_le m))
      have htk_le : tk (σ m) ≤ t := by
        have hlt : t⁻¹ < (σ m : ℝ) + 1 := by linarith
        exact (inv_le_comm₀ (by positivity) ht).mpr hlt.le
      exact (hTk_mem_iff (σ m) v).mpr (hCt_mono (htk_pos (σ m)) htk_le hvt)
    exact fun v hv ↦ closure_minimal hT_Q isClosed_closure
      (image_closure_subset_closure_image T.continuous ⟨v, hv, rfl⟩)
  have hT_fr : ∀ u ∈ frontier Q, T u ∈ frontier C := fun u hu ↦ by
    refine hC.frontier_eq.symm ▸ ⟨hT_cl u hu.1, fun hTuC ↦ ?_⟩
    have htend : Tendsto (fun m ↦ Tk (σ m) u) atTop (𝓝 (T u)) :=
      (ContinuousLinearMap.apply ℝ V u).continuous.continuousAt.tendsto.comp hT_tend
    obtain ⟨m, hm⟩ := (htend.eventually (hC.isOpen.mem_nhds hTuC)).exists
    have huQ : u ∈ Q := mem_iUnion₂.mpr ⟨tk (σ m), htk_pos (σ m), (hTk_mem_iff (σ m) u).mp hm⟩
    exact hu.2 (by rwa [hQ_open.interior_eq])
  have hTx₀_fr : T x₀ ∈ frontier C := hT_fr x₀ hx₀_frQ
  have hTh₀_fr : T h₀ ∈ frontier C := hT_fr h₀ hh₀_frQ
  have hTx₀_ne : T x₀ ≠ 0 := fun h0 ↦ by
    have heq : w₀ = T h₀ := by rw [← hTv₀, show v₀ = x₀ + h₀ by simp [h₀], map_add, h0, zero_add]
    exact (hC.frontier_eq ▸ hTh₀_fr).2 (heq ▸ hw₀_C)
  have hcol : ∀ h : V, T h ∈ frontier C → T (x₀ + h) ∈ frontier C →
      ∃ c : ℝ, 0 ≤ c ∧ T h = c • T x₀ := by
    intro h hTh hTxh
    by_cases h0 : T h = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    · have hmid : (1 - (2⁻¹ : ℝ)) • T x₀ + (2⁻¹ : ℝ) • T h ∈ frontier C := by
        have hEq : (1 - (2⁻¹ : ℝ)) • T x₀ + (2⁻¹ : ℝ) • T h = (2⁻¹ : ℝ) • T (x₀ + h) := by
          rw [map_add, smul_add]; congr 1; norm_num
        rw [hEq]
        exact hC.frontier_smul_mem hTxh (by norm_num)
      obtain ⟨c, hc_pos, hc_eq⟩ := ((isStrictlyConvexCone_iff_no_frontier_openSegment C).mp hSC).2
        hTx₀_ne h0 hTx₀_fr hTh (by norm_num : (2⁻¹ : ℝ) ∈ Ioo 0 1) hmid
      exact ⟨c, hc_pos.le, hc_eq⟩
  obtain ⟨c_pos, hc_pos_nn, hc_pos_eq⟩ := hcol h_pos (hT_fr _ hh_pos_fr.1) (hT_fr _ hh_pos_fr.2)
  obtain ⟨c_neg, hc_neg_nn, hc_neg_eq⟩ := hcol h_neg (hT_fr _ hh_neg_fr.1) (hT_fr _ hh_neg_fr.2)
  have hdenom : 0 < s_pos + s_neg := add_pos hs_pos_gt hs_neg_gt
  have hh₀_comb : h₀ = (s_neg / (s_pos + s_neg)) • h_pos + (s_pos / (s_pos + s_neg)) • h_neg := by
    have h1 : s_neg / (s_pos + s_neg) + s_pos / (s_pos + s_neg) = 1 := by
      field_simp [hdenom.ne']; ring
    have h2 : s_neg / (s_pos + s_neg) * s_pos = s_pos / (s_pos + s_neg) * s_neg := by ring
    calc h₀ = (s_neg / (s_pos + s_neg) + s_pos / (s_pos + s_neg)) • h₀ := by rw [h1, one_smul]
      _ = ((s_neg / (s_pos + s_neg)) • h₀ + (s_neg / (s_pos + s_neg) * s_pos) • d) +
          ((s_pos / (s_pos + s_neg)) • h₀ - (s_pos / (s_pos + s_neg) * s_neg) • d) := by
        rw [add_smul, h2]; abel
      _ = (s_neg / (s_pos + s_neg)) • h_pos + (s_pos / (s_pos + s_neg)) • h_neg := by
        simp only [h_pos, h_neg, smul_add, smul_sub, smul_smul]
  let c₀ : ℝ := (s_neg / (s_pos + s_neg)) * c_pos + (s_pos / (s_pos + s_neg)) * c_neg
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hTh₀_eq : T h₀ = c₀ • T x₀ := by
    rw [hh₀_comb, map_add, map_smul, map_smul, hc_pos_eq, hc_neg_eq, smul_smul, smul_smul,
      ← add_smul]
  have hw₀_eq : w₀ = (1 + c₀) • T x₀ := by
    rw [← hTv₀, show v₀ = x₀ + h₀ by simp [h₀], map_add, hTh₀_eq, add_smul (1 : ℝ) c₀, one_smul]
  have hw₀_fr : w₀ ∈ frontier C := hw₀_eq ▸ hC.frontier_smul_mem hTx₀_fr (by linarith)
  exact (hC.frontier_eq ▸ hw₀_fr).2 hw₀_C

/-- **Benoist–Loftin Strict-Convexity Duality for Cocompact Sharp Convex Cones**:
For any sharp open convex cone `C ⊆ V` in a finite-dimensional real normed space `V` preserved by
a subgroup `Γ ≤ GL(ℝ, V)` acting cocompactly on `projectivizeCone C`, `C` is strictly convex if
and only if `openDualCone C` is strictly convex. -/
theorem isStrictlyConvexCone_iff_openDualCone_of_cocompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C)
    {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hΓ_pres : ∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C)
    (hΓ_coc : ∃ K : Set (ℙ ℝ V), K ⊆ projectivizeCone C ∧ IsCompact K ∧
      ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.1 • K) :
    IsStrictlyConvexCone C ↔ IsStrictlyConvexCone (openDualCone C) := by
  refine ⟨fun hSC ↦ isStrictlyConvexCone_openDualCone_of_cocompact hSC hΓ_pres hΓ_coc,
    fun hSCd ↦ ?_⟩
  have hΓd_pres : ∀ γ' ∈ Γ.map (contragredientGLHom V), ∀ φ ∈ openDualCone C,
      γ' • φ ∈ openDualCone C := by
    rintro _ ⟨γ, hγ, rfl⟩ φ hφ
    exact contragredientGLHom_mem_openDualCone (hΓ_pres γ⁻¹ (Subgroup.inv_mem Γ hγ)) hφ
  have hΓd_coc := exists_compact_fundamentalSet_openDualCone hC hΓ_pres hΓ_coc
  have hSCdd : IsStrictlyConvexCone (openDualCone (openDualCone C)) :=
    isStrictlyConvexCone_openDualCone_of_cocompact hSCd hΓd_pres hΓd_coc
  have hbij : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ V).toLinearMap := by
    have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ V).toLinearMap :=
      (NormedSpace.inclusionInDoubleDualLi (E := V) ℝ).injective
    have hfin : Module.finrank ℝ V = Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ V)) := by
      have h1 : Module.finrank ℝ (StrongDual ℝ V) = Module.finrank ℝ V := by
        rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq,
          Subspace.dual_finrank_eq]
      have h2 : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ V)) =
          Module.finrank ℝ (StrongDual ℝ V) := by
        rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := StrongDual ℝ V) (F' := ℝ)).finrank_eq,
          Subspace.dual_finrank_eq]
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let ι : V ≃L[ℝ] StrongDual ℝ (StrongDual ℝ V) :=
    (LinearEquiv.ofBijective
      (NormedSpace.inclusionInDoubleDual ℝ V).toLinearMap hbij).toContinuousLinearEquiv
  have hι_img : ι '' C = openDualCone (openDualCone C) :=
    hC.image_inclusionInDoubleDual_eq_openDualCone_openDualCone
  exact (isStrictlyConvexCone_image_cle_iff ι).mp (hι_img.symm ▸ hSCdd)

end BenoistStrictConvex

end TauCeti
