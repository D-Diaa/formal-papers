/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingFinal
public import PaperLib.Analysis.SeveralComplexVariablesDbar.RankZeroTangency
public import PaperLib.Analysis.SeveralComplexVariablesDbar.SegrePersistence

/-!
# Bedford–Fornæss / Diederich–Fornæss / Fornæss–Stensønes Model Containment (`ℂ²` and `ℂ³`)

This module combines:
1. `exists_graphNormalForm` (`NormalForm.lean`) and `re_redLevi_nonneg_of_hlevi`
   (`BumpingCalculus.lean`),
2. `noHoloCurveOn_of_graphNormalForm_dim0` (`SegreVariety.lean`) and
   `noHoloCurveOn_of_graphNormalForm_dim1` (`SegrePersistence.lean`),
3. Noetherian well-founded induction on `vanishingIdealOn` (`RegularLocus.lean`) driven by
   `exists_pos_quadFormF_dim0`, `exists_pos_psiRank1_dim1` (`ComplexTangency.lean`),
   `exists_pos_detQuadFormF_dim1` (`RankZeroTangency.lean`), and the three outward bumping steps
   `bumping_step_dim0`, `bumping_step_dim1_rank1`, `bumping_step_dim1_rank0`
   (`BumpingInduction.lean`), together with `noHoloCurveOn_of_bump_dim0` / `dim1`,
4. the Łojasiewicz final outward radial bump `bumping_final_dim0` / `bumping_final_dim1`
   (`BumpingFinal.lean`),

to prove `diederichFornaess_modelContainment_core`, which definitionally matches the canonical
megatheorem `Complex.diederichFornaess_modelContainment`.
-/

open Set Metric Filter Topology

namespace Complex

public section ModelContainmentSec

/-- If `φ 0 = 0` and `φ - φ₁ = O(‖·‖^k)` at `0` with `0 < k`, then `φ₁ 0 = 0`. -/
private lemma eq_zero_of_sub_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {φ φ₁ : E → ℝ} {k : ℕ} (hk : 0 < k) (hφ0 : φ 0 = 0)
    (hO : Asymptotics.IsBigO (𝓝 (0 : E)) (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ k)) :
    φ₁ 0 = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  have h0 := hC.self_of_nhds
  rw [norm_zero, zero_pow hk.ne', norm_zero, mul_zero, norm_le_zero_iff, hφ0, zero_sub,
    neg_eq_zero] at h0
  exact h0

/-- Noetherian well-founded bumping induction in `ℂ²` (`m = 0`): starting from a real-analytic
pseudoconvex graph `φ ≤ G.φ` with `NoHoloCurveOn ρ₀ φ`, produces an outward bumped real-analytic
pseudoconvex graph `φ_f ≤ G.φ` agreeing with `G.φ` to order `2L + 1` whose Levi-degeneracy locus
`{leviScalar φ_f = 0}` is isolated at `0`. -/
private lemma exists_isolated_leviScalar_bump_dim0 {L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin 2))} {p : EuclideanSpace ℂ (Fin 2)}
    (G : GraphNormalForm 0 L Ω p)
    (I : Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 1)))) :
    ∀ (ρ : ℝ) (φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ),
      0 < ρ → ρ ≤ G.ρ →
      AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ) →
      φ (0, 0) = 0 →
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ, φ q ≤ G.φ q) →
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
        (fun q ↦ G.φ q - φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) →
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2), 0 ≤ leviScalar φ q) →
      (∃ ρ₀ > 0, NoHoloCurveOn ρ₀ φ) →
      vanishingIdealOn (leviScalar φ) univ = I →
      ∃ (ρ_f : ℝ) (φ_f : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ),
        0 < ρ_f ∧ ρ_f ≤ G.ρ ∧
        AnalyticOnNhd ℝ φ_f (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ_f) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ_f, φ_f q ≤ G.φ q) ∧
        Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
          (fun q ↦ G.φ q - φ_f q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ_f / 2), 0 ≤ leviScalar φ_f q) ∧
        (∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)), leviScalar φ_f q = 0 → q = 0) := by
  have hwf : WellFounded ((· > ·) :
      Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 1))) →
      Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 1))) → Prop) :=
    isNoetherian_iff.mp (isNoetherianRing_analyticGerms_real (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
  induction I using hwf.induction with
  | h I ih =>
  intro ρ φ hρ hρ_le hφ hφ0 hφ_le hφ_O hφ_levi ⟨ρ₀, hρ₀, hno⟩ hI
  by_cases hiso : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)), leviScalar φ q = 0 → q = 0
  · exact ⟨ρ, φ, hρ, hρ_le, hφ, hφ_le, hφ_O, hφ_levi, hiso⟩
  · have hZ0 : leviScalar φ 0 = 0 := by
      by_contra hne
      have hcont := (analyticOnNhd_leviScalar hφ 0 (mem_ball_self (half_pos hρ))).continuousAt
      exact hiso ((hcont.eventually_ne hne).mono fun q hq h0 ↦ absurd h0 hq)
    obtain ⟨s, F, hF, hgen⟩ := exists_fin_generators_vanishingIdealOn (leviScalar φ) univ
    have hF_van_ev : ∀ ℓ : Fin s,
        ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)), leviScalar φ q = 0 → F ℓ q = 0 := by
      intro ℓ
      have hmem : TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) ∈
          vanishingIdealOn (leviScalar φ) univ := by
        rw [← hgen]; exact Ideal.subset_span ⟨ℓ, rfl⟩
      exact ((mem_vanishingIdealOn_iff (hF ℓ)).mp hmem).mono fun q hq h0 ↦ hq h0 (mem_univ q)
    have hev_all : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)),
        ∀ ℓ : Fin s, AnalyticAt ℝ (F ℓ) q ∧ (leviScalar φ q = 0 → F ℓ q = 0) :=
      Filter.eventually_all.mpr fun ℓ ↦ (hF ℓ).eventually_analyticAt.and (hF_van_ev ℓ)
    obtain ⟨r_F, hr_F, hr_F_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
    set ρ' : ℝ := min ρ r_F
    have hρ' : 0 < ρ' := lt_min hρ hr_F
    have hρ'_le : ρ' ≤ ρ := min_le_left _ _
    have hφ' : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ') :=
      hφ.mono (ball_subset_ball hρ'_le)
    have hφ'_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ' / 2),
        0 ≤ leviScalar φ q := fun q hq ↦
      hφ_levi q (ball_subset_ball (by linarith) hq)
    have hF' : ∀ ℓ : Fin s,
        AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ') := fun ℓ q hq ↦
      (hr_F_prop q (ball_subset_ball (min_le_right _ _) hq) ℓ).1
    have hF_van : ∀ ℓ : Fin s, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ' / 2),
        leviScalar φ q = 0 → F ℓ q = 0 := fun ℓ q hq h0 ↦
      (hr_F_prop q (ball_subset_ball ((half_le_self hρ'.le).trans (min_le_right _ _)) hq) ℓ).2 h0
    have hQ_pos := exists_pos_quadFormF_dim0 hρ' hρ₀ hφ' hφ0 hno hF' hgen hiso
    obtain ⟨ρ₁, φ₁, hρ₁, hρ₁_le, hφ₁, hφ₁_le, hφ₁_O, hφ₁_levi, hφ₁_inv, hlt⟩ :=
      bumping_step_dim0 (L := L) hρ' hφ' hφ'_levi hF' hF_van hZ0 hQ_pos
    have hρ₁_le_ρ : ρ₁ ≤ ρ := by linarith
    have hρ₁_le_G : ρ₁ ≤ G.ρ := hρ₁_le_ρ.trans hρ_le
    have hφ₁0 : φ₁ (0, 0) = 0 :=
      eq_zero_of_sub_isBigO_pow (Nat.succ_pos (2 * L)) hφ0 hφ₁_O
    have hφ₁_le_G : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ₁, φ₁ q ≤ G.φ q :=
      fun q hq ↦ (hφ₁_le q hq).trans (hφ_le q (ball_subset_ball hρ₁_le_ρ hq))
    have hφ₁_O_G : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
        (fun q ↦ G.φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
      have hsplit : (fun q ↦ G.φ q - φ₁ q) = fun q ↦ (G.φ q - φ q) + (φ q - φ₁ q) :=
        funext fun q ↦ by ring
      rw [hsplit]
      exact hφ_O.add hφ₁_O
    have hno₁ : ∃ ρ₀' > 0, NoHoloCurveOn ρ₀' φ₁ :=
      ⟨min (ρ₁ / 2) ρ₀, lt_min (half_pos hρ₁) hρ₀, noHoloCurveOn_of_bump_dim0 hno hφ₁ hφ₁_inv⟩
    exact ih (vanishingIdealOn (leviScalar φ₁) univ) (by rw [← hI]; exact hlt)
      ρ₁ φ₁ hρ₁ hρ₁_le_G hφ₁ hφ₁0 hφ₁_le_G hφ₁_O_G hφ₁_levi hno₁ rfl

/-- Noetherian well-founded bumping induction in `ℂ³` (`m = 1`): starting from a real-analytic
pseudoconvex graph `φ ≤ G.φ` with `NoHoloCurveOn ρ₀ φ`, produces an outward bumped real-analytic
pseudoconvex graph `φ_f ≤ G.φ` agreeing with `G.φ` to order `2L + 1` whose Levi-degeneracy locus
`{leviDet φ_f = 0}` is isolated at `0`. -/
private lemma exists_isolated_leviDet_bump_dim1 {L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (G : GraphNormalForm 1 L Ω p)
    (I : Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 2)))) :
    ∀ (ρ : ℝ) (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ),
      0 < ρ → ρ ≤ G.ρ →
      AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ) →
      φ (0, 0) = 0 →
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ, φ q ≤ G.φ q) →
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
        (fun q ↦ G.φ q - φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) →
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
        ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re) →
      (∃ ρ₀ > 0, NoHoloCurveOn ρ₀ φ) →
      vanishingIdealOn (leviDet φ) univ = I →
      ∃ (ρ_f : ℝ) (φ_f : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ),
        0 < ρ_f ∧ ρ_f ≤ G.ρ ∧
        AnalyticOnNhd ℝ φ_f (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ_f) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ_f, φ_f q ≤ G.φ q) ∧
        Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
          (fun q ↦ G.φ q - φ_f q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ_f / 2),
          ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ_f q v' v').re) ∧
        (∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)), leviDet φ_f q = 0 → q = 0) := by
  have hwf : WellFounded ((· > ·) :
      Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 2))) →
      Ideal (TauCeti.analyticGerms ℝ (0 : ℝ × EuclideanSpace ℂ (Fin 2))) → Prop) :=
    isNoetherian_iff.mp (isNoetherianRing_analyticGerms_real (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
  induction I using hwf.induction with
  | h I ih =>
  intro ρ φ hρ hρ_le hφ hφ0 hφ_le hφ_O hφ_levi ⟨ρ₀, hρ₀, hno⟩ hI
  by_cases hiso : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)), leviDet φ q = 0 → q = 0
  · exact ⟨ρ, φ, hρ, hρ_le, hφ, hφ_le, hφ_O, hφ_levi, hiso⟩
  · have hZ0 : leviDet φ 0 = 0 := by
      by_contra hne
      have hcont := (analyticOnNhd_leviDet hφ 0 (mem_ball_self (half_pos hρ))).continuousAt
      exact hiso ((hcont.eventually_ne hne).mono fun q hq h0 ↦ absurd h0 hq)
    obtain ⟨s, F, hF, hgen⟩ := exists_fin_generators_vanishingIdealOn (leviDet φ) univ
    have hF_van_ev : ∀ ℓ : Fin s,
        ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)), leviDet φ q = 0 → F ℓ q = 0 := by
      intro ℓ
      have hmem : TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) ∈
          vanishingIdealOn (leviDet φ) univ := by
        rw [← hgen]; exact Ideal.subset_span ⟨ℓ, rfl⟩
      exact ((mem_vanishingIdealOn_iff (hF ℓ)).mp hmem).mono fun q hq h0 ↦ hq h0 (mem_univ q)
    have hev_all : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
        ∀ ℓ : Fin s, AnalyticAt ℝ (F ℓ) q ∧ (leviDet φ q = 0 → F ℓ q = 0) :=
      Filter.eventually_all.mpr fun ℓ ↦ (hF ℓ).eventually_analyticAt.and (hF_van_ev ℓ)
    obtain ⟨r_F, hr_F, hr_F_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
    set ρ' : ℝ := min ρ r_F
    have hρ' : 0 < ρ' := lt_min hρ hr_F
    have hρ'_le : ρ' ≤ ρ := min_le_left _ _
    have hφ' : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ') :=
      hφ.mono (ball_subset_ball hρ'_le)
    have hφ'_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ' / 2),
        ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re := fun q hq v' ↦
      hφ_levi q (ball_subset_ball (by linarith) hq) v'
    have hF' : ∀ ℓ : Fin s,
        AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ') := fun ℓ q hq ↦
      (hr_F_prop q (ball_subset_ball (min_le_right _ _) hq) ℓ).1
    have hF_van : ∀ ℓ : Fin s, ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ' / 2),
        leviDet φ q = 0 → F ℓ q = 0 := fun ℓ q hq h0 ↦
      (hr_F_prop q (ball_subset_ball ((half_le_self hρ'.le).trans (min_le_right _ _)) hq) ℓ).2 h0
    have hstep : ∃ (ρ₁ : ℝ) (φ₁ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ),
        0 < ρ₁ ∧ ρ₁ ≤ ρ' / 2 ∧
        AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁, φ₁ q ≤ φ q) ∧
        Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
          (fun q ↦ φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
          ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ₁ q v' v').re) ∧
        (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ₁ / 2),
          leviDet φ₁ q = 0 → leviDet φ q = 0 ∧ φ₁ q = φ q) ∧
        vanishingIdealOn (leviDet φ) univ < vanishingIdealOn (leviDet φ₁) univ := by
      by_cases hacc : (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ∈
          closure ({q | leviDet φ q = 0} ∩ ({q | 0 < leviTrace φ q} ∩ ({0}ᶜ)))
      · exact bumping_step_dim1_rank1 (L := L) hρ' hφ' hφ'_levi hF' hF_van hZ0
          (exists_pos_psiRank1_dim1 hρ' hρ₀ hφ' hφ0 hφ'_levi hno hF' hgen hacc)
      · exact bumping_step_dim1_rank0 (L := L) hρ' hφ' hφ'_levi hF' hF_van hZ0
          (exists_pos_detQuadFormF_dim1 hρ' hρ₀ hφ' hφ0 hφ'_levi hno hF' hgen hacc hiso)
    obtain ⟨ρ₁, φ₁, hρ₁, hρ₁_le, hφ₁, hφ₁_le, hφ₁_O, hφ₁_levi, hφ₁_inv, hlt⟩ := hstep
    have hρ₁_le_ρ : ρ₁ ≤ ρ := by linarith
    have hρ₁_le_G : ρ₁ ≤ G.ρ := hρ₁_le_ρ.trans hρ_le
    have hφ₁0 : φ₁ (0, 0) = 0 :=
      eq_zero_of_sub_isBigO_pow (Nat.succ_pos (2 * L)) hφ0 hφ₁_O
    have hφ₁_le_G : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ₁, φ₁ q ≤ G.φ q :=
      fun q hq ↦ (hφ₁_le q hq).trans (hφ_le q (ball_subset_ball hρ₁_le_ρ hq))
    have hφ₁_O_G : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
        (fun q ↦ G.φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
      have hsplit : (fun q ↦ G.φ q - φ₁ q) = fun q ↦ (G.φ q - φ q) + (φ q - φ₁ q) :=
        funext fun q ↦ by ring
      rw [hsplit]
      exact hφ_O.add hφ₁_O
    have hno₁ : ∃ ρ₀' > 0, NoHoloCurveOn ρ₀' φ₁ :=
      ⟨min (ρ₁ / 2) ρ₀, lt_min (half_pos hρ₁) hρ₀,
        noHoloCurveOn_of_bump_dim1 hno hφ₁ hφ₁_levi hφ₁_inv⟩
    exact ih (vanishingIdealOn (leviDet φ₁) univ) (by rw [← hI]; exact hlt)
      ρ₁ φ₁ hρ₁ hρ₁_le_G hφ₁ hφ₁0 hφ₁_le_G hφ₁_O_G hφ₁_levi hno₁ rfl

/-- Unbundled local Diederich–Fornæss model containment in `ℂ²` (`m = 0`), matching
`HasDFModelContainmentAt Ω p L` definitionally. -/
theorem diederichFornaess_modelContainment_dim0 {L : ℕ} (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin 2))} {p : EuclideanSpace ℂ (Fin 2)}
    (hpsc : IsPseudoconvex Ω) (han : HasRealAnalyticBoundary Ω)
    (hp : p ∈ frontier Ω) (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) :
    IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 2)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (R H_low : EuclideanSpace ℂ (Fin 1) → ℝ) (s : EuclideanSpace ℂ (Fin 2) → ℝ)
      (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧ AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧
      IsRealHomogeneous 1 (2 * k : ℝ) H_low ∧
      IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
      Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 2) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧
        (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  obtain ⟨G⟩ := exists_graphNormalForm (m := 0) (L := L) hpsc han hp htype
  obtain ⟨r, hr, hr_le, hred_nn⟩ :=
    re_redLevi_nonneg_of_hlevi G.hρ G.hφ_an G.hφ_zero G.hlevi
  have hρ_init : 0 < 2 * r := by linarith
  have hρ_init_le : 2 * r ≤ G.ρ := by linarith
  have hφ_init : AnalyticOnNhd ℝ G.φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (2 * r)) :=
    G.hφ_an.mono (ball_subset_ball hρ_init_le)
  have hlevi_init : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ((2 * r) / 2),
      0 ≤ leviScalar G.φ q := fun q hq ↦ by
    have hq_r : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) r := by
      rwa [show 2 * r / 2 = r by ring] at hq
    have hnn := hred_nn q hq_r e10
    rw [re_redLevi_dim0_eq hφ_init hq] at hnn
    simpa [e10_ofLp_zero] using hnn
  have hO_init : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
      (fun q ↦ G.φ q - G.φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
    simp only [sub_self]; exact Asymptotics.isBigO_zero _ _
  obtain ⟨ρ_f, φ_f, hρ_f, hρ_f_le, hφ_f, hφ_f_le, hφ_f_O, hφ_f_levi, hiso⟩ :=
    exists_isolated_leviScalar_bump_dim0 G (vanishingIdealOn (leviScalar G.φ) univ)
      (2 * r) G.φ hρ_init hρ_init_le hφ_init G.hφ_zero (fun _ _ ↦ le_rfl) hO_init hlevi_init
      (noHoloCurveOn_of_graphNormalForm_dim0 G) rfl
  obtain ⟨hbump, hmod⟩ :=
    bumping_final_dim0 hL G hp hρ_f hρ_f_le hφ_f hφ_f_le hφ_f_O hφ_f_levi hiso
  refine ⟨hbump, fun M₀ ↦ ?_⟩
  obtain ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, C_mod,
    hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
    _, _, _, _, hH_nz, hR_an, hR0, hH_hom, hH_psh, _, hRH_O,
    hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩ := hmod M₀
  exact ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol,
    (fun z' ↦ hermitianPart R_poly (tangEmbed 0 z')),
    (fun z' ↦ hermitianPart H_poly (tangEmbed 0 z')),
    s, k, M, C_mod,
    hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
    hR_an, hR0, hH_hom, hH_psh, hH_nz, hRH_O,
    hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩

/-- Unbundled local Diederich–Fornæss and bivariate mixed-polynomial model containment in `ℂ³`
(`m = 1`), matching `HasDFBivarPolyContainmentAt Ω p L` definitionally. -/
theorem diederichFornaess_modelContainment_dim1 {L : ℕ} (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (hpsc : IsPseudoconvex Ω) (han : HasRealAnalyticBoundary Ω)
    (hp : p ∈ frontier Ω) (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) :
    (IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
      ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
        (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
        (R H_low : EuclideanSpace ℂ (Fin 2) → ℝ) (s : EuclideanSpace ℂ (Fin 3) → ℝ)
        (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
        AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
        (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
        1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧ AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧
        IsRealHomogeneous 2 (2 * k : ℝ) H_low ∧
        IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
        Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
        AnalyticOnNhd ℝ s V ∧
        (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 3) in 𝓝 0,
          |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
        IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
        Ω_tilde ∩ V = {w | w ∈ V ∧
          (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) ∧
    ∀ M₀ : ℕ, ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ) (k M : ℕ) (C : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧ (∃ z', hermitianPart H_poly z' ≠ 0) ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 0) (fun zw ↦ hermitianPart R_poly zw - hermitianPart H_poly zw)
        (fun zw ↦ ‖zw‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 3) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re + hermitianPart R_poly (euclideanTail w) +
        C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  obtain ⟨G⟩ := exists_graphNormalForm (m := 1) (L := L) hpsc han hp htype
  obtain ⟨r, hr, hr_le, hred_nn⟩ :=
    re_redLevi_nonneg_of_hlevi G.hρ G.hφ_an G.hφ_zero G.hlevi
  have hρ_init : 0 < 2 * r := by linarith
  have hρ_init_le : 2 * r ≤ G.ρ := by linarith
  have hφ_init : AnalyticOnNhd ℝ G.φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (2 * r)) :=
    G.hφ_an.mono (ball_subset_ball hρ_init_le)
  have hlevi_init : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ((2 * r) / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi G.φ q v' v').re := fun q hq v' ↦
    hred_nn q (by rwa [show 2 * r / 2 = r by ring] at hq) v'
  have hO_init : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
      (fun q ↦ G.φ q - G.φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
    simp only [sub_self]; exact Asymptotics.isBigO_zero _ _
  obtain ⟨ρ_f, φ_f, hρ_f, hρ_f_le, hφ_f, hφ_f_le, hφ_f_O, hφ_f_levi, hiso⟩ :=
    exists_isolated_leviDet_bump_dim1 G (vanishingIdealOn (leviDet G.φ) univ)
      (2 * r) G.φ hρ_init hρ_init_le hφ_init G.hφ_zero (fun _ _ ↦ le_rfl) hO_init hlevi_init
      (noHoloCurveOn_of_graphNormalForm_dim1 G) rfl
  obtain ⟨hbump, hmod⟩ :=
    bumping_final_dim1 hL G hp hρ_f hρ_f_le hφ_f hφ_f_le hφ_f_O hφ_f_levi hiso
  refine ⟨⟨hbump, fun M₀ ↦ ?_⟩, fun M₀ ↦ ?_⟩
  · obtain ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, C_mod,
      hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
      _, _, _, _, hH_nz, hR_an, hR0, hH_hom, hH_psh, _, hRH_O,
      hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩ := hmod M₀
    exact ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol,
      hermitianPart R_poly, hermitianPart H_poly, s, k, M, C_mod,
      hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
      hR_an, hR0, hH_hom, hH_psh, hH_nz, hRH_O,
      hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩
  · obtain ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, C_mod,
      hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
      hR_pf, hH_pf, hH_deg, hH_ne, hH_nz, _, _, _, _, hH_psh_zw, hRH_O,
      hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩ := hmod M₀
    exact ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, C_mod,
      hU, hpU, hV, h0V, hΦ, hΨ, hΦp, hBij, hΨΦ, hΦΨ, hk1, hkL, hM, hC,
      hR_pf, hH_pf, hH_deg, hH_ne, hH_nz, hH_psh_zw, hRH_O,
      hs_an, hs_rem, hΩ_psc, h0_fr, hsub, hcut⟩

/-- Combined unbundled statement of `Complex.diederichFornaess_modelContainment`, matching the
canonical megatheorem signature definitionally. -/
theorem diederichFornaess_modelContainment_core :
    (∀ (m L : ℕ), m ≤ 1 → 1 ≤ L → ∀ (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) p,
        IsPseudoconvex Ω → HasRealAnalyticBoundary Ω → p ∈ frontier Ω →
        HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ)) →
        IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
          ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
            (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
            (R H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
            (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ) (k M : ℕ) (C : ℝ),
            IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
            AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
            (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
            1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧ AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧
            IsRealHomogeneous (m + 1) (2 * k : ℝ) H_low ∧
            IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
            Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
            AnalyticOnNhd ℝ s V ∧
            (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 2)) in 𝓝 0,
              |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
            IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
            Ω_tilde ∩ V = {w | w ∈ V ∧
              (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (Ω : Set (EuclideanSpace ℂ (Fin 3))) p,
        IsPseudoconvex Ω → HasRealAnalyticBoundary Ω → p ∈ frontier Ω →
        HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ)) →
        (IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
          ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
            (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
            (R H_low : EuclideanSpace ℂ (Fin 2) → ℝ) (s : EuclideanSpace ℂ (Fin 3) → ℝ)
            (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
            AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
            (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
            1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧ AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧
            IsRealHomogeneous 2 (2 * k : ℝ) H_low ∧
            IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
            Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
            AnalyticOnNhd ℝ s V ∧
            (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 3) in 𝓝 0,
              |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
            IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
            Ω_tilde ∩ V = {w | w ∈ V ∧
              (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) ∧
        ∀ M₀ : ℕ, ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
          (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
          (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ) (k M : ℕ) (C : ℝ),
          IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
          AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
          (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
          1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
          IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
          (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
          H_poly.support.Nonempty ∧ (∃ z', hermitianPart H_poly z' ≠ 0) ∧
          IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
          Asymptotics.IsBigO (𝓝 0) (fun zw ↦ hermitianPart R_poly zw - hermitianPart H_poly zw)
            (fun zw ↦ ‖zw‖ ^ (2 * k + 1)) ∧
          AnalyticOnNhd ℝ s V ∧
          (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 3) in 𝓝 0,
            |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
          IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
          Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re + hermitianPart R_poly (euclideanTail w) +
            C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) := by
  refine ⟨fun m L hm hL Ω p hpsc han hp htype ↦ ?_,
    fun L hL Ω p hpsc han hp htype ↦ diederichFornaess_modelContainment_dim1 hL hpsc han hp htype⟩
  interval_cases m
  · exact diederichFornaess_modelContainment_dim0 hL hpsc han hp htype
  · exact (diederichFornaess_modelContainment_dim1 hL hpsc han hp htype).1

end ModelContainmentSec

end Complex
