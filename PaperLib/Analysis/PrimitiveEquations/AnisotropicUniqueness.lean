module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicCompare

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Global Uniqueness of Periodic 3D $\varepsilon$-Anisotropic Strong Velocity Solutions

This module proves unconditional global uniqueness of the velocity field $(\mathbf{u}_h, u_3)$ for
periodic strong solutions of the $\varepsilon$-rescaled 3D anisotropic Navier–Stokes system under
purely vertical Coriolis rotation ($\alpha = \beta = 0$):
* `aniso_h2_le_of_Ioo_subset_U`: fixed-step Cao–Titi $u_3$-regularity extension across any open
  subinterval of the local-$H^2$-bounded set $U_{H^2}$.
* `aniso_strong_vel_eq_global`: Baire category argument on the closed complement
  $B_{H^2} = [0, T] \setminus U_{H^2}$ showing $B_{H^2} = \emptyset$, hence global spectral
  equality $a' = a^A$.
* `anisotropic_velocity_unique`: full physical-space a.e. uniqueness of $(\mathbf{u}_h, u_3)$ for
  any periodic strong solution of the $\varepsilon$-anisotropic velocity system.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section AnisoSpectralUniqueness

/-- Compactness covering lemma: if every point of `[p, q]` lies in a locally bounded subset of
`[0, T]`, then the function is uniformly bounded on `[p, q]`. -/
private lemma exists_bound_on_Icc_of_local_bound {T p q : ℝ} {E : ℝ → ℝ}
    (hpq_sub : Icc p q ⊆ Icc 0 T)
    (hloc : ∀ t ∈ Icc p q, ∃ r > 0, ∃ M : ℝ,
      ∀ s ∈ Icc 0 T ∩ Ioo (t - r) (t + r), E s ≤ M) :
    ∃ M : ℝ, ∀ t ∈ Icc p q, E t ≤ M := by
  have hcov : ∀ t ∈ Icc p q, ∃ U ∈ 𝓝 t, ∃ M : ℝ, ∀ s ∈ Icc 0 T ∩ U, E s ≤ M := fun t ht ↦ by
    obtain ⟨r, hr, M, hM⟩ := hloc t ht
    exact ⟨Ioo (t - r) (t + r), Ioo_mem_nhds (by linarith) (by linarith), M, hM⟩
  have hpick : ∀ t : ℝ, ∃ U : Set ℝ, ∃ M : ℝ,
      t ∈ Icc p q → U ∈ 𝓝 t ∧ ∀ s ∈ Icc 0 T ∩ U, E s ≤ M := fun t ↦ by
    by_cases ht : t ∈ Icc p q
    · obtain ⟨U, hU, M, hM⟩ := hcov t ht
      exact ⟨U, M, fun _ ↦ ⟨hU, hM⟩⟩
    · exact ⟨univ, 0, fun h ↦ absurd h ht⟩
  choose U M hUM using hpick
  obtain ⟨S, hS_sub, hS_cov⟩ :=
    isCompact_Icc.elim_nhds_subcover U (fun t ht ↦ (hUM t ht).1)
  refine ⟨∑ t ∈ S, max (M t) 0, fun s hs ↦ ?_⟩
  have hs_mem := hS_cov hs
  simp only [mem_iUnion] at hs_mem
  obtain ⟨t, htS, hsUt⟩ := hs_mem
  have hle1 : E s ≤ M t := (hUM t (hS_sub t htS)).2 s ⟨hpq_sub hs, hsUt⟩
  have hle2 : M t ≤ max (M t) 0 := le_max_left _ _
  have hle3 : max (M t) 0 ≤ ∑ t' ∈ S, max (M t') 0 :=
    Finset.single_le_sum (fun t' _ ↦ le_max_right _ _) htS
  exact hle1.trans (hle2.trans hle3)


/-- **Fixed-step Cao–Titi $u_3$ extension lemma**: at any anchor point `q₀ ∈ [0, T]`, there exists
a constant `K ≥ 0` (independent of `x`) such that for every `x ∈ [q₀, T]` with `(q₀, x)` contained
in the locally $H^2$-bounded set `U`, we have `E₂(a' x) ≤ K`. -/
theorem aniso_h2_le_of_Ioo_subset_U {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T q₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq₀ : q₀ ∈ Icc 0 T)
    {a' b' : ℝ → Fin 3 → Mode3 → ℂ}
    (ha'_herm : ∀ t ∈ Icc 0 T, ∀ i k, a' t i (-k) = starRingEnd ℂ (a' t i k))
    (ha'_even0 : ∀ t ∈ Icc 0 T, ∀ k, a' t 0 (modeVertReflect k) = a' t 0 k)
    (ha'_even1 : ∀ t ∈ Icc 0 T, ∀ k, a' t 1 (modeVertReflect k) = a' t 1 k)
    (ha'_odd2 : ∀ t ∈ Icc 0 T, ∀ k, a' t 2 (modeVertReflect k) = -a' t 2 k)
    (ha'_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a' t 2 k = 0)
    (ha'_h2 : ∀ t ∈ Icc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2)
    (ha'_l2_cont : ∀ t₀ ∈ Icc 0 T, ∀ i,
      Tendsto (fun t ↦ ∑' k : Mode3, ‖a' t i k - a' t₀ i k‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hb'_int : ∀ i k, IntegrableOn (fun τ ↦ b' τ i k) (Icc 0 T) volume)
    (ha'_eq : ∀ t ∈ Icc 0 T, ∀ i k, a' t i k = a' 0 i k + ∫ τ in Ioo 0 t, b' τ i k)
    (hb'_eq : ∀ᵐ τ ∂volume.restrict (Icc 0 T), ∀ i k,
      b' τ i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' τ) i k)
    (hu3_h3_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) (Icc 0 T) volume) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Icc q₀ T,
        (∀ p q : ℝ, q₀ < p → p ≤ q → q < x → ∃ M : ℝ, ∀ t ∈ Icc p q,
          (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2) ≤ M) →
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' x i k‖ ^ 2) ≤ K := by
  let E2 : ℝ → ℝ := fun t ↦
    ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2
  have hE2_nn : ∀ t, 0 ≤ E2 t := fun t ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  let u3H3 : ℝ → ℝ := fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2
  have hu3_nn : ∀ s, 0 ≤ u3H3 s := fun s ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
  let U3 : ℝ := ∫ s in Icc 0 T, u3H3 s
  have hU3_nn : 0 ≤ U3 := setIntegral_nonneg measurableSet_Icc fun s _ ↦ hu3_nn s
  obtain ⟨K, hK_nn, hK⟩ := anisoLocalSol_h2_bound_of_u3_h3_int (γ := γ) (Tmax := T)
    (M0 := E2 q₀) (U3 := U3) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 (hE2_nn q₀)
  let Mstar : ℝ := max (E2 q₀) K
  have hMstar_nn : 0 ≤ Mstar := le_trans hK_nn (le_max_right _ _)
  let δstar : ℝ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε Mstar
  have hδstar_pos : 0 < δstar := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hMstar_nn
  have hind : ∀ n : ℕ, ∀ x ∈ Icc q₀ T,
      x - q₀ ≤ (n : ℝ) * δstar →
      (∀ p q : ℝ, q₀ < p → p ≤ q → q < x → ∃ M : ℝ, ∀ t ∈ Icc p q, E2 t ≤ M) →
      ∃ w : ℝ → Fin 3 → Mode3 → ℂ,
        IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (x - q₀) (a' q₀) w ∧
        (∀ τ ∈ Icc 0 (x - q₀), w τ = a' (q₀ + τ)) ∧
        E2 x ≤ K := by
    intro n
    induction n with
    | zero =>
      intro x hx hlen _
      have hxq : x = q₀ := by
        simp only [Nat.cast_zero, zero_mul] at hlen
        linarith only [hx.1, hlen]
      rw [hxq]
      have hsol0 := isSpectralAnisoLocalSol_zero (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
        (L₁ := L₁) (L₂ := L₂) (h := h) (ε := ε)
        (ha'_herm q₀ hq₀) (ha'_even0 q₀ hq₀) (ha'_even1 q₀ hq₀) (ha'_odd2 q₀ hq₀)
        (ha'_div q₀ hq₀) (ha'_h2 q₀ hq₀)
      have hK0 := hK le_rfl (hq₀.1.trans hq₀.2) hsol0 le_rfl
        (by rw [Icc_self, Measure.restrict_singleton]; simp [hU3_nn])
        0 ⟨le_rfl, le_rfl⟩
      rw [sub_self]
      refine ⟨fun _ ↦ a' q₀, hsol0, fun τ hτ ↦ ?_, hK0⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      rw [hτ0, add_zero]
    | succ n ih =>
      intro x hx hlen hUx
      by_cases hle : x - q₀ ≤ (n : ℝ) * δstar
      · exact ih x hx hle hUx
      · have hgt : (n : ℝ) * δstar < x - q₀ := not_le.mp hle
        let y : ℝ := q₀ + (n : ℝ) * δstar
        have hy_q₀ : q₀ ≤ y := by dsimp only [y]; nlinarith [hδstar_pos]
        have hy_x : y < x := by dsimp only [y]; linarith
        have hy_T : y ≤ T := hy_x.le.trans hx.2
        have hy_mem : y ∈ Icc 0 T := ⟨hq₀.1.trans hy_q₀, hy_T⟩
        have hUy : ∀ p q : ℝ, q₀ < p → p ≤ q → q < y → ∃ M : ℝ, ∀ t ∈ Icc p q, E2 t ≤ M :=
          fun p q hp hpq hqy ↦ hUx p q hp hpq (hqy.trans hy_x)
        obtain ⟨w₁, hw₁, hw₁_eq, hE2y⟩ := ih y ⟨hy_q₀, hy_T⟩ (by dsimp only [y]; linarith) hUy
        have hE2y_star : E2 y ≤ Mstar := hE2y.trans (le_max_right _ _)
        obtain ⟨w₂_full, hw₂_full, _, _⟩ := exists_spectralAnisoLocalSol (γ := γ)
          hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hMstar_nn
          (ha'_herm y hy_mem) (ha'_even0 y hy_mem) (ha'_even1 y hy_mem) (ha'_odd2 y hy_mem)
          (ha'_div y hy_mem) (ha'_h2 y hy_mem) hE2y_star
        have hxy_le : x - y ≤ δstar := by
          dsimp only [y]; push_cast at hlen; linarith
        have hw₂ := hw₂_full.restrict_le hxy_le
        have hU_yx : ∀ p q : ℝ, y < p → p ≤ q → q < x → ∃ M : ℝ, ∀ t ∈ Icc p q, E2 t ≤ M :=
          fun p q hyp hpq hqx ↦ hUx p q (lt_of_le_of_lt hy_q₀ hyp) hpq hqx
        have heq_yx := aniso_strong_vel_l2_diff_eq_zero hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
          hy_mem.1 hy_x hx.2 ha'_herm ha'_div ha'_h2 ha'_l2_cont hb'_int ha'_eq hb'_eq hw₂ hU_yx
        have hw₁_end : w₁ (y - q₀) = a' y := by
          have h := hw₁_eq (y - q₀) ⟨sub_nonneg.mpr hy_q₀, le_rfl⟩
          rwa [add_sub_cancel] at h
        have hw₂' : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (x - y) (w₁ (y - q₀)) w₂_full := by
          rwa [hw₁_end]
        have happ := hw₁.append (sub_nonneg.mpr hy_q₀) (sub_nonneg.mpr hy_x.le) hw₂'
        have hsum_len : (y - q₀) + (x - y) = x - q₀ := by ring
        rw [hsum_len] at happ
        let w : ℝ → Fin 3 → Mode3 → ℂ := fun τ ↦ a' (q₀ + τ)
        have hw_sol : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (x - q₀) (a' q₀) w := by
          refine happ.congr (sub_nonneg.mpr hx.1) fun τ hτ ↦ ?_
          by_cases hτle : τ ≤ y - q₀
          · simp only [hτle, ↓reduceIte, w]
            exact (hw₁_eq τ ⟨hτ.1, hτle⟩).symm
          · simp only [hτle, ↓reduceIte, w]
            have hτgt : y - q₀ < τ := not_le.mp hτle
            have ht_mem : q₀ + τ ∈ Icc y x := ⟨by linarith, by linarith [hτ.2]⟩
            have h := heq_yx (q₀ + τ) ht_mem
            have hsub_eq : q₀ + τ - y = τ - (y - q₀) := by ring
            rwa [hsub_eq] at h
        have hu3_le : (∫ τ in Icc 0 (x - q₀),
            ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖w τ 2 k‖ ^ 2) ≤ U3 := by
          have hsh : (∫ τ in Icc 0 (x - q₀), u3H3 (q₀ + τ)) = ∫ s in Icc q₀ x, u3H3 s := by
            rw [integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.1),
              intervalIntegral.integral_comp_add_left u3H3 q₀, add_zero, add_sub_cancel,
              intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
          change (∫ τ in Icc 0 (x - q₀), u3H3 (q₀ + τ)) ≤ U3
          rw [hsh]
          exact setIntegral_mono_set hu3_h3_int (ae_of_all _ hu3_nn)
            (Icc_subset_Icc hq₀.1 hx.2).eventuallySubset
        have hKx := hK (sub_nonneg.mpr hx.1) (by linarith [hq₀.1, hx.2]) hw_sol le_rfl hu3_le
          (x - q₀) ⟨sub_nonneg.mpr hx.1, le_rfl⟩
        have hwx : w (x - q₀) = a' x := by dsimp only [w]; rw [add_sub_cancel]
        rw [hwx] at hKx
        exact ⟨w, hw_sol, fun _ _ ↦ rfl, hKx⟩
  refine ⟨K, hK_nn, fun x hx hUx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((x - q₀) / δstar)
  have hlen : x - q₀ ≤ (n : ℝ) * δstar := (div_le_iff₀ hδstar_pos).mp hn
  obtain ⟨_, _, _, hle⟩ := hind n x hx hlen hUx
  exact hle

/-- **Global spectral uniqueness via Baire category + Cao–Titi cascade**: any strong spectral
solution `(a', b')` on `[0, T]` with strong $\ell^2$ continuity, `a' 0 = aA 0`, and
`∫₀ᵀ ‖a'(s)₂‖_{H^3}^2 ds < ∞` agrees identically with the global spectral solution `aA` on
`[0, T]`. -/
theorem aniso_strong_vel_eq_global {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 ≤ T)
    {a₀ : Fin 3 → Mode3 → ℂ} {a' b' aA : ℝ → Fin 3 → Mode3 → ℂ}
    (haA : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ aA)
    (ha'_init : a' 0 = a₀)
    (ha'_herm : ∀ t ∈ Icc 0 T, ∀ i k, a' t i (-k) = starRingEnd ℂ (a' t i k))
    (ha'_even0 : ∀ t ∈ Icc 0 T, ∀ k, a' t 0 (modeVertReflect k) = a' t 0 k)
    (ha'_even1 : ∀ t ∈ Icc 0 T, ∀ k, a' t 1 (modeVertReflect k) = a' t 1 k)
    (ha'_odd2 : ∀ t ∈ Icc 0 T, ∀ k, a' t 2 (modeVertReflect k) = -a' t 2 k)
    (ha'_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a' t 2 k = 0)
    (ha'_h2 : ∀ t ∈ Icc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2)
    (ha'_l2_cont : ∀ t₀ ∈ Icc 0 T, ∀ i,
      Tendsto (fun t ↦ ∑' k : Mode3, ‖a' t i k - a' t₀ i k‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hb'_int : ∀ i k, IntegrableOn (fun τ ↦ b' τ i k) (Icc 0 T) volume)
    (ha'_eq : ∀ t ∈ Icc 0 T, ∀ i k, a' t i k = a' 0 i k + ∫ τ in Ioo 0 t, b' τ i k)
    (hb'_eq : ∀ᵐ τ ∂volume.restrict (Icc 0 T), ∀ i k,
      b' τ i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' τ) i k)
    (hu3_h3_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) (Icc 0 T) volume) :
    ∀ t ∈ Icc 0 T, a' t = aA t := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, ha'_init, haA.init]
  let E2 : ℝ → ℝ := fun t ↦
    ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2
  let V : Set ℝ := {t : ℝ | ∃ r > 0, ∃ M : ℝ, ∀ s ∈ Icc 0 T ∩ Ioo (t - r) (t + r), E2 s ≤ M}
  let B : Set ℝ := Icc 0 T \ V
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro t ⟨r, hr, M, hM⟩
    refine ⟨r, hr, fun t' ht' ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht'
    let r' : ℝ := min (t' - (t - r)) ((t + r) - t')
    have hr' : 0 < r' := lt_min (by linarith [ht'.2]) (by linarith [ht'.1])
    refine ⟨r', hr', M, fun s hs ↦ hM s ⟨hs.1, ?_, ?_⟩⟩
    · have := min_le_left (t' - (t - r)) ((t + r) - t')
      linarith [hs.2.1]
    · have := min_le_right (t' - (t - r)) ((t + r) - t')
      linarith [hs.2.2]
  have hB_closed : IsClosed B := isClosed_Icc.sdiff hV_open
  have hB_empty : B = ∅ := by
    by_contra hB_ne'
    have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_ne'
    let E2N : ℕ → ℝ → ℝ := fun N t ↦
      ∑ i : Fin 3, epsCompWeight ε i *
        ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2
    have hE2N_cont : ∀ N : ℕ, ContinuousOn (E2N N) (Icc 0 T) := fun N ↦
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul <|
        continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul <|
          ((continuousOn_of_eq_add_integral (hb'_int i k) fun τ hτ ↦ ha'_eq τ hτ i k).norm).pow 2
    have hE2_lsc : ∀ t ∈ Icc 0 T, ∀ M : ℝ, E2 t ≤ M ↔ ∀ N : ℕ, E2N N t ≤ M := fun t ht M ↦ by
      constructor
      · intro hM N
        refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((ha'_h2 t ht i).sum_le_tsum (modeBox N) fun k _ ↦
            mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
          (epsCompWeight_nonneg ε i)).trans hM
      · intro hN
        have htend : Tendsto (fun N ↦ E2N N t) atTop (𝓝 (E2 t)) :=
          tendsto_finsetSum _ fun i _ ↦
            (tendsto_sum_modeBox (ha'_h2 t ht i)).const_mul (epsCompWeight ε i)
        exact le_of_tendsto htend (Eventually.of_forall hN)
    let F : ℕ → Set B := fun n ↦ {x : B | E2 x.1 ≤ (n : ℝ)}
    have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
      have heq : F n = ⋂ N : ℕ, {x : B | E2N N x.1 ≤ (n : ℝ)} := by
        ext x
        simp only [F, mem_ofPred_eq, mem_iInter]
        exact hE2_lsc x.1 x.2.1 (n : ℝ)
      rw [heq]
      refine isClosed_iInter fun N ↦ isClosed_le ?_ continuous_const
      exact (hE2N_cont N).comp_continuous continuous_subtype_val fun x ↦ x.2.1
    have hF_union : (⋃ n : ℕ, F n) = univ := by
      ext x
      simp only [mem_iUnion, F, mem_ofPred_eq, mem_univ, iff_true]
      exact exists_nat_ge (E2 x.1)
    let hNonempty : Nonempty B := hB_ne.to_subtype
    let hBaire : BaireSpace B :=
      @BaireSpace.of_completelyPseudoMetrizable B _ hB_closed.isCompletelyPseudoMetrizableSpace
    obtain ⟨n₀, ⟨⟨t₀, ht₀_B⟩, ht₀_int⟩⟩ :=
      @nonempty_interior_of_iUnion_of_closed B ℕ _ hBaire hNonempty _ F hF_closed hF_union
    have hnhds : F n₀ ∈ 𝓝 (⟨t₀, ht₀_B⟩ : B) := mem_interior_iff_mem_nhds.mp ht₀_int
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let M : ℝ := (n₀ : ℝ)
    have hM_nn : 0 ≤ M := Nat.cast_nonneg n₀
    have hB_ball : ∀ t ∈ B, t ∈ Ioo (t₀ - ρ) (t₀ + ρ) → E2 t ≤ M := fun t htB htI ↦ by
      have hmem : (⟨t, htB⟩ : B) ∈ Metric.ball (⟨t₀, ht₀_B⟩ : B) ρ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [htI.2], by linarith [htI.1]⟩
      exact hball hmem
    let δ : ℝ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M
    have hδ_pos : 0 < δ := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM_nn
    let r₁ : ℝ := min ρ (δ / 2)
    have hr₁_pos : 0 < r₁ := lt_min hρ_pos (by linarith)
    have hr₁_le_ρ : r₁ ≤ ρ := min_le_left ρ (δ / 2)
    have hr₁_le_half : r₁ ≤ δ / 2 := min_le_right ρ (δ / 2)
    let r₀ : ℝ := r₁ / 2
    have hr₀_eq : r₀ = r₁ / 2 := rfl
    have hr₀_pos : 0 < r₀ := by linarith only [hr₀_eq, hr₁_pos]
    let q₀ : ℝ := max 0 (t₀ - r₀)
    have hq₀_mem : q₀ ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (by linarith [ht₀_B.1.2])⟩
    obtain ⟨K_q, _, hK_q⟩ := aniso_h2_le_of_Ioo_subset_U hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      hq₀_mem ha'_herm ha'_even0 ha'_even1 ha'_odd2 ha'_div ha'_h2 ha'_l2_cont hb'_int ha'_eq
      hb'_eq hu3_h3_int
    obtain ⟨B_A, hB_A⟩ := haA.h2_bdd
    let M_tot : ℝ := max (max M (2 * M + 1)) (max B_A K_q)
    have ht₀_V : t₀ ∈ V := by
      refine ⟨r₀, hr₀_pos, M_tot, fun x ⟨hx_T, hx_I⟩ ↦ ?_⟩
      by_cases hxB : x ∈ B
      · have hle_M : E2 x ≤ M := hB_ball x hxB
          ⟨by linarith only [hx_I.1, hr₀_eq, hr₁_pos, hr₁_le_ρ],
           by linarith only [hx_I.2, hr₀_eq, hr₁_pos, hr₁_le_ρ]⟩
        exact hle_M.trans ((le_max_left _ _).trans (le_max_left _ _))
      · rcases hx_T.1.eq_or_lt with rfl | hx_pos
        · have h0_eq : E2 0 = ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖aA 0 i k‖ ^ 2 := by
            dsimp only [E2]; rw [ha'_init, haA.init]
          rw [h0_eq]
          exact (hB_A 0 ⟨le_rfl, hT⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
        · by_cases hBx_ne : (B ∩ Iic x).Nonempty
          · let p : ℝ := sSup (B ∩ Iic x)
            have hBx_closed : IsClosed (B ∩ Iic x) := hB_closed.inter isClosed_Iic
            have hBx_bdd : BddAbove (B ∩ Iic x) := ⟨x, fun _ hy ↦ hy.2⟩
            have hp_mem : p ∈ B ∩ Iic x := hBx_closed.csSup_mem hBx_ne hBx_bdd
            have hpB : p ∈ B := hp_mem.1
            have hpx : p < x := lt_of_le_of_ne hp_mem.2 fun h ↦ hxB (h ▸ hpB)
            have hU_px : ∀ p' q' : ℝ, p < p' → p' ≤ q' → q' < x →
                ∃ M' : ℝ, ∀ t ∈ Icc p' q', E2 t ≤ M' := fun p' q' hp' hp'q' hq'x ↦ by
              refine exists_bound_on_Icc_of_local_bound
                (Icc_subset_Icc (hpB.1.1.trans hp'.le) (hq'x.le.trans hx_T.2)) fun t ht ↦ ?_
              have ht_not_B : t ∉ B := fun htB ↦ by
                have hle_p : t ≤ p := le_csSup hBx_bdd ⟨htB, ht.2.trans hq'x.le⟩
                linarith only [hp', ht.1, hle_p]
              have ht_T : t ∈ Icc 0 T := ⟨hpB.1.1.trans (hp'.le.trans ht.1),
                (ht.2.trans hq'x.le).trans hx_T.2⟩
              by_contra hnot
              exact ht_not_B ⟨ht_T, hnot⟩
            by_cases hp_near : t₀ - r₁ < p
            · have hp_ball : p ∈ Ioo (t₀ - ρ) (t₀ + ρ) :=
                ⟨by linarith only [hp_near, hr₁_le_ρ],
                 by linarith only [hpx, hx_I.2, hr₀_eq, hr₁_pos, hr₁_le_ρ]⟩
              have hE2p : E2 p ≤ M := hB_ball p hpB hp_ball
              obtain ⟨w, hw, hw_bdd, _⟩ := exists_spectralAnisoLocalSol (γ := γ)
                hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM_nn
                (ha'_herm p hpB.1) (ha'_even0 p hpB.1) (ha'_even1 p hpB.1) (ha'_odd2 p hpB.1)
                (ha'_div p hpB.1) (ha'_h2 p hpB.1) hE2p
              have hxp_le : x - p ≤ δ := by
                linarith only [hp_near, hx_I.2, hr₀_eq, hr₁_pos, hr₁_le_half]
              have hw' := hw.restrict_le hxp_le
              have heq := aniso_strong_vel_l2_diff_eq_zero hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
                hpB.1.1 hpx hx_T.2 ha'_herm ha'_div ha'_h2 ha'_l2_cont hb'_int ha'_eq hb'_eq
                hw' hU_px
              have hE2x : E2 x ≤ 2 * M + 1 := by
                have h1 := heq x ⟨hpx.le, le_rfl⟩
                dsimp only [E2]
                rw [h1]
                exact hw_bdd (x - p) ⟨sub_nonneg.mpr hpx.le, hxp_le⟩
              exact hE2x.trans ((le_max_right _ _).trans (le_max_left _ _))
            · have hp_far : p ≤ t₀ - r₁ := not_lt.mp hp_near
              have hq₀_eq : q₀ = t₀ - r₀ :=
                max_eq_right (by linarith only [hpB.1.1, hp_far, hr₀_eq, hr₁_pos])
              have hq₀_gt_p : p < q₀ := by linarith only [hp_far, hq₀_eq, hr₀_eq, hr₁_pos]
              have hq₀_le_x : q₀ ≤ x := by linarith only [hx_I.1, hq₀_eq]
              have hE2x : E2 x ≤ K_q := hK_q x ⟨hq₀_le_x, hx_T.2⟩
                fun p' q' hp' hp'q' hq'x ↦ hU_px p' q' (hq₀_gt_p.trans hp') hp'q' hq'x
              exact hE2x.trans ((le_max_right _ _).trans (le_max_right _ _))
          · have hBx_empty : B ∩ Iic x = ∅ := Set.not_nonempty_iff_eq_empty.mp hBx_ne
            have hU_0x : ∀ p' q' : ℝ, 0 < p' → p' ≤ q' → q' < x →
                ∃ M' : ℝ, ∀ t ∈ Icc p' q', E2 t ≤ M' := fun p' q' hp' hp'q' hq'x ↦ by
              refine exists_bound_on_Icc_of_local_bound
                (Icc_subset_Icc hp'.le (hq'x.le.trans hx_T.2)) fun t ht ↦ ?_
              have ht_not_B : t ∉ B := fun htB ↦ by
                have hmem : t ∈ B ∩ Iic x := ⟨htB, ht.2.trans hq'x.le⟩
                rw [hBx_empty] at hmem; exact hmem
              have ht_T : t ∈ Icc 0 T := ⟨hp'.le.trans ht.1, (ht.2.trans hq'x.le).trans hx_T.2⟩
              by_contra hnot
              exact ht_not_B ⟨ht_T, hnot⟩
            have haA_x : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (x - 0) (a' 0) aA := by
              rw [sub_zero, ha'_init]; exact haA.restrict_le hx_T.2
            have heq := aniso_strong_vel_l2_diff_eq_zero hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
              le_rfl hx_pos hx_T.2 ha'_herm ha'_div ha'_h2 ha'_l2_cont hb'_int ha'_eq hb'_eq
              haA_x hU_0x
            have hE2x : E2 x ≤ B_A := by
              have h1 := heq x ⟨hx_pos.le, le_rfl⟩
              rw [sub_zero] at h1
              dsimp only [E2]; rw [h1]
              exact hB_A x hx_T
            exact hE2x.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact ht₀_B.2 ht₀_V
  -- Since `B = ∅`, `Ioo 0 T ⊆ V`, so Comparison Lemma A on `[0, T]` yields `a' = aA`
  have hU_0T : ∀ p q : ℝ, 0 < p → p ≤ q → q < T → ∃ M : ℝ, ∀ t ∈ Icc p q, E2 t ≤ M :=
    fun p q hp hpq hqT ↦ exists_bound_on_Icc_of_local_bound
      (Icc_subset_Icc hp.le hqT.le) fun t ht ↦ by
        have ht_T : t ∈ Icc 0 T := ⟨hp.le.trans ht.1, ht.2.trans hqT.le⟩
        by_contra hnot
        have hmem : t ∈ B := ⟨ht_T, hnot⟩
        rw [hB_empty] at hmem; exact hmem
  have haA' : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (T - 0) (a' 0) aA := by
    rw [sub_zero, ha'_init]; exact haA
  have heq := aniso_strong_vel_l2_diff_eq_zero hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
    le_rfl hT_pos le_rfl ha'_herm ha'_div ha'_h2 ha'_l2_cont hb'_int ha'_eq hb'_eq haA' hU_0T
  intro t ht
  simpa only [sub_zero] using heq t ht

end AnisoSpectralUniqueness

section AnisoPhysicalUniqueness

/-- **Global physical-space velocity uniqueness** for periodic strong solutions of the
$\varepsilon$-rescaled 3D anisotropic Navier–Stokes system under purely vertical Coriolis
rotation ($\alpha = \beta = 0$): any physical velocity solution matching the initial data
`(uh₀, u3₀)` agrees a.e. with the constructed anisotropic velocity `(uhA, u3A)` at every `t ≥ 0`. -/
theorem anisotropic_velocity_unique {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {aA : ℝ → Fin 3 → Mode3 → ℂ}
    (haA : ∀ T, 0 ≤ T → IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T
      (peToAniso3 L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i))) aA)
    (huhA_fc : ∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = aA t i.castSucc k)
    (hu3A_fc : ∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = aA t 2 k)
    (huhA_mem : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uhA t))
    (hu3A_mem : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3A t))
    {uh' dtUh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3' dtU3' p' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h0_uh : uh' 0 = uh₀)
    (huh'_pe : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uh' t) ∧ IsEvenInZ (uh' t))
    (hu3'_pe : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3' t) ∧ IsOddInZ (u3' t))
    (hp'_pe : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (p' t) ∧ IsEvenInZ (p' t))
    (huh'_h3 : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uh' t))
    (hu3'_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3' t))
    (hu3'_h3_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (u3' t))
    (hu3'_grad_int : ∀ T, 0 ≤ T → IntegrableOn
      (fun t ↦ scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3' t)) (Icc 0 T))
    (hp'_h1_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (p' t))
    (hdtUh'_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicHorizHk L₁ L₂ h 1 (dtUh' t))
    (hdtU3'_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtU3' t))
    (hwt_uh : HasHorizWeakTimeDerivGlobal (periodicBox L₁ L₂ h) uh' dtUh')
    (hwt_u3 : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) u3' dtU3')
    (hbar' : ∀ t, 0 ≤ t → u3' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh' t))
    (hres' : ∀ᵐ t ∂volume.restrict (Ici 0),
      (fun x ↦ dtUh' t x 0 +
          weakConvect3D (periodicBox L₁ L₂ h) (uh' t) (u3' t) (fun y ↦ uh' t y 0) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh' t y 0) x -
          γ * uh' t x 1 + weakPartialDeriv (periodicBox L₁ L₂ h) 0 (p' t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
      (fun x ↦ dtUh' t x 1 +
          weakConvect3D (periodicBox L₁ L₂ h) (uh' t) (u3' t) (fun y ↦ uh' t y 1) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh' t y 1) x +
          γ * uh' t x 0 + weakPartialDeriv (periodicBox L₁ L₂ h) 1 (p' t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 ∧
      (fun x ↦ ε ^ 2 * (dtU3' t x +
          weakConvect3D (periodicBox L₁ L₂ h) (uh' t) (u3' t) (u3' t) x -
          weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (u3' t) x) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 2 (p' t) x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    ∀ t : ℝ, 0 ≤ t →
      uh' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhA t ∧
      u3' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3A t := by
  intro T hT
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hvol_pos := boxVolume_pos hL₁ hL₂ hh
  let a' : ℝ → Fin 3 → Mode3 → ℂ := fun t i ↦ match i with
    | 0 => perFourierCoeff L₁ L₂ h (fun x ↦ uh' t x 0)
    | 1 => perFourierCoeff L₁ L₂ h (fun x ↦ uh' t x 1)
    | 2 => perFourierCoeff L₁ L₂ h (u3' t)
  let b' : ℝ → Fin 3 → Mode3 → ℂ := fun t i ↦ match i with
    | 0 => perFourierCoeff L₁ L₂ h (fun x ↦ dtUh' t x 0)
    | 1 => perFourierCoeff L₁ L₂ h (fun x ↦ dtUh' t x 1)
    | 2 => perFourierCoeff L₁ L₂ h (dtU3' t)
  have hsubIcc : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
  have huh'_lp : ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
      MemLp (fun x ↦ uh' t x j) 2 (volume.restrict (periodicBox L₁ L₂ h)) := fun t ht j ↦
    (memDomainHk_zero_iff_memLp hΩ).mp (((huh'_h3 t ht.1).1 j).mono (by decide))
  have hu3'_lp : ∀ t ∈ Icc 0 T,
      MemLp (u3' t) 2 (volume.restrict (periodicBox L₁ L₂ h)) := fun t ht ↦
    (memDomainHk_zero_iff_memLp hΩ).mp ((hu3'_h2 t ht.1).1.mono (by decide))
  have hdtUh'_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j : Fin 2,
      MemLp (fun x ↦ dtUh' s x j) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtUh'_ae] with s hs j
    exact (memDomainHk_zero_iff_memLp hΩ).mp ((hs.1 j).mono (by decide))
  have hdtU3'_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtU3' s) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtU3'_ae] with s hs
    exact (memDomainHk_zero_iff_memLp hΩ).mp (hs.1.mono (by decide))
  have ha'_herm : ∀ t ∈ Icc 0 T, ∀ i k, a' t i (-k) = starRingEnd ℂ (a' t i k) := fun t _ i k ↦ by
    fin_cases i
    · exact perFourierCoeff_neg (fun x ↦ uh' t x 0) k
    · exact perFourierCoeff_neg (fun x ↦ uh' t x 1) k
    · exact perFourierCoeff_neg (u3' t) k
  have ha'_even0 : ∀ t ∈ Icc 0 T, ∀ k, a' t 0 (modeVertReflect k) = a' t 0 k := fun t ht k ↦
    perFourierCoeff_vertReflect_of_even
      (fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ((huh'_pe t ht.1).2 x)) k
  have ha'_even1 : ∀ t ∈ Icc 0 T, ∀ k, a' t 1 (modeVertReflect k) = a' t 1 k := fun t ht k ↦
    perFourierCoeff_vertReflect_of_even
      (fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ((huh'_pe t ht.1).2 x)) k
  have ha'_odd2 : ∀ t ∈ Icc 0 T, ∀ k, a' t 2 (modeVertReflect k) = -a' t 2 k := fun t ht k ↦
    perFourierCoeff_vertReflect_of_odd (hu3'_pe t ht.1).2 k
  have hbar_fc : ∀ t ∈ Icc 0 T,
      (∀ k : Mode3, k 2 = 0 → a' t 2 k = 0 ∧
        (modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k = 0) ∧
      (∀ k : Mode3, k 2 ≠ 0 → a' t 2 k =
        -((modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k) /
          (modeFreq L₁ L₂ h k 2 : ℂ)) := fun t ht ↦
    perFourierCoeff_baroclinic_eq hL₁ hL₂ hh
      ((huh'_h3 t ht.1).mono (by decide))
      (fun j ↦ (isBoxPeriodic_comp (huh'_pe t ht.1).1 j).isBoxPeriodicAE)
      ((hu3'_h2 t ht.1).mono (by decide))
      (hu3'_pe t ht.1).1.isBoxPeriodicAE (hu3'_pe t ht.1).2 (hbar' t ht.1)
  have ha'_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a' t 2 k = 0 := by
    intro t ht k
    by_cases hk2 : k 2 = 0
    · obtain ⟨hu3z, hdivh⟩ := (hbar_fc t ht).1 k hk2
      rw [hu3z, mul_zero, add_zero]; exact hdivh
    · have h2eq := (hbar_fc t ht).2 k hk2
      have hfreq_ne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
        rw [modeFreq_two]
        have hk2r : (k 2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk2
        have hne : Real.pi * (k 2 : ℝ) / h ≠ 0 :=
          div_ne_zero (mul_ne_zero Real.pi_ne_zero hk2r) hh.ne'
        exact Complex.ofReal_ne_zero.mpr hne
      rw [h2eq, mul_div_cancel₀ _ hfreq_ne]; ring
  have ha'_init : a' 0 =
      peToAniso3 L₁ L₂ h (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i)) := by
    ext i k
    fin_cases i
    · change perFourierCoeff L₁ L₂ h (fun x ↦ uh' 0 x 0) k =
        perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x 0) k
      rw [h0_uh]
    · change perFourierCoeff L₁ L₂ h (fun x ↦ uh' 0 x 1) k =
        perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x 1) k
      rw [h0_uh]
    · change a' 0 2 k = baroclinicCoeff L₁ L₂ h
        (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₀ x i)) k
      have hbar0 := hbar_fc 0 ⟨le_rfl, hT⟩
      rw [baroclinicCoeff_def]
      by_cases hk2 : k 2 = 0
      · simp only [hk2, ↓reduceIte]
        exact (hbar0.1 k hk2).1
      · simp only [hk2, ↓reduceIte]
        rw [hbar0.2 k hk2]
        dsimp only [a']; rw [h0_uh]
  have ha'_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2 := fun t ht i ↦ by
    fin_cases i
    · exact summable_modeWeight_perFourierCoeff hL₁ hL₂ hh
        ⟨((huh'_h3 t ht.1).1 0).mono (by decide), ((huh'_h3 t ht.1).2 0).mono (by decide)⟩
        (isBoxPeriodic_comp (huh'_pe t ht.1).1 0).isBoxPeriodicAE
    · exact summable_modeWeight_perFourierCoeff hL₁ hL₂ hh
        ⟨((huh'_h3 t ht.1).1 1).mono (by decide), ((huh'_h3 t ht.1).2 1).mono (by decide)⟩
        (isBoxPeriodic_comp (huh'_pe t ht.1).1 1).isBoxPeriodicAE
    · exact summable_modeWeight_perFourierCoeff hL₁ hL₂ hh
        (hu3'_h2 t ht.1) (hu3'_pe t ht.1).1.isBoxPeriodicAE
  have hwt_uh_on : HasHorizWeakTimeDerivOn (periodicBox L₁ L₂ h) T uh' dtUh' :=
    fun t ht ↦ hwt_uh t ht.1
  have hwt_u3_on : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T u3' dtU3' :=
    fun t ht ↦ hwt_u3 t ht.1
  have hb'_eq_int : ∀ i : Fin 3, ∀ k : Mode3,
      IntegrableOn (fun s ↦ b' s i k) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, a' t i k = a' 0 i k + ∫ s in Ioo 0 t, b' s i k := fun i k ↦ by
    fin_cases i
    · exact perFourierCoeff_sub_eq_integral_of_hasHorizWeakTimeDerivOn hT hwt_uh_on
        huh'_lp hdtUh'_lp 0 k
    · exact perFourierCoeff_sub_eq_integral_of_hasHorizWeakTimeDerivOn hT hwt_uh_on
        huh'_lp hdtUh'_lp 1 k
    · exact perFourierCoeff_sub_eq_integral_of_hasScalarWeakTimeDerivOn hT hwt_u3_on
        hu3'_lp hdtU3'_lp k
  have hb'_int : ∀ i k, IntegrableOn (fun s ↦ b' s i k) (Icc 0 T) volume :=
    fun i k ↦ (hb'_eq_int i k).1
  have ha'_eq : ∀ t ∈ Icc 0 T, ∀ i k, a' t i k = a' 0 i k + ∫ s in Ioo 0 t, b' s i k :=
    fun t ht i k ↦ (hb'_eq_int i k).2 t ht
  have ha'_l2_cont : ∀ t₀ ∈ Icc 0 T, ∀ i : Fin 3,
      Tendsto (fun t ↦ ∑' k : Mode3, ‖a' t i k - a' t₀ i k‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ i ↦ by
      fin_cases i
      · exact tendsto_tsum_sq_perFourierCoeff_sub_of_hasScalarWeakTimeDerivOn hL₁ hL₂ hh hT
          (hasScalarWeakTimeDerivOn_of_hasHorizWeakTimeDerivGlobal hwt_uh 0)
          (fun t ht ↦ huh'_lp t ht 0) (hdtUh'_lp.mono fun _ hs ↦ hs 0) ht₀
      · exact tendsto_tsum_sq_perFourierCoeff_sub_of_hasScalarWeakTimeDerivOn hL₁ hL₂ hh hT
          (hasScalarWeakTimeDerivOn_of_hasHorizWeakTimeDerivGlobal hwt_uh 1)
          (fun t ht ↦ huh'_lp t ht 1) (hdtUh'_lp.mono fun _ hs ↦ hs 1) ht₀
      · exact tendsto_tsum_sq_perFourierCoeff_sub_of_hasScalarWeakTimeDerivOn hL₁ hL₂ hh hT
          hwt_u3_on hu3'_lp hdtU3'_lp ht₀
  -- 3D divergence-free of `b' s` a.e. via Lebesgue differentiation on `Icc 0 T`
  have hdiv_b_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ k : Mode3,
      (modeFreq L₁ L₂ h k 0 : ℂ) * b' s 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * b' s 1 k +
        (modeFreq L₁ L₂ h k 2 : ℂ) * b' s 2 k = 0 := by
    rw [ae_all_iff]
    intro k
    let f : ℝ → ℂ := fun s ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * b' s 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * b' s 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * b' s 2 k
    have hf_int : IntegrableOn f (Icc 0 T) volume :=
      (((hb'_int 0 k).const_mul _).add ((hb'_int 1 k).const_mul _)).add
        ((hb'_int 2 k).const_mul _)
    refine ae_eq_zero_of_setIntegral_Icc_eq_zero hT hf_int fun t ht ↦ ?_
    have hsub_t : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    rw [integral_Icc_eq_integral_Ioo]
    have h0 : IntegrableOn (fun s ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * b' s 0 k) (Ioo 0 t) volume :=
      IntegrableOn.mono_set ((hb'_int 0 k).const_mul _) hsub_t
    have h1 : IntegrableOn (fun s ↦ (modeFreq L₁ L₂ h k 1 : ℂ) * b' s 1 k) (Ioo 0 t) volume :=
      IntegrableOn.mono_set ((hb'_int 1 k).const_mul _) hsub_t
    have h2 : IntegrableOn (fun s ↦ (modeFreq L₁ L₂ h k 2 : ℂ) * b' s 2 k) (Ioo 0 t) volume :=
      IntegrableOn.mono_set ((hb'_int 2 k).const_mul _) hsub_t
    have h01 : IntegrableOn (fun s ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * b' s 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * b' s 1 k) (Ioo 0 t) volume := h0.add h1
    change ∫ s in Ioo 0 t, ((modeFreq L₁ L₂ h k 0 : ℂ) * b' s 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * b' s 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * b' s 2 k) = 0
    rw [integral_add h01 h2, integral_add h0 h1,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have he0 : (∫ s in Ioo 0 t, b' s 0 k) = a' t 0 k - a' 0 0 k := by
      have := ha'_eq t ht 0 k; linear_combination -this
    have he1 : (∫ s in Ioo 0 t, b' s 1 k) = a' t 1 k - a' 0 1 k := by
      have := ha'_eq t ht 1 k; linear_combination -this
    have he2 : (∫ s in Ioo 0 t, b' s 2 k) = a' t 2 k - a' 0 2 k := by
      have := ha'_eq t ht 2 k; linear_combination -this
    rw [he0, he1, he2]
    have hdt := ha'_div t ht k
    have hd0 := ha'_div 0 ⟨le_rfl, hT⟩ k
    linear_combination hdt - hd0
  -- Identify `b' s = anisoModalRHS (a' s)` a.e. using `anisoModalRHS_eq_of_residuals_ae_zero`
  have hb'_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i k,
      b' s i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' s) i k := by
    have hres_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hres'
    have hdtUh_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtUh'_ae
    have hdtU3_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtU3'_ae
    have hp_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hp'_h1_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hdiv_b_ae, hres_T, hdtUh_T, hdtU3_T, hp_T]
      with s hs hdiv_s hres_s hdtUh_s hdtU3_s hp_s
    exact anisoModalRHS_eq_of_residuals_ae_zero hL₁ hL₂ hh hε0
      ((huh'_h3 s hs.1).mono (by decide)) (huh'_pe s hs.1).1
      (hu3'_h2 s hs.1) (hu3'_pe s hs.1).1
      hdtUh_s hdtU3_s hp_s (hp'_pe s hs.1).1
      (fun j k ↦ by fin_cases j <;> rfl) (fun _ ↦ rfl)
      (fun j k ↦ by fin_cases j <;> rfl) (fun _ ↦ rfl)
      hdiv_s hres_s.1 hres_s.2.1 hres_s.2.2
  -- Extract `IntegrableOn (‖a' s 2‖_{H^3}^2)` from `scalarGradHkNormSq 2 (ε • u3' s)` + z-oddness
  have hu3_h3_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) (Icc 0 T) volume := by
    let C_poinc : ℝ := (1 + (h / Real.pi) ^ 2) * (6 : ℝ) ^ 2 / (boxVolume L₁ L₂ h * ε ^ 2)
    have hC_nn : 0 ≤ C_poinc := by positivity
    have hdom_int : IntegrableOn
        (fun s ↦ C_poinc * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3' s))
        (Icc 0 T) volume := (hu3'_grad_int T hT).const_mul C_poinc
    have hu3_h3_ae := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hu3'_h3_ae
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        (Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) ≤
          C_poinc * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3' s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu3_h3_ae] with s hs hu3_3
      have hss : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2 :=
        summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu3_3 (hu3'_pe s hs.1).1.isBoxPeriodicAE
      refine ⟨hss, ?_⟩
      have heps_per : IsBoxPeriodicAE L₁ L₂ h (ε • u3' s) := by
        have hper := (hu3'_pe s hs.1).1
        have hper' : IsBoxPeriodic L₁ L₂ h (ε • u3' s) :=
          ⟨fun x ↦ by simp [hper.1 x], fun x ↦ by simp [hper.2.1 x],
            fun x ↦ by simp [hper.2.2 x]⟩
        exact hper'.isBoxPeriodicAE
      have hbd := (scalarGradHkNormSq_fourier_bounds hL₁ hL₂ hh (s := 2) (hu3_3.smul ε) heps_per).2
      have hfc_smul : ∀ k : Mode3,
          ‖perFourierCoeff L₁ L₂ h (ε • u3' s) k‖ ^ 2 = ε ^ 2 * ‖a' s 2 k‖ ^ 2 := fun k ↦ by
        rw [perFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_pow]
      have hpoinc_k : ∀ k : Mode3,
          modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2 ≤
            (1 + (h / Real.pi) ^ 2) *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2) := fun k ↦ by
        by_cases hk2 : k 2 = 0
        · have hz := (hbar_fc s hs).1 k hk2
          rw [hz.1, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero]
        · have hk2_ge : (1 : ℝ) ≤ |(k 2 : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |k 2| := Int.one_le_abs hk2
            exact_mod_cast h1
          have hfreq_ge : (Real.pi / h) ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
            have h1 : modeFreq L₁ L₂ h k 2 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
              rw [modeFreqSq_def]
              exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 2)
            have h2 : (Real.pi / h) ^ 2 ≤ modeFreq L₁ L₂ h k 2 ^ 2 := by
              rw [modeFreq_two]
              have h3 : Real.pi / h ≤ |Real.pi * (k 2 : ℝ) / h| := by
                rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]
                have := mul_le_mul_of_nonneg_left hk2_ge Real.pi_pos.le
                have := div_le_div_of_nonneg_right this hh.le
                simpa only [mul_one] using this
              simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h3 2
            exact h2.trans h1
          have h1_le : 1 ≤ (h / Real.pi) ^ 2 * modeFreqSq L₁ L₂ h k := by
            have hm := mul_le_mul_of_nonneg_left hfreq_ge (sq_nonneg (h / Real.pi))
            have hcancel : (h / Real.pi) ^ 2 * (Real.pi / h) ^ 2 = 1 := by
              field_simp [hh.ne', Real.pi_ne_zero]
            linarith only [hm, hcancel]
          have hmw : modeWeight L₁ L₂ h 3 k ≤
              (1 + (h / Real.pi) ^ 2) * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k) := by
            have hw3 : modeWeight L₁ L₂ h 3 k =
                (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h 2 k := by
              rw [modeWeight_def, modeWeight_def, pow_succ]; ring
            rw [hw3]
            have hfac : 1 + modeFreqSq L₁ L₂ h k ≤
                (1 + (h / Real.pi) ^ 2) * modeFreqSq L₁ L₂ h k := by linarith only [h1_le]
            have hm := mul_le_mul_of_nonneg_right hfac
              (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
            linarith only [hm]
          have hm := mul_le_mul_of_nonneg_right hmw (sq_nonneg ‖a' s 2 k‖)
          linarith only [hm]
      have hgrad_sum : Summable fun k : Mode3 ↦
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2 := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
            (sq_nonneg _)) (fun k ↦ ?_) hss
        have hmw : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k ≤ modeWeight L₁ L₂ h 3 k := by
          have hw3 : modeWeight L₁ L₂ h 3 k =
              (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h 2 k := by
            rw [modeWeight_def, modeWeight_def, pow_succ]; ring
          rw [hw3]
          nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]
        exact mul_le_mul_of_nonneg_right hmw (sq_nonneg _)
      have htsum_poinc : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2) ≤
          (1 + (h / Real.pi) ^ 2) *
            ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact hss.tsum_le_tsum hpoinc_k (hgrad_sum.mul_left _)
      have htsum_bd : boxVolume L₁ L₂ h * ε ^ 2 *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2) ≤
          (6 : ℝ) ^ 2 * scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3' s) := by
        have hrew : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
              ‖perFourierCoeff L₁ L₂ h (ε • u3' s) k‖ ^ 2) =
            ε ^ 2 * ∑' k : Mode3,
              modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [hfc_smul k]; ring
        rw [hrew] at hbd
        linarith only [hbd]
      have hden_pos : 0 < boxVolume L₁ L₂ h * ε ^ 2 := mul_pos hvol_pos (sq_pos_of_pos hε0)
      have htsum_grad : (∑' k : Mode3,
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖a' s 2 k‖ ^ 2) ≤
          (6 : ℝ) ^ 2 / (boxVolume L₁ L₂ h * ε ^ 2) *
            scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 (ε • u3' s) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith only [htsum_bd]
      refine htsum_poinc.trans ((mul_le_mul_of_nonneg_left htsum_grad (by positivity)).trans_eq ?_)
      dsimp only [C_poinc]; ring
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a' s 2 k‖ ^ 2)
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_tsum_of_modeBox (fun k ↦ ?_) (hpt_ae.mono fun _ h ↦ h.1)
      have hcont : ContinuousOn (fun s ↦ a' s 2 k) (Icc 0 T) :=
        continuousOn_of_eq_add_integral (hb'_int 2 k) fun s hs ↦ ha'_eq s hs 2 k
      exact ((hcont.norm.pow 2).const_mul (modeWeight L₁ L₂ h 3 k)).aestronglyMeasurable
        measurableSet_Icc
    refine Integrable.mono' hdom_int hmeas ?_
    filter_upwards [hpt_ae] with s hs
    rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))]
    exact hs.2
  have hspec_eq := aniso_strong_vel_eq_global hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hT
    (haA T hT) ha'_init ha'_herm ha'_even0 ha'_even1 ha'_odd2 ha'_div ha'_h2 ha'_l2_cont
    hb'_int ha'_eq hb'_eq hu3_h3_int T ⟨hT, le_rfl⟩
  have hcomp_eq : ∀ j : Fin 2,
      (fun x ↦ uh' T x j) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] (fun x ↦ uhA T x j) := by
    intro j
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
      (huh'_lp T ⟨hT, le_rfl⟩ j)
      ((memDomainHk_zero_iff_memLp hΩ).mp (((huhA_mem T hT).1 j).mono (by decide))) fun k ↦ ?_
    rw [huhA_fc T hT j k]
    have hjk := congrFun (congrFun hspec_eq j.castSucc) k
    fin_cases j <;> exact hjk
  refine ⟨?_, ?_⟩
  · filter_upwards [hcomp_eq 0, hcomp_eq 1] with x hx0 hx1
    ext j; fin_cases j
    · exact hx0
    · exact hx1
  · refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
      (hu3'_lp T ⟨hT, le_rfl⟩)
      ((memDomainHk_zero_iff_memLp hΩ).mp ((hu3A_mem T hT).1.mono (by decide))) fun k ↦ ?_
    rw [hu3A_fc T hT k]
    exact congrFun (congrFun hspec_eq 2) k

end AnisoPhysicalUniqueness

end TauCeti.PDE

end
