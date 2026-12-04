module

public import PaperLib.Analysis.PDE.BiharmonicSchrodingerEvolution

import Mathlib.Order.Zorn
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Maximal Solutions and Exponent Regime for Energy-Critical IBNLS

This module establishes maximal-lifespan theory, base/sharpness witnesses, and
nonlinearity-regularity exponent characterizations for the focusing energy-critical inhomogeneous
biharmonic nonlinear Schrödinger equation (IBNLS) on `ℝ^N` (`N ≥ 5`, `0 < b < min 4 (N / 2)`),
entirely under standard Lean axioms:

1. **Maximal Extension & Base/Sharpness Theory (standard Lean axioms)**:
   * `IsMaximalEnergyCritIBNLSSolution`: maximal forward energy-critical `H^2` solution predicate
     on `[0, Tmax)` forbidding strict `H^2` continuations beyond `Tmax`.
   * `exists_maximal_of_local_energyCritIBNLSSolution`: Zorn's-lemma maximal forward continuation
     from any local energy-critical `H^2` solution under standard Lean axioms.
   * `isEnergyCritIBNLSSolution_zero`, `isMaximalEnergyCritIBNLSSolution_zero`, and
     `not_isMaximalEnergyCritIBNLSSolution_zero_lt_top`: unconditional global maximal `u ≡ 0`
     solution at `u₀ = 0`, together with sharpness showing no finite `T < ⊤` is maximal for `0`.
   * `exists_radial_negative_energy_h2`: unconditional rescaled complex Gaussian witness in
     `H^{2}(ℝ^N, ℂ)` with radial symmetry and strictly negative `biharmonicEnergy`.
2. **Energy-Critical `H^2` Nonlinearity-Regularity Regime**:
   * `one_le_energyCritExponent_iff` and `le_eleven_of_pos_le_half_twelve_sub`: algebraic
     characterizations of the `H^2` nonlinearity-regularity condition
     `α = (8 - 2b)/(N - 4) ≥ 1 ↔ b ≤ (12 - N)/2`, which implies `5 ≤ N ≤ 11` whenever `0 < b`.

## Main declarations

* `PaperLib.BiharmonicSchrodinger.IsMaximalEnergyCritIBNLSSolution`,
  `PaperLib.BiharmonicSchrodinger.isMaximalEnergyCritIBNLSSolution_def`
* `PaperLib.BiharmonicSchrodinger.IsMaximalEnergyCritIBNLSSolution.toIsEnergyCritIBNLSSolution`,
  `PaperLib.BiharmonicSchrodinger.IsMaximalEnergyCritIBNLSSolution.not_extend`,
  `PaperLib.BiharmonicSchrodinger.isMaximalEnergyCritIBNLSSolution_of_top`
* `PaperLib.BiharmonicSchrodinger.exists_maximal_of_local_energyCritIBNLSSolution`
* `PaperLib.BiharmonicSchrodinger.isEnergyCritIBNLSSolution_zero`,
  `PaperLib.BiharmonicSchrodinger.isMaximalEnergyCritIBNLSSolution_zero`,
  `PaperLib.BiharmonicSchrodinger.not_isMaximalEnergyCritIBNLSSolution_zero_lt_top`
* `PaperLib.BiharmonicSchrodinger.exists_radial_negative_energy_h2`
* `PaperLib.BiharmonicSchrodinger.one_le_energyCritExponent_iff`,
  `PaperLib.BiharmonicSchrodinger.le_eleven_of_pos_le_half_twelve_sub`
-/

public section

noncomputable section

open BiharmonicSchrodinger Filter Function InnerProductSpace MeasureTheory Metric Module
  PaperLib.Analysis.PDE PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

namespace PaperLib.BiharmonicSchrodinger

section UnmarkedMaximalAndWitnesses

/-- Predicate characterizing a maximal forward energy-critical `H^2` solution `u` on `[0, Tmax)`:
`u` is an energy-critical `H^2` solution on `[0, Tmax)` that admits no energy-critical `H^2`
extension to `[0, T')` for any `T' > Tmax`. -/
def IsMaximalEnergyCritIBNLSSolution (N : ℕ) (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (Tmax : ENNReal)
    (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : Prop :=
  IsEnergyCritIBNLSSolution N hN b u₀ Tmax u ∧
    ∀ (T' : ENNReal) (v : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)),
      Tmax < T' →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → v t = u t) →
      ¬ IsEnergyCritIBNLSSolution N hN b u₀ T' v

/-- Definitional unfolding of `PaperLib.BiharmonicSchrodinger.IsMaximalEnergyCritIBNLSSolution`. -/
theorem isMaximalEnergyCritIBNLSSolution_def (N : ℕ) (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (Tmax : ENNReal)
    (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    IsMaximalEnergyCritIBNLSSolution N hN b u₀ Tmax u ↔
      IsEnergyCritIBNLSSolution N hN b u₀ Tmax u ∧
        ∀ (T' : ENNReal) (v : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)),
          Tmax < T' →
          (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → v t = u t) →
          ¬ IsEnergyCritIBNLSSolution N hN b u₀ T' v := by
  rw [IsMaximalEnergyCritIBNLSSolution]

/-- A maximal energy-critical `H^2` solution is an energy-critical `H^2` solution. -/
theorem IsMaximalEnergyCritIBNLSSolution.toIsEnergyCritIBNLSSolution {N : ℕ} {hN : 5 ≤ N}
    {b : ℝ} {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsMaximalEnergyCritIBNLSSolution N hN b u₀ Tmax u) :
    IsEnergyCritIBNLSSolution N hN b u₀ Tmax u :=
  ((isMaximalEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).1

/-- Non-extendability past `Tmax` for a maximal energy-critical `H^2` solution. -/
theorem IsMaximalEnergyCritIBNLSSolution.not_extend {N : ℕ} {hN : 5 ≤ N}
    {b : ℝ} {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax T' : ENNReal}
    {u v : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsMaximalEnergyCritIBNLSSolution N hN b u₀ Tmax u) (hT : Tmax < T')
    (heq : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → v t = u t) :
    ¬ IsEnergyCritIBNLSSolution N hN b u₀ T' v :=
  ((isMaximalEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2 T' v hT heq

/-- Every global (`Tmax = ⊤`) energy-critical `H^2` solution is automatically maximal. -/
theorem isMaximalEnergyCritIBNLSSolution_of_top {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ ⊤ u) :
    IsMaximalEnergyCritIBNLSSolution N hN b u₀ ⊤ u := by
  rw [isMaximalEnergyCritIBNLSSolution_def]
  exact ⟨hu, fun _ _ hlt _ ↦ absurd hlt (not_lt_of_ge le_top)⟩

private lemma isEnergyCritIBNLSSolution_congr {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u v : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    (heq : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → v t = u t) :
    IsEnergyCritIBNLSSolution N hN b u₀ Tmax v := by
  rw [isEnergyCritIBNLSSolution_def]
  refine ⟨hu.pos_tmax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq 0 le_rfl (by simpa using hu.pos_tmax), hu.init]
  · refine hu.continuousOn.congr fun t ht ↦ heq t ht.1 ht.2
  · intro t ht0 htT
    rw [heq t ht0 htT]
    exact hu.mass_const ht0 htT
  · intro t ht0 htT
    rw [heq t ht0 htT]
    exact hu.energy_const _ ht0 htT
  · intro hrad t ht0 htT
    rw [heq t ht0 htT]
    exact hu.radial_const hrad ht0 htT
  · intro T hT0 hTT
    obtain ⟨ε, δ, U, hε0, hδ0, hε_lim, hδ_lim, hU, happrox⟩ := hu.exists_smoothReg_approx hT0 hTT
    refine ⟨ε, δ, U, hε0, hδ0, hε_lim, hδ_lim, hU, fun η hη ↦ ?_⟩
    obtain ⟨K, hK⟩ := happrox η hη
    refine ⟨K, fun k hk t ht hUk ↦ ?_⟩
    rw [heq t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hTT)]
    exact hK k hk t ht hUk

private structure CanonicalSol (N : ℕ) (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) where
  T : ENNReal
  u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)
  sol : IsEnergyCritIBNLSSolution N hN b u₀ T u
  zero_out : ∀ t : ℝ, ¬ (0 ≤ t ∧ ENNReal.ofReal t < T) → u t = 0

private lemma CanonicalSol.ext_iff {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (s₁ s₂ : CanonicalSol N hN b u₀) :
    s₁ = s₂ ↔ s₁.T = s₂.T ∧ s₁.u = s₂.u := by
  cases s₁; cases s₂; simp

private def canonicalizeSol {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {T : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ T u) :
    CanonicalSol N hN b u₀ := by
  classical
  refine ⟨T, fun t ↦ if 0 ≤ t ∧ ENNReal.ofReal t < T then u t else 0, ?_, ?_⟩
  · exact isEnergyCritIBNLSSolution_congr hu fun t ht0 htT ↦ by simp [ht0, htT]
  · intro t hnot
    simp [hnot]

private instance instPartialOrderCanonicalSol {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} :
    PartialOrder (CanonicalSol N hN b u₀) where
  le s₁ s₂ := s₁.T ≤ s₂.T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < s₁.T → s₂.u t = s₁.u t
  le_refl s := ⟨le_rfl, fun _ _ _ ↦ rfl⟩
  le_trans s₁ s₂ s₃ h12 h23 :=
    ⟨h12.1.trans h23.1, fun t ht0 htT ↦
      (h23.2 t ht0 (htT.trans_le h12.1)).trans (h12.2 t ht0 htT)⟩
  le_antisymm s₁ s₂ h12 h21 := by
    have hT : s₁.T = s₂.T := le_antisymm h12.1 h21.1
    rw [CanonicalSol.ext_iff]
    refine ⟨hT, funext fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t ∧ ENNReal.ofReal t < s₁.T
    · exact (h12.2 t ht.1 ht.2).symm
    · have ht2 : ¬ (0 ≤ t ∧ ENNReal.ofReal t < s₂.T) := by rwa [← hT]
      rw [s₁.zero_out t ht, s₂.zero_out t ht2]

/-- **Maximal forward continuation via Zorn's lemma**: every local energy-critical `H^2` solution
on `[0, T₀)` extends to a maximal energy-critical `H^2` solution on `[0, Tmax)` with `T₀ ≤ Tmax`. -/
theorem exists_maximal_of_local_energyCritIBNLSSolution {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {T₀ : ENNReal}
    {u_loc : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hloc : IsEnergyCritIBNLSSolution N hN b u₀ T₀ u_loc) :
    ∃ (Tmax : ENNReal) (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)),
      T₀ ≤ Tmax ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T₀ → u t = u_loc t) ∧
      IsMaximalEnergyCritIBNLSSolution N hN b u₀ Tmax u := by
  classical
  let s₀ : CanonicalSol N hN b u₀ := canonicalizeSol hloc
  let S : Set (CanonicalSol N hN b u₀) := {s | s₀ ≤ s}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch s₁ hs₁
    let Tstar : ENNReal := sSup (CanonicalSol.T '' c)
    have hs₁_le_Tstar : s₁.T ≤ Tstar := le_sSup ⟨s₁, hs₁, rfl⟩
    have hpos_Tstar : 0 < Tstar := s₁.sol.pos_tmax.trans_le hs₁_le_Tstar
    let ustar : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ) := fun t ↦
      if h : ∃ s ∈ c, 0 ≤ t ∧ ENNReal.ofReal t < s.T then h.choose.u t else 0
    have hustar_eq : ∀ s ∈ c, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < s.T → ustar t = s.u t := by
      intro s hs t ht0 htT
      have hex : ∃ s' ∈ c, 0 ≤ t ∧ ENNReal.ofReal t < s'.T := ⟨s, hs, ht0, htT⟩
      dsimp only [ustar]
      simp only [hex, ↓reduceDIte]
      obtain ⟨hsc, _, hts'⟩ := hex.choose_spec
      rcases eq_or_ne hex.choose s with heq | hne
      · rw [heq]
      · rcases hch hsc hs hne with hle | hge
        · exact (hle.2 t ht0 hts').symm
        · exact hge.2 t ht0 htT
    have hmem_iff : ∀ t : ℝ,
        (0 ≤ t ∧ ENNReal.ofReal t < Tstar) ↔ ∃ s ∈ c, 0 ≤ t ∧ ENNReal.ofReal t < s.T := by
      intro t
      constructor
      · rintro ⟨ht0, htT⟩
        obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := lt_sSup_iff.1 htT
        exact ⟨s, hs, ht0, hlt⟩
      · rintro ⟨s, hs, ht0, htT⟩
        exact ⟨ht0, htT.trans_le (le_sSup ⟨s, hs, rfl⟩)⟩
    have hustar_sol : IsEnergyCritIBNLSSolution N hN b u₀ Tstar ustar := by
      rw [isEnergyCritIBNLSSolution_def]
      refine ⟨hpos_Tstar, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hustar_eq s₁ hs₁ 0 le_rfl (by simpa using s₁.sol.pos_tmax), s₁.sol.init]
      · intro t ht
        obtain ⟨s, hs, ht0, ht_s⟩ := (hmem_iff t).1 ht
        have hsub : {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < s.T} ⊆
            {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < Tstar} :=
          fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_le (le_sSup ⟨s, hs, rfl⟩)⟩
        have hcont_s : ContinuousWithinAt ustar
            {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < s.T} t :=
          (s.sol.continuousOn t ⟨ht0, ht_s⟩).congr
            (fun τ hτ ↦ hustar_eq s hs τ hτ.1 hτ.2) (hustar_eq s hs t ht0 ht_s)
        refine hcont_s.mono_of_mem_nhdsWithin ?_
        rcases eq_or_ne s.T ⊤ with htop | hne_top
        · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Set.univ, univ_mem, fun τ hτ ↦ ⟨hτ.2.1, ?_⟩⟩
          rw [htop]; exact ENNReal.ofReal_lt_top
        · have hlt_r : t < s.T.toReal := by
            have h1 : ENNReal.ofReal t < ENNReal.ofReal s.T.toReal := by
              rwa [ENNReal.ofReal_toReal hne_top]
            exact (ENNReal.ofReal_lt_ofReal_iff
              (ENNReal.toReal_pos s.sol.pos_tmax.ne' hne_top)).1 h1
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Set.Iio s.T.toReal, Iio_mem_nhds hlt_r, fun τ hτ ↦ ⟨hτ.2.1, ?_⟩⟩
          rw [← ENNReal.ofReal_toReal hne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff
            (ENNReal.toReal_pos s.sol.pos_tmax.ne' hne_top)).2 hτ.1
      · intro t ht0 htT
        obtain ⟨s, hs, _, ht_s⟩ := (hmem_iff t).1 ⟨ht0, htT⟩
        rw [hustar_eq s hs t ht0 ht_s]
        exact s.sol.mass_const ht0 ht_s
      · intro t ht0 htT
        obtain ⟨s, hs, _, ht_s⟩ := (hmem_iff t).1 ⟨ht0, htT⟩
        rw [hustar_eq s hs t ht0 ht_s]
        exact s.sol.energy_const _ ht0 ht_s
      · intro hrad t ht0 htT
        obtain ⟨s, hs, _, ht_s⟩ := (hmem_iff t).1 ⟨ht0, htT⟩
        rw [hustar_eq s hs t ht0 ht_s]
        exact s.sol.radial_const hrad ht0 ht_s
      · intro T hT0 hTT
        obtain ⟨s, hs, _, hT_s⟩ := (hmem_iff T).1 ⟨hT0, hTT⟩
        obtain ⟨ε, δ, U, hε0, hδ0, hε_lim, hδ_lim, hU, happrox⟩ :=
          s.sol.exists_smoothReg_approx hT0 hT_s
        refine ⟨ε, δ, U, hε0, hδ0, hε_lim, hδ_lim, hU, fun η hη ↦ ?_⟩
        obtain ⟨K, hK⟩ := happrox η hη
        refine ⟨K, fun k hk t ht hUk ↦ ?_⟩
        rw [hustar_eq s hs t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hT_s)]
        exact hK k hk t ht hUk
    let ub : CanonicalSol N hN b u₀ :=
      ⟨Tstar, ustar, hustar_sol, fun t hnot ↦ by
        have h1 := mt (hmem_iff t).2 hnot
        dsimp only [ustar]; simp [h1]⟩
    have hub_le : ∀ z ∈ c, z ≤ ub := fun z hz ↦
      ⟨le_sSup ⟨z, hz, rfl⟩, fun t ht0 htT ↦ hustar_eq z hz t ht0 htT⟩
    exact ⟨ub, (hcS hs₁).trans (hub_le s₁ hs₁), hub_le⟩
  obtain ⟨m, hs₀_le_m, hmax⟩ := zorn_le_nonempty₀ S hchain s₀ (le_rfl : s₀ ≤ s₀)
  refine ⟨m.T, m.u, hs₀_le_m.1, ?_, ?_⟩
  · intro t ht0 htT
    rw [hs₀_le_m.2 t ht0 htT]
    dsimp [s₀, canonicalizeSol]; simp [ht0, htT]
  · rw [isMaximalEnergyCritIBNLSSolution_def]
    refine ⟨m.sol, fun T' v hT' hv_eq hv_sol ↦ ?_⟩
    let s' : CanonicalSol N hN b u₀ := canonicalizeSol hv_sol
    have hm_le_s' : m ≤ s' := ⟨hT'.le, fun t ht0 htT ↦ by
      change (if 0 ≤ t ∧ ENNReal.ofReal t < T' then v t else 0) = m.u t
      simp [ht0, htT.trans hT', hv_eq t ht0 htT]⟩
    have hs'_mem : s' ∈ S := hs₀_le_m.trans hm_le_s'
    have hs'_le_m : s' ≤ m := hmax.2 hs'_mem hm_le_s'
    exact not_le_of_gt hT' hs'_le_m.1

/-- Unmarked base case: `u(t) = 0` is a global (`Tmax = ⊤`) energy-critical `H^2` solution for
`u₀ = 0` whenever `5 ≤ N`. -/
theorem isEnergyCritIBNLSSolution_zero {N : ℕ} (hN : 5 ≤ N) (b : ℝ) :
    IsEnergyCritIBNLSSolution N hN b 0 ⊤ (fun _ ↦ 0) := by
  rw [isEnergyCritIBNLSSolution_def]
  refine ⟨ENNReal.zero_lt_top, rfl, continuous_const.continuousOn,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun hrad _ _ _ ↦ hrad, fun T _ _ ↦ ?_⟩
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ 1 / ((k : ℝ) + 1), fun _ _ ↦ 0,
    fun k ↦ by positivity, fun k ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat,
    fun k ↦ ?_, fun η hη ↦ ⟨0, fun k _ t ht hUk ↦ ?_⟩⟩
  · rw [isSmoothRegIBNLSSolution_def]
    refine ⟨contDiff_const, fun _ _ ↦ MemLp.zero, ?_, fun t _ x ↦ ?_⟩
    · intro _ _
      have h0 : Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)) = 0 := by simp
      rw [h0]; exact MemLp.zero
    · have hd0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := deriv_const t (0 : ℂ)
      have hΔ0 : Δ (Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ))) x = 0 := by
        have h1 : Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)) =
            (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)) := by ext; simp
        rw [h1]; simp
      rw [hd0, hΔ0]; simp
  · have hzero_h2 : ∀ (hc : ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)))
        (hm0 : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)) 2 volume)
        (hmΔ : MemLp (Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ))) 2 volume),
        ofContDiffMemLpH2 hc hm0 hmΔ = 0 := fun hc hm0 hmΔ ↦ by
      have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp; omega
      by_contra hne
      have hlap_pos := norm_sobolevH2Laplacian_pos_of_ne_zero hfin hne
      have hlap0 := sobolevH2Laplacian_ofContDiffMemLpH2_ae hc hm0 hmΔ
      have hΔ0 : Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℂ)) = 0 := by simp
      rw [hΔ0] at hlap0
      have hlap_zero : sobolevH2Laplacian (ofContDiffMemLpH2 hc hm0 hmΔ) = 0 :=
        Lp.ext (hlap0.trans (Lp.coeFn_zero ℂ 2 volume).symm)
      rw [hlap_zero, norm_zero] at hlap_pos
      exact lt_irrefl 0 hlap_pos
    rw [hzero_h2 _ (hUk.memLp t ht) (hUk.memLp_laplacian t ht), sub_self, norm_zero]
    exact hη

/-- Unmarked base case: `u(t) = 0` is a global maximal energy-critical `H^2` solution for `u₀ = 0`
whenever `5 ≤ N`. -/
theorem isMaximalEnergyCritIBNLSSolution_zero {N : ℕ} (hN : 5 ≤ N) (b : ℝ) :
    IsMaximalEnergyCritIBNLSSolution N hN b 0 ⊤ (fun _ ↦ 0) :=
  isMaximalEnergyCritIBNLSSolution_of_top (isEnergyCritIBNLSSolution_zero hN b)

/-- Unmarked sharpness: no finite `T < ⊤` is maximal for the zero trajectory `u ≡ 0`, since `u ≡ 0`
extends globally to `⊤`. -/
theorem not_isMaximalEnergyCritIBNLSSolution_zero_lt_top {N : ℕ} (hN : 5 ≤ N) (b : ℝ)
    {T : ENNReal} (hT : T < ⊤) :
    ¬ IsMaximalEnergyCritIBNLSSolution N hN b 0 T (fun _ ↦ 0) := by
  intro hmax
  exact hmax.not_extend hT (fun _ _ _ ↦ rfl) (isEnergyCritIBNLSSolution_zero hN b)

/-- Unmarked intended-domain witness: for every `5 ≤ N` and `0 ≤ b < 4`, rescaling the radial
complex Gaussian `gaussianH2ℂ` produces a nonzero radial `u₀ ∈ H^{2}(ℝ^N, ℂ)` with strictly
negative critical IBNLS energy `biharmonicEnergy hn b u₀ < 0`. -/
theorem exists_radial_negative_energy_h2 {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb0 : 0 ≤ b)
    (hb4 : b < 4) :
    ∃ u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ),
      u₀ ≠ 0 ∧
      IsRadialH2 u₀ ∧
      biharmonicEnergy (by simp [hN] : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b u₀ <
        0 := by
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp [hN]
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp; omega
  let g : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) := gaussianH2ℂ (E := EuclideanSpace ℝ (Fin N))
  have hg_ne : g ≠ 0 := gaussianH2ℂ_ne_zero
  have hg_rad : IsRadialH2 g := isRadialH2_gaussianH2ℂ
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hfin hb4.le
  have hp_gt2 : 2 < p := two_lt_rellichSobolevExp hfin hb4
  have hint_g := integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4.le g
  have hI_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin N),
      ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p := by
    by_contra hle
    push Not at hle
    have hnn : ∀ x : EuclideanSpace ℝ (Fin N),
        0 ≤ ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p := fun _ ↦ by positivity
    have hzero_int : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p) = 0 :=
      le_antisymm hle (integral_nonneg hnn)
    have hae_zero : (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint_g).1 hzero_int
    have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, x ≠ 0 := by
      have : Nontrivial (EuclideanSpace ℝ (Fin N)) := Module.nontrivial_of_finrank_pos hfin_pos
      exact ae_iff.2 (by simp [measure_singleton])
    have hae_g : (sobolevH2Value g : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hae_zero, hae_nz] with x hx hnx
      have hxb : 0 < ‖x‖ ^ (-b) := Real.rpow_pos_of_pos (norm_pos_iff.2 hnx) _
      have h1 : ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p = 0 := hx
      have hp0 : ‖sobolevH2Value g x‖ ^ p = 0 := (mul_eq_zero.1 h1).resolve_left hxb.ne'
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').1 hp0)
    have hval0 : sobolevH2Value g = 0 := Lp.ext (hae_g.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    have hgrad_pos := sum_norm_sobolevH2Partial_sq_pos_of_ne_zero hfin_pos
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))) hg_ne
    have hgrad_le := sum_norm_sobolevH2Partial_sq_le_laplacian_mul_value
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))) g
    rw [hval0, norm_zero, mul_zero] at hgrad_le
    linarith
  have hN5 : (5 : ℝ) ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
    exact_mod_cast hfin
  set A : ℝ := (1 / 2 : ℝ) * ‖sobolevH2Laplacian g‖ ^ 2
  set B : ℝ := (((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 4) /
      (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - b))) *
    ∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p
  have hB_pos : 0 < B := mul_pos (div_pos (by linarith) (by linarith)) hI_pos
  have ht : Tendsto (fun c : ℝ ↦ c ^ (p - 2) * B) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hp_gt2)).atTop_mul_const hB_pos
  obtain ⟨c, hc_gt, hc1⟩ := ((tendsto_atTop.1 ht (A + 1)).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hc0 : 0 < c := by linarith
  refine ⟨(c : ℂ) • g, ?_, hg_rad.smul (c : ℂ), ?_⟩
  · exact smul_ne_zero (Complex.ofReal_ne_zero.2 hc0.ne') hg_ne
  · have hae_smul : (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ ^ (-b) * ‖sobolevH2Value ((c : ℂ) • g) x‖ ^ p) =ᵐ[volume]
        fun x ↦ c ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p) := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (c : ℂ) (sobolevH2Value g)] with x hx
      rw [hx, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hc0.le,
        Real.mul_rpow hc0.le (norm_nonneg _)]
      ring
    have hnorm_smul : ‖sobolevH2Laplacian ((c : ℂ) • g)‖ ^ 2 =
        c ^ 2 * ‖sobolevH2Laplacian g‖ ^ 2 := by
      rw [map_smul, norm_smul, Complex.norm_of_nonneg hc0.le, mul_pow]
    rw [biharmonicEnergy_def, hnorm_smul, integral_congr_ae hae_smul, integral_const_mul]
    have hsplit : c ^ p = c ^ 2 * c ^ (p - 2) := by
      rw [← Real.rpow_two c, ← Real.rpow_add hc0]; congr 1; ring
    have hrew : (1 / 2 : ℝ) * (c ^ 2 * ‖sobolevH2Laplacian g‖ ^ 2) -
        (((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 4) /
          (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - b))) *
          (c ^ p * ∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value g x‖ ^ p) =
        c ^ 2 * (A - c ^ (p - 2) * B) := by
      rw [hsplit]; dsimp [A, B]; ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc0) (by linarith)

/-- Equivalence between the An–Ryu–Kim `H^2` nonlinearity-regularity condition
`1 ≤ (8 - 2 * b) / (N - 4)` and `b ≤ (12 - N) / 2` for `5 ≤ N`. -/
theorem one_le_energyCritExponent_iff {N : ℕ} (hN : 5 ≤ N) {b : ℝ} :
    1 ≤ (8 - 2 * b) / ((N : ℝ) - 4) ↔ b ≤ (12 - (N : ℝ)) / 2 := by
  have hN4 : (0 : ℝ) < (N : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [one_le_div hN4]
  constructor <;> intro h <;> linarith

/-- Any dimension `N` admitting `0 < b ≤ (12 - N) / 2` satisfies `N ≤ 11`. -/
theorem le_eleven_of_pos_le_half_twelve_sub {N : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb_ark : b ≤ (12 - (N : ℝ)) / 2) : N ≤ 11 := by
  have hlt : (N : ℝ) < 12 := by linarith
  have hnat : N < 12 := by exact_mod_cast hlt
  omega

end UnmarkedMaximalAndWitnesses

end PaperLib.BiharmonicSchrodinger
